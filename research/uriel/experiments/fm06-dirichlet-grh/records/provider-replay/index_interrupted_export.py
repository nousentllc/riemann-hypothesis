"""Locate complete, named target records in the saved stock-export prefix."""
import argparse
import hashlib
import json
from pathlib import Path

from provider_restore import load, write


def index_stream(stream, targets, checkpoint):
    names = [case["name"] for case in load(targets)]
    prefixes = {""}
    for name in names:
        parts = name.split(".")
        prefixes.update(".".join(parts[:i]) for i in range(1, len(parts) + 1))
    wanted = set(names)
    known = {0: ""}
    digest = hashlib.sha256()
    end = 0
    incomplete = 0
    records = {}
    with stream.open("rb") as file:
        for line in file:
            begin = end
            end += len(line)
            digest.update(line)
            if not line.endswith(b"\n"):
                incomplete = len(line)
                continue
            if line.startswith(b'{"in":'):
                item = json.loads(line)
                string = item.get("str")
                if string and string["pre"] in known:
                    path = ".".join(filter(None, (known[string["pre"]],string["str"])))
                    if path in prefixes:
                        known[item["in"]] = path
            elif line.startswith((b'{"thm":',b'{"def":')):
                kind, item = next(iter(json.loads(line).items()))
                name = known.get(item["name"])
                if name in wanted:
                    if name in records or not all(type(item[key]) is int for key in ("type","value")):
                        raise ValueError("Unexpected target record for " + name)
                    records[name] = dict(kind=kind, byte_start=begin, byte_end_exclusive=end,
                                         type_id=item["type"], value_id=item["value"])
    expected = load(checkpoint)["streams"]["500"]
    if end != expected["bytes"] or digest.hexdigest() != expected["sha256"]:
        raise ValueError("Saved input differs from the pause receipt")
    return dict(bytes=end, sha256=digest.hexdigest(), incomplete_final_line_bytes=incomplete,
                complete_target_records=records, missing_names=[n for n in names if n not in records],
                scope="Positions of complete target declarations in an unfinished stream. No checker verdict.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stream","targets","checkpoint","out"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    result = index_stream(args.stream,args.targets,args.checkpoint)
    write(args.out,result)
    print(len(result["complete_target_records"]), "complete target records; absent:", result["missing_names"])
