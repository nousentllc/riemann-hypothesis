"""Compare the pinned NDJSON writers' expression-sharing and declaration code."""
import argparse
import hashlib
import json
from pathlib import Path


def identity(data):
    return hashlib.sha256(data).hexdigest()


def inspect(standalone_path, bundled_path):
    result = {}
    sections = [
        ("index_lookup_and_emission", "@[inline]\ndef getIdx", "def dumpName"),
        ("expression_and_dependency_writer", "partial def dumpExprAux", "def dumpMetadata"),
    ]
    for label, path in (("standalone", standalone_path), ("bundled", bundled_path)):
        data = path.read_bytes()
        text = data.decode().replace("public partial def ", "partial def ").replace("public def ", "def ")
        spans = {}
        for name, start, end in sections:
            segment = text[text.index(start):text.index(end, text.index(start))].encode()
            spans[name] = {"sha256": identity(segment), "bytes": len(segment)}
        result[label] = {"file_sha256": identity(data), "spans": spans}
    result["normalized_spans_match"] = result["standalone"]["spans"] == result["bundled"]["spans"]
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("standalone", type=Path)
    parser.add_argument("bundled", type=Path)
    args = parser.parse_args()
    print(json.dumps(inspect(args.standalone, args.bundled), indent=2))
