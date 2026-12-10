import hashlib,json,pathlib,re,sys
p=pathlib.Path(sys.argv[1]);a=json.loads((p/"batch-plan.json").read_text());s=(p/"batch.log").read_text()
m=re.findall(r"'"+re.escape(a["root"])+r"' depends on axioms:\s*\[([^\]]*)\]",s)
assert len(m)==1 and "sorryAx" not in s
ax=sorted(x.strip() for x in m[0].split(",") if x.strip())
assert set(ax)<={"propext","Classical.choice","Quot.sound"}
def sha(path):
    with path.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
src=p/(a["module"]+".lean"); assert not re.search(rb'\b(sorry|admit|native_decide)\b',src.read_bytes())
print(json.dumps({"status":"PASS",**a,"roots":{a["root"]:ax},"source_sha256":sha(src),"olean_sha256":sha(p/(a["module"]+".olean"))},indent=2))
