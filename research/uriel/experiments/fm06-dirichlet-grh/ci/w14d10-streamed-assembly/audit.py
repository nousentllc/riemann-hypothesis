import hashlib,json,pathlib,re,sys
p=pathlib.Path(sys.argv[1]);m=sys.argv[2];v=json.loads((p/(m+"-plan.json")).read_text())
src=p/(m+".lean");log=(p/(m+".log")).read_text();a=re.findall(r"'"+re.escape(v["root"])+r"' depends on axioms:\s*\[([^\]]*)\]",log)
assert len(a)==1 and "sorryAx" not in log and not re.search(rb'\b(sorry|admit|native_decide)\b',src.read_bytes())
ax=sorted(x.strip() for x in a[0].split(",") if x.strip());assert set(ax)<={"Classical.choice","Quot.sound","propext"}
t=(p/(m+"-resource.log")).read_text()
def metric(k):return re.search(re.escape(k)+r":\s*(.+)",t).group(1).strip()
assert metric("Exit status")=="0"
print(json.dumps({"status":"PASS","roots":{v["root"]:ax},"source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"olean_sha256":hashlib.sha256((p/(m+".olean")).read_bytes()).hexdigest(),"wall":metric("Elapsed (wall clock) time (h:mm:ss or m:ss)"),"max_rss_kib":int(metric("Maximum resident set size (kbytes)")),**v},indent=2))
