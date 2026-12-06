#!/usr/bin/env python3
"""Decode a Lean NDJSON export (format 3.1.0) and render named roots exactly as
tools/GroundTruth.lean renders them from the live environment.
Usage: decode.py EXPORT.ndjson NAME [NAME ...]   -> lines "NAME<TAB>type|value<TAB>rendering"
"""
import json, sys
sys.setrecursionlimit(100000)
path, roots = sys.argv[1], sys.argv[2:]
names, exprs, decls = {0: ""}, {}, {}
for line in open(path):
    o = json.loads(line)
    if "in" in o:
        k = next(x for x in o if x != "in"); v = o[k]
        pre = names[v["pre"]]; comp = v["str"] if k == "str" else str(v["i"])
        names[o["in"]] = f"{pre}.{comp}" if pre else comp
    elif "ie" in o:
        exprs[o["ie"]] = o
    else:
        for k in ("def", "thm", "opaque", "axiom"):
            if k in o:
                decls[names[o[k]["name"]]] = o[k]
memo = {}
def r(i):
    if i in memo: return memo[i]
    o = exprs[i]; k = next(x for x in o if x != "ie"); v = o[k]
    if k == "bvar": s = f"#{v}"
    elif k == "sort": s = "Sort"
    elif k == "const": s = f"`{names[v['name']]}"
    elif k == "app": s = f"({r(v['fn'])} {r(v['arg'])})"
    elif k == "lam": s = f"(fun {names[v['name']]}:{v['binderInfo']} {r(v['type'])} => {r(v['body'])})"
    elif k == "forallE": s = f"(forall {names[v['name']]}:{v['binderInfo']} {r(v['type'])}, {r(v['body'])})"
    elif k == "letE": s = f"(let {names[v['name']]} {r(v['type'])} := {r(v['value'])}; {r(v['body'])})"
    elif k == "natVal": s = str(v)
    elif k == "strVal": s = json.dumps(v)
    elif k == "mdata": s = r(v["expr"])
    elif k == "proj": s = f"({r(v['struct'])}.{names[v['typeName']]}.{v['idx']})"
    else: s = "?"
    memo[i] = s; return s
for n in roots:
    d = decls[n]
    print(f"{n}\ttype\t{r(d['type'])}")
    if "value" in d: print(f"{n}\tvalue\t{r(d['value'])}")
