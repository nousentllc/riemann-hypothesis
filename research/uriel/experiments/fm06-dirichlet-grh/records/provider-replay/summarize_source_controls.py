"""Compare the two source-build arms and validate that only the module root changed."""
import argparse
from pathlib import Path
from provider_restore import load, sha, write


def control(work):
    files = {"source_root":"source-build-two.json", "repository_root":"source-build-reporoot.json",
             "divergence":"source-build-two-differences.json"}
    src, repo, diff = (load(work / f) for f in files.values())
    for key in ("provider","source_archive_sha256","lean_sha256","original_lakefile_sha256","owner_audit_sha256",
                "reader_sha256","overlay_size","overlay_module_list_sha256"):
        assert src[key] == repo[key], key
    assert diff["source_build_receipt_sha256"] == sha(work/files["source_root"])
    assert set(src["results"]) == set(repo["results"]) == set(diff["results"]) and len(src["results"]) == 2
    rows = {}
    for name, a in src["results"].items():
        b = repo["results"][name]
        for key in ("source","module","cached_parts","imports_used"):
            assert a[key] == b[key]
        assert all(r[job]["exit"] == 0 for r in (a,b) for job in ("compiler","comparison"))
        c1, c2 = a["compiler"]["command"], b["compiler"]["command"]
        i = c1.index("-R")+1
        assert c1[i] == "src" and c2[i] == "." and c1[:i] + c1[i+1:] == c2[:i] + c2[i+1:]
        obs = diff["results"][name]["observation"]
        assert obs["self_controls_no_divergence"]
        fresh_from_cached = {n.replace("_private.src.","_private.",1) for n in obs["cache_only"]}
        assert all(n.startswith("_private.src."+a["module"]) for n in obs["cache_only"])
        assert fresh_from_cached == set(obs["fresh_only"])
        def result(r):
            return dict(type_equal=r["expressions"]["type_equal"], proof_equal=r["expressions"]["proof_equal"],
                        matching_part_count=sum(r["identical_part"].values()),compile_wall_seconds=r["compiler"]["wall_seconds"],
                        peak_rss_bytes=r["compiler"]["peak_rss_bytes"])
        rows[name]=dict(source_root=result(a), repository_root=result(b),
                        cached_named_constants=obs["cached_named_constants"], fresh_named_constants=obs["fresh_named_constants"],
                        changed_private_names=len(obs["cache_only"]), first_non_alpha_divergence=obs["first_non_alpha_divergence"])
    write(work/"source-build-control.json",dict(provider=src["provider"],
          receipt_sha256={label:sha(work/name) for label,name in files.items()},changed_compiler_option="-R src versus -R .",
          source_equivalence="Both source files match their pinned Git blob; the compiler, declared options and dependency overlay match across arms.",
          results=rows, scope="This control concerns the two named theorem owners and their three olean regions each."))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--work",type=Path,required=True)
    control(p.parse_args().work)
