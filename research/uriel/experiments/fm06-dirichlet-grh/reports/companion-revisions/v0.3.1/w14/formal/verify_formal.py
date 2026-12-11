#!/usr/bin/env python3
"""Reconcile retained W14 evidence. No Lean compilation or independent proof replay."""
import argparse
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile

B = 10_000_000
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
STEM = 'FM06.OddScale.B10000000Y167'
FULL_SHA = '4f41f9d9f578a0ac9b637038d94e5e6365d89c13bad27ae3a06c0893cb7bf9ad'
GLOBAL_SHA = 'b8fb0bb2221b7c44f618266d72df085d151228edb2c81e49e5bb004b1d56da38'
ROOT = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()


def verified_members(path, expected_sha):
    check(sha(path.read_bytes()) == expected_sha, f'{path.name} outer SHA-256')
    with ZipFile(path) as z:
        names = z.namelist()
        check(len(set(names)) == len(names) and z.testzip() is None, 'duplicate member or CRC')
        files = {name: z.read(name) for name in names}
    covered = {}
    for row in files['SHA256SUMS'].decode().splitlines():
        m = re.fullmatch(r'([a-f0-9]{64})  (?:\./)?(.+)', row)
        check(m is not None, 'malformed SHA256SUMS row')
        digest, name = m.groups()
        check(name not in covered and name in files, 'duplicate or absent listed member')
        check(sha(files[name]) == digest, f'inner SHA-256 {name}')
        covered[name] = digest
    check(set(covered) == set(files) - {'SHA256SUMS'}, 'manifest coverage')
    return files


def typed_axioms(log):
    return {r: set(a.split(', ')) for r, a in re.findall(
        r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", log.decode(), re.M)}


def parse_decision_tree(source, batches):
    # The actual aggregate is a binary tree. Compare each leaf's inclusive
    # interval against its own accepted type, including the asymmetric midrange.
    operations = iter(re.findall(r'by_cases hcut : f < (\d+)|· exact FM06\.OddScale\.B10000000Y167Batch(\d+)\.excluded', source))
    leaves = []

    def visit(lo, hi):
        cut, batch = next(operations)
        if cut:
            boundary = int(cut)
            check(lo < boundary <= hi, 'split out of range')
            visit(lo, boundary - 1)
            visit(boundary, hi)
        else:
            b = batches[int(batch)]
            check((lo, hi) == (b['lo'], b['hi']), f'branch interval {batch}')
            leaves.append(int(batch))

    visit(3, B)
    check(next(operations, None) is None and leaves == list(range(100)), 'decision tree exhaustiveness')


def resource_fields(data):
    text = data.decode()
    return {'wall_time': re.search(r'Elapsed .*?: (\S+)\n', text)[1],
            'peak_rss_kib': int(re.search(r'Maximum resident set size \(kbytes\): (\d+)', text)[1]),
            'major_page_faults': int(re.search(r'Major \(requiring I/O\) page faults: (\d+)', text)[1]),
            'exit_code': int(re.search(r'Exit status: (\d+)', text)[1])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('full100', type=Path)
    parser.add_argument('--sealed-w14', type=Path, help='v0.3.0 w14 directory containing evidence/accepted-2026-12-10')
    parser.add_argument('--global-zip', type=Path, help='optional exact accepted global artifact 16457717195')
    args = parser.parse_args()
    p = verified_members(args.full100, FULL_SHA)
    get = lambda name: json.loads(p[name])
    plan, rec = get('OddScaleAll10M-plan.json'), get('recovery-receipt.json')
    batches = rec['batches']
    source = p['OddScaleAll10M.lean'].decode()
    check(len(p) == 71 and sum(map(len, p.values())) == 2_507_449, 'result inventory')
    check(plan['records'] == batches and len(batches) == 100 and plan['cutoff'] == 167 and plan['B'] == B and plan['conductor_hi'] == B, 'plan')
    check(rec['status'] == 'PASS' and rec['module_count'] == 2100 and rec['run'] == 48485480115, 'production receipt')
    check(sum(b['import_bytes'] for b in batches) == rec['import_bytes'] == 89_461_723_864, 'logical import total')
    check(sum(b['part_root_count'] + 1 for b in batches) == rec['group_and_batch_root_count'] == 315107, 'root total')
    check([b['batch'] for b in batches] == list(range(100)) and all(a['hi'] + 1 == b['lo'] for a,b in zip(batches,batches[1:])), 'adjacency')
    check([b['root'] for b in batches] == [f'{STEM}Batch{i:03}.excluded' for i in range(100)], 'batch root set')
    check(len({b['job_id'] for b in batches}) == len({b['artifact_id'] for b in batches}) == 100, 'unique provenance')
    imports = [b['module'] for b in batches]
    for src in ['OddScaleAll10M.lean','OddScaleImports100.lean']:
        check(re.findall(r'^import (\w+)$', p[src].decode(), re.M) == imports, '100 imports in '+src)
    log = p['OddScaleImports100.log'].decode()
    signatures = re.findall(r'(FM06\.OddScale\.B10000000Y167Batch\d+\.excluded) \{f l : ℕ\} \[NeZero f\] \(hlo : (\d+) ≤ f\) \(hhi : f ≤ (\d+)\)\n  \(χ : DirichletCharacter ℂ f\) \(hl : Nat.Prime l\) \(hl3 : 3 ≤ l\) \(ho : orderOf χ = l\) \(hp : χ.IsPrimitive\) :\n  10000000 < FM06\.Obstruction\.obstructionCost f 167 χ', log)
    check(signatures == [(b['root'],str(b['lo']),str(b['hi'])) for b in batches], 'all elaborated batch signatures')
    parse_decision_tree(source, batches)
    aggregate = {STEM + '.completeOdd': AXIOMS}
    check(typed_axioms(p['OddScaleAll10M.log']) == aggregate, 'aggregate axiom readback')
    modules = ('OddScaleAll10M','OddScaleImports100')
    for module in modules:
        v = get(module+'-verdict.json')
        check(v['records'] == batches and v['status'] == 'PASS' and v['imported_batch_count'] == 100, 'matching verdict')
        check(v['source_sha256'] == sha(p[module+'.lean']) and v['olean_sha256'] == sha(p[module+'.olean']), 'source/object binding')
        check(v['recovery_receipt_sha256'] == sha(p['recovery-receipt.json']), 'recovery binding')
        r = resource_fields(p[module+'-resource.log'])
        check((v['wall'],v['max_rss_kib'],v['major_page_faults'],0) == tuple(r.values()), 'resource log '+module)
    finite = get('finite-adapter-verdict.json')
    for name, digest in finite['source_sha256s'].items():
        check(all(sha(p[f'{directory}/{name}']) == digest for directory in ['finite-sources','W14WaveBAdapter','W14WaveBFinite']), 'three source copies '+name)
    expected_roots = {'FM06.WaveB.'+name for name in ('finitePremiseFromOdd','globalSharpFromOdd','oddPremise','finitePremise','globalSharpFromFinite')}
    roots = {}
    for module, info in finite['compiled_modules'].items():
        check(sha(p[module+'.olean']) == info['sha256'] and len(p[module+'.olean']) == info['bytes'], 'finite object')
        check(sha(p[module+'-resource.log']) == info['resource_sha256'], 'finite resource digest')
        check(p[module+'.log'] == p[module+'/kernel.log'], 'finite readback duplicate')
        roots.update(typed_axioms(p[module+'.log']))
    check(roots == {r:AXIOMS for r in expected_roots} == {r:set(v) for r,v in finite['roots'].items()}, 'five finite roots')
    metadata = json.loads((ROOT/'provider-readback.json').read_text())
    provider = {b['id']:b for b in metadata['producer']}
    custody = json.loads((ROOT/'producer-custody.json').read_text())
    check(custody['release_draft'] and len(provider) == len(custody['files']) == 100, 'custody scope')
    for i, b in enumerate(batches):
        v, c = provider[b['artifact_id']], custody['files'][i]
        check(not v['expired'] and v['digest'] == 'sha256:'+b['artifact_sha256'] and v['name'] == b['artifact_name'] and v['bytes'] == b['zip_bytes'] and v['source'] == rec['pin'], 'live metadata '+str(i))
        check(c['sha256'] == b['artifact_sha256'] and c['bytes'] == b['zip_bytes'] and c['source_head'] == rec['pin'] and all(c[k] == b[k] for k in ('job_id','run_attempt','artifact_id','batch')) and all(c['proof'][k] == b[k] for k in ('lo','hi','root','olean_sha256')), 'custody identity '+str(i))
    check(len({r['release_asset_id'] for r in custody['files']}) == 100 and [r['batch_count'] for r in custody['snapshots']] == [86,14], 'custody coverage')
    g3 = get('g3-recovery-receipt.json')
    stored_g3 = next(r for r in json.loads((ROOT/'g3-custody.json').read_text())['records'] if r['artifact'] == g3['artifact'])
    check(stored_g3['sha256'] == g3['sha256'] and stored_g3['bytes'] == g3['bytes'] and stored_g3['release_asset_id'] == 859365162, 'G3 draft readback')
    check(not metadata['g3']['expired'] and metadata['g3']['digest'] == 'sha256:'+g3['sha256'] and len(g3['imports']) == 82, 'G3 metadata')
    result = {'audit':'retained receipts and source readback','full100_sha256':FULL_SHA,'manifest_entries':len(p)-1,'zip_members':len(p),'readback_batch_signatures':len(signatures),'decision_tree_leaves':100,'aggregate_roots':1,'finite_roots':len(roots),'producer_zip_bytes':sum(b['zip_bytes'] for b in batches),'logical_producer_import_bytes':rec['import_bytes'],'g3_required_imports':len(g3['imports']),'original_run_chronology':'compile → final resource recording → failed cleanup → successful artifact upload','lean_executed_here':False}
    if args.sealed_w14:
        d = args.sealed_w14/'evidence/accepted-2026-12-10'
        entries = json.loads((d/'source-map.json').read_text())
        for r in entries:
            contents = (args.sealed_w14/r['local_file']).read_bytes()
            check((len(contents),sha(contents),git_blob(contents)) == (r['bytes'],r['sha256'],r['git_blob']), 'sealed source '+r['local_file'])
        acc = json.loads((d/'FULL100-ACCEPTANCE.json').read_text())
        check(acc['provenance']['artifact_sha256'] == FULL_SHA and acc['finite_roots'] == finite['roots'], 'sealed acceptance')
        for module, resources in acc['resources'].items():
            check(resource_fields(p[module+'-resource.log']) == resources, 'original full statistics '+module)
        check((d/'finite-adapter-verdict.json').read_bytes() == p['finite-adapter-verdict.json'], 'sealed finite verdict')
        for name in ('FiniteSharpFromOdd','W09GlobalEnvelope','W14WaveBFinite','W14WaveBAdapter'):
            check((d/(name+'.lean')).read_bytes() == p['finite-sources/'+name+'.lean'], 'sealed finite source '+name)
        global_verdict = json.loads((d/'global-verdict.json').read_text())
        check(sha((d/'W14WaveBGRHGlobal.lean').read_bytes()) == global_verdict['source_sha256'], 'global source')
        check(typed_axioms((d/'global-kernel-readback.log').read_bytes()) == {r:AXIOMS for r in global_verdict['roots']} and len(global_verdict['roots'])==7, 'three inputs + four global conclusions')
        result['sealed_source_map_entries'] = len(entries)
    if args.global_zip:
        global_files = verified_members(args.global_zip, GLOBAL_SHA)
        check(global_files['fm06-wave-b-full100-48514539474-1.zip'] == args.full100.read_bytes(), 'nested receipt exact bytes')
        v = json.loads(global_files['verdict.json'])
        check(sha(global_files['W14WaveBGRHGlobal.olean']) == v['olean_sha256'] and sha(global_files['W14WaveBGRHGlobal.lean']) == v['source_sha256'], 'global source/object hashes')
        check(v['remaining_premises'] == ['FM06.W09.Global.MiddlePremises','Erdos985.DirichletLNonvanishingRightOfHalf'], 'global external premises')
        check(all(global_files['accepted/full100/'+n]==raw for n,raw in p.items()), 'nested member comparison')
        if args.sealed_w14:
            check((d/'global-kernel-readback.log').read_bytes() == global_files['kernel.log'] and (d/'global-verdict.json').read_bytes() == global_files['verdict.json'], 'global sealed readback')
        result['global_archive_manifest_entries'] = len(global_files)-1
        result['global_olean_bytes'] = len(global_files['W14WaveBGRHGlobal.olean'])
        result['global_composition_roots'] = len(v['new_global_roots'])
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
