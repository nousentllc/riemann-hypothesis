from pathlib import Path
import csv,json,re,hashlib,subprocess,sys,math
from fractions import Fraction as Q
from collections import Counter
import argparse
parser=argparse.ArgumentParser(description='Recheck Table 1 against the two supplied original PDFs and frozen FM-06 evidence.')
parser.add_argument('--original',type=Path,required=True)
parser.add_argument('--errata',type=Path,required=True)
parser.add_argument('--revision-dir',type=Path,required=True,help='Extracted FM06_Reviewer2_Revision directory')
parser.add_argument('--parent-sweep-dir',type=Path,required=True,help='Extracted Three-Verifiable-Corrections-v6/subgroup-record-sweep directory')
parser.add_argument('--prior-point-audit',type=Path,required=True,help='Specialist package audit/point-recheck.json')
parser.add_argument('--out',type=Path,required=True)
args=parser.parse_args(); R=args.revision_dir; OUT=args.out; OUT.mkdir(parents=True,exist_ok=True)
PARENT=args.parent_sweep_dir; AUDIT=args.prior_point_audit
sys.path.insert(0,str(R/'code'))
from exact_cutoff import log_rational,ln2
from uniform_hnf_sample import check
# Visual transcription of the supplied scans (p.77 and errata p.5),
# checked independently against the layout-preserving PDF text layer below.
ORIG='''3 2 13.417211 1.000000
4 3 4.592292 1.000000
6 5 3.316650 1.666667
12 7 2.145161 1.400000
20 11 2.319711 1.571429
24 13 2.452159 1.857143
120 17 1.571711 1.307692
780 23 1.262652 1.000000
920 29 1.533720 1.260870
1364 37 1.797547 1.275862
6090 41 1.506324 1.108108
26220 47 1.380249 1.093023
53570 53 1.412988 1.127660
67044 59 1.528140 1.113208
205608 61 1.380156 1.033898
249690 67 1.482887 1.135593
2225685 73 1.290801 1.000000
3442296 79 1.341717 1.082192
5053620 97 1.591658 1.227848
60369855 101 1.354115 1.041237
191895456 103 1.269674 1.000000
475528443 107 1.239532 1.000000
715236599 109 1.229120 1.000000'''
ERR='''3 2 13.417211 1.000000
4 3 4.592292 1.000000
6 5 3.316650 1.666667
12 7 2.145161 1.400000
20 11 2.319711 1.571429
24 13 2.452159 1.857143
70 19 2.142920 1.461538
714 31 1.736978 1.347826
1364 37 1.797547 1.275862
2706 43 1.824282 1.387097
26220 47 1.380249 1.093023
53570 53 1.412988 1.127660
67044 59 1.528140 1.113208
164220 71 1.648685 1.203390
5053620 97 1.591658 1.227848
60369855 101 1.354115 1.041237
191895456 103 1.269674 1.000000
475528443 107 1.239532 1.000000
715236599 109 1.229120 1.000000'''
def parse(s): return [(int(n),int(g),a,ap) for n,g,a,ap in (x.split() for x in s.splitlines())]
original,errata=parse(ORIG),parse(ERR)
assert len(original)==23 and len(errata)==19
paths=[args.original,args.errata]
pattern=r'^\s*(\d+)\s+(\d+)\s+(\d+\.\d{6})\s+(\d+\.\d{6})\s*$'
for path,page,rows in zip(paths,[9,5],[original,errata]):
    s=subprocess.check_output(['pdftotext','-f',str(page),'-l',str(page),'-layout',str(path),'-'],text=True)
    parsed=[(int(n),int(g),a,ap) for n,g,a,ap in re.findall(pattern,s,re.M)]
    assert parsed==rows,(path,parsed)
for rows,name,gcol in [(original,'printed-table.csv','G_printed'),(errata,'errata-table.csv','G')]:
    old=list(csv.DictReader((PARENT/'baseline'/name).open()));assert [(int(x['n']),int(x[gcol])) for x in old]==[(n,g) for n,g,*_ in rows]
PR=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
P=128;S=1<<P
def rounded(x):return (x*10**6+Q(1,2)).__floor__()
def fmt(i):return f'{i//10**6}.{i%10**6:06d}'
def val(n,g):
    l,u=log_rational(n,1,P); ll=log_rational(l,S,P)[0];uu=log_rational(u,S,P)[1];l2,u2=ln2(P); assert ll>0
    low,high=Q(g*l2*S,u*uu),Q(g*u2*S,l*ll); a,b=rounded(low),rounded(high);assert a==b
    p=PR[n.bit_length()-2]; ap=Q(g,p);assert (ap*10**6+Q(1,2)).denominator!=1
    return fmt(a),fmt(rounded(ap)),p
rr=list(csv.DictReader((R/'receipts/candidate-replacement-table.csv').open())); records=[(int(x['n']),int(x['G'])) for x in rr]
recordmap=dict(records); origmap={n:(g,a,ap) for n,g,a,ap in original}; errmap={n:(g,a,ap) for n,g,a,ap in errata}
points={x['n']:x for x in json.loads(AUDIT.read_text())['rows']}; union=sorted(set(origmap)|set(errmap)); assert len(union)==27
# Recalculate all printed pointwise thresholds with full lattice indices in this pass.
fresh={n:check(n) for n in sorted(set(union)|set(recordmap)|{10**9})}
for n,g,a,ap in original+errata:
    assert val(n,g)[:2]==(a,ap),(n,val(n,g),a,ap)
    assert points[n]['G']==g and points[n]['index_before']>1 and points[n]['index_at']==1
    assert fresh[n][1]==g and fresh[n][2]>1 and fresh[n][3]==1
for n,g in records: assert fresh[n][1]==g and fresh[n][2]>1 and fresh[n][3]==1
assert fresh[10**9][1]==11

def writecsv(name,header,rows):
    with (OUT/name).open('w',newline='') as f:w=csv.writer(f);w.writerow(header);w.writerows(rows)
writecsv('original-1993-table1.csv',['n','G','a','a_prime'],original)
writecsv('errata-2023-table1.csv',['n','G','a','a_prime'],errata)
writecsv('source-verified-replacement-table.csv',['n','G','a','a_prime','denominator_prime','in_1993','in_2023'],[(n,g,*val(n,g),n in origmap,n in errmap) for n,g in records])
from bisect import bisect_left
writecsv('printed-row-adjudication.csv',['n','G','a','a_prime','in_1993','in_2023','strict_record','prior_record_n','prior_max_G','fresh_index_before','fresh_index_at'],[(n,fresh[n][1],*val(n,fresh[n][1])[:2],n in origmap,n in errmap,n in recordmap,*(records[bisect_left([x[0] for x in records],n)-1] if n>3 else ('','')),fresh[n][2],fresh[n][3]) for n in union])
writecsv('fresh-local-threshold-checks.csv',['n','G','index_before','index_at'],fresh.values())
summary=json.loads((PARENT/'results/summary.json').read_text()); count=sum(summary['histogram'].values()); total=sum(int(k)*v for k,v in summary['histogram'].items()); assert count==999999997
stats={}
for name,rows in [('1993',[(n,g) for n,g,*_ in original]),('2023',[(n,g) for n,g,*_ in errata]),('strict',records)]:
    vals=[Q(g,PR[n.bit_length()-2]) for n,g in rows]; stats[name]={'rows':len(rows),'mean_a_prime':float(sum(vals)/len(vals)),'mean_a_prime_rational':str(sum(vals)/len(vals)),'min_a_prime':float(min(vals)),'max_a_prime':float(max(vals)),'true_records':sum(n in recordmap for n,g in rows),'nonrecords':sum(n not in recordmap for n,g in rows),'missing_records':len(set(recordmap)-{n for n,g in rows})}
receipt={'sources':[{'filename':p.name,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'pages':pages,'printed_pages_inspected':inspected} for p,pages,inspected in zip(paths,[14,6],[[69,70,71,75,76,77,78],[5]])],'original_table_rows':23,'errata_rows':19,'original_transcription_matches_archived':True,'errata_transcription_matches_archived':True,'printed_ancillary_cells_reproduced':84,'distinct_printed_moduli':27,'fresh_lattice_threshold_checks':len(fresh),'all_fresh_checks_passed':True,'endpoint_check':{'n':10**9,'G':11,'index_before':2,'index_at':1},'record_counts':stats,'record_scan_domain':[3,999999999],'inclusive_domain':[3,1000000000],'full_scan_count':count,'endpoint_extra':1,'mean_G_excluding_endpoint':total/count,'mean_G_including_endpoint':(total+11)/(count+1),'sum_G_excluding_endpoint':total,'original_article_reported_mean_G':13.032,'scope':'Source page images and PDF text layers reconcile; actual original definitions confirmed at p.78. New point checks use independent-in-implementation full cyclic coordinate BSGS/HNF routine from the r2 package. Full-domain record evidence remains the previous complete sweep and fixed-envelope verifier. No external specialist review.'}
(OUT/'source-audit.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
