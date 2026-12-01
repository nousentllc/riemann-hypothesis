def main():
    import hashlib,json,pathlib,re
    artifact=pathlib.Path(__file__).resolve().parents[1]
    standard={'propext','Classical.choice','Quot.sound'}
    native={'LLS.chunk2_ok_'+str(i)+'._native.native_decide.ax_1_1' for i in range(15)}
    rows=[]
    cases=[('final-types-axioms.log',{
        'LLS.bach2_of_GRH':standard|native,
        'LLS.leastNonresidue2_of_GRH':standard|native,
        'LLS.miller2_of_GRH':standard|native,
        'LLS.Check.checkChunk_sound':standard,
        'Miller.millerTest_iff_prime':standard}),
        ('all-naturals-adapter.log',{'FM06.deterministicMiller_iff_prime':standard}),
        ('certified-cutoff.log',{'FM06.millerWithCutoff_iff_prime':standard,'FM06.exactCutoff_iff_prime':standard}),
        ('grh-adapter.log',{'FM06.deterministicMiller_iff_prime_of_GRH':standard|native}),
        ('generator-bridge.log',{'FM06.generators_q3':standard,'FM06.generators_q5':standard,'FM06.generators_q6':standard}),
        ('certificate-interface.log',{'FM06.good2_range_from_certificates':standard,'FM06.bach2_of_GRH_of_certificates':standard,'FM06.miller2_of_GRH_of_certificates':standard})]
    for filename,targets in cases:
        source=artifact/'logs'/filename
        observed={name:set(x.strip() for x in body.split(',') if x.strip()) for name,body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",source.read_text(),re.S)}
        for name,expected in targets.items():
            actual=observed.get(name)
            if actual!=expected:raise RuntimeError('Axiom inventory mismatch: '+name)
            rows.append({'target':name,'axioms':sorted(actual),'standard_count':len(actual&standard),'native_count':len(actual&native),'sorryAx':False,'receipt':filename,'receipt_sha256':hashlib.sha256(source.read_bytes()).hexdigest()})
    (artifact/'evidence/axiom-closure.json').write_text(json.dumps({'scope':'Locally printed Lean closures; GRH remains a premise; unconditional wrapper not built','targets':rows},indent=2)+'\n')
    print(json.dumps({'status':'passed','targets':len(rows),'final_native_axiom_count':15,'final_native_axioms_removed':0}))

if __name__=='__main__':
    main()
