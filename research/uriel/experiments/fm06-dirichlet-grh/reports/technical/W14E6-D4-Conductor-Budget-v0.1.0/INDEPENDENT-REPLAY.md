# Separate arithmetic implementation (N)

The C++17 source and output are archived here. Command: `g++ -O3 -std=c++17 independent.cpp -o w14ind && ./w14ind`. Actual local run exited 0. Wall 2.71s, user 2.64s, sys 0.07s, maximum RSS 55,060 KiB. These are arithmetic producer measurements on one container, not Lean certificate-check timings or matched speedup claims. All eight band counts and positive control agree with the JavaScript route. Minimum last-band certified odd lower cost 10,000,579. Both implementations use the same mathematical reduction and related sieve and linear algebra methods; this is implementation-level corroboration, not an independent formal proof or external replication.

Original local source SHA256: b4c957f312612e28d3142c43eae2f580b0e57dfc1140fa0f4852f184f366ee8e. Original log SHA256: b793b8f65d367fa5def91f5d1e8d9732a95f0eed5c8ef130fa8dc106a3fb996e. Original source Git blob expected 7576b2b0f849405c7b25ee69706d57af29f80f04.
