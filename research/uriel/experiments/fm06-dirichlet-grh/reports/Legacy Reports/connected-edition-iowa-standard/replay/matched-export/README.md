# Comparing two exporters on the same compiled root

The bounded-01 replay supplies the compiled provider module tree and its original closure receipt. Check out provider revision 507a75d91d131d627b380df4e32f6e9fb21dd067 and use the same pinned Mathlib and Lean 4.36.0 toolchain as the bounded provider experiments. The test uses a Mac with Apple silicon. Darwin reports process high-water RSS in bytes.

Clone the official leanprover/lean4export repository, check out 15f6055e299ad5b89345e533cc2192f4cc00f659, and run the **4.36.0** Lake executable in that checkout to build the unchanged historical source. Use the bounded-01 study's environment and compiled module overlay. With the pinned Lean bin directory on PATH, run the following from the LLS package or make its LEAN_PATH entries absolute.

    lake env python3 /path/to/matched_export.py --overlay /path/to/bounded-01/lib --old /path/to/lean4export/.lake/build/bin/lean4export --new /path/to/lean-4.36.0/bin/leanexport --stock /path/to/lean-4.36.0/bin/leanchecker --output /path/to/empty-study-directory

The driver selects one named declaration, exports it twice and checks the streams separately. Both checks have one thread and the same mimalloc setting. The JSON records the module and binary identities, stream digests, checker timings, page faults and peak resident memory. The raw affirmative lines accompany it. The historical exporter source was compiled on the new toolchain to hold the compiled input constant.

Run `python3 stream_shape.py /path/to/study-directory` to reproduce the record counts and separate metadata and body digests. To reproduce the source comparison, pass the old checkout’s `Export.lean` and the Lean 4.36.0 distribution’s `src/lean/LeanExport/Basic.lean` to `python3 compare_writer.py`. The comparison normalizes the visibility modifier and hashes two delimited source spans. It does not test the equivalence of the two complete programs.

The shared 24 GiB Mac ran the standalone exporter first. Supplementary jobs competed during part of its import and were temporarily suspended. The bundled exporter ran second and could benefit from warm filesystem caches. The timings describe those conditions. They cannot estimate the speedup from changing exporters. The key controlled measurements are the identity of the checker input and the peak process RSS in each replay.
