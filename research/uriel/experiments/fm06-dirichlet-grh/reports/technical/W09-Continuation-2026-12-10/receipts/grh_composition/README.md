# GRH joint composition: terminal record

Run 48535167521, attempt 1, job 149112483022, source `66e596421b8014ecbec10ab7ef3fe4249d018b1f`, ended **failure** at **2026-12-10 12:28:38 UTC (07:28:38 Eastern)**. This gate is **NOT_ACCEPTED**.

The fresh LLS bridge preflight and producer recovery steps report success. The heavy global composition step began at 11:37:34 UTC. The enclosing job ended 51 minutes 4 seconds later, before its configured 60-minute compiler bound. The step API retained an `in_progress` marker after the job completed; that stale marker does not establish continued execution or a timeout.

The root agent subsequently read the live GitHub run page accessibility tree. Its failure annotation states: "The hosted runner lost communication with the server. Anything in your workflow that terminates the runner process, starves it for CPU/Memory, or blocks its network access can cause this error." This establishes the observed failure class **HOSTED_RUNNER_LOST_COMMUNICATION**. The annotation lists possible causes; it does not establish which occurred. The underlying cause remains **UNDETERMINED**. `BROWSER-ANNOTATION.json` records the exact text, URL, observing agent and provenance.

No artifact was uploaded. Job-log retrieval returned HTTP 404 `BlobNotFound`. The commit check-run record confirms failure and one annotation, but summary/text are null. The returned annotation API endpoint was unavailable through the connector (HTTP 400 `INVALID_ARGUMENT`); browser observation supplied the failure class. Compiler exit code, resource peak, proof acceptance, compiled global object and cleanup verdict are unavailable. Neither a compiler timeout nor an out-of-memory event is established.

`TERMINAL-STATUS.json` is the compact interpretation. `RUN.json`, `JOBS.json`, and `CHECK-RUNS-RAW.json` retain authoritative metadata. Retrieval failures and the empty artifact list are preserved separately. `SHA256SUMS` covers these local evidence files. There is no extracted archive and no successful theorem receipt. No rerun or cancellation was made.

Earlier accepted full finite-plus-tail composition and separately accepted GRH bridge results remain valid at their own recorded scopes. This failed attempt establishes no additional four-root, same-environment GRH composition acceptance.
