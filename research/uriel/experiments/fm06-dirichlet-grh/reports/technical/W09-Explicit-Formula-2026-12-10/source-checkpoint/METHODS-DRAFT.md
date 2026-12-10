# FM06 W09: real-cutoff explicit formula and global composition

## Study boundary

This continuation starts from research checkpoint 0854b7ccf9a9111b6943f57d755621e715acddcb. That checkpoint already records accepted full100 finite assembly, the uniform tail and sharpness adapter, the finite-plus-tail global composition under MiddlePremises and LLSOutside, and the precise external GRH-to-LLSOutside bridge. It also records independent replay of the two unconditional tailArithmetic and noStrictAtThree roots. The present study tests the literal composition using the precise GRH bridge and develops the missing negative-shift explicit-formula chain. Final status is supplied by terminal receipts; this methods file alone is not an acceptance record.

## Exact assumptions and conventions

The analytic formula uses a Dirichlet character chi modulo N, with N nonzero, chi primitive and chi not principal. The external proposition is universally quantified nonvanishing of Dirichlet L-functions to the right of real part one half, with the principal-character pole at s=1 excluded. It remains an explicit hypothesis. The cutoff x is real and at least one; the smoothing exponent a satisfies 0<a<1/2. These are the range conditions needed by the twelve original W09 cells. The numerical extension with 27 cells is a separate preparation and does not replace any original exclusion.

The finite sum is represented by Finset.range (Nat.floor x+1). Thus it includes zero and an integral endpoint when x is an integer. The zero term vanishes because the von Mangoldt value at zero is zero; the endpoint has log(x/x)=0. Conversion to another summation convention must prove those facts explicitly. The exact smoothing weight is the real power (n/x)^a multiplied by log(x/n), subsequently cast to the complex numbers. The normalization is proved algebraically, rather than inferred from a plotted or sampled equality.

The completed-L convention is Mathlib's completedLFunction: its gamma factor is Gamma_R(s) for an even character and Gamma_R(s+1) for an odd character. There is no additional conductor power silently included in the D-G factorization. D denotes the logarithmic derivative of that completed L-function; G denotes the logarithmic derivative of its gamma factor. The conductor term must therefore be handled with the actual functional-equation normalization.

## Analytic construction

The real-cutoff Perron step extends the accepted logarithmic Perron argument from a natural cutoff to a positive real cutoff. Its coefficient summability hypothesis is explicit. The identity uses a contour whose shifted L-function argument has real part 2-a>1, which retains the accepted absolute-convergence environment.

For a completed-L zero rho, the paired coordinate is rho+a. Under the external GRH proposition its real part is 1/2+a<1. The existing pair-domination theorem therefore controls the term by an integrable contour majorant times a summable power of the zero norm. The multiplicity is the actual analyticOrderNatAt value. The gamma coordinates are a-(2k+parity chi). Their tail is summable after shifting k to k+1, and the finite k=0 head is restored explicitly. Each family theorem records termwise integrability, summable integral norms, residue summability, and the integral-tsum equality. These are the hypotheses needed to justify the infinite-sum interchange.

The paired kernel is R_x(w)=x^w/w^2-log(x)/w-1/w^2-log(x)/(2-w). Its relevant zero and gamma arguments avoid zero and have real part below one. The paired identity keeps its two infinite families together and evaluates the remaining L-function logarithmic derivative at 2-a. Multiplication by x^(-a) identifies the exact W09 real smoothing weight.

The next step separates the paired expression into powered zero and gamma sums and negative-point derivative terms. This requires actual series identities at -a. Gamma recurrence transports the accepted derivative and difference series from 2-a and retains the k=0 correction. The completed-L derivative is proved directly on a negative-side ball, preserving the zeros and multiplicities of chi. Functional-equation transport by itself would instead involve the inverse character; it would require a separately proved zero reindexing to identify the desired own-character series.

Negative-strip gamma differentiation and gamma-factor nonvanishing yield L'/L=D-G on -1<Re(s)<0. The accepted unconditional open-strip location of completed-L zeros supplies completed-L nonvanishing there. Consequently this factorization needs primitive and nonprincipal character hypotheses, but no GRH premise. The own-zero reciprocal-square derivative uses the explicit GRH proposition. These different assumption sets are preserved in the statements.

Algebraic unpairing uses the summable paired families, reciprocal-square families, and difference families to prove summability of the powered families. It does not introduce an extra unproved summability premise. The resulting exact formula still supplies no conductor-dependent numerical upper bound on those powered sums.

## Literal global composition protocol

The production source keeps the four global theorem statements and bodies unchanged. It imports the actual finite theorem, the uniform-tail/sharpness adapter, and the precise GRH bridge. Its seven named readbacks comprise those three inputs and the four global conclusions. The accepted finite/tail result is not replaced by an assumed FinitePremise. The precise GRH proposition and all twelve MiddlePremises fields remain explicit arguments.

The bounded retry controls physical resource pressure through a dedicated cgroup. Production memory.high is 12GiB, memory.max is 13GiB, memory.swap.max is 4GiB, CPU quota is 200 percent, and Lean uses two worker threads. GNU timeout supplies a 1200-second compile bound with a 15-second kill grace, with an independent systemd runtime bound of 1235 seconds. No virtual-address-space limit is imposed on the large mapped import closure. Host memory, disk pressure, cgroup counters, compiler logs and service state are sampled. Six bounded monitor windows preserve successive telemetry checkpoints. A service-result success is insufficient: compiler exit zero and the unchanged seven-root type/axiom audit are required.

Before producer recovery, live controls exercise normal exit, timeout and an actual hard cgroup OOM. The first OOM fixture used a 48MiB soft limit and 64MiB hard limit. It was throttled below the hard cap and reached its 30-second time bound. The gate correctly rejected it. The repair sets both thresholds to 64MiB only for that fixture and retains the exact oom-kill acceptance requirement. Production thresholds are unchanged. The corrected hosted fixture records an actual OOM kill.

## Acceptance and custody

K acceptance means terminal successful Lean compilation followed by exact named-root type and axiom readbacks, with the expected source, import and declaration inventories. The three standard axioms permitted by the existing project auditor are propext, Classical.choice and Quot.sound; admitted proofs and additional axioms fail. All protocol modules must compile, and stale objects are deleted before each compile. Twenty-seven synthetic audit controls exercise the harness; they do not establish a mathematical theorem.

R acceptance is a separate condition: actual exported proof values must be accepted from the same bytes by stock Lean and the independently built verified con-ron checker. The current work does not inherit R merely because it imports earlier K-accepted objects or because archive hashes agree. The earlier two-root R result remains exactly scoped to tailArithmetic and noStrictAtThree. The million-domain replay remains incomplete unless a new terminal verdict is explicitly recorded.

Exact Actions artifact size, authenticated digest, run identity, source commit, ZIP CRC and manifest hashes are checked before archival. Failed attempts remain in the history. A portable public Lean/Mathlib environment was split into bounded transport artifacts, with all 67,946 files and 9,007,252,787 uncompressed bytes checked during local restoration. Its compiler binary agrees with the hosted environment. The runtime is development infrastructure, not a new proof verdict. Local compiles are serialized and retain exact source, logs, resource measurements and object identity for every attempt.

## Mathematical obligations that remain after an explicit formula

An explicit formula for a primitive nonprincipal character does not supply the principal/zeta comparison by specializing chi to the principal character. The same cutoff and smoothing weight need a separate principal lower comparison. The negative-point logarithmic derivative and its derivative still need the precise reflected bounds. Powered zero and gamma sums need explicit numerical estimates. In even parity the normalized gamma head is 1/a^2; in odd parity it is x^(-1)/(1-a)^2. These finite terms cannot be discarded by reusing a positive-shift tail estimate.

Generation failure must be converted into the accepted primitive obstruction with all conductor and character side conditions. The analytic prime-power defect must then respect which primes divide the conductor, which are suppressed outside it, and the actual phase/order bound. The accepted conductor-saving arithmetic can be substituted only with a justified nonnegative coefficient and the exact prime-budget estimate. Each numerical contradiction must hold on the full closed interval of its corresponding field, retain the original exact decimal exponent, and use the correct cutoff. The report therefore tracks all twelve exclusions individually. Existing endpoint, coverage and middleAssembly declarations become useful only after those exclusion hypotheses are supplied.

## Human and AI contribution

Justin Candler directed this research continuation within the Nous Enterprises program. Uriel assisted with source recovery, proof drafting, compiler-guided repair, adversarial audit controls, resource instrumentation and report preparation. Compiler and checker outcomes are recorded as machine-verification evidence, with their trust and hypothesis boundaries stated separately from source review. This technical study makes no claim of independent human peer review or of a proof of GRH.
