# W09: from the normalized identity to the twelve middle exclusions

Working mathematical derivation, 10 December 2026 (America/Detroit). This is a new proof-development artifact. It does not modify the previous manuscripts or claim a new accepted Lean theorem, independent proof-byte replay, or external referee review.

## 1. Statement and exact scope

Write \(U_m=(\mathbb Z/m\mathbb Z)^\times\) and
\[
 H_y(m)=\langle p\bmod m:\ p\le y,\ p\ {\rm prime},\ p\nmid m\rangle.
\]
The target is to derive every fixed middle-cell conclusion \(H_{y_i}(m)=U_m\) from the same precise nonvanishing hypothesis used by the accepted global composition:
\[
\mathsf P:\quad
\forall N\ge1,\ \forall\chi\bmod N,\ \forall s\in\mathbb C,\quad
\Re s>\tfrac12,\quad(\chi\ne1\ {\rm or}\ s\ne1)
\Longrightarrow L(s,\chi)\ne0.
\]
No proof of \(\mathsf P\) is claimed. In particular, its principal character modulo one supplies the zeta nonvanishing assertion away from its pole. The usual functional equations then put the zeros of the completed nonprincipal Dirichlet functions and of the entire zeta completion on the critical line.

Here classical ERH means that all zeros of the entire zeta completion and every entire primitive nonprincipal Dirichlet completion, including those of complex characters, have real part \(1/2\). This agrees with the usual open-strip formulation together with the standard unconditional nonvanishing on \(\Re s=1\) and the functional equations. With the established analytic continuation and functional equations, this is equivalent to \(\mathsf P\). One direction follows by reflection of a zero to the right of the critical line, using the conjugate character in the Dirichlet functional equation. For the reverse direction, a character induced from a primitive character has
\[
 L(s,\chi)=L(s,\chi^\ast)
       \prod_{\substack{p\mid N\\p\nmid f}}(1-\chi^\ast(p)p^{-s}).
\]
Every extra Euler factor is nonzero when \(\Re s>0\), since its subtracted term has absolute value less than one. Principal characters use zeta as the primitive factor. Thus \(\mathsf P\) neither assumes nor proves additional mathematical nonvanishing beyond that classical ERH statement. The formal development uses its precise quantified predicate; no claim about an external machine provider is substituted for the mathematical hypothesis.

The accepted nonprincipal normalized identity is used at its exact domain: a primitive nonprincipal character of positive conductor, real \(x\ge1\), and \(0<a<1/2\), under \(\mathsf P\). The numerical cells have \(x>1\). The identity preserves the character's own zero multiplicities and includes the entire gamma family.

This note supplies the previously implicit principal comparison, normalization for complex characters, reflection, prime-power defect, large-prime relaxation, conductor budget and finite threshold argument. It uses the paired bound for both parities. The optional quadratic refinement is unnecessary because all twelve paired margins are positive.

The mathematical foundations used here are the established analytic continuation, functional equations, order-one Hadamard products and zero-counting bounds for zeta and primitive Dirichlet \(L\)-functions, together with their absolutely convergent Euler logarithmic derivatives on \(\Re s>1\). These are standard analytic theorems, not the desired middle exclusions. The completed functions and products are displayed in [Lamzouri–Li–Soundararajan, §2, equations (2.1)–(2.4)](https://arxiv.org/html/1309.3595v3#S2). The contour limiting estimates needed for the principal identity are supplied below. No asymptotic error constant enters the numerical cell inequalities.

## 2. The principal weighted identity

Fix \(x>1\), \(0<a<1/2\), \(\lambda=\log x\), and \(E=x^{-a}\). Put \(D_\zeta=\zeta'/\zeta\), and define
\[
 S_\zeta(x,a)=\sum_{1\le n<x}\Lambda(n)(n/x)^a\log(x/n).
\]
Every sum over zeros below counts analytic multiplicities.

### Lemma 1 — principal explicit formula

Under RH, and hence under \(\mathsf P\),
\[
 S_\zeta(x,a)=\frac{x}{(1+a)^2}-Z_\zeta(x,a)-T_\zeta(x,a)
       -E\{D_\zeta'(-a)+\lambda D_\zeta(-a)\},                 \tag{1}
\]
where
\[
 Z_\zeta=\sum_{\rho:\,\xi(\rho)=0}\frac{x^\rho}{(\rho+a)^2},
 \qquad
 T_\zeta=\sum_{j\ge1}\frac{x^{-2j}}{(2j-a)^2}.
\]
The zero family is absolutely summable, and \(Z_\zeta\) is real.

**Proof.** For \(b>1\), the absolutely convergent Euler series and the inverse Mellin kernel give
\[
 S_\zeta=-\frac1{2\pi i}\int_{b-i\infty}^{b+i\infty}
            D_\zeta(s)\frac{x^s}{(s+a)^2}\,ds.
\]
The interchange with the Euler series is justified by
\[
 \sum_{n\ge2}\Lambda(n)n^{-b}
 \int_{\mathbb R}\frac{dt}{(b+a)^2+t^2}<\infty.
\]
For \(u>0\), the inverse transform of \(u^s/(s+a)^2\) is \(u^{-a}\log u\) when \(u>1\), and zero when \(u\le1\). At \(u=1\) the kernel residue vanishes. Thus integer cutoffs have no half-weight endpoint term.

Shift a rectangular contour to \(\Re s=-R\), taking \(R\) through positive odd integers, with horizontal heights tending through good ordinates. The poles and residues of the integrand are:

| Point | Residue |
|---|---|
| \(s=1\) | \(x/(1+a)^2\) |
| Nontrivial zero \(\rho\) of multiplicity \(r_\rho\) | \(-r_\rho x^\rho/(\rho+a)^2\) |
| Trivial zero \(-2j,\ j\ge1\) | \(-x^{-2j}/(2j-a)^2\) |
| Kernel pole \(-a\) | \(-E[D_\zeta'(-a)+\lambda D_\zeta(-a)]\) |

The kernel point is not a zeta zero: the functional equation relates it to \(1+a>1\), and the sine and gamma factors there are finite and nonzero. The point zero is not a zero of zeta and contributes no trivial-zero head.

For completeness, the contour limits can be controlled as follows. The local estimate needed here is
\[
 \#\{\rho:T-1\le\Im\rho\le T+2\}=O(\log(T+2)),
\]
with multiplicities. It follows by subtracting the Riemann--von Mangoldt formula with \(O(\log T)\) error at \(T+2\) and \(T-2\), so endpoint multiplicities are included. A primary explicit version sufficient for this deduction is [Hasanalizade--Shen--Wong, Corollary 1.2, equation (1.5)](https://arxiv.org/pdf/2107.06506), which gives
\[
 \left|N(T)-\frac{T}{2\pi}\log\frac{T}{2\pi e}\right|
 \le0.1038\log T+0.2573\log\log T+9.3675\quad(T\ge e).
\]
The weaker global estimate \(N(T)=O(T\log T)\) alone would not justify the local step.
Choose each horizontal ordinate in a unit interval at distance at least \(c/\log(T+2)\) from those zero ordinates, with sufficiently small fixed \(c>0\). Such ordinates exist by deleting intervals of total length less than one. The Hadamard logarithmic-derivative difference between \(s\) and \(2+iT\) separates nearby zeros from the remaining unit-height bands. Nearby terms are \(O_R(\log^2 T)\); the distant bands contribute
\[
 O_R\!\left(\sum_{j\ge1}\frac{\log(T+j+2)}{j^2}\right)
       =O_R(\log(T+2)).
\]
The gamma and rational terms and \(D_\zeta(2+iT)\) have the usual bounded/logarithmic estimates. Thus on a fixed horizontal segment \(-R\le\Re s\le b\),
\[
 |D_\zeta(s)|=O_{R,b}(\log^2(T+2)).
\]
Its integral against \(x^s/(s+a)^2\) tends to zero as \(O_{R,b,x}(\log^2 T/T^2)\). The negative-height statement follows in the same way, or by zeta conjugation.

On \(\Re s=-R\), the functional equation gives
\[
 D_\zeta(s)=\log(2\pi)+\frac\pi2\cot\frac{\pi s}{2}
              -\psi(1-s)-D_\zeta(1-s).
\]
For odd integer \(R\), the cotangent is bounded on this line; the Euler series at \(1+R-it\) is uniformly bounded; and the digamma factor is \(O(\log(R+|t|+2))\). Consequently the absolute left-line integral is
\[
 O\!\left(x^{-R}\int_{\mathbb R}
       \frac{\log(R+|t|+2)}{(R-a)^2+t^2}\,dt\right)
 =O\!\left(\frac{x^{-R}\log(R+2)}R\right)\longrightarrow0.
\]
Take the horizontal limit for each fixed \(R\), and then let \(R\) tend to infinity. Under RH, absolute convergence of the nontrivial residues follows from
\[
 \left|\frac{x^\rho}{(\rho+a)^2}\right|
   =\frac{\sqrt x}{(a+1/2)^2+(\Im\rho)^2}
\]
and the zero count \(N(T)=O(T\log(T+2))\). The trivial series converges geometrically. This proves (1). Zeta zeros are conjugate paired with multiplicities, so absolute convergence makes \(Z_\zeta\) real. \(\square\)

Only existence and limiting decay were used in the contour estimates. Their constants do not have to be uniform in a cell or a conductor: the resulting identity is exact for each fixed input.

## 3. Own-character normalization and quantitative zero bound

Let \(\chi\) be primitive and nonprincipal of conductor \(f>0\), with \(\chi(-1)=(-1)^\kappa\), \(\kappa\in\{0,1\}\). Put
\[
 F_\chi(s)=(f/\pi)^{(s+\kappa)/2}\Gamma((s+\kappa)/2)L(s,\chi).
\]
The constant factor \((f/\pi)^{\kappa/2}\) is irrelevant to logarithmic derivatives. The zeros are the original character's completed-\(L\) zeros. Under \(\mathsf P\), the functional equation and conjugate character put all of them on \(\Re s=1/2\). In particular \(F_\chi(0)\ne0\).

### Lemma 2 — normalization without an invalid conjugate pairing

For real \(\sigma>1\), under \(\mathsf P\),
\[
 R_\chi(\sigma):=\sum_\rho \Re\frac1{\sigma-\rho}
  =\Re D_\chi(\sigma)+\frac12\log(f/\pi)
                   +\frac12\psi((\sigma+\kappa)/2).           \tag{2}
\]
The real series is absolutely convergent. No conjugation invariance of the zero set of \(\chi\) is assumed.

**Proof.** The order-one product gives, locally uniformly off the zeros,
\[
 \frac{F_\chi'}{F_\chi}(s)
   =B_\chi+\sum_\rho\left(\frac1{s-\rho}+\frac1\rho\right).
\]
The combined summands are absolutely locally summable, since their large-zero bound is \(O_s(|\rho|^{-2})\). Under \(\mathsf P\), the separate real series \(\sum_\rho\Re(1/\rho)\) converges absolutely: each term is \((1/2)/|\rho|^2\). Choose \(s_0=1/2+it_0\) where \(F_\chi(s_0)\ne0\); such a point exists because the zeros are discrete.

The functional equation and conjugation identity combine to give
\[
 F_\chi(s)=\epsilon_\chi\overline{F_\chi(1-\bar s)}.
\]
Differentiating this analytic identity and dividing at \(s_0\) gives
\[
 \frac{F_\chi'}{F_\chi}(s_0)
      =-\overline{\frac{F_\chi'}{F_\chi}(s_0)}.
\]
Its real part is zero. Every \(1/(s_0-\rho)\) is purely imaginary because both points lie on the critical line. Taking real parts in the absolutely convergent combined product therefore yields
\[
 \Re B_\chi+\sum_\rho\Re(1/\rho)=0.
\]
At real \(\sigma>1\), this removes the constant in the logarithmic derivative. Differentiating the defining gamma and conductor factors gives (2). \(\square\)

For zeta, use the entire function
\[
 \xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s).
\]
The same proof, including the polynomial factors, gives
\[
 R_\zeta(\sigma)=D_\zeta(\sigma)+\frac1\sigma+\frac1{\sigma-1}
                   -\frac12\log\pi+\frac12\psi(\sigma/2).    \tag{3}
\]

Now set \(\sigma=1+a\) and \(K=\sqrt x/(a+1/2)\). For \(\rho=1/2+i\gamma\),
\[
 |\rho+a|^2=|\sigma-\rho|^2,\qquad
 \Re\frac1{\sigma-\rho}
   =\frac{a+1/2}{(a+1/2)^2+\gamma^2}.
\]
Termwise absolute values and (2)–(3) prove the explicit bounds
\[
 |Z_\chi|\le K R_\chi(\sigma),\qquad
 |Z_\zeta|\le K R_\zeta(\sigma).                             \tag{4}
\]
All multiplicities remain present. A second factor of two from pairing would be incorrect.

## 4. Reflection and the exact comparison before optimization

Put \(u_\kappa=(\kappa-a)/2\), \(v_\kappa=(1+a+\kappa)/2\).
In a neighborhood of \(s=-a\), all relevant gamma factors and \(L\)-values are finite and nonzero. Logarithmic differentiation of the functional equation, without choosing logarithm branches, gives
\[
\begin{aligned}
 D_\chi(-a)
  &=-\log(f/\pi)-\tfrac12\psi(u_\kappa)-\tfrac12\psi(v_\kappa)
       -D_{\bar\chi}(\sigma),\\
 D_\chi'(-a)
  &=-\tfrac14\psi'(u_\kappa)+\tfrac14\psi'(v_\kappa)
       +D_{\bar\chi}'(\sigma).                              \tag{5}
\end{aligned}
\]
The final sign in the second line is positive: differentiating \(-D_{\bar\chi}(1-s)\) contributes \(+D_{\bar\chi}'(1-s)\). These are derivatives in the complex argument, not derivatives in the smoothing parameter.

At real \(\sigma>1\), absolutely convergent Euler series give
\[
 D_{\bar\chi}(\sigma)=\overline{D_\chi(\sigma)},\qquad
 D_{\bar\chi}'(\sigma)=\overline{D_\chi'(\sigma)}.
\]
Thus the real parts used below belong to \(\chi\) itself.

Write
\[
 T_\kappa=\sum_{j\ge0}\frac{x^{-(2j+\kappa)}}{(2j+\kappa-a)^2},
 \quad
 P=S_\zeta-\Re S_\chi.
\]
For clarity, the accepted nonprincipal formula being used is
\[
 S_\chi=\sum_{1\le n<x}\Lambda(n)\chi(n)(n/x)^a\log(x/n)
   =-Z_\chi-T_\kappa
      -E\{D_\chi'(-a)+\lambda D_\chi(-a)\},
\quad
 Z_\chi=\sum_{\rho:F_\chi(\rho)=0}\frac{x^\rho}{(\rho+a)^2}.
\]
The character is primitive and nonprincipal, its conductor is positive, \(0<a<1/2\), and zero multiplicities are counted in this absolutely convergent sum. In particular the even case contains the \(j=0\) term \(1/a^2\).
Subtracting the accepted nonprincipal identity from Lemma 1 gives the exact identity
\[
\begin{aligned}
 \frac{x}{\sigma^2}
 ={}&P+Z_\zeta-\Re Z_\chi+T_\zeta-T_\kappa\\
 &+E\{D_\zeta'(-a)-\Re D_\chi'(-a)
                   +\lambda[D_\zeta(-a)-\Re D_\chi(-a)]\}.   \tag{6}
\end{aligned}
\]
Apply (4), substitute (2)–(3) and (5), and set
\[
 c_f=K/2+E\lambda>0.
\]
The result is
\[
 \frac{x}{\sigma^2}
 \le C_\kappa+c_f\log f
      +P+(K+E\lambda)\Re D_\chi(\sigma)
      -E\Re D_\chi'(\sigma),                               \tag{7}
\]
where the character-independent scalar is
\[
\begin{aligned}
C_\kappa={}&K\left[D_\zeta(\sigma)-\log\pi
 +\frac1\sigma+\frac1a+\frac12\psi(v_0)+\frac12\psi(v_\kappa)\right]\\
&+E\left[D_\zeta'(-a)+\lambda D_\zeta(-a)
 +\frac14\psi'(u_\kappa)-\frac14\psi'(v_\kappa)\right.\\
&\hspace{27mm}\left.
 +\lambda\{-\log\pi+\tfrac12\psi(u_\kappa)+\tfrac12\psi(v_\kappa)\}\right]
 +T_\zeta-T_\kappa .
\end{aligned}
\]
Equation (7), rather than an assumed cell inequality, is the starting point for the arithmetic optimization.

### Optional simpler zeta reflection

The meromorphic completed zeta function has the functional equation
\(\pi^{-s/2}\Gamma(s/2)\zeta(s)=
\pi^{-(1-s)/2}\Gamma((1-s)/2)\zeta(1-s)\).
Its logarithmic derivative is legitimate near \(-a\), where it has neither a zero nor a pole. Consequently
\[
\begin{aligned}
D_\zeta(-a)&=\log\pi-\tfrac12\psi(u_0)-\tfrac12\psi(v_0)-D_\zeta(\sigma),\\
D_\zeta'(-a)&=-\tfrac14\psi'(u_0)+\tfrac14\psi'(v_0)+D_\zeta'(\sigma).
\end{aligned}
\]
This removes trigonometric functions from a possible future numerical/formal implementation. It does not obtain a principal explicit formula by an invalid substitution into the nonprincipal theorem. The current numerical certificates instead use the equivalent sine/cotangent functional equation and preserve the original inputs.

## 5. Prime-power decomposition, including every large prime

For a prime \(p\) and integer \(j\ge1\), write \(t_{p,j}=\Re\chi(p^j)\in[-1,1]\), and define
\[
\begin{aligned}
 A_{p,j}&=\log p\,[K+E(\lambda+j\log p)]p^{-j\sigma},\\
 w_{p,j}&=\mathbf1_{p^j<x}(p^j/x)^a\log(x/p^j),\\
 C_{p,j}&=A_{p,j}+\log p\,w_{p,j}.
\end{aligned}
\]
All these coefficients are nonnegative. The entire exponential part \(A_{p,j}\) remains present for every \(j\), even when \(p^j\ge x\). Only the smoothing term truncates.

The Euler logarithmic derivatives and the Mangoldt support give
\[
\begin{aligned}
 \Re D_\chi(\sigma)&=-\sum_{p,j}(\log p)t_{p,j}p^{-j\sigma},\\
 \Re D_\chi'(\sigma)&=\sum_{p,j}j(\log p)^2t_{p,j}p^{-j\sigma},\\
 P&=\sum_{p,j}\log p\,(1-t_{p,j})w_{p,j}.
\end{aligned}
\]
The first two are absolutely convergent because \(\sigma>1\); the third is finite. Hence all following rearrangements are justified.

Set
\[
\begin{aligned}
 Z_1&=-D_\zeta(\sigma)
      =\sum_p\frac{\log p}{p^\sigma-1},&
 Z_2&=D_\zeta'(\sigma)
      =\sum_p\frac{p^\sigma(\log p)^2}{(p^\sigma-1)^2},\\
 \Phi_1&=\sum_{p<x}\frac{\log p}{p^\sigma-1},&
 \Phi_2&=\sum_{p<x}\frac{p^\sigma(\log p)^2}{(p^\sigma-1)^2}.
\end{aligned}
\]
Define
\[
\begin{aligned}
B_\kappa={}&K\left[-\log\pi+\frac1\sigma+\frac1a
                 +\frac12\psi(v_0)+\frac12\psi(v_\kappa)-2\Phi_1\right]\\
&+E\left[D_\zeta'(-a)+\lambda D_\zeta(-a)
  +\frac14\psi'(u_\kappa)-\frac14\psi'(v_\kappa)\right.\\
&\qquad+\lambda\{-\log\pi+\tfrac12\psi(u_\kappa)+\tfrac12\psi(v_\kappa)\}\\
&\qquad\left.+Z_2-2\Phi_2+\lambda(Z_1-2\Phi_1)\right]+T_\zeta-T_\kappa.
                                                               \tag{8}
\end{aligned}
\]
This is precisely the manuscript's baseline.

### Lemma 3 — exact baseline decomposition

The right side of (7) equals
\[
 B_\kappa+c_f\log f
 +\sum_{p<x}\sum_{j\ge1}(1-t_{p,j})C_{p,j}
 -\sum_{p\ge x}\sum_{j\ge1}(1+t_{p,j})A_{p,j}.                \tag{9}
\]
In particular,
\[
 \frac{x}{\sigma^2}
 \le B_\kappa+c_f\log f+
        \sum_{p<x}\sum_{j\ge1}(1-t_{p,j})C_{p,j}.             \tag{10}
\]

**Proof.** Use the baseline \(t=1\) for \(p<x\) and \(t=-1\) for \(p\ge x\). Its Euler contribution is
\[
 \sum_{p,j}A_{p,j}-2\sum_{p<x,j}A_{p,j}
 =(K+E\lambda)(Z_1-2\Phi_1)+E(Z_2-2\Phi_2).
\]
The term \(K D_\zeta(\sigma)=-KZ_1\) already present in \(C_\kappa\) cancels the resulting \(KZ_1\), giving (8). At a small prime, replacing baseline one by \(t\) changes the expression by \((1-t)C_{p,j}\). At a large prime the smoothing term is zero, and replacing baseline minus one by \(t\) changes it by \(-(1+t)A_{p,j}\). This proves (9). The last series is nonnegative and subtracted, so omitting it yields a valid upper bound. \(\square\)

**There is no omitted-prime top-\(k\) tail.** Every \(p\ge x\) Euler term has already been included in the baseline and in the favorable last term of (9). The finite optimization concerns only the explicitly small-prime deviations in (10). A divisor of the ambient modulus larger than \(x\) does not introduce an additional variable cost.

## 6. The obstruction, phase majorant and conductor budget

### Lemma 4 — primitive obstruction

Let \(m\ge2\). If the eligible primes \(p<x\) do not generate the finite group \(U_m\), there is a primitive nonprincipal character \(\chi\) of conductor \(f\mid m\) with \(\chi(p)=1\) for every such prime.

**Proof.** Choose a maximal proper subgroup containing the generated subgroup. Its quotient has prime order and gives a nontrivial complex character trivial on the generators. Its primitive inducer has conductor \(f\mid m\). Reduction \(U_m\to U_f\) is surjective: a unit class modulo \(f\) can be supplemented by residue one at every prime divisor of \(m\) absent from \(f\), then lifted by CRT. Thus inflation preserves the nontrivial image and the inducer is nonprincipal. At primes coprime to \(m\), the original character and its inducer agree. \(\square\)

Although this construction gives prime order, the paired majorant below works for any primitive nonprincipal annihilator. The optional odd-character quadratic refinement is not used.

For every \(p<x\), let
\[
 F_p=\sum_{j\ge1}C_{p,j},\qquad
 D_p(\theta)=\sum_{j\ge1}(1-\cos(j\theta))C_{p,j}.
\]
These series converge absolutely, uniformly in the phase. The exponential parts are geometric series and their first derivatives; the smoothing part has finitely many exponents.

Let \(C_1=C_{p,1}\) and \(C_2=C_{p,2}>0\). Define
\[
 M_p=
 \begin{cases}
  2C_1,&C_1\ge4C_2,\\
  C_1+2C_2+C_1^2/(8C_2),&C_1<4C_2,
 \end{cases}
\quad
 V_p=\min\{2F_p,\ M_p+2(F_p-C_1-C_2)\}.
\]

### Lemma 5 — all-angle paired majorant

For every real \(\theta\), \(D_p(\theta)\le V_p\).

**Proof.** The first two terms, with \(z=\cos\theta\), equal
\[
 C_1(1-z)+2C_2(1-z^2),\qquad -1\le z\le1.
\]
If \(C_1\ge4C_2\), subtracting this from \(2C_1\) gives
\((1+z)[C_1-2C_2(1-z)]\ge0\).
Otherwise, subtracting it from \(C_1+2C_2+C_1^2/(8C_2)\) gives
\((C_1+4C_2z)^2/(8C_2)\ge0\).
The maximizing vertex in the second case lies in \([-1,1]\). Bound every later factor \(1-\cos(j\theta)\) by two. Independently \(D_p(\theta)\le2F_p\), so the minimum remains an upper bound. If a numerical interval cannot decide the branch, the unconstrained vertex expression remains a valid upper bound for every real \(z\); taking the minimum with \(2F_p\) is still safe. \(\square\)

For the character of Lemma 4 define
\[
 \mathcal F=\{p<x:p\mid f\},\qquad
 \mathcal Q=\{p<x:p\mid m,\ p\nmid f\}.
\]
At \(p\in\mathcal F\), every character power is zero, so the deviation in (10) is \(F_p\). At \(p\in\mathcal Q\), \(\chi(p)\) lies on the unit circle, so it is bounded by \(V_p\). At all other small primes the obstruction has \(\chi(p)=1\), so every deviation vanishes. Thus (10) yields
\[
 \frac{x}{\sigma^2}\le
 B_\kappa+c_f\log f+\sum_{p\in\mathcal F}F_p
                         +\sum_{p\in\mathcal Q}V_p.          \tag{11}
\]

The distinct primes in \(\mathcal Q\) divide \(m\) and are coprime to \(f\). Hence
\[
 f\prod_{p\in\mathcal Q}p\mid m,\qquad
 \log f+\sum_{p\in\mathcal Q}\log p\le\log m .
\]
Since \(c_f>0\), define
\[
 b_p=\max\{F_p,\ V_p-c_f\log p\}\ge0.
\]
Then, with the disjoint union \(\mathcal J=\mathcal F\cup\mathcal Q\),
\[
 \boxed{\quad
 \frac{x}{(1+a)^2}\le B_\kappa+c_f\log m
                         +\sum_{p\in\mathcal J}b_p,\qquad
 \mathcal J\subseteq\{p<x:p\ {\rm prime}\}.
 \quad}                                                     \tag{12}
\]
This establishes the required analytic inequality for every admissible obstruction; it was not assumed. Only primes outside the conductor receive the logarithmic saving.

## 7. Rational certificate interface and uniform cell implication

Fix exact rational \(0<L_0<L_1\), \(0<a<1/2\), and set
\[
 x=\frac{2L_0^2}{(\log3)^2}.
\]
Suppose the certificate establishes:

1. An integer \(y\ge1\) with \(y<x<y+1\), and the complete finite prime set \(\mathcal U=\{p\le y:p\ {\rm prime}\}\). In particular \(x>1\), as required by the weighted identity and \(c_f>0\); positivity of \(L_0\) alone would not ensure this.
2. A nonnegative integer \(k\) with \(\log P_{k+1}>L_1\), where \(P_{k+1}\) is the product of the first \(k+1\) primes.
3. Rational upper bounds \(u_p\ge b_p\) for every \(p\in\mathcal U\), and a nonnegative rational threshold \(\tau\).
4. Rational bounds \(B_\kappa^+\ge B_\kappa\) for each parity, a bound for \(c_fL_1\), and a lower bound for \(x/(1+a)^2\) that make
\[
 \frac{x}{(1+a)^2}-B_\kappa^+-c_fL_1
       -\left(k\tau+\sum_{p\in\mathcal U}\max(0,u_p-\tau)\right)>0
                                                               \tag{13}
\]
valid by directed arithmetic for \(\kappa=0,1\). The notation in (13) denotes the real target; each implemented operation is enclosed in the safe direction.

### Lemma 6 — finite threshold bound

If \(\mathcal J\subseteq\mathcal U\), \(|\mathcal J|\le k\), \(\tau\ge0\), and \(b_p\le u_p\) on \(\mathcal U\), then
\[
 \sum_{p\in\mathcal J}b_p
 \le k\tau+\sum_{p\in\mathcal U}\max(0,u_p-\tau).
\]

**Proof.** For each included prime,
\(b_p\le u_p\le\tau+\max(0,u_p-\tau)\).
Sum, use \(|\mathcal J|\tau\le k\tau\), and enlarge the remaining sum of nonnegative terms from \(\mathcal J\) to \(\mathcal U\). \(\square\)

When \(1\le k\le|\mathcal U|\), a threshold chosen as the \(k\)-th largest certified upper value makes the right side exactly the sum of the largest \(k\) values, including ties. No assertion that prime costs decrease with \(p\) is needed.

### Theorem 7 — the exact universal middle-cell exclusion

Under \(\mathsf P\), if the preceding rational certificate conditions hold, then
\[
 \forall m\in\mathbb N,\qquad
 L_0\le\log m\le L_1\Longrightarrow H_y(m)=U_m.               \tag{14}
\]

**Proof.** Fix any modulus in the interval. In the classical convention the logarithm requires \(m>0\), and \(L_0>0\) excludes \(m=1\). In the accepted Lean convention, \(\log0=\log1=0\), so the same lower bound also excludes \(m=0\). Thus \(m\ge2\). Suppose generation fails. The cutoff binding makes \(p\le y\) equivalent to \(p<x\), so Lemma 4 supplies the required primitive nonprincipal annihilator. If \(m\) had at least \(k+1\) distinct prime factors, its radical would be at least \(P_{k+1}\), giving
\(\log m\ge\log P_{k+1}>L_1\), a contradiction. Thus \(|\mathcal J|\le\omega(m)\le k\).

Apply (12), replace \(\log m\) by \(L_1\) using \(c_f>0\), and use Lemma 6 and \(B_\kappa\le B_\kappa^+\). This contradicts the strict inequality (13) for the actual parity of the character. Since the modulus and character were arbitrary, (14) holds on the entire closed interval. The argument never substitutes \(y\) or \(y+1\) into the real smoothing weight. \(\square\)

The gamma bound used in the current certificates is valid:
\[
 T_\zeta\le\frac{x^{-2}}{(2-a)^2(1-x^{-2})},\qquad
 -T_\kappa\le-\frac{x^{-\kappa}}{(\kappa-a)^2}.
\]
It follows termwise from \(2j-a\ge2-a>0\) for \(j\ge1\), and retention of the nonnegative \(j=0\) character term. Thus it produces an upper baseline rather than omitting an uncontrolled positive tail.

## 8. Application to the fixed twelve cells

The current exact integer certificates reside in the sibling numerical directory. They retain the original decimal strings as exact rational inputs, all prime costs in \(\mathcal U\), the primorial bounds, the natural cutoff binding, and both parity margins. Their all-angle threshold values use scale \(10^{12}\). The natural cutoffs are
\[
 (430,484,558,643,763,913,1122,1409,1803,2331,3086,4151),
\]
and the prime-factor budgets are
\[
 (8,8,9,9,10,10,11,12,14,15,17,19).
\]
The paired lower margins reported by the exact directed-integer calculation have minima
\[
 \min_i\Delta_{i,0}\ge17.114226387959,\qquad
 \min_i\Delta_{i,1}\ge4.077466734281.
\]
Both are strictly positive. A separate binding check in this directory reconciles the certificate's exact inputs and threshold arithmetic with the literal accepted twelve-field interface. The numerical implementation and its special-function remainder proofs are reviewed separately by the numerical agent.

Applying Theorem 7 to the verified certificates gives the conventional computer-assisted implication
\[
 \mathsf P\Longrightarrow
 \bigwedge_{i=1}^{12}\ 
 \forall m,\ L_i\le\log m\le U_i\Longrightarrow H_{y_i}(m)=U_m .
\]
This is the mathematical content required to fill MiddlePremises. Combining this classical implication with the accepted finite/tail/global composition leaves only \(\mathsf P\) as the stated conditional mathematical premise. This note supplies the classical proof chain; it does not assert that its new principal comparison, inequalities or numerical verifier have been translated and accepted by Lean. That machine-checking boundary remains explicit.

## 9. Findings and limits

No sign error or missing factor was found in the original baseline after an independent derivation. The formerly implicit steps are now expressed by lemmas with their full hypotheses. The most consequential clarifications are:

- The own-character normalization uses functional symmetry on the critical line, not a false conjugation pairing of a complex character's zeros.
- The principal comparison has its own pole and trivial-zero family. It is not an instance of a nonprincipal theorem.
- Large-prime Euler terms are included before finite optimization; their residual has a favorable sign. High powers of small primes still contribute.
- The conductor saving is applied only to distinct prime divisors outside the conductor.
- The unrefined paired majorant suffices for both parities, so the optional quadratic refinement is removed from the dependency chain.
- Exact closed intervals, natural cutoffs and the real smoothing parameter retain their distinct roles.

The symbolic checks accompanying this note verify residue signs, reflection algebra, baseline decomposition and paired quadratic identities. They do not prove complex-analytic theorems. The independent certificate-binding check verifies finite arithmetic and exact source/input correspondence; it does not prove the soundness of a special-function implementation. A complete kernel artifact and independent human analytic review are still separate assurance tasks. No axiom, admitted theorem, or unproved desired cell inequality has been inserted to obtain the implication above.

The classical derivation leaves no additional desired analytic exclusion as an assumption: Lemmas 1--6 and Theorem 7 provide the required comparisons and transfer. At the formal boundary, the missing construction is a Lean term from the precise nonvanishing predicate to the twelve universal fields, including formal counterparts of the principal comparison, own-character normalization, all-prime inequality and verified transcendental enclosures. New kernel checks of integer margins or generic finite-sum lemmas have a narrower scope and do not by themselves supply that term.
