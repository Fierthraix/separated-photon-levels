# Separated photon levels and the Wigner–Husimi inequality

## 1. Statement and scope

Use $[q,p]=i$ for one optical mode. Let $W_\rho$ and $Q_\rho$ be the Wigner and Husimi functions, each of integral one in $dq\,dp$. Define
$$
 V(\rho)=\int_{\mathbb R^2}|W_\rho|\,dq\,dp,\qquad
 H(\rho)=\frac{1}{8\pi}\left(\int_{\mathbb R^2}\sqrt{Q_\rho}\,dq\,dp\right)^2 .
$$
For a normalized state, the mass of the negative part of $W_\rho$ is $(V-1)/2$. The vacuum has $V=H=1$. [Gagatsos, Conjecture 1](https://arxiv.org/pdf/2611.30969#page=2) asks whether $V\le H$ for all one-mode states, with equality only for coherent states.

Take a finite set $T$ of nonnegative integers and a vector $\psi=\sum_{n\in T}a_n e^{i p_n}|n\rangle$ with $a_n\ge0$ and $p_n\in\mathbb R$. Both $V$ and $H$ extend to unnormalized rank-one operators $\psi\psi^\dagger$ and scale as the squared vector norm. Write
$$
 R_n=\sqrt{2^n/n!}\,\Gamma(1+n/2),\qquad L(S)=\sum_{n\in S}a_nR_n .
$$
Call $S$ separated if $\sqrt{n+2}-\sqrt{m+2}\ge8$ for every $m<n$ in $S$.

**Theorem 1.** If $T$ is separated and $0\notin T$, then
$$
 V(\psi\psi^\dagger)\le\frac{123}{125}H(\psi\psi^\dagger).
$$
The condition permits as many levels as desired. For instance take $n=(8j+2)^2-2$ for $j=0,\ldots,N-1$ with arbitrary amplitudes and phases.

**Theorem 2.** Suppose some separated $S\subseteq T$ excludes $0$. Put $U_0=51/50$ and $U_n=R_n$ for $n>0$. If
$$
 \sum_{n\in T\setminus S}a_n U_n \le \frac{L(S)}{128},
 \qquad\text{then}\qquad V(\psi\psi^\dagger)\le\frac{999}{1000}H(\psi\psi^\dagger).
$$
Here $T$ can be a full interval starting at vacuum. The condition controls a sum of weighted amplitudes. A bound on the total probability outside $S$ alone does not imply it uniformly in the photon cutoff.

Both theorems hold for any finite mixture of qualifying vectors, with the respective factor. Each vector has its own choice of levels. The inequality $V<H$ is strict for every nonzero state covered. In particular the results address superpositions and allow coherences between distinct photon numbers.

## 2. The two phase-space integrals

Choose $q-ip=\sqrt{q^2+p^2}\,e^{i\theta}$ and let $z=(q+ip)/\sqrt2$. Use $\mathbb A$ for the uniform angular average, and $\mathbb E$ for the radial integral against $e^{-x}dx$ on $x>0$. In each integral below the angle is uniform independently of $x$. The two radial substitutions differ.

For heterodyne detection, $Q=(2\pi)^{-1}|\langle z|\psi\rangle|^2$. Expanding the coherent state gives $\langle z|\psi\rangle=e^{-|z|^2/2}\sum_n a_ne^{ip_n}\bar z^n/\sqrt{n!}$. The vacuum square root integrates to $\sqrt{8\pi}$. Put $x=|z|^2/2=(q^2+p^2)/4$ and $\alpha_n=p_n+n\theta$. Then
$$
 r_n(x)=\frac{(2x)^{n/2}}{\sqrt{n!}},\qquad
 A(x,\theta)=\sum_{n\in T}a_n r_n(x)e^{i\alpha_n},\qquad
 H=(\mathbb E\,\mathbb A|A|)^2 .
$$
In particular $\mathbb E r_n=R_n$ by the gamma integral.

For Wigner use $x=2|z|^2=q^2+p^2$. The vacuum density is $e^{-x}/\pi$ and $dq\,dp=dx\,d\theta/2$ in absolute value. Write $j=\min(n,m)$, $l=|n-m|$ and
$$
 P_{l,j}(u)=(-1)^j j! L_j^{(l)}(u),\qquad
 g_{l,j}(u)=\frac{u^{l/2}P_{l,j}(u)}{\sqrt{j!(j+l)!}},\qquad
 d_{nm}(x)=g_{l,j}(2x).
$$
The standard oscillator matrix element for $|n\rangle\langle m|$ divided by the vacuum density is $d_{nm}(x)e^{i(n-m)\theta}$. See [Curtright, Fairlie and Zachos, Eq. (74)](https://www.hep.anl.gov/czachos/a.pdf#page=47), with the angular orientation specified above. Conjugate terms pair to give
$$
 V=\mathbb E\,\mathbb A\left|\sum_{n,m\in T}
     a_na_m d_{nm}(x)\cos(\alpha_n-\alpha_m)\right|.
$$
One can recover the formula directly from displaced parity. For $n\ge m$ write $D(2z)=e^{-2|z|^2}e^{2z a^\dagger}e^{-2\bar z a}$ with $a$ the lowering operator. The entry $\langle m|D(2z)(-1)^{a^\dagger a}|n\rangle$, divided by $e^{-2|z|^2}$, is
$$
 \sqrt{n!m!}\sum_{k=0}^m
 \frac{(-1)^k (2\bar z)^{n-k}(2z)^{m-k}}{k!(n-k)!(m-k)!}.
$$
Here $k$ counts the photons remaining after lowering. Factoring the phase and using $4|z|^2=2x$ gives the displayed $g$ by the polynomial expansion in Section 4. This also fixes the parity sign.

## 3. Recovering amplitudes on disjoint windows

Fix $x$ and $m\in T$. Taking the real part after multiplying $A$ by $e^{-i\alpha_m}$, then averaging over the angle, gives
$$
 a_m r_m(x)\le \mathbb A|A(x,\theta)|.
$$
All other frequencies average to zero. The bound remains true in the presence of arbitrary additional photon levels.

For $n\in S$ put $k=(n+2)/2$ and use the signed test function
$$
 t_n(x)=r_n(x)\left(1-\frac{(x-k)^4}{1024k^2}\right).
$$
It never exceeds $r_n$. If it is positive, then $|2x-(n+2)|<8\sqrt{n+2}$. For $m<n$ in $S$, spacing implies
$$
 n-m\ge 8(\sqrt{n+2}+\sqrt{m+2}).
$$
Hence the open windows do not overlap, even at the boundary value of the required spacing. At most one test function is positive at any $x$. The amplitudes are nonnegative, so
$$
 \sum_{n\in S}a_n t_n(x)\le \mathbb A|A(x,\theta)|.
$$
Keeping the negative tails of the tests makes their means easy to evaluate.

The probability density $e^{-x}r_n(x)/R_n$ is gamma with shape $k$ and unit scale. The first four raw moments are $k$, $k(k+1)$, $k(k+1)(k+2)$ and $k(k+1)(k+2)(k+3)$. Expanding the fourth centered power gives $3k^2+6k\le7k^2$, since every $n$ in $S$ is positive and $k\ge3/2$. Therefore
$$
 \mathbb E t_n\ge\frac{1017}{1024}R_n,\qquad
 \boxed{\sqrt H\ge \frac{1017}{1024}L(S).}
$$
This estimate has no dependence on the number of levels or phases, and it uses no assumptions on matrix elements of the Wigner function. The formal statement is Spaced.recover_sub.

A direct sum of the individual Fourier bounds would count a radius repeatedly. Restricting the bound to the best separated subset avoids this problem, and helps even when the actual support is dense.

## 4. Radial moments from the recurrence

Here $u>0$ and $\langle f\rangle=\int_0^\infty e^{-u} f(u)\,du$. For a fixed nonnegative integer $l$ abbreviate $P_j=P_{l,j}$. The monic associated Laguerre polynomials are
$$
 P_j(u)=(-1)^j j!\sum_{b=0}^j\binom{j+l}{j-b}\frac{(-u)^b}{b!}.
$$
Comparing coefficients gives $P_0=1$ and
$$
 uP_j=P_{j+1}+(2j+l+1)P_j+j(j+l)P_{j-1},
$$
where the last term is zero at $j=0$. The formal definition uses this recurrence.

For clarity, the orthogonality needed here follows from factorial moments. For any integers $a,j\ge0$, put $a^{\underline j}=\prod_{h=0}^{j-1}(a-h)$. Then
$$
 \langle u^{a+l}P_j\rangle=(a+l)!\,a^{\underline j}.
$$
The case $j=0$ is the gamma integral. To advance the index use the recurrence. After dividing by $(a+l)!$ the new expression is
$$
 (a+l+1)(a+1)^{\underline j}-(2j+l+1)a^{\underline j}
 -j(j+l)a^{\underline{j-1}}=a^{\underline{j+1}} .
$$
For $j=0$ omit the last term. For $j\ge1$ factor $a^{\underline{j-1}}$ from all terms. This proves the formula without dividing by a possibly zero falling factorial. Because each $P_i$ is monic of degree $i$, the formula and symmetry yield
$$
 \langle u^l P_i P_j\rangle=\mathbf 1_{i=j}\,j!(j+l)!.
$$
In particular $\langle g_{l,j}^2\rangle=1$. All integrands here are polynomials times the exponential weight.

Let $\mu=2j+l+1$. In $(u-\mu)^2P_j$ the coefficient of $P_j$ is $(j+1)(j+l+1)+j(j+l)$. Thus with $j=\min(n,m)$ and $l=|n-m|$,
$$
 \langle (u-\mu)^2 g_{l,j}^2\rangle=2nm+n+m+1=:v.
$$
At $l=0$ the coefficients of $P_{n+2},P_{n+1},P_n,P_{n-1},P_{n-2}$ in $u^2P_n$ are $1,4(n+1),6n^2+6n+2,4n^3,n^2(n-1)^2$, omitting negative indices. Squaring the norm and dividing by $(n!)^2$ gives
$$
 \langle u^4g_{0,n}^2\rangle=70n^4+140n^3+170n^2+100n+24=:F_n.
$$
Lean computes the same two coefficients by repeated application of the recurrence, including $n=0,1$.

## 5. Absolute integrals of Laguerre factors

Write $D_{nm}=\mathbb E|d_{nm}|$. Substituting $u=2x$ gives $D_{nm}=\frac12\int_0^\infty e^{-u/2}|g_{l,j}(u)|\,du$. Thus for a positive weight $w$ with finite integrals,
$$
 D_{nm}^2\le\frac14\langle g_{l,j}^2 w\rangle\int_0^\infty \frac{du}{w(u)}.
$$
This is Cauchy–Schwarz. The Lean proof integrates the corresponding quadratic inequality with a free parameter, also obtaining integrability.

Use $w(u)=1+(u-\mu)^2/v$. The average in the bound is two, and extending the reciprocal integral to the entire line gives $\pi\sqrt v$. Consequently
$$
 D_{nm}^2\le\frac{\pi}{2}\sqrt{2nm+n+m+1}.
$$
For the diagonal use $w(u)=1+(u/a)^4$ with $a^4=3F_n$. The average is $4/3$, and the reciprocal integral is $\pi a/(2\sqrt2)$. To verify the latter, scale to $a=1$, invert the positive ray and add the two representations. The combined integrand is
$$
 \frac{1+y^2}{1+y^4}
 =\frac{1}{1+(\sqrt2 y-1)^2}+\frac{1}{1+(\sqrt2 y+1)^2}.
$$
It is even, so its positive half-line integral is half its whole-line integral. Dividing by two once more yields $\pi/(2\sqrt2)$. We obtain
$$
 D_{nn}^2\le\frac{\pi a}{6\sqrt2},
 \qquad D_{nn}^8\le\frac{\pi^4 F_n}{1728}.
$$
This diagonal estimate appears in work by [Singh, Eq. (2)](https://research.shunyaekam.com/papers/phase-invariant-wigner.pdf) and [Wang](https://github.com/vexpaer/justsomepaper/blob/0ba5e43c6aeda41ce8c7d10485e43a462e12779e/papers/f19/paper/manuscript.pdf). The proof above is included so that both radial estimates can be checked from the recurrence.

The general cross-Wigner theorem of [Nistal](https://conjectures.nist.al/results/f19-wigner-husimi/) would also yield $D_{nm}\le\sqrt2 R_nR_m$ in this application. The next section deduces the required comparison directly from the two moment bounds. This avoids assuming a bilinear estimate in the formal proof.

## 6. Comparing radial scales

Set $B_n=R_n^2$. Gamma recursion gives $B_0=1$, $B_1=\pi/2$, $B_2=2$ and $(n+1)B_{n+2}=(n+2)B_n$.

**Diagonal terms.** For all $n\ge1$ we have
$$
 \frac{\pi^4 F_n}{1728}\le\left(\frac{97}{100}B_n\right)^8.
$$
For $n=1,2$ substitute $F_1=504$ and $F_2=3144$. The inequalities follow respectively from $\pi>3.14$ after canceling $\pi^4$, and $\pi<3.15$. The two-step induction uses the identity
$$
 \begin{aligned}
 (n+2)^8 F_n-(n+1)^8 F_{n+2}
  &=3000+20324n+60606n^2+102244n^3\\
  &\quad+107730n^4+74088n^5+33516n^6\\
  &\quad+9672n^7+1620n^8+120n^9 .
 \end{aligned}
$$
All coefficients are positive. Combining with Section 5 shows $D_{nn}\le(97/100)B_n$. For $n=0$ the radial entry is one and $D_{00}=1$.

**Cross terms.** We claim $D_{nm}\le\sqrt2 R_n R_m$ for all $n,m$. First, for $n\ge1$,
$$
 B_n^2\ge \frac65(n+1).
$$
The first two cases follow from the initial values. In the induction step use $(n+2)^2>(n+1)(n+3)$. For $n,m>0$ we have $v\le 2(n+1)(m+1)$, giving
$$
 \frac{D_{nm}^4}{B_n^2 B_m^2}\le
 \frac{\pi^2}{2(6/5)^2}<4 .
$$
If one index is zero, say $m=0$, then $v=n+1$ and $B_n^2\ge n+1$ also at $n=0$. The ratio is at most $\pi^2/4<4$.

The radial integral for a cross term ignores its angular oscillation. The oscillation is essential because the current cross-term bound exceeds $R_nR_m$. Taking the angular average before discarding the phase yields the needed gain.

## 7. Angular gain and conclusion

For $n\ne m$ the angle $\alpha_n-\alpha_m$ is uniform modulo $2\pi$. Thus $\mathbb A|\cos(\alpha_n-\alpha_m)|=2/\pi<17/25$. Lean needs only the latter inequality and obtains it without splitting at the zeros of the cosine. For $|y|\le1$,
$$
 |y|\le\frac13+\frac34 y^2-\frac14(y^2-4/9)^2.
$$
The difference is $(|y|-2/3)^2(3-(|y|+2/3)^2)/4\ge0$. Inserting the second and fourth cosine averages $1/2$ and $3/8$ gives a rational bound strictly below $17/25$.

For each pair $n\ne m$, Section 6 now gives
$$
 D_{nm}\,\mathbb A|\cos(\alpha_n-\alpha_m)|
 \le\sqrt2\,\frac{17}{25}R_nR_m
 \le\frac{97}{100}R_nR_m .
$$
For the positive diagonal the last bound holds by Section 6. For vacuum, $1\le(97/100)(51/50)^2$. Hence, using $U_n$ as defined in Theorem 2 and applying the triangle inequality to the Wigner expansion,
$$
 V\le \frac{97}{100}\left(\sum_{n\in T}a_n U_n\right)^2 .
$$
This estimate holds with no spacing hypothesis at all.

For Theorem 1 take $S=T$. The sum in the last display is $L(S)$. Section 3 finishes the proof because
$$
 \frac{97}{100}<\frac{123}{125}\left(\frac{1017}{1024}\right)^2 .
$$
For Theorem 2 the sum is bounded by $(129/128)L(S)$. This time use
$$
 \frac{97}{100}\left(\frac{129}{128}\right)^2
 <\frac{999}{1000}\left(\frac{1017}{1024}\right)^2 .
$$
Both comparisons hold for the zero vector too. A nonzero vector meeting either condition has $L(S)>0$, so the recovered lower bound makes $H>0$. The use of a factor strictly below one then gives the desired strictness. No claim of optimal constants is intended.

## 8. Mixtures and an infinite-support extension

**Finite mixtures.** Absorb square roots of the mixing probabilities into the amplitudes. Write $\rho=\sum_i\psi_i\psi_i^\dagger$ and use the measure $d\nu=e^{-x}dx\,d\theta/(2\pi)$. Let $f_i=|A_i|$ for the Husimi amplitudes of the individual vectors and $b_i=\int f_i\,d\nu$. The measured Husimi densities add, so
$$
 \sqrt{H(\rho)}=\int\sqrt{\sum_i f_i^2}\,d\nu .
$$
Put $b=\sqrt{\sum_i b_i^2}$. By finite Cauchy–Schwarz,
$$
 b^2=\int\sum_i b_i f_i\,d\nu
 \le b\int\sqrt{\sum_i f_i^2}\,d\nu .
$$
Hence $\sum_i H(\psi_i\psi_i^\dagger)\le H(\rho)$, including $b=0$. The signed Wigner functions add, so $V(\rho)\le\sum_iV(\psi_i\psi_i^\dagger)$. These statements prove the mixture claims with each factor unchanged. Different rows need no mutual spacing. A density matrix on any fixed finite separated positive support qualifies by spectral decomposition.

**Countably many levels, written extension.** Suppose a pure vector has square-summable coefficients and $H<\infty$. On each fixed circle the series for $A$ converges absolutely and uniformly in angle since
$$
 \sum_n a_n r_n(x)\le\left(\sum_n a_n^2\right)^{1/2} e^x .
$$
The Fourier extraction in Section 3 therefore applies to every finite subset of a separated positive core. Exhaust the core by finite subsets. We obtain $\sqrt H\ge(1017/1024)L(S)$ with $L(S)<\infty$. If the entire support is this core, or the additional weighted sum satisfies Theorem 2, then $\sum_{n\in T}a_nU_n$ is finite.

The truncations converge in state-vector norm. The displaced parity operator is unitary, so at each point of phase space its expectations in these unnormalized truncations converge to the expectation in the full vector. Fatou's lemma for the absolute Wigner functions and the spacing-free estimate of Section 7 yield
$$
 V\le\frac{97}{100}\left(\sum_{n\in T}a_nU_n\right)^2 .
$$
This suffices for the same constants. In particular one need not assume the relative weight condition at every cutoff.

The countable mixture extension follows by the same limiting argument. For a countable ensemble of finite total squared norm, partial sums of the Husimi densities increase to the full density. If $H(\rho)$ is finite each constituent has finite $H$. The Wigner sums converge pointwise by boundedness of displaced parity, and Fatou gives the result from the finite mixtures. This paragraph and the countable-support argument are outside Lean.

## 9. Prior results and the formal boundary

[Open Quantum Problems F19](https://openquantumproblems.com/p/F19) records the one-mode problem and partial results. [Gagatsos](https://arxiv.org/abs/2611.30969) gives the conjecture and the pure-state reduction. The unrestricted question remains open in the sources reviewed.

[Wang](https://github.com/jpbruneton/open_quantum_problems/issues/30) and [Singh](https://research.shunyaekam.com/papers/phase-invariant-wigner.pdf) treat phase-invariant states. These states have no coherences between different photon numbers. [Singh's sparse-state results](https://research.shunyaekam.com/papers/sparse-fock-coherence/) address selected pairs. [Kim](https://github.com/jpbruneton/open_quantum_problems/issues/165) covers superpositions of vacuum and one other number, among other results. [Ma](https://github.com/jpbruneton/open_quantum_problems/issues/188) treats states on levels zero, one and two. [Nistal](https://conjectures.nist.al/results/f19-wigner-husimi/) gives a bilinear inequality and refutes the proposed sharp multimode analogue in three or more modes.

The argument here combines disjoint signed tests for the heterodyne amplitude with angular averaging of every pair of Wigner entries. The separation and perturbation conditions allow arbitrarily large finite families of mutually coherent photon levels. The sources checked did not yield a previous proof covering this family. Priority has not been independently verified.

**Formal statement.** [Spaced.lean](Spaced.lean) works with the explicit phase-space expressions of Section 2. Its definitions use the positive part of the radial coordinate where needed outside the integration domain. The conversion from quantum operators and the identification of the recurrence with the named Laguerre polynomials are written explanations. The actual recurrence, orthogonality, radial and angular integrals, constants and finite sums are part of the formal proof.

Spaced.finite_fock and Spaced.finite_strict address finite separated vectors. Spaced.robust allows additional levels. Spaced.Ensemble.fock and Spaced.Ensemble.robust_fock give the respective finite-mixture inequalities. The intermediate Spaced.Estimates hypotheses are proved in Spaced.radial_estimates for the concrete matrix elements. No estimated integral enters as an assumption in the final theorems.

The [build record](Lean-check.txt) reports the versions, theorem signatures and axiom checks. The [separate exact test](check.py) compares the recurrence with oscillator wavefunctions at rational coordinates and checks polynomial moments and constants. These finite tests provide diagnostics. The general argument does not rely on them.

**Credit.** Project by @Fierthraix. OpenAI Codex developed the mathematics, formalization, checks and exposition. MIT license. No independent human peer review.
