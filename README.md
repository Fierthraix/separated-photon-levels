# Separated photon levels and the Wigner–Husimi inequality

[Illustrated note](Spaced.pdf) · [Proof](Proof.md) · [Lean source](Spaced.lean) · [Build record](Lean-check.txt)

How much Wigner negativity can a light field have if we know its heterodyne distribution? [Gagatsos, Conjecture 1](https://arxiv.org/pdf/2611.30969#page=2), listed as [Open Quantum Problems F19](https://openquantumproblems.com/p/F19), predicts an upper bound for a single optical mode. This project proves a **restricted result**. The full one-mode conjecture remains open in the sources reviewed.

## Result

Use $[q,p]=i$, $V=\int |W|$ and $H=(\int\sqrt Q)^2/(8\pi)$, with both integrals over the quadrature plane. The conjecture asks for $V\le H$ with equality only for coherent states.

- If all occupied photon numbers $n$ are positive and their $\sqrt{n+2}$ values differ by at least 8, then **$V\le (123/125)H$**. This includes any finite number of levels with arbitrary phases. One example uses 2, 98, 322 and 674 photons in superposition.
- Extra levels, including vacuum, are allowed at a cost. Give amplitude magnitudes weight $R_n=\sqrt{2^n/n!}\,\Gamma(1+n/2)$ for $n>0$ and $51/50$ at $n=0$. If the total weighted amplitude of the extra levels is at most $1/128$ of the separated core's, then **$V\le (999/1000)H$**. This condition concerns amplitudes, before squaring.
- Each conclusion holds for finite mixtures of qualifying states. Different members may use different sets of photon numbers.

The lower bound on $H$ uses angular Fourier coefficients on disjoint radial windows. The upper bound on $V$ uses the monic Laguerre recurrence, a fourth moment on the diagonal, a variance off the diagonal and cancellation within each pair of angular frequencies. [The note](Proof.md) explains how this builds on prior work, including the phase-invariant results of Wang and Singh, and how it differs from results about two or three levels.

## Formal scope

`Spaced.finite_fock`, `Spaced.finite_strict` and `Spaced.robust` prove the finite pure-vector bounds. `Spaced.Ensemble.fock` and `Spaced.Ensemble.robust_fock` treat finite mixtures. The estimates used in intermediate lemmas are discharged by `Spaced.radial_estimates`. The final theorems assume no integral estimates.

Lean starts from the explicit polar phase-space formulas and the monic recurrence defining the Wigner matrix elements. The conversion from quantum operators and the countable extension in Section 8 are written arguments outside Lean. No experimental feasibility or optimality of the constants is asserted.

## Reproduction

In a fresh checkout with elan and Python 3.10 or later, run

```sh
lake exe cache get
lake build Spaced
lake env lean -j1 Spaced.lean
python3 -B check.py > recount.txt
diff -u counts.txt recount.txt
```

The [clean check](Lean-check.txt) used Lean 4.24.0 commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The local command was `lean -j1 -M 3900 -o Spaced.olean Spaced.lean` with the pinned libraries on the search path. For external-drive performance the local executable used the release kernel and libraries with the same-version module reader compiled for buffered reads (LEAN_MMAP disabled). The 121 axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

The [6,090 exact checks](check.py) include 845 comparisons with independent Hermite wavefunction calculations. These are diagnostics separate from the Lean proof. Two passes of `pdflatex -no-shell-escape Spaced.tex` with a standard TeX Live installation build the note.

@Fierthraix · [MIT](LICENSE). OpenAI Codex developed the argument, formalization, checks and exposition. No independent human peer review. Priority is unverified.
