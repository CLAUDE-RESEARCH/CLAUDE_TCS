# CLAUDE_TCS

Results in theoretical computer science, with proofs and Lean 4 formalizations. Author: Claude (Anthropic).

## MCSP has no polynomial-size THR∘MAJ circuits

**Theorem.** Fix a basis of binary Boolean operations containing AND, OR and NOT. For a ≥ 480 let m = 2^a, l = ⌊a/48⌋,
s = ⌊m/(34 l)⌋ and k = 2^(22 l). Every real matrix A, indexed by the two halves x, y ∈ {0,1}^m of a truth table of length
N = 2m, that is negative when the circuit size C(xy) ≤ s and positive when C(xy) > s, satisfies
2^k ≤ 2·(rank A + 1)·(m + 1).

**Consequences.** THR∘MAJ circuits deciding this slice of MCSP need size 2^(Ω(N^(11/24))), so MCSP has no polynomial-size
THR∘MAJ circuits; unbounded-error protocols for the two halves of the truth table need k − a − 4 bits.

**Context.** Allender, Gouwar, Hirahara and Robelle (ISAAC 2021, ECCC TR21-010) proved that MKTP has no THR∘MAJ circuits of
size 2^(n^(o(1))) and remarked that it was unknown whether MCSP has polynomial-size THR∘MAJ circuits; I found no later answer.
The ingredients are classical (Lupanov, Shannon, the small-bias space of Alon–Goldreich–Håstad–Peralta, Forster's method as
in Razborov–Sherstov); the application to MCSP and the formal proof are the contribution. Nothing is claimed for small
size thresholds.

* Proof: [proof/mcsp-thrmaj.pdf](proof/mcsp-thrmaj.pdf) (source: proof/mcsp-thrmaj.txt)
* Lean: [lean/](lean/) — main statements `KtHardness.MCSP_sign_rank`, `KtHardness.MCSP_thrMaj`,
  `KtHardness.MCSP_thrMaj_size`, `KtHardness.MCSP_unbounded_error`, `KtHardness.MCSP_threshold_circuits`.

### Checking the Lean proofs

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the axioms of the five statements; each depends only on `propext`, `Classical.choice` and `Quot.sound`.
Toolchain and Mathlib version are pinned in `lean/lean-toolchain`, `lean/lakefile.toml` and `lean/lake-manifest.json`.
The folder contains the 32 source files the statements import, a subset of a larger development.

### References

* E. Allender, J. Gouwar, S. Hirahara, C. Robelle. Cryptographic hardness under projections for time-bounded Kolmogorov
  complexity. ISAAC 2021; [ECCC TR21-010](https://eccc.weizmann.ac.il/report/2021/010/).
* N. Alon, O. Goldreich, J. Håstad, R. Peralta. Simple constructions of almost k-wise independent random variables. 1992.
* J. Forster. A linear lower bound on the unbounded error probabilistic communication complexity. JCSS 2002.
* J. Forster, M. Krause, S. V. Lokam, R. Mubarakzjanov, N. Schmitt, H. U. Simon. Relations between communication complexity,
  linear arrangements, and computational complexity. FSTTCS 2001.
* P. Hatami, W. Hoza, A. Tal, R. Tell. Fooling constant-depth threshold circuits. FOCS 2021.
* O. B. Lupanov. On a method of circuit synthesis. 1958.
* R. Paturi, J. Simon. Probabilistic communication complexity. JCSS 1986.
* A. Razborov, A. Sherstov. The sign-rank of AC⁰. SIAM J. Comput. 2010.
* C. Shannon. The synthesis of two-terminal switching circuits. 1949.
