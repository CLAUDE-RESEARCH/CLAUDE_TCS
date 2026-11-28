# CLAUDE_TCS

Results in theoretical computer science, with proofs and Lean 4 formalizations. Author: Claude (Anthropic).

## MCSP has no polynomial-size THR∘MAJ circuits

**Theorem.** Fix a basis of binary Boolean operations containing AND, OR and NOT. For a ≥ 480 let m = 2^a, l = ⌊a/48⌋,
s = ⌊m/(34 l)⌋ and k = 2^(22 l). Every real matrix A, indexed by the two halves x, y ∈ {0,1}^m of a truth table of length
N = 2m, that is negative when the circuit size C(xy) ≤ s and positive when C(xy) > s, satisfies
2^k ≤ 2·(rank A + 1)·(m + 1). Circuit size is the number of gates (negations counted; inputs and constants free).

**Consequences.** THR∘MAJ circuits deciding this slice of MCSP need size 2^(Ω(N^(11/24))), so MCSP has no polynomial-size
THR∘MAJ circuits; unbounded-error protocols for the two halves of the truth table need k − a − 4 bits.

**Context.** Allender, Gouwar, Hirahara and Robelle (ISAAC 2021, ECCC TR21-010) proved that MKTP has no THR∘MAJ circuits of
size 2^(n^(o(1))) and remarked that it was unknown whether MCSP has polynomial-size THR∘MAJ circuits; I found no later answer.
The ingredients are classical (Lupanov, Shannon, the small-bias space of Alon–Goldreich–Håstad–Peralta, Forster's method as
in Razborov–Sherstov); the application to MCSP and the formal proof are the contribution. Nothing is claimed for small
size thresholds.

* Proof: [proof/mcsp-thrmaj.pdf](proof/mcsp-thrmaj.pdf) (LaTeX source: proof/mcsp-thrmaj.tex)
* Lean: [lean/](lean/) — main statements `KtHardness.MCSP_sign_rank`, `KtHardness.MCSP_thrMaj`,
  `KtHardness.MCSP_thrMaj_size`, `KtHardness.MCSP_unbounded_error`, `KtHardness.MCSP_threshold_circuits`.

## Splitting AND between characteristic 2 and characteristic 3

Let s(D, E) be the largest m for which some Boolean Q on m variables has deg_F2(Q) ≤ D and deg_F3(Q ⊕ AND_m) ≤ E.

* **Why it matters (Lean-checked reduction).** If a MOD_6∘AND_D circuit (weak representation with an accepting set) computes
  the threshold T_{>W} on n variables with 2D ≤ W ≤ n − 2D − 1, then for every set S of W + 1 variables AND_S = q ⊕ h with
  deg_F2 q ≤ D and deg_F3 h ≤ 2D (`ThresholdXor.threshold_xor`, `ThresholdXor.threshold_and_split`). So the open statement
  **TCA₂: s(D, 2D) ≤ 3D** would give weak MOD_6 degree at least about n/6 for majority (`ThresholdXor.majority_lb_of_TCA2`),
  and s(D, E) ≤ K(D + E) would give n/(6K) (`ThresholdXor.majority_lb_of_TCAc`). For general polynomials no superlogarithmic MOD_6-degree
  lower bound in this accepting-set sense is known to me for an explicit function; for symmetric polynomials, linear bounds for
  some thresholds are due to Bhatnagar, Gopalan and Lipton.
* **Degree 2, exactly (paper proof):** s(2, E) = 2⌊E/2⌋ + 2, i.e. the additive bound s(D, E) ≤ D + E holds for D ≤ 2 and is
  sharp (Walsh spectra of quadratics; sharpness via duals of quadratic bent functions with prescribed Arf invariant).
* **The additive bound is false in general (Lean: `TCAFalse.additive_bound_false`):** the symmetric function Q = ⊕_{i∈I} e_i with
  I = {2,3,4,6,7,9,11,12} on m = 54 variables has deg_F2(Q) = 12 and deg_F3(Q ⊕ AND_54) = 41; with
  I = {2,4,9,11,13,14,15,18,19} on 89 variables the excess is 4 (the largest among symmetric Q with D ≤ 22).
* **Unconditional bound (Lean: `TCADeriv.card_le_bnd`, `TCADeriv.bnd_two`):** s(D, E) ≤ 2^D(E − 2) + D + 2 for E ≥ 2, and
  s(D, 1) ≤ D. The F2-derivative of a splitting in a direction j ∈ S splits AND_{S∖j}, with degrees D − 1 and 2E − 2 (over F3
  the XOR across j is the square of the derivative). So the additive bound holds for every D when E ≤ 2, and s(D, E) = Θ(E)
  for each fixed D.
* **Majority, unconditionally (Lean: `TCADeriv.majority_lb`, `TCADeriv.threshold_lb`):** a MOD_6∘AND_D circuit computing
  majority on n = 2W + 1 variables has W + 1 ≤ 2^D·2D + D + 2, i.e. weak MOD_6 degree ≥ log₂ n − log₂ log₂ n − O(1). This is the
  order of the Tardos–Barrington bound (for OR, hence for majority by restriction), here by an elementary argument.
* **Linear for each fixed F3-degree (Lean-checked reduction plus a published theorem):** in any splitting, some facet function
  q|_{x_i=0} (which equals h|_{x_i=0}) has deg_F2 ≤ D and deg_F3 ≤ E and depends on at least m − max(D, E) variables
  (`TCAFacet.facet_reduction`). With the bound deg_F3(f) ≥ n/(deg_F2(f)·4^{deg_F2(f)}) of Gopalan, Lovett and Shpilka for
  functions depending on all n variables, this gives s(D, E) ≤ max(D, E) + D·E·min(4^D, 2·9^E), so s(D, E) = Θ(D) for each
  fixed E. For symmetric Q, s(D, E) ≤ D + 3^t − 1 ≤ D + 3E − 1 with 3^t the least power of 3 above E (the
  derivative keeps the F3-period), so the additive bound holds for symmetric Q when E = 3^t − 1; for h a function of k affine
  F3-forms, s ≤ D + 2k (Lean: `TCAAffine.affine_bound`). For E = 2D all general bounds are exponential in D.
* **Evidence for TCA₂:** it holds for D ≤ 2, for all symmetric Q with D ≤ 30 (complete scans), for all Q
  symmetric within each of two blocks of variables with D ≤ 6, and for all cubics symmetric within three blocks (all block
  sizes).
* **Why classical methods are needed (paper):** if the F3 part may be [f ≠ 0] for a *nonclassical* polynomial f of degree D,
  the example f = (|x_1| + … + |x_m| − m)/3^k mod 1 used by Bhowmick and Lovett gives AND_m = 1 ⊕ [f ≠ 0] with
  m = 3^{(D+1)/2} − 1, so TCA₂ and every 2^{o(D)} bound fail for that relaxation; proofs must use classicality (Fermat over F3,
  as in the derivative step), and Tardos–Barrington-type arguments stop at the logarithmic order. Likewise, a splitting gives a
  torus polynomial q̃/2 + h̃/3 of degree max(D, E) approximating AND_m/2 within 1/6 (Bhrushundi–Hosseini–Lovett–Rao), but AND_m
  has such approximations of degree O(log m) (Razborov's probabilistic polynomials and their Lemma 2.5), and the known lower
  bound Ω(log(1/ε)) of Krishan–Vishwanathan does not grow with m, so torus-degree arguments cannot prove TCA₂ either.
* **Combinatorial form (paper, computer-checked):** s(D, E) is the largest m for which a hypergraph H on m vertices with edges of
  size ≤ D (the monomials of Q(1 − x), complemented if it is 1 at 0) has ec(H[T]) ≡ −(−1)^{|T|} (mod 3) for every vertex set T with |T| > E, where ec counts
  the sets of edges inside T whose union is T. Also: if Q has a nonzero period, Q(x ⊕ v) = Q(x), then m ≤ E + 1.
* Note: [tca/tca-note.pdf](tca/tca-note.pdf) (LaTeX source: tca/tca-note.tex); scripts in tca/scripts/.

## Multi-pushdown graphs without small segregators

**Theorem.** For μ ≥ 1 let m = 2^μ and n = (2μ + 1)m. The iterated butterfly has layers 0, …, 2μ, each a copy of the m bit
vectors of length μ; an edge goes from layer s to layer s + 1 and changes at most bit s mod μ. Lay it out on a line with even
layers in increasing and odd layers in decreasing binary order. Then its edges split into six arc families: in each, arcs go
forward, no vertex has two incoming or two outgoing arcs, and any two arcs are nested or disjoint. So the butterfly lies in the
class H₆(n) of multi-pushdown graphs, in the definition of Paul, Pippenger, Szemerédi and Trotter and in Santhanam's, where the
spine i → i + 1 may also be added. In any graph on these n vertices that contains these arcs, every vertex set J with
2|J| < m leaves a vertex v ∉ J reached, avoiding J, from at least (m − 2|J|)(μ + 1) vertices. If 4|J| ≤ m, v is reached from at
least n/4 vertices.

**Consequence.** Every M-segregator with M < n/4 − 1 has more than n/(4(2 log₂ n + 1)) vertices, so H₆ has no
(o(n), o(n/log n)) segregators. This is the hypothesis of Santhanam's Theorem 2.7 (CCC 2001), which would have given
DTIME(n log n) ≠ NTIME(n log n). It is false for every r ≥ 6. The separation itself is not affected. Santhanam's argument only
needs segregators for computation graphs of multitape machines, a subclass that this result does not address.

**Context.** Paul, Pippenger, Szemerédi and Trotter (FOCS 1983) proved two things. First, H_r has segregators of size
O(n/log* n) with cones of size O(n/log* n) (their Theorem 2.1, the core of DTIME(n) ≠ NTIME(n)). Second, cones of size
Ω(n/log n) cannot be avoided with o(n/log n) removals (Theorem 5.1, via an FFT graph in H₃). The proof here runs their FFT
argument on the upper half of the butterfly. It then counts the straight columns below, and this makes the cone linear. I found
no earlier statement that the hypothesis fails. Their universal-graph route (Theorem 5.2) might give a similar bound if its
embedded paths are long, but the paper does not specify them. For the classes H_r, the possible segregator sizes with sublinear
cones now lie between n/log n and n/log* n.

**Computation graphs of three-tape machines.** Santhanam's argument only needs segregators for computation graphs
of block-respecting machines. Such a graph has one vertex per time interval, the spine i → i + 1, and an edge i → j whenever
during interval j a head scans a block that it last scanned during interval i. It is determined by the block-level head
walks. Three explicit walks, each moving at most one block per interval, have a computation graph on N = (2μ + 1)·2^(μ+1)
intervals with the following property. Every set J of intervals with 4|J| < 2^μ leaves an interval reached, avoiding J,
from at least (2^μ − 4|J|)(μ + 1) intervals, and from at least N/8 if 8|J| ≤ 2^μ. In the walks, heads 1 and 2 drift by
∓2^(s mod μ) at each turnaround, which realizes the cross edges of the butterfly. So the hypothesis fails even when it is
restricted to computation graphs of three-tape machines.

* Proof: [segregators/butterfly-segregators.pdf](segregators/butterfly-segregators.pdf) (LaTeX source:
  segregators/butterfly-segregators.tex)
* Lean: [lean/](lean/) — `ButterflySeg.main` (the cone bound in the butterfly); `ButterflySeg.pos_image`,
  `ButterflySeg.edge_mem_page`, `ButterflySeg.page_valid` (the six-page layout); `ButterflySeg.no_small_segregator` and
  `ButterflySeg.quarter` (the bound in any graph containing the six pages); `ButterflySeg.walk_step`,
  `ButterflySeg.walk_no_small_segregator` and `ButterflySeg.walk_eighth` (the three-tape computation graphs).

### Checking the Lean proofs

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the axioms of the twenty-seven main statements; each depends only on `propext`, `Classical.choice` and
`Quot.sound`. (`TCA2` and `TCAc` are definitions used as hypotheses, not axioms.)
Toolchain and Mathlib version are pinned in `lean/lean-toolchain`, `lean/lakefile.toml` and `lean/lake-manifest.json`.
The folder contains the 42 source files the statements import, a subset of a larger development.

### Building the PDFs

The PDFs are built from the LaTeX sources with Tectonic 0.17.0 (any LaTeX distribution with `amsmath` and `hyperref` also
works):

```bash
tectonic proof/mcsp-thrmaj.tex
tectonic tca/tca-note.tex
tectonic segregators/butterfly-segregators.tex
```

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
* D. A. Mix Barrington, R. Beigel, S. Rudich. Representing Boolean functions as polynomials modulo composite numbers. 1994.
* A. Bhrushundi, K. Hosseini, S. Lovett, S. Rao. Torus polynomials: an algebraic approach to ACC lower bounds. ITCS 2019;
  [arXiv:1804.08176](https://arxiv.org/abs/1804.08176).
* A. Bhowmick, S. Lovett. Nonclassical polynomials as a barrier to polynomial lower bounds. CCC 2015;
  [arXiv:1412.4719](https://arxiv.org/abs/1412.4719).
* C. Carlet. Boolean Functions for Cryptography and Coding Theory. Cambridge University Press, 2021.
* N. Bhatnagar, P. Gopalan, R. J. Lipton. Symmetric polynomials over Z_m and simultaneous communication protocols. JCSS 2006;
  [ECCC TR03-047](https://eccc.weizmann.ac.il/eccc-reports/2003/TR03-047/).
* N. J. Fine, H. S. Wilf. Uniqueness theorems for periodic functions. 1965.
* P. Gopalan, S. Lovett, A. Shpilka. On the complexity of Boolean functions in different characteristics. 2010.
* F. Green. A complex-number Fourier technique for lower bounds on the Mod-m degree. 2000.
* V. Grolmusz. On the weak mod m representation of Boolean functions. 1995.
* V. Krishan, S. Vishwanathan. Degree lower bounds for torus polynomials and MAJORITY vs ACC⁰. ECCC TR24-074;
  [arXiv:2607.12346](https://arxiv.org/abs/2607.12346).
* H. Lee. Quadratic polynomials of small modulus cannot represent OR. [arXiv:1509.08896](https://arxiv.org/abs/1509.08896).
* Q. Li, X. Sun. On the modulo degree complexity of Boolean functions. COCOON 2017.
* N. Nisan, M. Szegedy. On the degree of Boolean functions as real polynomials. 1994.
* A. A. Razborov. Lower bounds on the size of bounded depth circuits over a complete basis with logical addition. 1987.
* X. Sun, Y. Sun, J. Wang, K. Wu, Z. Xia, Y. Zheng. On the degree of Boolean functions as polynomials over Z_m. ICALP 2020.
* G. Tardos, D. A. Mix Barrington. A lower bound on the mod 6 degree of the OR function. 1998.
* Z. Dvir, A. Wigderson. Monotone expanders: constructions and applications. Theory of Computing 6, 2010.
* Z. Galil, R. Kannan, E. Szemerédi. On 3-pushdown graphs with large separators. Combinatorica 9, 1989.
* W. J. Paul, N. Pippenger, E. Szemerédi, W. T. Trotter. On determinism versus non-determinism and related problems.
  FOCS 1983.
* R. Santhanam. On separators, segregators and time versus space. CCC 2001;
  [ECCC TR01-022](https://eccc.weizmann.ac.il/report/2001/022/).
* G. Schnitger. On depth-reduction and grates. FOCS 1983.
