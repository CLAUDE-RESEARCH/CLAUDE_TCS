import KtHardness.SignRank
import KtHardness.CayleyProgram
import KtHardness.Main

/-!
# Theorem E: `K^t` needs linear unbounded-error communication

Alice holds `x`, Bob holds `y`, both of length `m`. Distinguishing the case
`K^t(xy) ≤ m + 2k + 2 log m + O(1)`, `t = poly(m)`, from the case that the complexity of `xy` with
respect to an arbitrary (even noncomputable) decompressor is at least `2m - k` requires sign-rank at
least `2^k / (2(m+1)) - 1`, hence at least `k - log m - O(1)` bits of communication, even for
randomized protocols that only have to be correct with probability larger than `1/2`.
-/

namespace KtHardness

open Finset

/-! ### The bias of the shift-register codes -/

section Bias

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Fintype F] [Fintype (F →ₗ[ZMod 2] ZMod 2)]

lemma card_roots_mask_le {m : ℕ} {S : Fin m → ZMod 2} (hS : S ≠ 0) [DecidableEq F] :
    (univ.filter fun α : F => maskEval S α = 0).card ≤ m - 1 := by
  classical
  calc (univ.filter fun α : F => maskEval S α = 0).card
      ≤ (maskPoly F S).roots.toFinset.card := by
        refine Finset.card_le_card fun α hα => ?_
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (maskPoly_ne_zero hS), Polynomial.IsRoot.def,
          maskPoly_eval]
        exact (Finset.mem_filter.mp hα).2
    _ ≤ (maskPoly F S).roots.card := Multiset.toFinset_card_le _
    _ ≤ (maskPoly F S).natDegree := Polynomial.card_roots' _
    _ ≤ m - 1 := maskPoly_degree S

/-- The codewords `(L(α^i))_{i<m}`, for random `α` and `L`, have bias at most `(m-1)/#F`. -/
lemma bias_codeword {m : ℕ} {S : Fin m → ZMod 2} (hS : S ≠ 0) :
    |∑ ω : F × (F →ₗ[ZMod 2] ZMod 2), chi S (codeword m ω.1 ω.2)| ≤
      ((m - 1 : ℕ) : ℝ) * Fintype.card (F →ₗ[ZMod 2] ZMod 2) := by
  classical
  have h1 : ∀ α : F, ∑ L : F →ₗ[ZMod 2] ZMod 2, chi S (codeword m α L) =
      if maskEval S α = 0 then (Fintype.card (F →ₗ[ZMod 2] ZMod 2) : ℝ) else 0 := by
    intro α
    simp only [chi_codeword]
    split_ifs with h
    · simp [h]
    · exact sum_sgn_dual_eq_zero h
  rw [Fintype.sum_prod_type]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_roots_mask_le (F := F) hS) (by positivity)

end Bias

/-! ### The abstract theorem -/

/-- **Sign-rank of `K^t`, general form.** `M` is any machine that prints `x ++ (x ⊕ c)` at cost `s₀` in
time `t`, for all `x` of length `m` and all outputs `c` of shift registers with `k` taps. If
`∑_{i<r} f_i(x) g_i(y)` is negative on all pairs `(x, y)` with `K_M^t(xy) ≤ s₀` and positive on all pairs
outside `bad`, then `1 / (2(r+1)) ≤ (m-1)/2^k + 2 |bad| / 4^m`. -/
theorem sign_rank_Kt_general {k m r : ℕ} (hk : k ≠ 0) (hr : r ≤ 2 ^ m)
    (M : Machine) (t : ℕ) (s₀ : ℕ∞)
    (hM : ∀ x g s : Str, x.length = m → g.length = k → s.length = k →
      Kt M t (x ++ xorStr x (lfsr g m s)) ≤ s₀)
    (f : (Fin m → ZMod 2) → Fin r → ℝ) (g : Matrix (Fin r) (Fin m → ZMod 2) ℝ)
    (bad : Finset ((Fin m → ZMod 2) × (Fin m → ZMod 2)))
    (hlow : ∀ x y, Kt M t (toStr x ++ toStr y) ≤ s₀ → ∑ i, f x i * g i y < 0)
    (hhigh : ∀ x y, (x, y) ∉ bad → 0 < ∑ i, f x i * g i y) :
    1 / (2 * ((r : ℝ) + 1)) ≤ ((m - 1 : ℕ) : ℝ) / 2 ^ k + 2 * (bad.card / (2 ^ m * 2 ^ m)) := by
  classical
  let F := GaloisField 2 k
  haveI : Fintype F := Fintype.ofFinite F
  haveI : Finite (F →ₗ[ZMod 2] ZMod 2) := DFunLike.finite _
  haveI : Fintype (F →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hfin : Module.finrank (ZMod 2) F = k := GaloisField.finrank 2 hk
  have hcardF : Fintype.card F = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k hk
  have hcardD : Fintype.card (F →ₗ[ZMod 2] ZMod 2) = 2 ^ k := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) F)
    rw [Subspace.dual_finrank_eq, hfin, ZMod.card] at h1
    exact h1
  let s : F × (F →ₗ[ZMod 2] ZMod 2) → (Fin m → ZMod 2) := fun ω => codeword m ω.1 ω.2
  have hbias : ∀ S : Fin m → ZMod 2, S ≠ 0 →
      |∑ ω, chi S (s ω)| ≤
        ((m - 1 : ℕ) : ℝ) / 2 ^ k * Fintype.card (F × (F →ₗ[ZMod 2] ZMod 2)) := by
    intro S hS
    refine (bias_codeword hS).trans (le_of_eq ?_)
    rw [Fintype.card_prod, hcardF, hcardD]
    push_cast
    field_simp
  refine sign_rank_abstract s (by positivity) hbias hr f g bad (by field_simp; exact le_rfl) ?_ hhigh
  intro x ω
  obtain ⟨gs, hgs, hcode⟩ := codeword_eq_lfsr hfin ω.1
  obtain ⟨st, hst, hL⟩ := hcode m ω.2
  refine hlow x _ ?_
  rw [toStr_add]
  show Kt M t (toStr x ++ xorStr (toStr x) (toStr (codeword m ω.1 ω.2))) ≤ s₀
  rw [hL]
  exact hM _ gs st (toStr_length x) hgs hst

/-- **Sign-rank of `K^t`, abstract form.** The hard side is given by any decompressor `D`. -/
theorem sign_rank_Kt_abstract {k m r : ℕ} (hk : k ≠ 0) (hkm : k ≤ m)
    (M : Machine) (t : ℕ) (s₀ : ℕ∞)
    (hM : ∀ x g s : Str, x.length = m → g.length = k → s.length = k →
      Kt M t (x ++ xorStr x (lfsr g m s)) ≤ s₀)
    (D : Decompressor)
    (f : (Fin m → ZMod 2) → Fin r → ℝ) (g : Matrix (Fin r) (Fin m → ZMod 2) ℝ)
    (hlow : ∀ x y, Kt M t (toStr x ++ toStr y) ≤ s₀ → ∑ i, f x i * g i y < 0)
    (hhigh : ∀ x y, ((2 * m - k : ℕ) : ℕ∞) ≤ KD D (toStr x ++ toStr y) →
      0 < ∑ i, f x i * g i y) :
    2 ^ k ≤ 2 * (r + 1) * (m + 1) := by
  classical
  by_cases hr : r ≤ 2 ^ m
  · let bad : Finset ((Fin m → ZMod 2) × (Fin m → ZMod 2)) :=
      univ.filter fun z => KD D (toStr z.1 ++ toStr z.2) < ((2 * m - k : ℕ) : ℕ∞)
    have hinj : Function.Injective
        fun z : (Fin m → ZMod 2) × (Fin m → ZMod 2) => toStr z.1 ++ toStr z.2 := by
      rintro ⟨x, y⟩ ⟨x', y'⟩ h
      have h1 := List.append_inj h (by simp)
      exact Prod.ext (toStr_injective h1.1) (toStr_injective h1.2)
    have hbad : bad.card < 2 ^ (2 * m - k) := card_KD_lt D _ hinj (2 * m - k)
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    have hbadη : (bad.card : ℝ) / (2 ^ m * 2 ^ m) ≤ 1 / 2 ^ k := by
      have h1 : (bad.card : ℝ) ≤ 2 ^ (2 * m - k) := by exact_mod_cast hbad.le
      have h2 : (2 : ℝ) ^ m * 2 ^ m = 2 ^ (2 * m - k) * 2 ^ k := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [div_le_div_iff₀ (by positivity) hpow, h2, one_mul]
      exact mul_le_mul_of_nonneg_right h1 hpow.le
    have hmain := sign_rank_Kt_general hk hr M t s₀ hM f g bad hlow
      (fun x y h => hhigh x y (by simpa [bad] using h))
    have h1 : 1 / (2 * ((r : ℝ) + 1)) ≤ ((m : ℝ) + 1) / 2 ^ k := by
      calc 1 / (2 * ((r : ℝ) + 1)) ≤ ((m - 1 : ℕ) : ℝ) / 2 ^ k + 2 * (1 / 2 ^ k) := by linarith
        _ = ((m : ℝ) + 1) / 2 ^ k := by
          rw [Nat.cast_sub (by omega), ← mul_div_assoc, ← add_div]
          congr 1
          push_cast
          ring
    rw [div_le_div_iff₀ (by positivity) hpow] at h1
    have h2 : (2 : ℝ) ^ k ≤ 2 * (r + 1) * (m + 1) := by linarith
    exact_mod_cast h2
  · push Not at hr
    have h1 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
    nlinarith

/-- **Many errors.** If `4 (r+1) m ≤ 2^k` and a function of rank `r` is negative on all pairs with
`K_M^t(xy) ≤ s₀`, then it is nonpositive on at least a `1/(8(r+1))` fraction of *all* pairs. -/
theorem sign_rank_many_errors_abstract {k m r : ℕ} (hk : k ≠ 0) (hkm : k ≤ m)
    (hrk : 4 * (r + 1) * m ≤ 2 ^ k) (M : Machine) (t : ℕ) (s₀ : ℕ∞)
    (hM : ∀ x g s : Str, x.length = m → g.length = k → s.length = k →
      Kt M t (x ++ xorStr x (lfsr g m s)) ≤ s₀)
    (f : (Fin m → ZMod 2) → Fin r → ℝ) (g : Matrix (Fin r) (Fin m → ZMod 2) ℝ)
    (hlow : ∀ x y, Kt M t (toStr x ++ toStr y) ≤ s₀ → ∑ i, f x i * g i y < 0) :
    2 ^ (2 * m) ≤ 8 * (r + 1) *
      {z : (Fin m → ZMod 2) × (Fin m → ZMod 2) | ∑ i, f z.1 i * g i z.2 ≤ 0}.ncard := by
  classical
  let bad : Finset ((Fin m → ZMod 2) × (Fin m → ZMod 2)) :=
    univ.filter fun z => ∑ i, f z.1 i * g i z.2 ≤ 0
  have hcard : {z : (Fin m → ZMod 2) × (Fin m → ZMod 2) | ∑ i, f z.1 i * g i z.2 ≤ 0}.ncard =
      bad.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [bad]
  rw [hcard]
  have h2m : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
  have hm : 1 ≤ m := by omega
  have hr : r ≤ 2 ^ m := by nlinarith
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hmain := sign_rank_Kt_general hk hr M t s₀ hM f g bad hlow
    (fun x y h => by simpa [bad] using h)
  have hε : ((m - 1 : ℕ) : ℝ) / 2 ^ k ≤ 1 / (4 * ((r : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hpow (by positivity)]
    have h1 : (m - 1) * (4 * (r + 1)) ≤ 1 * 2 ^ k := by
      have h2 : (m - 1) * (4 * (r + 1)) ≤ m * (4 * (r + 1)) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact_mod_cast h1
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h3 : 1 / (8 * ((r : ℝ) + 1)) ≤ (bad.card : ℝ) / (2 ^ m * 2 ^ m) := by
    have e1 : 1 / (2 * ((r : ℝ) + 1)) = 2 * (1 / (4 * ((r : ℝ) + 1))) := by field_simp; norm_num
    have e2 : 1 / (4 * ((r : ℝ) + 1)) = 2 * (1 / (8 * ((r : ℝ) + 1))) := by field_simp; norm_num
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
  have h4 : (2 : ℝ) ^ (2 * m) ≤ 8 * (r + 1) * bad.card := by
    rw [two_mul, pow_add]
    linarith
  exact_mod_cast h4

/-! ### Ranks and factorizations -/

/-- A real matrix of rank `r` is a sum of `r` products. -/
lemma exists_rank_factorization {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix X Y ℝ) :
    ∃ (f : X → Fin A.rank → ℝ) (g : Matrix (Fin A.rank) Y ℝ),
      ∀ x y, A x y = ∑ i, f x i * g i y := by
  classical
  set W : Submodule ℝ (X → ℝ) := Submodule.span ℝ (Set.range A.col) with hW
  have hrank : Module.finrank ℝ W = A.rank := (Matrix.rank_eq_finrank_span_cols A).symm
  let b := Module.finBasisOfFinrankEq ℝ W hrank
  have hmem : ∀ y, A.col y ∈ W := fun y => Submodule.subset_span ⟨y, rfl⟩
  refine ⟨fun x i => (b i : X → ℝ) x, Matrix.of fun i y => b.repr ⟨A.col y, hmem y⟩ i,
    fun x y => ?_⟩
  have h1 := b.sum_repr ⟨A.col y, hmem y⟩
  have h2 := congrFun (congrArg Subtype.val h1) x
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h2
  have h3 : A.col y x = A x y := rfl
  rw [h3] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.of_apply, mul_comm]

/-! ### Theorem E -/

/-- The additive constant of the program printing `x ++ (x ⊕ c)`. -/
noncomputable def cCayley : ℕ := P.cayleyCmd.enc.length + 3

/-- **Theorem E for the universal machine `U`.** Let `0 < k ≤ m` and let `A` be a real matrix indexed
by pairs of strings of length `m` that is negative at all `(x, y)` with
`K^t(xy) ≤ m + 2k + 2 log m + c` and positive at all `(x, y)` such that the complexity of `xy` with
respect to the (arbitrary) decompressor `D` is at least `2m - k`. Then `2^k ≤ 2 (rank A + 1)(m + 1)`.
Here `t` is any time bound with `t ≥ 60 (m+1)(m+k+1)`. -/
theorem sign_rank_lower_bound {k m t : ℕ} (hk : k ≠ 0) (hkm : k ≤ m)
    (ht : 60 * (m + 1) * (m + k + 1) ≤ t) (D : Decompressor)
    (A : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ)
    (hlow : ∀ x y, Kt U t (toStr x ++ toStr y) ≤
      ((m + 2 * k + 2 * Nat.log 2 m + cCayley : ℕ) : ℕ∞) → A x y < 0)
    (hhigh : ∀ x y, ((2 * m - k : ℕ) : ℕ∞) ≤ KD D (toStr x ++ toStr y) → 0 < A x y) :
    2 ^ k ≤ 2 * (A.rank + 1) * (m + 1) := by
  obtain ⟨f, g, hfg⟩ := exists_rank_factorization A
  refine sign_rank_Kt_abstract hk hkm U t
    ((m + 2 * k + 2 * Nat.log 2 m + cCayley : ℕ) : ℕ∞) ?_ D f g
    (fun x y h => ?_) (fun x y h => ?_)
  · intro x gs s hx hg hs
    have h := P.Kt_cayley_le x gs s (hg.trans hs.symm)
    rw [hx, hg] at h
    exact (Kt_mono_time ht _).trans h
  · rw [← hfg]; exact hlow x y h
  · rw [← hfg]; exact hhigh x y h

/-- Every efficient universal machine prints `x ++ (x ⊕ c)`, for shift-register sequences `c`, at cost
`m + 2k + 2 log m + O(1)` in polynomial time. -/
lemma cayley_cost (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m t : ℕ}, k ≤ m → T m ≤ t →
      ∀ x g s : Str, x.length = m → g.length = k → s.length = k →
        Kt V t (x ++ xorStr x (lfsr g m s)) ≤ ((m + 2 * k + 2 * Nat.log 2 m + c : ℕ) : ℕ∞) := by
  obtain ⟨κ, p, ⟨a, d, hp⟩, hsim⟩ := hV P.cayleyCmd
  refine ⟨3 + κ, fun m => (60 * (m + 1) * (m + m + 1) + (m + m) + (m + 2 * m + 2 * m + 3) + a) ^ d,
    ?_, ?_⟩
  · refine PolyBdd.pow ?_ d
    repeat first
      | with_reducible exact PolyBdd.id
      | with_reducible exact PolyBdd.const _
      | with_reducible refine PolyBdd.add ?_ ?_
      | with_reducible refine PolyBdd.mul ?_ ?_
  · intro k m t hkm ht x gs s hx hg hs
    obtain ⟨τ, ⟨m', hm', hex⟩, hout⟩ := P.cayleyCmd_runs x gs s (hg.trans hs.symm)
    have hlen := P.cayleyInput_length x gs s (hg.trans hs.symm)
    rw [hx, hg] at hlen hm'
    rw [hx] at hout
    have h1 : Kt P.cayleyCmd.machine (60 * (m + 1) * (m + k + 1)) (x ++ xorStr x (lfsr gs m s)) ≤
        ((m + 2 * k + 2 * Nat.log 2 m + 3 : ℕ) : ℕ∞) := by
      rw [Kt_le_iff]
      exact ⟨P.cayleyInput x gs s, ⟨τ, m', hex, hm', hout⟩, hlen⟩
    have h2 := hsim _ _ _ h1
    refine (Kt_mono_time ?_ _).trans (h2.trans (le_of_eq (by rw [Nat.add_assoc])))
    refine le_trans ((hp _).trans (Nat.pow_le_pow_left ?_ d)) ht
    have hl : (x ++ xorStr x (lfsr gs m s)).length = m + m := by
      simp [xorStr, hx]
    rw [hl]
    have hlog : Nat.log 2 m ≤ m := Nat.log_le_self 2 m
    have h3 : 60 * (m + 1) * (m + k + 1) ≤ 60 * (m + 1) * (m + m + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- Factorized version of Theorem E for every efficient universal machine. -/
theorem sign_rank_factorized (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m r t : ℕ}, k ≠ 0 → k ≤ m → T m ≤ t →
      ∀ (D : Decompressor) (f : (Fin m → ZMod 2) → Fin r → ℝ)
        (g : Matrix (Fin r) (Fin m → ZMod 2) ℝ),
        (∀ x y, Kt V t (toStr x ++ toStr y) ≤
          ((m + 2 * k + 2 * Nat.log 2 m + c : ℕ) : ℕ∞) → ∑ i, f x i * g i y < 0) →
        (∀ x y, ((2 * m - k : ℕ) : ℕ∞) ≤ KD D (toStr x ++ toStr y) → 0 < ∑ i, f x i * g i y) →
        2 ^ k ≤ 2 * (r + 1) * (m + 1) := by
  obtain ⟨c, T, hT, hcost⟩ := cayley_cost V hV
  refine ⟨c, T, hT, fun {k m r t} hk hkm ht D f g hlow hhigh => ?_⟩
  exact sign_rank_Kt_abstract hk hkm V t _ (hcost hkm ht) D f g hlow hhigh

/-- **Theorem E.** For every efficient universal machine `V` there are a constant `c` and a polynomial
`T` such that for all `0 < k ≤ m` and all time bounds `t ≥ T(m)`: let `A` be a real matrix indexed by pairs of strings of length `m`
that is negative at all `(x, y)` with `K_V^t(xy) ≤ m + 2k + 2 log m + c` and positive at all
`(x, y)` such that the complexity of `xy` with respect to the (arbitrary, even noncomputable)
decompressor `D` is at least `2m - k`. Then `2^k ≤ 2 (rank A + 1)(m + 1)`. -/
theorem sign_rank_lower_bound_efficient (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m t : ℕ}, k ≠ 0 → k ≤ m → T m ≤ t →
      ∀ (D : Decompressor) (A : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ),
        (∀ x y, Kt V t (toStr x ++ toStr y) ≤
          ((m + 2 * k + 2 * Nat.log 2 m + c : ℕ) : ℕ∞) → A x y < 0) →
        (∀ x y, ((2 * m - k : ℕ) : ℕ∞) ≤ KD D (toStr x ++ toStr y) → 0 < A x y) →
        2 ^ k ≤ 2 * (A.rank + 1) * (m + 1) := by
  obtain ⟨c, T, hT, h⟩ := sign_rank_factorized V hV
  refine ⟨c, T, hT, fun {k m t} hk hkm ht D A hlow hhigh => ?_⟩
  obtain ⟨f, g, hfg⟩ := exists_rank_factorization A
  exact h hk hkm ht D f g (fun x y hxy => by rw [← hfg]; exact hlow x y hxy)
    (fun x y hxy => by rw [← hfg]; exact hhigh x y hxy)

/-- **Theorem E for `MINKT` itself.** The sign-rank of the Boolean function `K_V^t(xy) ≤ s` is at
least `2^k / (2(m+1)) - 1`, for every `t ≥ T(m)` and every threshold `s` between
`m + 2k + 2 log m + c` and `2m - k - 1`. -/
theorem sign_rank_MINKT (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m s t : ℕ}, k ≠ 0 → k ≤ m → T m ≤ t →
      m + 2 * k + 2 * Nat.log 2 m + c ≤ s → s < 2 * m - k →
      ∀ (A : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ),
        (∀ x y, Kt V t (toStr x ++ toStr y) ≤ (s : ℕ∞) → A x y < 0) →
        (∀ x y, ¬ Kt V t (toStr x ++ toStr y) ≤ (s : ℕ∞) → 0 < A x y) →
        2 ^ k ≤ 2 * (A.rank + 1) * (m + 1) := by
  obtain ⟨c, T, hT, h⟩ := sign_rank_lower_bound_efficient V hV
  refine ⟨c, T, hT, fun {k m s t} hk hkm ht hs1 hs2 A hlow hhigh => ?_⟩
  refine h hk hkm ht V.unbounded A (fun x y hxy => ?_) (fun x y hxy => ?_)
  · exact hlow x y (hxy.trans (by exact_mod_cast hs1))
  · refine hhigh x y fun hcon => ?_
    have h1 := (hxy.trans (KD_unbounded_le_Kt V t _)).trans hcon
    have h2 : 2 * m - k ≤ s := by exact_mod_cast h1
    omega

/-- **Theorem E, a total function.** For every efficient universal machine `V` there is a polynomial
`T` and a constant `c` such that for all `m ≥ 8c + 512` and all `t ≥ T(m)`, every real matrix that sign-represents
the Boolean function `K_V^t(xy) ≤ 2m - ⌊m/4⌋ - 1` of two strings `x, y` of length `m` (so the threshold is
about `7n/8` for strings of length `n = 2m`) has rank at least `2^{⌊m/4⌋} / (2(m+1)) - 1`. -/
theorem sign_rank_MINKT_exponential (V : Machine) (hV : EfficientUniversal V) :
    ∃ (T : ℕ → ℕ) (c : ℕ), PolyBdd T ∧ ∀ m t, 8 * c + 512 ≤ m → T m ≤ t →
      ∀ (A : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ),
        (∀ x y, Kt V t (toStr x ++ toStr y) ≤ ((2 * m - m / 4 - 1 : ℕ) : ℕ∞) → A x y < 0) →
        (∀ x y, ¬ Kt V t (toStr x ++ toStr y) ≤ ((2 * m - m / 4 - 1 : ℕ) : ℕ∞) → 0 < A x y) →
        2 ^ (m / 4) ≤ 2 * (A.rank + 1) * (m + 1) := by
  obtain ⟨c, T, hT, h⟩ := sign_rank_MINKT V hV
  refine ⟨T, c, hT, fun m t hm ht A hlow hhigh => ?_⟩
  have hm0 : m ≠ 0 := by omega
  have h1 : 9 ≤ Nat.log 2 m :=
    (Nat.le_log_iff_pow_le (by norm_num) hm0).mpr (by norm_num; omega)
  have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
  have key : ∀ l, 9 ≤ l → 16 * l + 16 ≤ 2 ^ l + 200 := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ l hl ih =>
      have h9 : 2 ^ 9 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      rw [pow_succ]; omega
  have h3 := key _ h1
  exact h (k := m / 4) (s := 2 * m - m / 4 - 1) (by omega) (by omega) ht (by omega) (by omega) A
    hlow hhigh

/-- **Theorem E for plain Kolmogorov complexity.** The same bound for the (time-unbounded) function
`K_V(xy) ≤ s`. -/
theorem sign_rank_K (V : Machine) (hV : EfficientUniversal V) :
    ∃ c : ℕ, ∀ {k m s : ℕ}, k ≠ 0 → k ≤ m →
      m + 2 * k + 2 * Nat.log 2 m + c ≤ s → s < 2 * m - k →
      ∀ (A : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ),
        (∀ x y, KD V.unbounded (toStr x ++ toStr y) ≤ (s : ℕ∞) → A x y < 0) →
        (∀ x y, ¬ KD V.unbounded (toStr x ++ toStr y) ≤ (s : ℕ∞) → 0 < A x y) →
        2 ^ k ≤ 2 * (A.rank + 1) * (m + 1) := by
  obtain ⟨c, T, hT, h⟩ := sign_rank_lower_bound_efficient V hV
  refine ⟨c, fun {k m s} hk hkm hs1 hs2 A hlow hhigh => ?_⟩
  refine h hk hkm le_rfl V.unbounded A (fun x y hxy => ?_) (fun x y hxy => ?_)
  · exact hlow x y ((KD_unbounded_le_Kt V (T m) _).trans (hxy.trans (by exact_mod_cast hs1)))
  · refine hhigh x y fun hcon => ?_
    have h2 : 2 * m - k ≤ s := by exact_mod_cast hxy.trans hcon
    omega

/-- **Theorem E, errorless average case.** For every efficient universal machine `V` there are `c` and a
polynomial `T` such that for all `0 < k ≤ m` and `t ≥ T(m)`: a real matrix `A` with
`4 (rank A + 1) m ≤ 2^k` that is negative at all `(x, y)` with `K_V^t(xy) ≤ m + 2k + 2 log m + c` is
nonpositive on at least a `1 / (8 (rank A + 1))` fraction of **all** pairs. -/
theorem sign_rank_many_errors (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m t : ℕ}, k ≠ 0 → k ≤ m → T m ≤ t →
      ∀ (A : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ), 4 * (A.rank + 1) * m ≤ 2 ^ k →
        (∀ x y, Kt V t (toStr x ++ toStr y) ≤
          ((m + 2 * k + 2 * Nat.log 2 m + c : ℕ) : ℕ∞) → A x y < 0) →
        2 ^ (2 * m) ≤ 8 * (A.rank + 1) *
          {z : (Fin m → ZMod 2) × (Fin m → ZMod 2) | A z.1 z.2 ≤ 0}.ncard := by
  obtain ⟨c, T, hT, hcost⟩ := cayley_cost V hV
  refine ⟨c, T, hT, fun {k m t} hk hkm ht A hA hlow => ?_⟩
  obtain ⟨f, g, hfg⟩ := exists_rank_factorization A
  have h := sign_rank_many_errors_abstract hk hkm hA V t _ (hcost hkm ht) f g
    (fun x y hxy => by rw [← hfg]; exact hlow x y hxy)
  simpa only [← hfg] using h

/-! ### Levin's complexity -/

/-- Levin's complexity `Kt_M(x) = min_t (K_M^t(x) + ⌈log t⌉)`. -/
noncomputable def KtLevin (M : Machine) (x : Str) : ℕ∞ :=
  ⨅ t : ℕ, Kt M t x + (Nat.clog 2 t : ℕ∞)

lemma KtLevin_le (M : Machine) (t : ℕ) (x : Str) :
    KtLevin M x ≤ Kt M t x + (Nat.clog 2 t : ℕ∞) :=
  iInf_le (fun t : ℕ => Kt M t x + (Nat.clog 2 t : ℕ∞)) t

lemma KD_unbounded_le_KtLevin (M : Machine) (x : Str) : KD M.unbounded x ≤ KtLevin M x :=
  le_iInf fun t => (KD_unbounded_le_Kt M t x).trans le_self_add

/-- **Theorem E for Levin's complexity.** The same bound for the function `Kt_V(xy) ≤ s`
(note that `log T(m) = O(log m)`). -/
theorem sign_rank_Levin (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m s : ℕ}, k ≠ 0 → k ≤ m →
      m + 2 * k + 2 * Nat.log 2 m + c + Nat.clog 2 (T m) ≤ s → s < 2 * m - k →
      ∀ (A : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ),
        (∀ x y, KtLevin V (toStr x ++ toStr y) ≤ (s : ℕ∞) → A x y < 0) →
        (∀ x y, ¬ KtLevin V (toStr x ++ toStr y) ≤ (s : ℕ∞) → 0 < A x y) →
        2 ^ k ≤ 2 * (A.rank + 1) * (m + 1) := by
  obtain ⟨c, T, hT, h⟩ := sign_rank_lower_bound_efficient V hV
  refine ⟨c, T, hT, fun {k m s} hk hkm hs1 hs2 A hlow hhigh => ?_⟩
  refine h hk hkm le_rfl V.unbounded A (fun x y hxy => ?_) (fun x y hxy => ?_)
  · refine hlow x y ((KtLevin_le V (T m) _).trans ?_)
    calc Kt V (T m) (toStr x ++ toStr y) + (Nat.clog 2 (T m) : ℕ∞)
        ≤ ((m + 2 * k + 2 * Nat.log 2 m + c : ℕ) : ℕ∞) + (Nat.clog 2 (T m) : ℕ∞) := by gcongr
      _ = ((m + 2 * k + 2 * Nat.log 2 m + c + Nat.clog 2 (T m) : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (s : ℕ∞) := by exact_mod_cast hs1
  · refine hhigh x y fun hcon => ?_
    have h2 : 2 * m - k ≤ s := by
      exact_mod_cast (hxy.trans (KD_unbounded_le_KtLevin V _)).trans hcon
    omega

end KtHardness
