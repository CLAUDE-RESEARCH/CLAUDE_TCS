import KtHardness.MCSP

/-!
# Depth-two circuits: thresholds of majorities

End-to-end statements for `THR ∘ MAJ` circuits: a real threshold of `M` majority gates, each of at most
`S` literals and constants (with repetitions), that decides `K_V^t(xy) ≤ s`, or a slice of MCSP, satisfies
`2^k ≤ 2 (M (2S+1) + 2)(m+1)`. Also: the unbounded-error communication complexity of MCSP.
-/

namespace KtHardness

open Finset

/-- Literals and constants of two strings of length `m`. -/
inductive Lit (m : ℕ)
  | x (j : Fin m) (b : Bool)
  | y (j : Fin m) (b : Bool)
  | c (b : Bool)

/-- 0/1 value of a literal; `b = true`: positive, `b = false`: negated. -/
def Lit.val {m : ℕ} (x y : Fin m → ZMod 2) : Lit m → ℤ
  | .x j true => ((x j).val : ℤ)
  | .x j false => 1 - ((x j).val : ℤ)
  | .y j true => ((y j).val : ℤ)
  | .y j false => 1 - ((y j).val : ℤ)
  | .c b => if b then 1 else 0

/-- Majority of a list of literals (repetitions allowed). -/
def maj {m : ℕ} (l : List (Lit m)) (x y : Fin m → ZMod 2) : ℝ :=
  if (l.length : ℤ) ≤ 2 * (l.map (Lit.val x y)).sum then 1 else 0

lemma maj_weights {m : ℕ} (l : List (Lit m)) :
    ∃ (w v : Fin m → ℤ) (c : ℤ), ∑ j, |w j| ≤ (l.length : ℤ) ∧
      ∀ x y, (l.map (Lit.val x y)).sum =
        ∑ j, w j * ((x j).val : ℤ) + ∑ j, v j * ((y j).val : ℤ) + c := by
  classical
  induction l with
  | nil => exact ⟨0, 0, 0, by simp, fun x y => by simp⟩
  | cons t l ih =>
    obtain ⟨w, v, c, hw, hs⟩ := ih
    have key : ∀ (σ : ℤ) (j : Fin m), |σ| = 1 → ∑ i, |(w + (Pi.single j σ : Fin m → ℤ)) i| ≤ ((t :: l).length : ℤ) := by
      intro σ j hσ
      calc ∑ i, |(w + (Pi.single j σ : Fin m → ℤ)) i| ≤ ∑ i, (|w i| + |(Pi.single j σ : Fin m → ℤ) i|) :=
            Finset.sum_le_sum fun i _ => abs_add_le _ _
        _ = ∑ i, |w i| + ∑ i, |(Pi.single j σ : Fin m → ℤ) i| := Finset.sum_add_distrib
        _ = ∑ i, |w i| + 1 := by
            congr 1
            rw [Finset.sum_eq_single j]
            · simp [hσ]
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · simp
        _ ≤ _ := by push_cast [List.length_cons]; omega
    have hlen : ∑ j, |w j| ≤ ((t :: l).length : ℤ) := by push_cast [List.length_cons]; omega
    have hsx : ∀ (u : Fin m → ℤ) (σ : ℤ) (j : Fin m) (x : Fin m → ZMod 2),
        ∑ i, (u + (Pi.single j σ : Fin m → ℤ)) i * ((x i).val : ℤ) =
          ∑ i, u i * ((x i).val : ℤ) + σ * ((x j).val : ℤ) := by
      intro u σ j x
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    rcases t with ⟨j, _ | _⟩ | ⟨j, _ | _⟩ | b
    · exact ⟨w + Pi.single j (-1), v, c + 1, key (-1) j (by simp), fun x y => by
        rw [hsx]; simp [Lit.val, hs]; ring⟩
    · exact ⟨w + Pi.single j 1, v, c, key 1 j (by simp), fun x y => by
        rw [hsx]; simp [Lit.val, hs]; ring⟩
    · exact ⟨w, v + Pi.single j (-1), c + 1, hlen, fun x y => by
        rw [hsx]; simp [Lit.val, hs]; ring⟩
    · exact ⟨w, v + Pi.single j 1, c, hlen, fun x y => by
        rw [hsx]; simp [Lit.val, hs]; ring⟩
    · exact ⟨w, v, c + (if b then 1 else 0), hlen, fun x y => by
        simp [Lit.val, hs]; ring⟩

lemma maj_eq_gate {m : ℕ} (l : List (Lit m)) :
    ∃ (w v : Fin m → ℤ) (θ : ℤ), ∑ j, |w j| ≤ (l.length : ℤ) ∧
      ∀ x y, maj l x y = gate w v θ x y := by
  obtain ⟨w, v, c, hw, hs⟩ := maj_weights l
  refine ⟨w, v, -((2 * c - l.length) / 2), hw, fun x y => ?_⟩
  unfold maj gate
  rw [hs]
  congr 1
  apply propext
  constructor <;> intro h <;> omega

/-- The predicate computed by a real threshold of majority gates. -/
def ThrMaj {m M : ℕ} (lits : Fin M → List (Lit m)) (u : Fin M → ℝ) (t : ℝ)
    (x y : Fin m → ZMod 2) : Prop := t ≤ ∑ i, u i * maj (lits i) x y

/-- A threshold of majorities is sign-represented by a matrix of small rank. -/
lemma thrMaj_factor {m M S : ℕ} (lits : Fin M → List (Lit m)) (hS : ∀ i, (lits i).length ≤ S)
    (u : Fin M → ℝ) (t : ℝ) :
    ∃ (f : (Fin m → ZMod 2) → Fin (1 + M * (2 * S + 1)) → ℝ)
      (g : Matrix (Fin (1 + M * (2 * S + 1))) (Fin m → ZMod 2) ℝ),
      ∀ x y, (ThrMaj lits u t x y → ∑ i, f x i * g i y < 0) ∧
        (¬ ThrMaj lits u t x y → 0 < ∑ i, f x i * g i y) := by
  classical
  choose w v θ hw hg using fun i => maj_eq_gate (lits i)
  set F : (Fin m → ZMod 2) × (Fin m → ZMod 2) → ℝ :=
    fun z => ∑ i, u i * maj (lits i) z.1 z.2 with hF
  -- a strict gap below the threshold
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z, F z < t → F z < t - δ := by
    by_cases hne : (univ.filter fun z => F z < t).Nonempty
    · obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image _ F hne
      have h0 := (Finset.mem_filter.mp hz₀).2
      refine ⟨(t - F z₀) / 2, by linarith, fun z hz => ?_⟩
      have := hmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      linarith
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      exact absurd ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩ hne
  have h1 := (FactorRank.const (X := Fin m → ZMod 2) (Y := Fin m → ZMod 2) (t - δ)).add
    (FactorRank.sum univ (2 * S + 1) (fun i x y => -u i * gate (w i) (v i) (θ i) x y)
      fun i => (gate_factorRank (w i) (v i) (θ i)
        ((hw i).trans (by exact_mod_cast hS i))).mul_left fun _ => -u i)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨f, g, hfg⟩ := h1
  have hgate : ∀ x y, ∑ i, -u i * gate (w i) (v i) (θ i) x y = -F (x, y) := by
    intro x y
    simp only [hF, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hg]; ring
  refine ⟨f, g, fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩
  · rw [← hfg]
    show t - δ + ∑ i, -u i * gate (w i) (v i) (θ i) x y < 0
    rw [hgate]
    have e : t ≤ F (x, y) := hxy
    linarith
  · rw [← hfg]
    show 0 < t - δ + ∑ i, -u i * gate (w i) (v i) (θ i) x y
    rw [hgate]
    have h2 := hgap (x, y) (not_le.mp hxy)
    linarith

/-- **`THR ∘ MAJ` circuits for `K^t`.** For every efficient universal machine `V`: a real threshold of `M`
majorities of at most `S` literals that decides `K_V^t(xy) ≤ s`, for a threshold `s` between
`m + 2k + 2 log m + c` and `2m - k - 1`, satisfies `2^k ≤ 2 (M (2S+1) + 2)(m+1)`. -/
theorem MINKT_thrMaj (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m s t : ℕ}, k ≠ 0 → k ≤ m → T m ≤ t →
      m + 2 * k + 2 * Nat.log 2 m + c ≤ s → s < 2 * m - k →
      ∀ (M S : ℕ) (lits : Fin M → List (Lit m)), (∀ i, (lits i).length ≤ S) →
      ∀ (u : Fin M → ℝ) (τ : ℝ),
        (∀ x y, Kt V t (toStr x ++ toStr y) ≤ (s : ℕ∞) ↔ ThrMaj lits u τ x y) →
        2 ^ k ≤ 2 * (M * (2 * S + 1) + 2) * (m + 1) := by
  obtain ⟨c, T, hT, h⟩ := sign_rank_factorized V hV
  refine ⟨c, T, hT, fun {k m s t} hk hkm ht hs1 hs2 M S lits hS u τ hdec => ?_⟩
  obtain ⟨f, g, hfg⟩ := thrMaj_factor lits hS u τ
  have h2 := h hk hkm ht V.unbounded f g (fun x y hxy => ?_) (fun x y hxy => ?_)
  · calc 2 ^ k ≤ 2 * (1 + M * (2 * S + 1) + 1) * (m + 1) := h2
      _ = 2 * (M * (2 * S + 1) + 2) * (m + 1) := by ring
  · exact (hfg x y).1 ((hdec x y).mp (hxy.trans (by exact_mod_cast hs1)))
  · refine (hfg x y).2 fun hcon => ?_
    have h1 := (hxy.trans (KD_unbounded_le_Kt V t _)).trans ((hdec x y).mpr hcon)
    have h3 : 2 * m - k ≤ s := by exact_mod_cast h1
    omega

open Circ

variable {𝒪 : Set (Bool → Bool → Bool)}

/-- **`THR ∘ MAJ` circuits for MCSP.** A real threshold of `M` majorities of at most `S` literals (and
constants, so that a size bound may be hard-wired) that decides the slice
`s = 2^a / (34 ⌊a/48⌋)` of MCSP satisfies `2^k ≤ 2 (M (2S+1) + 2)(2^a + 1)`, `k = 2^{22 ⌊a/48⌋}`. -/
theorem MCSP_thrMaj (h𝒪 : Full 𝒪) {a : ℕ} (ha : 480 ≤ a) (M S : ℕ) (lits : Fin M → List (Lit (2 ^ a)))
    (hS : ∀ i, (lits i).length ≤ S) (u : Fin M → ℝ) (τ : ℝ)
    (hdec : ∀ x y, SizeLE 𝒪 (tt x y) (2 ^ a / (34 * (a / 48))) ↔ ThrMaj lits u τ x y) :
    2 ^ 2 ^ (22 * (a / 48)) ≤ 2 * (M * (2 * S + 1) + 2) * (2 ^ a + 1) := by
  obtain ⟨f, g, hfg⟩ := thrMaj_factor lits hS u τ
  obtain ⟨l, ρ, hρ, rfl⟩ : ∃ l ρ, ρ < 48 ∧ a = 48 * l + ρ :=
    ⟨a / 48, a % 48, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 48).symm⟩
  have hdiv : (48 * l + ρ) / 48 = l := by omega
  rw [hdiv] at hdec ⊢
  have h2 := MCSP_sign_rank_factorized h𝒪 (by omega) hρ f g
    (fun x y h => (hfg x y).1 ((hdec x y).mp h))
    (fun x y h => (hfg x y).2 fun hcon => h ((hdec x y).mpr hcon))
  calc 2 ^ 2 ^ (22 * l) ≤ 2 * (1 + M * (2 * S + 1) + 1) * (2 ^ (48 * l + ρ) + 1) := h2
    _ = 2 * (M * (2 * S + 1) + 2) * (2 ^ (48 * l + ρ) + 1) := by ring

/-- Explicit form: at most `2^z` majorities of fan-in at most `2^z` need `2 z + a + 6 ≥ 2^{22 ⌊a/48⌋}`. So
`THR ∘ MAJ` circuits for MCSP on inputs of length `N = 2^{a+1}` have size `2^{Ω(N^{11/24})}`. -/
theorem MCSP_thrMaj_size (h𝒪 : Full 𝒪) {a z : ℕ} (ha : 480 ≤ a) (M S : ℕ) (hM : M ≤ 2 ^ z)
    (hSz : S ≤ 2 ^ z) (lits : Fin M → List (Lit (2 ^ a))) (hS : ∀ i, (lits i).length ≤ S)
    (u : Fin M → ℝ) (τ : ℝ)
    (hdec : ∀ x y, SizeLE 𝒪 (tt x y) (2 ^ a / (34 * (a / 48))) ↔ ThrMaj lits u τ x y) :
    2 ^ (22 * (a / 48)) ≤ 2 * z + a + 6 := by
  have h1 := MCSP_thrMaj h𝒪 ha M S lits hS u τ hdec
  have hz : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  have hm : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : M * (2 * S + 1) + 2 ≤ 8 * (2 ^ z * 2 ^ z) := by
    have : M * (2 * S + 1) ≤ 2 ^ z * (3 * 2 ^ z) := Nat.mul_le_mul hM (by omega)
    nlinarith
  have h3 : 2 ^ 2 ^ (22 * (a / 48)) ≤ 2 ^ (2 * z + a + 6) := by
    calc 2 ^ 2 ^ (22 * (a / 48)) ≤ 2 * (M * (2 * S + 1) + 2) * (2 ^ a + 1) := h1
      _ ≤ 2 * (8 * (2 ^ z * 2 ^ z)) * (2 * 2 ^ a) := by gcongr; omega
      _ ≤ 2 ^ (2 * z + a + 6) := by
        have e : 2 ^ (2 * z + a + 6) = 64 * (2 ^ z * 2 ^ z * 2 ^ a) := by
          rw [pow_add, pow_add, two_mul, pow_add]; ring
        rw [e]; nlinarith [Nat.zero_le (2 ^ z * 2 ^ z * 2 ^ a)]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3

/-- **Unbounded-error communication complexity of MCSP** (the two halves of the truth table are given to
the two parties). -/
theorem MCSP_unbounded_error (h𝒪 : Full 𝒪) {a : ℕ} (ha : 480 ≤ a)
    (π : Protocol (Fin (2 ^ a) → ZMod 2) (Fin (2 ^ a) → ZMod 2))
    (hlow : ∀ x y, SizeLE 𝒪 (tt x y) (2 ^ a / (34 * (a / 48))) → 1 / 2 < π.acc x y)
    (hhigh : ∀ x y, ¬ SizeLE 𝒪 (tt x y) (2 ^ a / (34 * (a / 48))) → π.acc x y < 1 / 2) :
    2 ^ (22 * (a / 48)) ≤ π.cost + a + 4 := by
  obtain ⟨l, ρ, hρ, rfl⟩ : ∃ l ρ, ρ < 48 ∧ a = 48 * l + ρ :=
    ⟨a / 48, a % 48, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 48).symm⟩
  have hdiv : (48 * l + ρ) / 48 = l := by omega
  rw [hdiv] at hlow hhigh ⊢
  have h1 : FactorRank (1 + 2 ^ π.cost) (fun (x : Fin (2 ^ (48 * l + ρ)) → ZMod 2)
      (y : Fin (2 ^ (48 * l + ρ)) → ZMod 2) => (1 / 2 : ℝ) + -1 * π.acc x y) :=
    (FactorRank.const (1 / 2)).add (π.acc_factorRank.mul_left fun _ => -1)
  obtain ⟨f, g, hfg⟩ := h1
  have h2 := MCSP_sign_rank_factorized h𝒪 (by omega) hρ f g
    (fun x y hxy => by rw [← hfg]; have := hlow x y hxy; linarith)
    (fun x y hxy => by rw [← hfg]; have := hhigh x y hxy; linarith)
  have h4 : 1 ≤ 2 ^ π.cost := Nat.one_le_two_pow
  have h5 : 1 ≤ 2 ^ (48 * l + ρ) := Nat.one_le_two_pow
  have h6 : 2 ^ 2 ^ (22 * l) ≤ 2 ^ (π.cost + (48 * l + ρ) + 4) := by
    calc 2 ^ 2 ^ (22 * l) ≤ 2 * (1 + 2 ^ π.cost + 1) * (2 ^ (48 * l + ρ) + 1) := h2
      _ ≤ (8 * 2 ^ π.cost) * (2 * 2 ^ (48 * l + ρ)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 ^ (π.cost + (48 * l + ρ) + 4) := by
        rw [pow_add 2 (π.cost + (48 * l + ρ)) 4, pow_add 2 π.cost]; ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h6

end KtHardness
