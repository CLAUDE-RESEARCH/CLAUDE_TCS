import KtHardness.UnboundedError

/-!
# Corollaries of Theorem E: communication protocols and threshold circuits

* Unbounded-error communication: randomized protocols (with private coins) that accept with probability
  larger than `1/2` if `K^t(xy)` is small and smaller than `1/2` if `xy` is random need
  `k - log m - O(1)` bits of communication.
* Threshold circuits: real thresholds of `N` majority gates (more generally, of integer threshold gates
  with small weights) need `N ≥ 2^k / poly(m)`.
-/

namespace KtHardness

open Finset

section Factor

variable {X Y : Type*}

/-- `F` is a sum of `n` products of a function of `x` and a function of `y`. -/
def FactorRank (n : ℕ) (F : X → Y → ℝ) : Prop :=
  ∃ (f : X → Fin n → ℝ) (g : Matrix (Fin n) Y ℝ), ∀ x y, F x y = ∑ i, f x i * g i y

/-- The same with an arbitrary index type. -/
lemma FactorRank.of_index {ι : Type*} [Fintype ι] {F : X → Y → ℝ} (f : X → ι → ℝ) (g : ι → Y → ℝ)
    (h : ∀ x y, F x y = ∑ i, f x i * g i y) : FactorRank (Fintype.card ι) F := by
  let e := Fintype.equivFin ι
  refine ⟨fun x j => f x (e.symm j), Matrix.of fun j y => g (e.symm j) y, fun x y => ?_⟩
  rw [h]
  simp only [Matrix.of_apply]
  exact (Equiv.sum_comp e.symm fun i => f x i * g i y).symm

lemma FactorRank.add {n n' : ℕ} {F F' : X → Y → ℝ} (h : FactorRank n F) (h' : FactorRank n' F') :
    FactorRank (n + n') fun x y => F x y + F' x y := by
  obtain ⟨f, g, hF⟩ := h
  obtain ⟨f', g', hF'⟩ := h'
  have h1 := FactorRank.of_index (ι := Fin n ⊕ Fin n') (F := fun x y => F x y + F' x y)
    (fun x => Sum.elim (f x) (f' x)) (fun i y => Sum.elim (fun i => g i y) (fun i => g' i y) i)
    (fun x y => by simp [Fintype.sum_sum_type, hF, hF'])
  simpa using h1

lemma FactorRank.mono {n n' : ℕ} (hn : n ≤ n') {F : X → Y → ℝ} (h : FactorRank n F) :
    FactorRank n' F := by
  have h0 : FactorRank (n' - n) (fun (_ : X) (_ : Y) => (0 : ℝ)) :=
    ⟨fun _ _ => 0, 0, fun x y => by simp⟩
  have h1 := h.add h0
  rw [Nat.add_sub_cancel' hn] at h1
  simpa using h1

lemma FactorRank.mul_left {n : ℕ} {F : X → Y → ℝ} (h : FactorRank n F) (u : X → ℝ) :
    FactorRank n fun x y => u x * F x y := by
  obtain ⟨f, g, hF⟩ := h
  refine ⟨fun x i => u x * f x i, g, fun x y => ?_⟩
  show u x * F x y = _
  rw [hF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma FactorRank.mul_right {n : ℕ} {F : X → Y → ℝ} (h : FactorRank n F) (v : Y → ℝ) :
    FactorRank n fun x y => v y * F x y := by
  obtain ⟨f, g, hF⟩ := h
  refine ⟨f, Matrix.of fun i y => v y * g i y, fun x y => ?_⟩
  show v y * F x y = _
  rw [hF, Finset.mul_sum]
  simp only [Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma FactorRank.const (a : ℝ) : FactorRank 1 fun (_ : X) (_ : Y) => a :=
  ⟨fun _ _ => a, Matrix.of fun _ _ => 1, fun x y => by simp⟩

lemma FactorRank.sum {ι : Type*} (S : Finset ι) (n : ℕ) (F : ι → X → Y → ℝ)
    (h : ∀ i, FactorRank n (F i)) : FactorRank (S.card * n) fun x y => ∑ i ∈ S, F i x y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, Matrix.of fun _ _ => 0, fun x y => by simp⟩
  | insert i S hi ih =>
    have h1 := (h i).add ih
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    simpa [Finset.sum_insert hi] using h1

end Factor

/-! ### Communication protocols -/

/-- Two-party randomized communication protocols with private coins: at every node one of the parties
sends a bit, which is `1` (right child) with a probability that depends on the input of this party. -/
inductive Protocol (X Y : Type) where
  | leaf (accept : Bool)
  | alice (p : X → unitInterval) (l r : Protocol X Y)
  | bob (p : Y → unitInterval) (l r : Protocol X Y)

namespace Protocol

variable {X Y : Type}

/-- The number of communicated bits (in the worst case). -/
def cost : Protocol X Y → ℕ
  | .leaf _ => 0
  | .alice _ l r => max l.cost r.cost + 1
  | .bob _ l r => max l.cost r.cost + 1

/-- The acceptance probability. -/
noncomputable def acc : Protocol X Y → X → Y → ℝ
  | .leaf b, _, _ => if b then 1 else 0
  | .alice p l r, x, y => (1 - (p x : ℝ)) * l.acc x y + (p x : ℝ) * r.acc x y
  | .bob p l r, x, y => (1 - (p y : ℝ)) * l.acc x y + (p y : ℝ) * r.acc x y

lemma acc_factorRank (π : Protocol X Y) : FactorRank (2 ^ π.cost) π.acc := by
  induction π with
  | leaf b => exact FactorRank.const _
  | alice p l r ihl ihr =>
    have hl : 2 ^ l.cost ≤ 2 ^ max l.cost r.cost := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : 2 ^ r.cost ≤ 2 ^ max l.cost r.cost := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := ((ihl.mono hl).mul_left fun x => 1 - (p x : ℝ)).add
      ((ihr.mono hr).mul_left fun x => (p x : ℝ))
    rw [← two_mul, ← pow_succ'] at h1
    exact h1
  | bob p l r ihl ihr =>
    have hl : 2 ^ l.cost ≤ 2 ^ max l.cost r.cost := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : 2 ^ r.cost ≤ 2 ^ max l.cost r.cost := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := ((ihl.mono hl).mul_right fun y => 1 - (p y : ℝ)).add
      ((ihr.mono hr).mul_right fun y => (p y : ℝ))
    rw [← two_mul, ← pow_succ'] at h1
    exact h1

end Protocol

/-- **Corollary of Theorem E: unbounded-error communication.** For every efficient universal machine
`V` there are `c` and a polynomial `T` such that for all `0 < k ≤ m` and `t ≥ T(m)` every private-coin
protocol that accepts `(x, y)` with probability larger than `1/2` if `K_V^t(xy) ≤ m + 2k + 2 log m + c`, and
with probability smaller than `1/2` if the complexity of `xy` with respect to the (arbitrary)
decompressor `D` is at least `2m - k`, communicates at least `k - log m - 4` bits. -/
theorem unbounded_error_communication_lower_bound (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m t : ℕ}, k ≠ 0 → k ≤ m → T m ≤ t →
      ∀ (D : Decompressor) (π : Protocol (Fin m → ZMod 2) (Fin m → ZMod 2)),
        (∀ x y, Kt V t (toStr x ++ toStr y) ≤
          ((m + 2 * k + 2 * Nat.log 2 m + c : ℕ) : ℕ∞) → 1 / 2 < π.acc x y) →
        (∀ x y, ((2 * m - k : ℕ) : ℕ∞) ≤ KD D (toStr x ++ toStr y) → π.acc x y < 1 / 2) →
        k ≤ π.cost + Nat.log 2 m + 4 := by
  obtain ⟨c, T, hT, h⟩ := sign_rank_factorized V hV
  refine ⟨c, T, hT, fun {k m t} hk hkm ht D π hlow hhigh => ?_⟩
  have h1 : FactorRank (1 + 2 ^ π.cost)
      fun (x : Fin m → ZMod 2) (y : Fin m → ZMod 2) => (1 / 2 : ℝ) + -1 * π.acc x y :=
    (FactorRank.const (1 / 2)).add (π.acc_factorRank.mul_left fun _ => -1)
  obtain ⟨f, g, hfg⟩ := h1
  have h2 := h hk hkm ht D f g
    (fun x y hxy => by rw [← hfg]; have := hlow x y hxy; linarith)
    (fun x y hxy => by rw [← hfg]; have := hhigh x y hxy; linarith)
  have h3 : m + 1 ≤ 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have h4 : 1 ≤ 2 ^ π.cost := Nat.one_le_two_pow
  have h5 : 2 ^ k ≤ 2 ^ (π.cost + Nat.log 2 m + 4) := by
    calc 2 ^ k ≤ 2 * (1 + 2 ^ π.cost + 1) * (m + 1) := h2
      _ ≤ (8 * 2 ^ π.cost) * 2 ^ (Nat.log 2 m + 1) := Nat.mul_le_mul (by omega) h3
      _ = 2 ^ (π.cost + Nat.log 2 m + 4) := by
        rw [show π.cost + Nat.log 2 m + 4 = 3 + π.cost + (Nat.log 2 m + 1) by ring,
          pow_add 2 (3 + π.cost), pow_add 2 3]
        rfl
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h5

/-- **Errorless average case for protocols.** A protocol of cost `d` that accepts all `(x, y)` with
`K_V^t(xy) ≤ m + 2k + 2 log m + c` with probability larger than `1/2` accepts at least a
`1 / (8 (2^d + 2))` fraction of **all** pairs with probability at least `1/2`, unless `2^d` is larger
than about `2^k / (4m)`. -/
theorem unbounded_error_many_errors (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m t : ℕ}, k ≠ 0 → k ≤ m → T m ≤ t →
      ∀ π : Protocol (Fin m → ZMod 2) (Fin m → ZMod 2), 4 * (2 ^ π.cost + 2) * m ≤ 2 ^ k →
        (∀ x y, Kt V t (toStr x ++ toStr y) ≤
          ((m + 2 * k + 2 * Nat.log 2 m + c : ℕ) : ℕ∞) → 1 / 2 < π.acc x y) →
        2 ^ (2 * m) ≤ 8 * (2 ^ π.cost + 2) *
          {z : (Fin m → ZMod 2) × (Fin m → ZMod 2) | 1 / 2 ≤ π.acc z.1 z.2}.ncard := by
  obtain ⟨c, T, hT, hcost⟩ := cayley_cost V hV
  refine ⟨c, T, hT, fun {k m t} hk hkm ht π hπ hlow => ?_⟩
  have h1 : FactorRank (1 + 2 ^ π.cost)
      fun (x : Fin m → ZMod 2) (y : Fin m → ZMod 2) => (1 / 2 : ℝ) + -1 * π.acc x y :=
    (FactorRank.const (1 / 2)).add (π.acc_factorRank.mul_left fun _ => -1)
  obtain ⟨f, g, hfg⟩ := h1
  have e : 1 + 2 ^ π.cost + 1 = 2 ^ π.cost + 2 := by ring
  have h := sign_rank_many_errors_abstract hk hkm (by rw [e]; exact hπ) V t _ (hcost hkm ht) f g
    (fun x y hxy => by rw [← hfg]; have := hlow x y hxy; linarith)
  rw [e] at h
  have hset : {z : (Fin m → ZMod 2) × (Fin m → ZMod 2) | ∑ i, f z.1 i * g i z.2 ≤ 0} =
      {z | 1 / 2 ≤ π.acc z.1 z.2} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [← hfg]
    constructor <;> intro h <;> linarith
  rwa [hset] at h

/-! ### Threshold circuits -/

/-- An integer threshold gate on `(x, y)`, with weights `a` on the bits of `x` and `b` on the bits of
`y`. -/
def gate {m : ℕ} (a b : Fin m → ℤ) (θ : ℤ) (x y : Fin m → ZMod 2) : ℝ :=
  if θ ≤ ∑ j, a j * ((x j).val : ℤ) + ∑ j, b j * ((y j).val : ℤ) then 1 else 0

lemma abs_weight_le {m : ℕ} (a : Fin m → ℤ) {W : ℕ} (hW : ∑ j, |a j| ≤ (W : ℤ))
    (x : Fin m → ZMod 2) : |∑ j, a j * ((x j).val : ℤ)| ≤ (W : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans hW)
  rw [abs_mul]
  have h1 : |((x j).val : ℤ)| ≤ 1 := by
    have h2 := ZMod.val_lt (x j)
    rw [abs_of_nonneg (by positivity)]
    omega
  calc |a j| * |((x j).val : ℤ)| ≤ |a j| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |a j| := mul_one _

lemma gate_factorRank {m : ℕ} (a b : Fin m → ℤ) (θ : ℤ) {W : ℕ} (hW : ∑ j, |a j| ≤ (W : ℤ)) :
    FactorRank (2 * W + 1) (gate a b θ) := by
  classical
  have h := FactorRank.of_index (ι := Finset.Icc (-(W : ℤ)) (W : ℤ)) (F := gate a b θ)
    (fun x i => if ∑ j, a j * ((x j).val : ℤ) = (i : ℤ) then (1 : ℝ) else 0)
    (fun i y => if θ ≤ (i : ℤ) + ∑ j, b j * ((y j).val : ℤ) then (1 : ℝ) else 0) ?_
  · have hcard : Fintype.card (Finset.Icc (-(W : ℤ)) (W : ℤ)) = 2 * W + 1 := by
      rw [Fintype.card_coe, Int.card_Icc]
      omega
    rwa [hcard] at h
  · intro x y
    have hx := abs_le.mp (abs_weight_le a hW x)
    have hmem : ∑ j, a j * ((x j).val : ℤ) ∈ Finset.Icc (-(W : ℤ)) (W : ℤ) :=
      Finset.mem_Icc.mpr hx
    rw [Finset.sum_eq_single (⟨_, hmem⟩ : Finset.Icc (-(W : ℤ)) (W : ℤ))]
    · simp [gate]
    · intro i _ hi
      have hne : ¬ ∑ j, a j * ((x j).val : ℤ) = (i : ℤ) := fun h => hi (Subtype.ext h.symm)
      rw [if_neg hne, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **Corollary of Theorem E: threshold circuits.** Let `F = u₀ + ∑_{i<N} u_i · G_i` be a real
combination of `N` integer threshold gates whose weights on the first half of the input have absolute
sum at most `W` (for majority gates, `W ≤ m`). If, for some `t ≥ T(m)`, `F` is negative on all `xy` with
`K_V^t(xy) ≤ m + 2k + 2 log m + c` and positive on all `xy` whose complexity with respect to `D`
is at least `2m - k`, then `2^k ≤ 2 (N (2W+1) + 2)(m+1)`. -/
theorem threshold_circuit_lower_bound (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k m t : ℕ}, k ≠ 0 → k ≤ m → T m ≤ t →
      ∀ (D : Decompressor) (N W : ℕ) (a b : Fin N → Fin m → ℤ) (θ : Fin N → ℤ)
        (u : Fin N → ℝ) (u₀ : ℝ), (∀ i, ∑ j, |a i j| ≤ (W : ℤ)) →
        (∀ x y, Kt V t (toStr x ++ toStr y) ≤
          ((m + 2 * k + 2 * Nat.log 2 m + c : ℕ) : ℕ∞) →
            u₀ + ∑ i, u i * gate (a i) (b i) (θ i) x y < 0) →
        (∀ x y, ((2 * m - k : ℕ) : ℕ∞) ≤ KD D (toStr x ++ toStr y) →
            0 < u₀ + ∑ i, u i * gate (a i) (b i) (θ i) x y) →
        2 ^ k ≤ 2 * (N * (2 * W + 1) + 2) * (m + 1) := by
  obtain ⟨c, T, hT, h⟩ := sign_rank_factorized V hV
  refine ⟨c, T, hT, fun {k m t} hk hkm ht D N W a b θ u u₀ hW hlow hhigh => ?_⟩
  have h1 := (FactorRank.const (X := Fin m → ZMod 2) (Y := Fin m → ZMod 2) u₀).add
    (FactorRank.sum univ (2 * W + 1) (fun i x y => u i * gate (a i) (b i) (θ i) x y)
      fun i => (gate_factorRank (a i) (b i) (θ i) (hW i)).mul_left fun _ => u i)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨f, g, hfg⟩ := h1
  have h2 := h hk hkm ht D f g
    (fun x y hxy => by rw [← hfg]; exact hlow x y hxy)
    (fun x y hxy => by rw [← hfg]; exact hhigh x y hxy)
  calc 2 ^ k ≤ 2 * (1 + N * (2 * W + 1) + 1) * (m + 1) := h2
    _ = 2 * (N * (2 * W + 1) + 2) * (m + 1) := by ring

end KtHardness
