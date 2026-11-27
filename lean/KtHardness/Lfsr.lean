import KtHardness.Algebra

/-!
# Linear feedback shift registers

`lfsr g n s` is the first `n` output bits of the shift register with taps `g` and initial
state `s`. Every codeword `(L(α^i))_{i<n}` is of this form with taps and state of length `k`.
-/

namespace KtHardness

/-- `1 ↦ true`, `0 ↦ false`. -/
def toB (a : ZMod 2) : Bool := decide (a = 1)

lemma toB_add (a b : ZMod 2) : toB (a + b) = xor (toB a) (toB b) := by
  revert a b; decide

lemma toB_mul (a b : ZMod 2) : toB (a * b) = (toB a && toB b) := by
  revert a b; decide

@[simp] lemma toB_zero : toB 0 = false := by decide

lemma toB_injective : Function.Injective toB := by
  intro a b; revert a b; decide

/-- The string of a vector. -/
def toStr {n : ℕ} (x : Fin n → ZMod 2) : Str := List.ofFn fun i => toB (x i)

@[simp] lemma toStr_length {n : ℕ} (x : Fin n → ZMod 2) : (toStr x).length = n := by
  simp [toStr]

lemma toStr_injective {n : ℕ} : Function.Injective (toStr (n := n)) := by
  intro x y h
  have h1 : (fun i => toB (x i)) = fun i => toB (y i) := List.ofFn_injective h
  funext i
  exact toB_injective (congrFun h1 i)

/-- Inner product of two bit lists. -/
def dot (g s : List Bool) : Bool := (List.zipWith and g s).foldr xor false

@[simp] lemma dot_nil_left (s : List Bool) : dot [] s = false := by simp [dot]
@[simp] lemma dot_nil_right (g : List Bool) : dot g [] = false := by simp [dot]
@[simp] lemma dot_cons (a b : Bool) (g s : List Bool) :
    dot (a :: g) (b :: s) = xor (a && b) (dot g s) := by simp [dot]

/-- The first `n` output bits of the shift register with taps `g` in state `s`. -/
def lfsr (g : List Bool) : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, s =>
    match s ++ [dot g s] with
    | [] => []
    | b :: s' => b :: lfsr g n s'

@[simp] lemma lfsr_length (g : List Bool) (n : ℕ) (s : List Bool) : (lfsr g n s).length = n := by
  induction n generalizing s with
  | zero => simp [lfsr]
  | succ n ih =>
    cases s with
    | nil => simp [lfsr, ih]
    | cons b s => simp [lfsr, ih]

/-- The window `a i, a (i+1), …, a (i+k-1)` of a sequence. -/
def window (a : ℕ → Bool) (i k : ℕ) : List Bool := (List.range k).map fun j => a (i + j)

@[simp] lemma window_length (a : ℕ → Bool) (i k : ℕ) : (window a i k).length = k := by
  simp [window]

lemma window_succ_last (a : ℕ → Bool) (i k : ℕ) :
    window a i (k + 1) = window a i k ++ [a (i + k)] := by
  simp [window, List.range_succ]

lemma window_succ_first (a : ℕ → Bool) (i k : ℕ) :
    window a i (k + 1) = a i :: window a (i + 1) k := by
  simp only [window, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  congr 1
  omega

/-- A sequence satisfying the recurrence is produced by the shift register. -/
lemma lfsr_window (a : ℕ → Bool) (g : List Bool) (k : ℕ)
    (hrec : ∀ i, a (i + k) = dot g (window a i k)) (n i : ℕ) :
    lfsr g n (window a i k) = window a i n := by
  induction n generalizing i with
  | zero => simp [lfsr, window]
  | succ n ih =>
    have h1 : window a i k ++ [dot g (window a i k)] = a i :: window a (i + 1) k := by
      rw [← hrec i, ← window_succ_last, window_succ_first]
    rw [lfsr, h1]
    simp only [ih (i + 1)]
    rw [window_succ_first]

lemma toB_sum_mul_eq_dot {k : ℕ} (g x : Fin k → ZMod 2) :
    toB (∑ j, g j * x j) = dot (toStr g) (toStr x) := by
  induction k with
  | zero => simp [toStr]
  | succ k ih =>
    rw [Fin.sum_univ_succ, toB_add, toB_mul, ih (fun j => g j.succ) (fun j => x j.succ)]
    simp [toStr, List.ofFn_succ]

lemma toStr_eq_window {n : ℕ} (a : ℕ → ZMod 2) (i : ℕ) :
    toStr (fun j : Fin n => a (i + j)) = window (fun m => toB (a m)) i n := by
  unfold toStr window
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp

section Field

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]

/-- Every element of an extension of degree `k` satisfies a monic recurrence of order `k`. -/
lemma exists_recurrence {k : ℕ} (hk : Module.finrank (ZMod 2) F = k) (α : F) :
    ∃ g : Fin k → ZMod 2, α ^ k = ∑ j : Fin k, g j • α ^ (j : ℕ) := by
  classical
  have hint : IsIntegral (ZMod 2) α := IsIntegral.of_finite (ZMod 2) α
  set m := minpoly (ZMod 2) α with hm
  have hmonic : m.Monic := minpoly.monic hint
  have hdeg : m.natDegree ≤ k := hk ▸ minpoly.natDegree_le α
  set P : Polynomial (ZMod 2) := m * Polynomial.X ^ (k - m.natDegree) with hP
  have hPm : P.Monic := hmonic.mul (Polynomial.monic_X_pow _)
  have hPd : P.natDegree = k := by
    rw [hP, Polynomial.Monic.natDegree_mul hmonic (Polynomial.monic_X_pow _),
      Polynomial.natDegree_X_pow]
    omega
  have hroot : Polynomial.aeval α P = 0 := by
    rw [hP, map_mul, hm, minpoly.aeval, zero_mul]
  refine ⟨fun j => - P.coeff j, ?_⟩
  rw [hPm.as_sum, hPd] at hroot
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at hroot
  have h2 : α ^ k = - ∑ i ∈ Finset.range k, algebraMap (ZMod 2) F (P.coeff i) * α ^ i :=
    eq_neg_of_add_eq_zero_left hroot
  rw [h2, ← Fin.sum_univ_eq_sum_range
    (fun i => algebraMap (ZMod 2) F (P.coeff i) * α ^ i) k, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_smul, Algebra.smul_def]

/-- Every codeword is the output of a shift register with `k` taps and a `k`-bit state. -/
lemma codeword_eq_lfsr {k : ℕ} (hk : Module.finrank (ZMod 2) F = k) (α : F) :
    ∃ g : List Bool, g.length = k ∧ ∀ (n : ℕ) (L : F →ₗ[ZMod 2] ZMod 2),
      ∃ s : List Bool, s.length = k ∧ toStr (codeword n α L) = lfsr g n s := by
  obtain ⟨g, hg⟩ := exists_recurrence hk α
  refine ⟨toStr g, by simp, fun n L => ?_⟩
  set a : ℕ → ZMod 2 := fun i => L (α ^ i) with ha
  refine ⟨window (fun m => toB (a m)) 0 k, by simp, ?_⟩
  rw [lfsr_window]
  · rw [← toStr_eq_window]
    unfold codeword
    congr 1
    funext i
    simp [ha]
  · intro i
    rw [← toStr_eq_window, ← toB_sum_mul_eq_dot]
    congr 1
    have : α ^ (i + k) = ∑ j : Fin k, g j • α ^ (i + (j : ℕ)) := by
      rw [pow_add, hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, pow_add]
    rw [ha]
    simp only
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul, smul_eq_mul]

end Field

end KtHardness
