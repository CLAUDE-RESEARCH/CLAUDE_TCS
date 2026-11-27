import KtHardness.CodeCircuit
import KtHardness.Shannon
import KtHardness.Communication

/-!
# The sign-rank of MCSP

The abstract sign-rank bound also applies to circuit size: for truth tables of length `N = 2m`,
`m = 2^a`, `a ≥ 480`, and the threshold `s = m / (34 ⌊a/48⌋)` (about `0.7 N / log N`), the function
"the truth table `xy` has circuits of size at most `s`" has sign-rank at least
`2^k / (2(m+1)) - 1`, where `k = 2^{22 ⌊a/48⌋} = Ω(m^{11/24})`. Hence `THR ∘ MAJ` circuits for MCSP need
size `2^{Ω(N^{11/24})}` (see `ThrMaj`). This holds for circuits over every basis of binary operations that contains
conjunction, disjunction and negation (where all gates, including negations, are counted).
-/

namespace KtHardness

open Finset

namespace Circ

variable {𝒪 : Set (Bool → Bool → Bool)}

/-- The function of `a + 1` variables with the truth table `x y`. -/
def tt {a : ℕ} (x y : Fin (2 ^ a) → ZMod 2) : BF (a + 1) := fun z =>
  if z 0 = true then toB (y (idx a fun i => z i.succ)) else toB (x (idx a fun i => z i.succ))

lemma tt_injective {a : ℕ} {x y x' y' : Fin (2 ^ a) → ZMod 2} (h : tt x y = tt x' y') :
    x = x' ∧ y = y' := by
  constructor
  · funext j
    have h1 := congrFun h (Fin.cons false ((idx a).symm j))
    simp only [tt, Fin.cons_zero, Fin.cons_succ] at h1
    simpa using toB_injective (by simpa using h1)
  · funext j
    have h1 := congrFun h (Fin.cons true ((idx a).symm j))
    simp only [tt, Fin.cons_zero, Fin.cons_succ] at h1
    simpa using toB_injective (by simpa using h1)

/-- Blocks of rows. -/
lemma exists_blocks (a s : ℕ) (hs : 0 < s) :
    ∃ blk : (Fin a → Bool) → Fin (2 ^ a / s + 1),
      ∀ i, (univ.filter fun u => blk u = i).card ≤ s := by
  classical
  refine ⟨fun u => ⟨(idx a u : ℕ) / s, ?_⟩, fun i => ?_⟩
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (idx a u).isLt.le)
  · have h1 : (univ.filter fun u : Fin a → Bool =>
        (⟨(idx a u : ℕ) / s, Nat.lt_succ_of_le (Nat.div_le_div_right (idx a u).isLt.le)⟩ :
          Fin (2 ^ a / s + 1)) = i).card ≤ (Finset.range s).card := by
      refine Finset.card_le_card_of_injOn (fun u => (idx a u : ℕ) % s) ?_ ?_
      · intro u _
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hs))
      · intro u hu u' hu' h
        have e1 := congrArg Fin.val (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
        have e2 := congrArg Fin.val (Finset.mem_filter.mp (Finset.mem_coe.mp hu')).2
        simp only at e1 e2 h
        have e3 : (idx a u : ℕ) = (idx a u' : ℕ) := by
          rw [← Nat.div_add_mod (idx a u : ℕ) s, ← Nat.div_add_mod (idx a u' : ℕ) s, e1, e2, h]
        exact (idx a).injective (Fin.ext e3)
    simpa using h1

/-- The size of the circuits given by Lupanov's construction for `a + b` variables. -/
def lupSize (a b s : ℕ) : ℕ :=
  2 ^ (a + 2) + 2 ^ (b + 2) + ((2 ^ a / s + 1) * 2 ^ s * s + (2 ^ a / s + 1) * 2 ^ b) +
    2 * ((2 ^ a / s + 1) * 2 ^ s)

lemma adds_half (h𝒪 : Full 𝒪) {a b s : ℕ} (hs : 0 < s) (x : Fin (2 ^ (a + b)) → ZMod 2) :
    Adds 𝒪 (lupSize a b s) ∅
      {fun z : Fin (a + b + 1) → Bool => toB (x (idx (a + b) fun i => z i.succ))} := by
  obtain ⟨blk, hblk⟩ := exists_blocks a s hs
  have h := lupanov (n := a + b + 1) h𝒪 (fun i : Fin a => (Fin.castAdd b i).succ)
    (fun j : Fin b => (Fin.natAdd a j).succ)
    (fun u v => toB (x (idx (a + b) (Fin.append u v)))) blk hblk
  have e : (fun z : Fin (a + b + 1) → Bool => toB (x (idx (a + b)
      (Fin.append (fun i : Fin a => z (Fin.castAdd b i).succ)
        fun j : Fin b => z (Fin.natAdd a j).succ)))) =
      fun z => toB (x (idx (a + b) fun i => z i.succ)) := by
    funext z
    congr 3
    exact Fin.append_castAdd_natAdd (f := fun i => z i.succ)
  rw [e] at h
  exact h

/-- **Compressible truth tables.** The truth table `x (x + c)`, for a codeword `c`, has small
circuits. -/
theorem size_low (h𝒪 : Full 𝒪) {F : Type*} [Field F] [Algebra (ZMod 2) F] {k a b s : ℕ} (hs : 0 < s)
    (bas : Module.Basis (Fin k) (ZMod 2) F) (x : Fin (2 ^ (a + b)) → ZMod 2) (α : F)
    (L : F →ₗ[ZMod 2] ZMod 2) :
    SizeLE 𝒪 (tt x (x + codeword (2 ^ (a + b)) α L))
      (lupSize a b s + ((a + b) * (k * (5 * k + 6)) + 5 * k) + 6) := by
  set X : BF (a + b + 1) := fun z => toB (x (idx (a + b) fun i => z i.succ)) with hX
  set C : BF (a + b + 1) := fun z => toB (L (selProd (fun j : Fin (a + b) => j.succ)
    (fun j : Fin (a + b) => α ^ (2 ^ (j : ℕ))) z)) with hC
  set D : BF (a + b + 1) := fun z => z 0 && C z with hD
  have hCval : ∀ z : Fin (a + b + 1) → Bool,
      C z = toB (codeword (2 ^ (a + b)) α L (idx (a + b) fun i => z i.succ)) := by
    intro z
    simp only [hC, codeword, selProd]
    rw [pow_idx]
  have A1 : Adds 𝒪 (lupSize a b s) ∅ {X} := adds_half h𝒪 hs x
  have A2 : Adds 𝒪 ((a + b) * (k * (5 * k + 6)) + 5 * k) (∅ ∪ {X}) {C} :=
    (adds_code h𝒪 bas (fun j : Fin (a + b) => j.succ) (fun j => α ^ (2 ^ (j : ℕ))) L).mono le_rfl
      (Set.empty_subset _) le_rfl
  have A3 : Adds 𝒪 1 (∅ ∪ ({X} ∪ {C})) {D} :=
    Adds.andG h𝒪 (f := fun z => z 0) (Or.inr (mem_base_proj 0)) (Or.inl (Or.inr (Or.inr rfl)))
  have A4 : Adds 𝒪 5 (∅ ∪ ({X} ∪ {C} ∪ {D})) {tt x (x + codeword (2 ^ (a + b)) α L)} := by
    have h6 := Adds.xorG h𝒪 (S := ∅ ∪ ({X} ∪ {C} ∪ {D})) (f := X) (g := D)
      (Or.inl (Or.inr (Or.inl (Or.inl rfl)))) (Or.inl (Or.inr (Or.inr rfl)))
    suffices hfun : (fun z => xor (X z) (D z)) = tt x (x + codeword (2 ^ (a + b)) α L) by
      rwa [hfun] at h6
    funext z
    simp only [tt, hD, hCval, hX, Pi.add_apply]
    by_cases hz : z 0 = true
    · rw [if_pos hz, hz, Bool.true_and, toB_add]
    · have hz' : z 0 = false := by simpa using hz
      rw [if_neg hz, hz', Bool.false_and, Bool.xor_false]
  have A := ((A1.trans A2).trans A3).trans A4
  exact SizeLE.of_adds (A.mono (by omega) le_rfl le_rfl) (Or.inr rfl)

/-! ### Arithmetic -/

lemma two_pow_ge {l : ℕ} (hl : 10 ≤ l) : 1024 ≤ 2 ^ l := by
  calc 1024 = 2 ^ 10 := by norm_num
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl

lemma low_numeric {l ρ : ℕ} (hl : 10 ≤ l) (hρ : ρ < 48) :
    lupSize (3 * l) (45 * l + ρ) (36 * l) +
      ((48 * l + ρ) * (2 ^ (22 * l) * (5 * 2 ^ (22 * l) + 6)) + 5 * 2 ^ (22 * l)) + 6 ≤
        2 ^ (48 * l + ρ) / (34 * l) := by
  have hq := two_pow_ge hl
  have hlq : l ≤ 2 ^ l := Nat.lt_two_pow_self.le
  have e : ∀ c : ℕ, 2 ^ (c * l) = (2 ^ l) ^ c := fun c => by rw [mul_comm, pow_mul]
  rw [Nat.le_div_iff_mul_le (by omega)]
  unfold lupSize
  rw [pow_add 2 (3 * l) 2, pow_add 2 (45 * l + ρ) 2, pow_add 2 (45 * l) ρ, pow_add 2 (48 * l) ρ, e 3,
    e 45, e 36, e 22, e 48]
  set q := 2 ^ l with hqdef
  set R := 2 ^ ρ with hR
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  set d := q ^ 3 / (36 * l) with hd
  have hd1 : d * (36 * l) ≤ q ^ 3 := Nat.div_mul_le_self _ _
  have hd2 : d + 1 ≤ q ^ 3 := by
    have h1 : d * 360 ≤ q ^ 3 := (Nat.mul_le_mul_left d (by omega : 360 ≤ 36 * l)).trans hd1
    have h2 : 1024 ≤ q ^ 3 := hq.trans (Nat.le_self_pow (by norm_num) q)
    omega
  have hpow : ∀ c, c ≤ 45 → q ^ c ≤ q ^ 45 * R := fun c hc =>
    (Nat.pow_le_pow_right (by omega) hc).trans (Nat.le_mul_of_pos_right _ hR1)
  set Q := q ^ 45 * R with hQ
  have t1 : q ^ 3 * 2 ^ 2 ≤ 4 * Q := by have := hpow 3 (by omega); omega
  have t3 : (d + 1) * q ^ 36 * (36 * l) ≤ 36 * Q := by
    calc (d + 1) * q ^ 36 * (36 * l) ≤ q ^ 3 * q ^ 36 * (36 * q) := by gcongr
      _ = 36 * q ^ 40 := by ring
      _ ≤ 36 * Q := Nat.mul_le_mul_left _ (hpow 40 (by omega))
  have t5 : 2 * ((d + 1) * q ^ 36) ≤ 2 * Q := by
    have : (d + 1) * q ^ 36 ≤ Q := by
      calc (d + 1) * q ^ 36 ≤ q ^ 3 * q ^ 36 := by gcongr
        _ = q ^ 39 := by ring
        _ ≤ Q := hpow 39 (by omega)
    omega
  have t6 : (48 * l + ρ) * (q ^ 22 * (5 * q ^ 22 + 6)) ≤ 583 * Q := by
    have h1 : 1 ≤ q ^ 22 := Nat.one_le_pow _ _ (by omega)
    calc (48 * l + ρ) * (q ^ 22 * (5 * q ^ 22 + 6)) ≤ 53 * q * (q ^ 22 * (11 * q ^ 22)) := by
          gcongr
          · omega
          · omega
      _ = 583 * q ^ 45 := by ring
      _ ≤ 583 * Q := Nat.mul_le_mul_left _ (hpow 45 (by omega))
  have t7 : 5 * q ^ 22 ≤ 5 * Q := Nat.mul_le_mul_left _ (hpow 22 (by omega))
  have t8 : 6 ≤ 6 * Q := by
    have : q ^ 0 ≤ Q := hpow 0 (by omega)
    rw [pow_zero] at this
    omega
  have hsum : q ^ 3 * 2 ^ 2 + Q * 2 ^ 2 + ((d + 1) * q ^ 36 * (36 * l) + (d + 1) * Q) +
      2 * ((d + 1) * q ^ 36) + ((48 * l + ρ) * (q ^ 22 * (5 * q ^ 22 + 6)) + 5 * q ^ 22) + 6 ≤
      d * Q + 641 * Q := by
    have h1 : (d + 1) * Q = d * Q + Q := by ring
    omega
  have m1 : 36 * (d * Q * (34 * l)) ≤ 34 * (q ^ 48 * R) := by
    calc 36 * (d * Q * (34 * l)) = 34 * (d * (36 * l) * (q ^ 45 * R)) := by rw [hQ]; ring
      _ ≤ 34 * (q ^ 3 * (q ^ 45 * R)) := by gcongr
      _ = 34 * (q ^ 48 * R) := by ring
  have m2 : 36 * (641 * Q * (34 * l)) ≤ 2 * (q ^ 48 * R) := by
    calc 36 * (641 * Q * (34 * l)) ≤ 36 * (641 * (q ^ 45 * R) * (34 * q)) := by gcongr
      _ = 784584 * (q ^ 46 * R) := by ring
      _ ≤ (2 * q ^ 2) * (q ^ 46 * R) := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
      _ = 2 * (q ^ 48 * R) := by ring
  have m3 := Nat.mul_le_mul_right (34 * l) hsum
  have m4 : (d * Q + 641 * Q) * (34 * l) = d * Q * (34 * l) + 641 * Q * (34 * l) := by ring
  omega

lemma count_numeric {l ρ : ℕ} (hl : 10 ≤ l) (hρ : ρ < 48) (B : Finset (BF (48 * l + ρ + 1)))
    (hB : ∀ f ∈ B, SizeLE 𝒪 f (2 ^ (48 * l + ρ) / (34 * l))) :
    B.card * 2 ^ 2 ^ (22 * l) ≤ 2 ^ (2 * 2 ^ (48 * l + ρ)) := by
  have hq := two_pow_ge hl
  have hlq : l ≤ 2 ^ l := Nat.lt_two_pow_self.le
  have e : ∀ c : ℕ, 2 ^ (c * l) = (2 ^ l) ^ c := fun c => by rw [mul_comm, pow_mul]
  set T := 2 ^ (48 * l + ρ) with hT
  set S := T / (34 * l) with hSdef
  set H := 2 ^ (48 * l + ρ - 2) with hH
  have hTH : T = 4 * H := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [hT, hH, h4, ← pow_add]
    congr 1
    omega
  have hS : S * (34 * l) ≤ T := Nat.div_mul_le_self _ _
  have hS0 : S + 1 ≤ T := by
    have h1 : S * 340 ≤ T := (Nat.mul_le_mul_left S (by omega : 340 ≤ 34 * l)).trans hS
    have h2 : 1024 ≤ T := hq.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hX1 : (192 * S) ^ S ≤ 2 ^ (7 * H) := by
    have h1 : 192 * S ≤ T := by
      calc 192 * S = S * 192 := by ring
        _ ≤ S * (34 * l) := Nat.mul_le_mul_left S (by omega)
        _ ≤ T := hS
    calc (192 * S) ^ S ≤ T ^ S := Nat.pow_le_pow_left h1 S
      _ = 2 ^ ((48 * l + ρ) * S) := by rw [hT, ← pow_mul]
      _ ≤ 2 ^ (7 * H) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h2 : 34 * (l * S) ≤ 4 * H := by
            calc 34 * (l * S) = S * (34 * l) := by ring
              _ ≤ T := hS
              _ = 4 * H := hTH
          have h3 : (48 * l + ρ) * S ≤ 53 * (l * S) := by
            calc (48 * l + ρ) * S ≤ (53 * l) * S := Nat.mul_le_mul_right _ (by omega)
              _ = 53 * (l * S) := by ring
          omega
  have hHq : 1024 * (2 ^ l) ^ 2 ≤ H := by
    calc 1024 * (2 ^ l) ^ 2 ≤ 2 ^ l * (2 ^ l) ^ 2 := Nat.mul_le_mul_right _ hq
      _ = 2 ^ (3 * l) := by rw [e 3]; ring
      _ ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX2 : (16 * (2 * (48 * l + ρ + 1 + 2)) ^ 2) ^ (48 * l + ρ + 1 + 2) ≤ 2 ^ (7 * H) := by
    have h1 : 16 * (2 * (48 * l + ρ + 1 + 2)) ^ 2 ≤ 2 ^ (4 * l) := by
      calc 16 * (2 * (48 * l + ρ + 1 + 2)) ^ 2 ≤ 16 * (2 * (53 * 2 ^ l)) ^ 2 := by
            gcongr
            omega
        _ = 179776 * (2 ^ l) ^ 2 := by ring
        _ ≤ (1024 * 1024) * (2 ^ l) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ (2 ^ l * 2 ^ l) * (2 ^ l) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hq hq)
        _ = 2 ^ (4 * l) := by rw [e 4]; ring
    calc (16 * (2 * (48 * l + ρ + 1 + 2)) ^ 2) ^ (48 * l + ρ + 1 + 2)
        ≤ (2 ^ (4 * l)) ^ (48 * l + ρ + 1 + 2) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (4 * l * (48 * l + ρ + 1 + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ (7 * H) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          calc 4 * l * (48 * l + ρ + 1 + 2) ≤ 4 * 2 ^ l * (53 * 2 ^ l) := by
                gcongr
                omega
            _ = 212 * (2 ^ l) ^ 2 := by ring
            _ ≤ 7 * H := by omega
  have hcard := card_sizeLE_le (n := 48 * l + ρ + 1) hX1 hX2 B hB
  have hfin : (48 * l + ρ + 1 + 2) + (S + 1) * (2 ^ (7 * H) * S) ≤ 2 ^ (7 * H + 106 * l) := by
    have h1 : 48 * l + ρ + 1 + 2 ≤ 2 ^ (7 * H) := by
      calc 48 * l + ρ + 1 + 2 ≤ 1024 * (2 ^ l) ^ 2 := by nlinarith
        _ ≤ H := hHq
        _ ≤ 2 ^ H := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ (7 * H) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (S + 1) * (2 ^ (7 * H) * S) ≤ T * T * 2 ^ (7 * H) := by
      calc (S + 1) * (2 ^ (7 * H) * S) ≤ T * (2 ^ (7 * H) * T) := by
            gcongr
            omega
        _ = T * T * 2 ^ (7 * H) := by ring
    have h3 : 1 + T * T ≤ 2 ^ (106 * l) := by
      have h4 : T * T = 2 ^ (96 * l + 2 * ρ) := by rw [hT, ← pow_add]; congr 1; ring
      have h5 : 1 ≤ 2 ^ (96 * l + 2 * ρ) := Nat.one_le_two_pow
      calc 1 + T * T ≤ 2 ^ (96 * l + 2 * ρ) * 2 := by omega
        _ = 2 ^ (96 * l + 2 * ρ + 1) := by rw [pow_succ]
        _ ≤ 2 ^ (106 * l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (48 * l + ρ + 1 + 2) + (S + 1) * (2 ^ (7 * H) * S)
        ≤ 2 ^ (7 * H) + T * T * 2 ^ (7 * H) := Nat.add_le_add h1 h2
      _ = 2 ^ (7 * H) * (1 + T * T) := by ring
      _ ≤ 2 ^ (7 * H) * 2 ^ (106 * l) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (7 * H + 106 * l) := by rw [← pow_add]
  refine le_trans (Nat.mul_le_mul_right _ (hcard.trans hfin)) ?_
  calc 2 ^ (7 * H + 106 * l) * 2 ^ 2 ^ (22 * l)
      = 2 ^ (7 * H + 106 * l + 2 ^ (22 * l)) := by rw [← pow_add]
    _ ≤ 2 ^ (2 * T) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 : 106 * l ≤ 2 ^ (22 * l) := by
          calc 106 * l ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul (by omega) hlq
            _ = 2 ^ (l + l) := by rw [← pow_add]
            _ ≤ 2 ^ (22 * l) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 * 2 ^ (22 * l) ≤ H := by
          calc 2 * 2 ^ (22 * l) = 2 ^ (22 * l + 1) := by rw [pow_succ]; ring
            _ ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega

lemma size_low' (h𝒪 : Full 𝒪) {F : Type*} [Field F] [Algebra (ZMod 2) F] {k a b c s : ℕ} (hc : a + b = c)
    (hs : 0 < s) (bas : Module.Basis (Fin k) (ZMod 2) F) (x : Fin (2 ^ c) → ZMod 2) (α : F)
    (L : F →ₗ[ZMod 2] ZMod 2) :
    SizeLE 𝒪 (tt x (x + codeword (2 ^ c) α L))
      (lupSize a b s + (c * (k * (5 * k + 6)) + 5 * k) + 6) := by
  subst hc
  exact size_low h𝒪 hs bas x α L

end Circ

open Circ

/-- **The sign-rank of MCSP**, factorized form. -/
theorem MCSP_sign_rank_factorized {𝒪 : Set (Bool → Bool → Bool)} (h𝒪 : Full 𝒪) {l ρ r : ℕ} (hl : 10 ≤ l) (hρ : ρ < 48)
    (f : (Fin (2 ^ (48 * l + ρ)) → ZMod 2) → Fin r → ℝ)
    (g : Matrix (Fin r) (Fin (2 ^ (48 * l + ρ)) → ZMod 2) ℝ)
    (hlow : ∀ x y, SizeLE 𝒪 (tt x y) (2 ^ (48 * l + ρ) / (34 * l)) → ∑ i, f x i * g i y < 0)
    (hhigh : ∀ x y, ¬ SizeLE 𝒪 (tt x y) (2 ^ (48 * l + ρ) / (34 * l)) → 0 < ∑ i, f x i * g i y) :
    2 ^ 2 ^ (22 * l) ≤ 2 * (r + 1) * (2 ^ (48 * l + ρ) + 1) := by
  classical
  have hk : (2 ^ (22 * l)) ≠ 0 := by positivity
  have hkm : (2 ^ (22 * l)) ≤ (2 ^ (48 * l + ρ)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hr : r ≤ 2 ^ (2 ^ (48 * l + ρ))
  · let F := GaloisField 2 (2 ^ (22 * l))
    haveI : Fintype F := Fintype.ofFinite F
    haveI : Finite (F →ₗ[ZMod 2] ZMod 2) := DFunLike.finite _
    haveI : Fintype (F →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
    have hfin : Module.finrank (ZMod 2) F = (2 ^ (22 * l)) := GaloisField.finrank 2 hk
    have hcardF : Fintype.card F = 2 ^ (2 ^ (22 * l)) := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (2 ^ (22 * l)) hk
    have hcardD : Fintype.card (F →ₗ[ZMod 2] ZMod 2) = 2 ^ (2 ^ (22 * l)) := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) F)
      rw [Subspace.dual_finrank_eq, hfin, ZMod.card] at h1
      exact h1
    let bas : Module.Basis (Fin (2 ^ (22 * l))) (ZMod 2) F := Module.finBasisOfFinrankEq (ZMod 2) F hfin
    let s : F × (F →ₗ[ZMod 2] ZMod 2) → (Fin (2 ^ (48 * l + ρ)) → ZMod 2) := fun ω => codeword (2 ^ (48 * l + ρ)) ω.1 ω.2
    have hbias : ∀ S : Fin (2 ^ (48 * l + ρ)) → ZMod 2, S ≠ 0 →
        |∑ ω, chi S (s ω)| ≤
          (((2 ^ (48 * l + ρ)) - 1 : ℕ) : ℝ) / 2 ^ (2 ^ (22 * l)) * Fintype.card (F × (F →ₗ[ZMod 2] ZMod 2)) := by
      intro S hS
      refine (bias_codeword hS).trans (le_of_eq ?_)
      rw [Fintype.card_prod, hcardF, hcardD]
      push_cast
      field_simp
    let bad : Finset ((Fin (2 ^ (48 * l + ρ)) → ZMod 2) × (Fin (2 ^ (48 * l + ρ)) → ZMod 2)) :=
      univ.filter fun z => SizeLE 𝒪 (tt z.1 z.2) ((2 ^ (48 * l + ρ)) / (34 * l))
    have hbad : bad.card * 2 ^ (2 ^ (22 * l)) ≤ 2 ^ (2 * (2 ^ (48 * l + ρ))) := by
      have h0 := count_numeric hl hρ (bad.image fun z => tt z.1 z.2) (by
        intro f hf
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
        exact (Finset.mem_filter.mp hz).2)
      rwa [Finset.card_image_of_injective] at h0
      intro z z' h
      obtain ⟨h1, h2⟩ := tt_injective h
      exact Prod.ext h1 h2
    have hpow : (0 : ℝ) < 2 ^ (2 ^ (22 * l)) := by positivity
    have hbadη : (bad.card : ℝ) / (2 ^ (2 ^ (48 * l + ρ)) * 2 ^ (2 ^ (48 * l + ρ))) ≤ 1 / 2 ^ (2 ^ (22 * l)) := by
      rw [div_le_div_iff₀ (by positivity) hpow, one_mul, ← pow_add, ← two_mul]
      exact_mod_cast hbad
    have hmain : 1 / (2 * ((r : ℝ) + 1)) ≤
        (((2 ^ (48 * l + ρ)) - 1 : ℕ) : ℝ) / 2 ^ (2 ^ (22 * l)) + 2 * (bad.card / (2 ^ (2 ^ (48 * l + ρ)) * 2 ^ (2 ^ (48 * l + ρ)))) := by
      refine sign_rank_abstract s (by positivity) hbias hr f g bad (by field_simp; exact le_rfl) ?_ ?_
      · intro x ω
        refine hlow x _ ?_
        exact (size_low' h𝒪 (a := 3 * l) (b := 45 * l + ρ) (s := 36 * l) (by ring) (by omega) bas x ω.1
          ω.2).mono (low_numeric hl hρ)
      · intro x y h
        exact hhigh x y (by simpa [bad] using h)
    have h1 : 1 / (2 * ((r : ℝ) + 1)) ≤ (((2 ^ (48 * l + ρ)) : ℝ) + 1) / 2 ^ (2 ^ (22 * l)) := by
      have hm1 : 1 ≤ (2 ^ (48 * l + ρ)) := Nat.one_le_two_pow
      calc 1 / (2 * ((r : ℝ) + 1)) ≤ (((2 ^ (48 * l + ρ)) - 1 : ℕ) : ℝ) / 2 ^ (2 ^ (22 * l)) + 2 * (1 / 2 ^ (2 ^ (22 * l))) := by linarith
        _ = (((2 ^ (48 * l + ρ)) : ℝ) + 1) / 2 ^ (2 ^ (22 * l)) := by
          rw [Nat.cast_sub hm1, ← mul_div_assoc, ← add_div]
          congr 1
          push_cast
          ring
    rw [div_le_div_iff₀ (by positivity) hpow] at h1
    have h2 : (2 : ℝ) ^ (2 ^ (22 * l)) ≤ 2 * (r + 1) * ((2 ^ (48 * l + ρ)) + 1) := by linarith
    exact_mod_cast h2
  · push Not at hr
    have h1 : 2 ^ (2 ^ (22 * l)) ≤ 2 ^ (2 ^ (48 * l + ρ)) := Nat.pow_le_pow_right (by norm_num) hkm
    calc 2 ^ 2 ^ (22 * l) ≤ r := h1.trans hr.le
      _ ≤ 2 * (r + 1) := by omega
      _ ≤ 2 * (r + 1) * (2 ^ (48 * l + ρ) + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- **The sign-rank of MCSP.** Let `𝒪` be a basis of binary operations that contains conjunction,
disjunction and negation. Let `a ≥ 480`, `m = 2^a` and `s = m / (34 ⌊a/48⌋)`. Every real matrix that
sign-represents the function "the truth table `xy` of length `2m` has circuits over `𝒪` with at most `s`
gates" has rank at least `2^{2^{22 ⌊a/48⌋}} / (2(m+1)) - 1`; here `2^{22 ⌊a/48⌋} ≥ (m / 2^48)^{11/24}`. -/
theorem MCSP_sign_rank {𝒪 : Set (Bool → Bool → Bool)} (h𝒪 : Full 𝒪) {a : ℕ} (ha : 480 ≤ a)
    (A : Matrix (Fin (2 ^ a) → ZMod 2) (Fin (2 ^ a) → ZMod 2) ℝ)
    (hlow : ∀ x y, SizeLE 𝒪 (tt x y) (2 ^ a / (34 * (a / 48))) → A x y < 0)
    (hhigh : ∀ x y, ¬ SizeLE 𝒪 (tt x y) (2 ^ a / (34 * (a / 48))) → 0 < A x y) :
    2 ^ 2 ^ (22 * (a / 48)) ≤ 2 * (A.rank + 1) * (2 ^ a + 1) := by
  obtain ⟨l, ρ, hρ, rfl⟩ : ∃ l ρ, ρ < 48 ∧ a = 48 * l + ρ :=
    ⟨a / 48, a % 48, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 48).symm⟩
  have hdiv : (48 * l + ρ) / 48 = l := by omega
  rw [hdiv] at hlow hhigh ⊢
  obtain ⟨f, g, hfg⟩ := exists_rank_factorization A
  exact MCSP_sign_rank_factorized h𝒪 (by omega) hρ f g (fun x y h => by rw [← hfg]; exact hlow x y h)
    (fun x y h => by rw [← hfg]; exact hhigh x y h)

/-- **MCSP and threshold circuits.** A real threshold of `N` integer threshold gates with small weights
(for majority gates, `W ≤ m`) that computes this slice of MCSP has
`N ≥ 2^k / poly(m W)`, `k = 2^{22 ⌊a/48⌋} = Ω(m^{11/24})`. -/
theorem MCSP_threshold_circuits {𝒪 : Set (Bool → Bool → Bool)} (h𝒪 : Full 𝒪) {a : ℕ}
    (ha : 480 ≤ a) (N W : ℕ)
    (w v : Fin N → Fin (2 ^ a) → ℤ) (θ : Fin N → ℤ) (u : Fin N → ℝ) (u₀ : ℝ)
    (hW : ∀ i, ∑ j, |w i j| ≤ (W : ℤ))
    (hlow : ∀ x y, SizeLE 𝒪 (tt x y) (2 ^ a / (34 * (a / 48))) →
      u₀ + ∑ i, u i * gate (w i) (v i) (θ i) x y < 0)
    (hhigh : ∀ x y, ¬ SizeLE 𝒪 (tt x y) (2 ^ a / (34 * (a / 48))) →
      0 < u₀ + ∑ i, u i * gate (w i) (v i) (θ i) x y) :
    2 ^ 2 ^ (22 * (a / 48)) ≤ 2 * (N * (2 * W + 1) + 2) * (2 ^ a + 1) := by
  obtain ⟨l, ρ, hρ, rfl⟩ : ∃ l ρ, ρ < 48 ∧ a = 48 * l + ρ :=
    ⟨a / 48, a % 48, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 48).symm⟩
  have hdiv : (48 * l + ρ) / 48 = l := by omega
  rw [hdiv] at hlow hhigh ⊢
  have h1 := (FactorRank.const (X := Fin (2 ^ (48 * l + ρ)) → ZMod 2)
    (Y := Fin (2 ^ (48 * l + ρ)) → ZMod 2) u₀).add
    (FactorRank.sum univ (2 * W + 1) (fun i x y => u i * gate (w i) (v i) (θ i) x y)
      fun i => (gate_factorRank (w i) (v i) (θ i) (hW i)).mul_left fun _ => u i)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨f, g, hfg⟩ := h1
  have h2 := MCSP_sign_rank_factorized h𝒪 (by omega) hρ f g
    (fun x y h => by rw [← hfg]; exact hlow x y h) (fun x y h => by rw [← hfg]; exact hhigh x y h)
  calc 2 ^ 2 ^ (22 * l) ≤ 2 * (1 + N * (2 * W + 1) + 1) * (2 ^ (48 * l + ρ) + 1) := h2
    _ = 2 * (N * (2 * W + 1) + 2) * (2 ^ (48 * l + ρ) + 1) := by ring

end KtHardness
