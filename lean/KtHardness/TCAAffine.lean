import KtHardness.TCADeriv

/-!
# XOR splittings whose `F₃` part is a function of few affine forms

If `q ⊕ h = AND_S` with `deg_{F₂} q ≤ D` and `h(T) = φ(L_1(T), …, L_k(T))` for affine forms `L_i(T) = c_i + Σ_{j ∈ T} a_i(j)`
over `F₃` and any `φ : F₃^k → Bool`, then `|S| ≤ D + 2k` (`TCAAffine.affine_bound`).

Proof: such an `h` has `F₃`-degree at most `2k` (`ind_degLE`, by Fermat), and the derivative step of `TCADeriv` maps it to a
function of `k` affine forms again (drop the coefficient of `x_j` and replace `φ` by `x ↦ φ(x) ⊕ φ(x + a(j))`), while lowering the
`F₂`-degree of `q`. After `D` steps `q` is constant and `|S|` is at most the degree `2k`.
-/

open Finset LowWeight

namespace TCAAffine

variable {m : ℕ}

/-- The affine form `T ↦ c + Σ_{j ∈ T} a j` over `F₃`. -/
def aff (c : ZMod 3) (a : Fin m → ZMod 3) (T : Finset (Fin m)) : ZMod 3 := c + ∑ j ∈ T, a j

/-- The coefficients with the variable `x_j` dropped. -/
def dropj {k : ℕ} (a : Fin k → Fin m → ZMod 3) (j : Fin m) : Fin k → Fin m → ZMod 3 :=
  fun i l => if l = j then 0 else a i l

section Closure

variable {K : Type*} [CommRing K]

theorem degLE_fsum {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin m) → K)
    (hf : ∀ i ∈ s, DegLE D (f i)) : DegLE D (fun T => ∑ i ∈ s, f i T) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    have e : (fun T : Finset (Fin m) => ∑ i ∈ (∅ : Finset ι), f i T) = fun _ => (0 : K) := by
      funext T
      simp
    rw [e]
    exact degLE_mono (Nat.zero_le D) (degLE_const 0)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have e : (fun T => ∑ i ∈ insert a s, f i T) = f a + (fun T => ∑ i ∈ s, f i T) := by
      funext T
      simp [Finset.sum_insert ha]
    rw [e]
    exact degLE_add h1 h2

theorem degLE_fprod {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin m) → K)
    (hf : ∀ i ∈ s, DegLE D (f i)) : DegLE (s.card * D) (fun T => ∏ i ∈ s, f i T) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    have e : (fun T : Finset (Fin m) => ∏ i ∈ (∅ : Finset ι), f i T) = fun _ => (1 : K) := by
      funext T
      simp
    rw [e, Finset.card_empty, zero_mul]
    exact degLE_const 1
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have e : (fun T => ∏ i ∈ insert a s, f i T) = f a * (fun T => ∏ i ∈ s, f i T) := by
      funext T
      simp [Finset.prod_insert ha]
    rw [e, Finset.card_insert_of_notMem ha, show (s.card + 1) * D = D + s.card * D by ring]
    exact degLE_mul h1 h2

end Closure

theorem aff_degLE (c : ZMod 3) (a : Fin m → ZMod 3) : DegLE 1 (aff c a) := by
  have e : aff c a = (fun _ => c) + (fun T => ∑ j : Fin m, a j * (if j ∈ T then (1 : ZMod 3) else 0)) := by
    funext T
    simp [aff, mul_ite, Finset.sum_ite_mem]
  rw [e]
  refine degLE_add (degLE_mono (Nat.zero_le 1) (degLE_const c)) (degLE_fsum univ _ (fun j _ => ?_))
  have h := degLE_mul (degLE_const (a j)) (degLE_var (K := ZMod 3) j)
  rw [zero_add] at h
  exact h

theorem factor_degLE (L : Finset (Fin m) → ZMod 3) (hL : DegLE 1 L) (c : ZMod 3) :
    DegLE 2 (fun T => 1 - (L T - c) ^ 2) := by
  have h1 : DegLE 1 (L - fun _ => c) := degLE_sub hL (degLE_mono (Nat.zero_le 1) (degLE_const c))
  have h2 := degLE_pow h1 2
  rw [mul_one] at h2
  have h3 := degLE_sub (degLE_mono (Nat.zero_le 2) (degLE_const (1 : ZMod 3))) h2
  exact h3

/-- A Boolean function of `k` affine forms over `F₃` has `F₃`-degree at most `2k`. -/
theorem ind_degLE {k : ℕ} (L : Fin k → Finset (Fin m) → ZMod 3) (hL : ∀ i, DegLE 1 (L i))
    (φ : (Fin k → ZMod 3) → Bool) :
    DegLE (2 * k) (fun T => if φ (fun i => L i T) then (1 : ZMod 3) else 0) := by
  have key : ∀ T, (if φ (fun i => L i T) then (1 : ZMod 3) else 0) =
      ∑ c ∈ univ.filter (fun c => φ c = true), ∏ i : Fin k, (1 - (L i T - c i) ^ 2) := by
    intro T
    have hprod : ∀ c : Fin k → ZMod 3, ∏ i : Fin k, (1 - (L i T - c i) ^ 2) =
        if (fun i => L i T) = c then 1 else 0 := by
      intro c
      have hf : ∀ i, (1 : ZMod 3) - (L i T - c i) ^ 2 = if L i T = c i then 1 else 0 :=
        fun i => by simpa using ThresholdXor.fermat_one (p := 3) (c i) (L i T)
      simp only [hf]
      rw [Finset.prod_boole]
      simp [funext_iff]
    simp only [hprod]
    rw [Finset.sum_ite_eq]
    simp
  have hsum : DegLE (2 * k) (fun T => ∑ c ∈ univ.filter (fun c => φ c = true),
      ∏ i : Fin k, (1 - (L i T - c i) ^ 2)) := by
    apply degLE_fsum
    intro c _
    have h := degLE_fprod (univ : Finset (Fin k)) (fun i T => 1 - (L i T - c i) ^ 2)
      (fun i _ => factor_degLE (L i) (hL i) (c i))
    rw [Finset.card_univ, Fintype.card_fin, mul_comm] at h
    exact h
  have e : (fun T => if φ (fun i => L i T) then (1 : ZMod 3) else 0) =
      (fun T => ∑ c ∈ univ.filter (fun c => φ c = true), ∏ i : Fin k, (1 - (L i T - c i) ^ 2)) := funext key
  rw [e]
  exact hsum

theorem sum_drop (T : Finset (Fin m)) (j : Fin m) (f : Fin m → ZMod 3) :
    ∑ l ∈ T, (if l = j then 0 else f l) = ∑ l ∈ T.erase j, f l := by
  by_cases hj : j ∈ T
  · rw [← Finset.insert_erase hj, Finset.sum_insert (Finset.notMem_erase j T), Finset.erase_insert (Finset.notMem_erase j T)]
    have e0 : (if j = j then (0 : ZMod 3) else f j) = 0 := by simp
    rw [e0, zero_add]
    apply Finset.sum_congr rfl
    intro l hl
    simp [Finset.ne_of_mem_erase hl]
  · rw [Finset.erase_eq_of_notMem hj]
    apply Finset.sum_congr rfl
    intro l hl
    have : l ≠ j := fun e => hj (e ▸ hl)
    simp [this]

theorem aff_erase {k : ℕ} (c : Fin k → ZMod 3) (a : Fin k → Fin m → ZMod 3) (j : Fin m) (T : Finset (Fin m)) (i : Fin k) :
    aff (c i) (a i) (T.erase j) = aff (c i) (dropj a j i) T := by
  simp only [aff, dropj]
  rw [sum_drop]

theorem aff_insert {k : ℕ} (c : Fin k → ZMod 3) (a : Fin k → Fin m → ZMod 3) (j : Fin m) (T : Finset (Fin m)) (i : Fin k) :
    aff (c i) (a i) (insert j T) = aff (c i) (dropj a j i) T + a i j := by
  rw [← aff_erase]
  have h1 : insert j T = insert j (T.erase j) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    tauto
  simp only [aff]
  rw [h1, Finset.sum_insert (Finset.notMem_erase j T)]
  ring

/-- **Affine forms.** If `q ⊕ h = AND_S`, `deg_{F₂} q ≤ D`, and `h` is a Boolean function of `k` affine forms over `F₃`, then
`|S| ≤ D + 2k`. -/
theorem affine_bound {k : ℕ} : ∀ (D : ℕ) (S : Finset (Fin m)) (q : Finset (Fin m) → Bool)
    (c : Fin k → ZMod 3) (a : Fin k → Fin m → ZMod 3) (φ : (Fin k → ZMod 3) → Bool),
    DegLE D (fun T => if q T then (1 : ZMod 2) else 0) →
    (∀ T, (xor (q T) (φ (fun i => aff (c i) (a i) T)) = true ↔ S ⊆ T)) → S.card ≤ D + 2 * k := by
  intro D
  induction D with
  | zero =>
    intro S q c a φ hq hs
    have hqc := TCADeriv.const_of_degLE_zero q hq
    have hdeg := ind_degLE (fun i => aff (c i) (a i)) (fun i => aff_degLE (c i) (a i)) φ
    have hb := TCADeriv.card_le_of_const (fun T => φ (fun i => aff (c i) (a i) T)) (q ∅) S (fun T => by
      have hx := hs T
      rw [hqc T] at hx
      revert hx
      generalize q ∅ = x
      generalize φ (fun i => aff (c i) (a i) T) = y
      by_cases hST : S ⊆ T <;> cases x <;> cases y <;> simp [hST]) hdeg
    omega
  | succ D ih =>
    intro S q c a φ hq hs
    rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
    · rw [hS, Finset.card_empty]
      omega
    · have key : ∀ T, xor (φ (fun i => aff (c i) (a i) (T.erase j))) (φ (fun i => aff (c i) (a i) (insert j T))) =
          xor (φ (fun i => aff (c i) (dropj a j i) T)) (φ (fun i => aff (c i) (dropj a j i) T + a i j)) := by
        intro T
        rw [show (fun i => aff (c i) (a i) (T.erase j)) = (fun i => aff (c i) (dropj a j i) T) from
              funext (aff_erase c a j T),
            show (fun i => aff (c i) (a i) (insert j T)) = (fun i => aff (c i) (dropj a j i) T + a i j) from
              funext (aff_insert c a j T)]
      have h1 := ih (S.erase j) (fun T => xor (q (T.erase j)) (q (insert j T))) c (dropj a j)
        (fun x => xor (φ x) (φ (fun i => x i + a i j))) (TCADeriv.deriv2_degLE q j hq) (fun T => by
          have hd := TCADeriv.deriv_split q (fun T => φ (fun i => aff (c i) (a i) T)) S hs hj T
          beta_reduce at hd
          rw [key T] at hd
          exact hd)
      rw [Finset.card_erase_of_mem hj] at h1
      have : 0 < S.card := Finset.card_pos.mpr ⟨j, hj⟩
      omega

end TCAAffine
