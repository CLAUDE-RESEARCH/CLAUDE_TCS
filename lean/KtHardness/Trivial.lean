import KtHardness.NPMembership

/-!
# A universal machine for which `K^t` is trivial for short time bounds

`wCmd κ e` is `V` without the fast lane. It is a universal machine (with linear time overhead if
`e = 1`, see `W_linearTimeUniversal`), but for all nonempty `x` and all time bounds
`8|x| + 6 ≤ t ≤ κ |x|^e` its complexity is trivial: `K^t_W(x) = |x| + 2`.
-/

namespace KtHardness

open P

namespace V

open Mac

/-- `V` without the fast lane. -/
def wCmd (κ e : ℕ) : Cmd := .cond 0 .skip (.seq (.pop 0) (.cond 0 .skip .skip literal)) (univ κ e)

lemma wCmd_out {κ e : ℕ} {q x : Str} {t : ℕ} :
    (wCmd κ e).machine.out q t x ↔
      ∃ τ m, Exec (wCmd κ e) (st q [] [] [] [] [] [] [] [] [] []) τ m ∧ m ≤ t ∧ τ 1 = x := by
  show (∃ τ m, Exec (wCmd κ e) (initState q) τ m ∧ m ≤ t ∧ τ 1 = x) ↔ _
  rw [initState_eq_st]

theorem Kt_W_le_Kt_U (κ e : ℕ) {t k : ℕ} {x : Str} (h : Kt U t x ≤ (k : ℕ∞)) :
    Kt (wCmd κ e).machine (t + k + delayTime κ e x.length + 3) x ≤ ((k + 1 : ℕ) : ℕ∞) := by
  obtain ⟨p, hp, hlen⟩ := Kt_le_iff.mp h
  rw [Kt_le_iff]
  refine ⟨true :: p, ?_, by simp; omega⟩
  rw [wCmd_out]
  obtain ⟨m, hm, hex⟩ := univ_runs (κ := κ) (e := e) (b := true) hp
  refine ⟨_, m + 1, Exec.cond1 (l := p) (by simp) hex, by omega, rfl⟩

theorem Kt_W_le_length (κ e : ℕ) (x : Str) :
    Kt (wCmd κ e).machine (8 * x.length + 6) x ≤ ((x.length + 2 : ℕ) : ℕ∞) := by
  rw [Kt_le_iff]
  refine ⟨false :: true :: x, ?_, by simp⟩
  rw [wCmd_out]
  obtain ⟨m0, hm0, h0⟩ := pop0' false (true :: x)
  obtain ⟨m, hm, hex⟩ := literal_runs true x
  refine ⟨_, _, Exec.cond0 (l := true :: x) (by simp)
    (Exec.seq h0 (Exec.cond1 (l := x) (by simp) hex)), by omega, rfl⟩

/-- For short time bounds the complexity with respect to `W` is trivial. -/
theorem Kt_W_eq (κ e : ℕ) {t : ℕ} {x : Str} (hx : x ≠ []) (ht1 : 8 * x.length + 6 ≤ t)
    (ht2 : t ≤ κ * x.length ^ e) :
    Kt (wCmd κ e).machine t x = ((x.length + 2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact (Kt_mono_time ht1 x).trans (Kt_W_le_length κ e x)
  · refine le_iInf ?_
    rintro ⟨q, hq⟩
    rw [wCmd_out] at hq
    obtain ⟨τ, mm, hex, hmm, hτ⟩ := hq
    show ((x.length + 2 : ℕ) : ℕ∞) ≤ (q.length : ℕ∞)
    unfold wCmd at hex
    cases hex with
    | condE h0 h =>
      exfalso
      cases h
      simp at hτ
      exact hx hτ
    | cond1 h0 h =>
      exfalso
      simp only [st_0] at h0
      subst h0
      have := univ_slow h
      rw [hτ] at this
      omega
    | cond0 h0 h =>
      simp only [st_0] at h0
      subst h0
      rename_i l
      cases h with
      | seq hp h =>
      obtain ⟨e1, -⟩ := runs_eq hp (pop0' false l)
      subst e1
      cases h with
      | condE h1 h =>
        exfalso
        cases h
        simp at hτ
        exact hx hτ
      | cond0 h1 h =>
        exfalso
        cases h
        simp at hτ
        exact hx hτ
      | cond1 h1 h =>
        simp only [st_0] at h1
        subst h1
        rename_i y
        obtain ⟨e1, -⟩ := runs_eq h (literal_runs true y)
        subst e1
        simp only [st_1] at hτ
        subst hτ
        simp only [List.length_cons]
        exact le_rfl

end V

end KtHardness
