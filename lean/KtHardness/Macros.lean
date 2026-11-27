import KtHardness.LfsrProgram

/-!
# Verified macros for the multi-stack language
-/

namespace KtHardness

open P

/-- Unary strings. -/
abbrev rep (n : ℕ) : Str := List.replicate n true

lemma rep_add (a b : ℕ) : rep a ++ rep b = rep (a + b) :=
  (List.replicate_add a b true).symm

namespace Mac

/-! ### Determinism helpers -/

lemma exec_pos {c : Cmd} {σ τ : State} {m : ℕ} (h : Exec c σ τ m) : 1 ≤ m := by
  induction h <;> omega

/-- Uniqueness of final states, for `Runs`. -/
lemma runs_eq {c : Cmd} {σ τ τ' : State} {m T : ℕ} (h : Exec c σ τ m) (h' : Runs c σ T τ') :
    τ = τ' ∧ m ≤ T := by
  obtain ⟨m', hm', h'⟩ := h'
  obtain ⟨e1, e2⟩ := h.det h'
  exact ⟨e1, by omega⟩

/-! ### Moving and clearing stacks -/

lemma moveLoop_runs {src dst : ℕ} (h : src ≠ dst) (l : Str) (σ : State) (hσ : σ src = l) :
    Runs (.loop src (move src dst)) σ (4 * l.length + 1)
      (Function.update (Function.update σ src []) dst (l.reverse ++ σ dst)) := by
  induction l generalizing σ with
  | nil =>
    have e : Function.update (Function.update σ src []) dst (([] : Str).reverse ++ σ dst) = σ := by
      funext r
      by_cases h1 : r = dst
      · subst h1; simp
      · by_cases h2 : r = src
        · subst h2; simp [Function.update, h1, hσ]
        · simp [Function.update, h1, h2]
    rw [e]
    exact Runs.mono (Runs.loopE hσ) (by simp)
  | cons b l ih =>
    set σ1 : State := Function.update (Function.update σ src l) dst (b :: σ dst) with hσ1
    have h1 : σ1 src = l := by simp [hσ1, Function.update, h]
    have h2 : σ1 dst = b :: σ dst := by simp [hσ1]
    have hstep : Runs (move src dst) σ 3 σ1 := by
      have hplain : (move src dst).Plain := by
        unfold move; exact ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      refine Runs.plain' hplain ?_ (by exact le_rfl)
      unfold move
      have hd : (Function.update σ src l) dst = σ dst := by
        simp [Function.update, Ne.symm h]
      cases b <;> simp [Cmd.run, hσ, hσ1, hd]
    have hrec := ih σ1 h1
    have e : Function.update (Function.update σ1 src []) dst (l.reverse ++ σ1 dst)
        = Function.update (Function.update σ src []) dst ((b :: l).reverse ++ σ dst) := by
      funext r
      by_cases h3 : r = dst
      · subst h3; simp [h2]
      · by_cases h4 : r = src
        · subst h4; simp [Function.update, h3]
        · simp [hσ1, Function.update, h3, h4]
    rw [e] at hrec
    exact Runs.mono (Runs.loopS (by rw [hσ]; simp) hstep hrec) (by simp; omega)

lemma clearLoop_runs (r : ℕ) (l : Str) (σ : State) (hσ : σ r = l) :
    Runs (.loop r (.pop r)) σ (2 * l.length + 1) (Function.update σ r []) := by
  induction l generalizing σ with
  | nil =>
    have e : Function.update σ r [] = σ := by rw [← hσ]; simp
    rw [e]
    exact Runs.mono (Runs.loopE hσ) (by simp)
  | cons b l ih =>
    have h1 : Runs (.pop r) σ 1 (Function.update σ r l) := by
      refine ⟨1, le_rfl, ?_⟩
      have := Exec.pop r σ
      rwa [hσ, List.tail_cons] at this
    have hrec := ih (Function.update σ r l) (by simp)
    rw [Function.update_idem] at hrec
    exact Runs.mono (Runs.loopS (by rw [hσ]; simp) h1 hrec) (by simp; omega)

/-- Clearing a unary stack takes at least as many steps as it has symbols. -/
lemma clearLoop_slow (r k : ℕ) {σ τ : State} {m : ℕ} (hσ : σ r = rep k)
    (h : Exec (.loop r (.pop r)) σ τ m) : k < m := by
  induction k generalizing σ m with
  | zero => exact exec_pos h
  | succ k ih =>
    cases h with
    | loopE h0 => rw [hσ] at h0; simp [rep, List.replicate_succ] at h0
    | loopS _ h1 h2 =>
      cases h1
      have h3 : (Function.update σ r (σ r).tail) r = rep k := by
        simp [hσ, rep, List.replicate_succ]
      have := ih h3 h2
      omega

/-! ### Pushing constants -/

/-- Push `k` copies of `b`. -/
def pushN (r : ℕ) (b : Bool) : ℕ → Cmd
  | 0 => .skip
  | k + 1 => .seq (.push r b) (pushN r b k)

/-- Push the elements of a list, the first one first. -/
def pushRev (r : ℕ) : List Bool → Cmd
  | [] => .skip
  | b :: l => .seq (.push r b) (pushRev r l)

lemma pushN_runs (r : ℕ) (b : Bool) (k : ℕ) (σ : State) :
    Runs (pushN r b k) σ (k + 1) (Function.update σ r (List.replicate k b ++ σ r)) := by
  induction k generalizing σ with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    have : Function.update σ r (List.replicate 0 b ++ σ r) = σ := by simp
    rw [this]; exact .skip σ
  | succ k ih =>
    have h := ih (Function.update σ r (b :: σ r))
    have e : Function.update (Function.update σ r (b :: σ r)) r
        (List.replicate k b ++ (Function.update σ r (b :: σ r)) r)
        = Function.update σ r (List.replicate (k + 1) b ++ σ r) := by
      rw [Function.update_idem, Function.update_self]
      congr 1
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [e] at h
    exact Runs.mono (Runs.seq ⟨1, le_rfl, .push r b σ⟩ h) (by omega)

lemma pushRev_runs (r : ℕ) (l : List Bool) (σ : State) :
    Runs (pushRev r l.reverse) σ (l.length + 1) (Function.update σ r (l ++ σ r)) := by
  have key : ∀ (l : List Bool) (σ : State),
      Runs (pushRev r l) σ (l.length + 1) (Function.update σ r (l.reverse ++ σ r)) := by
    intro l
    induction l with
    | nil =>
      intro σ
      refine ⟨1, by omega, ?_⟩
      have : Function.update σ r (([] : List Bool).reverse ++ σ r) = σ := by simp
      rw [this]; exact .skip σ
    | cons b l ih =>
      intro σ
      have h := ih (Function.update σ r (b :: σ r))
      have e : Function.update (Function.update σ r (b :: σ r)) r
          (l.reverse ++ (Function.update σ r (b :: σ r)) r)
          = Function.update σ r ((b :: l).reverse ++ σ r) := by
        rw [Function.update_idem, Function.update_self]
        simp
      rw [e] at h
      exact Runs.mono (Runs.seq ⟨1, le_rfl, .push r b σ⟩ h) (by simp; omega)
  have h := key l.reverse σ
  rwa [List.reverse_reverse, List.length_reverse] at h

lemma push_runs (r : ℕ) (b : Bool) (σ : State) :
    Runs (.push r b) σ 1 (Function.update σ r (b :: σ r)) := ⟨1, le_rfl, .push r b σ⟩

/-! ### Emptying a unary stack into another one, with output -/

/-- Empty the unary stack `src` into `dst`, pushing `k` symbols on stack `out` per symbol. -/
def addMul (out src dst k : ℕ) : Cmd :=
  .loop src (.seq (.pop src) (.seq (.push dst true) (pushN out true k)))

lemma addMul_runs {out src dst : ℕ} (h1 : src ≠ dst) (h2 : src ≠ out) (h3 : dst ≠ out)
    (k s t : ℕ) (σ : State) (hs : σ src = rep s) (ht : σ dst = rep t) :
    Runs (addMul out src dst k) σ ((k + 4) * s + 1)
      (Function.update (Function.update (Function.update σ src []) dst (rep (t + s))) out
        (rep (k * s) ++ σ out)) := by
  unfold addMul
  induction s generalizing t σ with
  | zero =>
    have e : Function.update (Function.update (Function.update σ src []) dst (rep (t + 0))) out
        (rep (k * 0) ++ σ out) = σ := by
      funext r
      by_cases hr1 : r = out
      · subst hr1; simp [rep]
      · by_cases hr2 : r = dst
        · subst hr2; simp [Function.update, hr1, ht]
        · by_cases hr3 : r = src
          · subst hr3
            have : σ r = [] := by simpa [rep] using hs
            simp [Function.update, hr1, hr2, this]
          · simp [Function.update, hr1, hr2, hr3]
    rw [e]
    exact Runs.mono (Runs.loopE (by simpa [rep] using hs)) (by omega)
  | succ s ih =>
    set σ1 : State := Function.update σ src (rep s) with hσ1
    set σ2 : State := Function.update σ1 dst (rep (t + 1)) with hσ2
    set σ3 : State := Function.update σ2 out (rep k ++ σ out) with hσ3
    have r1 : Runs (.pop src) σ 1 σ1 := by
      refine ⟨1, le_rfl, ?_⟩
      have := Exec.pop src σ
      rwa [hs, show (rep (s + 1)).tail = rep s by simp [rep, List.replicate_succ]] at this
    have r2 : Runs (.push dst true) σ1 1 σ2 := by
      have h := push_runs dst true σ1
      have : true :: σ1 dst = rep (t + 1) := by
        rw [hσ1, Function.update_of_ne (Ne.symm h1), ht]
        simp [rep, List.replicate_succ]
      rwa [this] at h
    have r3 : Runs (pushN out true k) σ2 (k + 1) σ3 := by
      have h := pushN_runs out true k σ2
      have : σ2 out = σ out := by
        rw [hσ2, Function.update_of_ne (Ne.symm h3), hσ1, Function.update_of_ne (Ne.symm h2)]
      rwa [this] at h
    have hs3 : σ3 src = rep s := by
      rw [hσ3, Function.update_of_ne h2, hσ2, Function.update_of_ne h1, hσ1, Function.update_self]
    have ht3 : σ3 dst = rep (t + 1) := by
      rw [hσ3, Function.update_of_ne h3, hσ2, Function.update_self]
    have h31 : σ3 out = rep k ++ σ out := by rw [hσ3, Function.update_self]
    have hrec := ih (t + 1) σ3 hs3 ht3
    have e : Function.update (Function.update (Function.update σ3 src []) dst (rep (t + 1 + s))) out
        (rep (k * s) ++ σ3 out)
        = Function.update (Function.update (Function.update σ src []) dst (rep (t + (s + 1)))) out
        (rep (k * (s + 1)) ++ σ out) := by
      have e2 : rep (k * s) ++ σ3 out = rep (k * (s + 1)) ++ σ out := by
        rw [h31, ← List.append_assoc, rep_add]; rfl
      have e1 : t + 1 + s = t + (s + 1) := by omega
      rw [e2, e1]
      funext r
      by_cases hr1 : r = out
      · subst hr1; simp
      · by_cases hr2 : r = dst
        · subst hr2; simp [Function.update, hr1]
        · by_cases hr3 : r = src
          · subst hr3; simp [Function.update, hr1, hr2]
          · simp [hσ3, hσ2, hσ1, Function.update, hr1, hr2, hr3]
    rw [e] at hrec
    have hne : σ src ≠ [] := by rw [hs]; simp [rep, List.replicate_succ]
    refine Runs.mono (Runs.loopS hne (r1.seq (r2.seq r3)) hrec) ?_
    ring_nf
    omega

/-! ### Powers in unary -/

def mulInner : Cmd := .loop 4 (.seq (.pop 4) (.seq (.push 6 true) (.push 7 true)))
def mulBack : Cmd := .loop 6 (.seq (.pop 6) (.push 4 true))
def mulBody : Cmd := .seq (.pop 5) (.seq mulInner mulBack)
def mulFin : Cmd := .loop 7 (.seq (.pop 7) (.push 5 true))
def mulStep : Cmd := .seq (.loop 5 mulBody) mulFin

/-- Multiply stack 5 by `(stack 4)^d` (in unary). -/
def powN : ℕ → Cmd
  | 0 => .skip
  | d + 1 => .seq mulStep (powN d)

lemma mulInner_runs (A p q : ℕ) (a0 a1 a2 a3 a5 a8 a9 a10 : Str) :
    Runs mulInner (st a0 a1 a2 a3 (rep A) a5 (rep p) (rep q) a8 a9 a10) (4 * A + 1)
      (st a0 a1 a2 a3 [] a5 (rep (p + A)) (rep (q + A)) a8 a9 a10) := by
  unfold mulInner
  induction A generalizing p q with
  | zero => exact Runs.loopE (by simp)
  | succ A ih =>
    have h := ih (p + 1) (q + 1)
    have e1 : p + 1 + A = p + (A + 1) := by omega
    have e2 : q + 1 + A = q + (A + 1) := by omega
    rw [e1, e2] at h
    refine Runs.mono (Runs.loopS (T := 3) (by simp [List.replicate_succ]) (Runs.plain' (by decide)
      (τ := st a0 a1 a2 a3 (rep A) a5 (rep (p + 1)) (rep (q + 1)) a8 a9 a10) ?_ (by decide)) h)
      (by omega)
    simp [Cmd.run, rep, List.replicate_succ]

lemma mulBack_runs (p A : ℕ) (a0 a1 a2 a3 a5 a7 a8 a9 a10 : Str) :
    Runs mulBack (st a0 a1 a2 a3 (rep A) a5 (rep p) a7 a8 a9 a10) (3 * p + 1)
      (st a0 a1 a2 a3 (rep (A + p)) a5 [] a7 a8 a9 a10) := by
  unfold mulBack
  induction p generalizing A with
  | zero => exact Runs.loopE (by simp)
  | succ p ih =>
    have h := ih (A + 1)
    have e1 : A + 1 + p = A + (p + 1) := by omega
    rw [e1] at h
    refine Runs.mono (Runs.loopS (T := 2) (by simp [List.replicate_succ]) (Runs.plain' (by decide)
      (τ := st a0 a1 a2 a3 (rep (A + 1)) a5 (rep p) a7 a8 a9 a10) ?_ (by decide)) h) (by omega)
    simp [Cmd.run, rep, List.replicate_succ]

lemma mulFin_runs (q M : ℕ) (a0 a1 a2 a3 a4 a6 a8 a9 a10 : Str) :
    Runs mulFin (st a0 a1 a2 a3 a4 (rep M) a6 (rep q) a8 a9 a10) (3 * q + 1)
      (st a0 a1 a2 a3 a4 (rep (M + q)) a6 [] a8 a9 a10) := by
  unfold mulFin
  induction q generalizing M with
  | zero => exact Runs.loopE (by simp)
  | succ q ih =>
    have h := ih (M + 1)
    have e1 : M + 1 + q = M + (q + 1) := by omega
    rw [e1] at h
    refine Runs.mono (Runs.loopS (T := 2) (by simp [List.replicate_succ]) (Runs.plain' (by decide)
      (τ := st a0 a1 a2 a3 a4 (rep (M + 1)) a6 (rep q) a8 a9 a10) ?_ (by decide)) h) (by omega)
    simp [Cmd.run, rep, List.replicate_succ]

lemma mulLoop_runs (M A q : ℕ) (a0 a1 a2 a3 a8 a9 a10 : Str) :
    Runs (.loop 5 mulBody) (st a0 a1 a2 a3 (rep A) (rep M) [] (rep q) a8 a9 a10)
      (M * (7 * A + 4) + 1)
      (st a0 a1 a2 a3 (rep A) [] [] (rep (q + M * A)) a8 a9 a10) := by
  induction M generalizing q with
  | zero =>
    have h := Runs.loopE (r := 5) (c := mulBody)
      (σ := st a0 a1 a2 a3 (rep A) [] [] (rep q) a8 a9 a10) rfl
    simpa using h
  | succ M ih =>
    have h := ih (q + A)
    have e1 : q + A + M * A = q + (M + 1) * A := by ring
    rw [e1] at h
    have h1 : Runs (.pop 5) (st a0 a1 a2 a3 (rep A) (rep (M + 1)) [] (rep q) a8 a9 a10) 1
        (st a0 a1 a2 a3 (rep A) (rep M) [] (rep q) a8 a9 a10) :=
      Runs.plain' (by decide) (by simp [Cmd.run, rep, List.replicate_succ]) (by decide)
    have h2 := mulInner_runs A 0 q a0 a1 a2 a3 (rep M) a8 a9 a10
    have h3 := mulBack_runs (0 + A) 0 a0 a1 a2 a3 (rep M) (rep (q + A)) a8 a9 a10
    have e2 : 0 + (0 + A) = A := by omega
    rw [e2] at h3
    refine Runs.mono (Runs.loopS (by simp [List.replicate_succ]) (h1.seq (h2.seq h3)) h) ?_
    ring_nf
    omega

lemma mulStep_runs (M A : ℕ) (a0 a1 a2 a3 a8 a9 a10 : Str) :
    Runs mulStep (st a0 a1 a2 a3 (rep A) (rep M) [] [] a8 a9 a10)
      (10 * (M * A) + 4 * M + 2)
      (st a0 a1 a2 a3 (rep A) (rep (M * A)) [] [] a8 a9 a10) := by
  have h1 := mulLoop_runs M A 0 a0 a1 a2 a3 a8 a9 a10
  have h2 := mulFin_runs (0 + M * A) 0 a0 a1 a2 a3 (rep A) [] a8 a9 a10
  have e : 0 + (0 + M * A) = M * A := by omega
  rw [e] at h2
  refine Runs.mono (h1.seq h2) ?_
  ring_nf
  omega

lemma powN_runs (d M A Q j : ℕ) (hQ : 1 ≤ Q) (hA : A ≤ Q) (hM : M ≤ Q ^ j)
    (a0 a1 a2 a3 a8 a9 a10 : Str) :
    Runs (powN d) (st a0 a1 a2 a3 (rep A) (rep M) [] [] a8 a9 a10)
      (16 * d * Q ^ (j + d) + 1)
      (st a0 a1 a2 a3 (rep A) (rep (M * A ^ d)) [] [] a8 a9 a10) := by
  induction d generalizing M j with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    have e : M * A ^ 0 = M := by simp
    rw [e]; exact .skip _
  | succ d ih =>
    have hMA : M * A ≤ Q ^ (j + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul hM hA
    have h1 := mulStep_runs M A a0 a1 a2 a3 a8 a9 a10
    have h2 := ih (M * A) (j + 1) hMA
    have e : M * A * A ^ d = M * A ^ (d + 1) := by ring
    rw [e] at h2
    refine Runs.mono (h1.seq h2) ?_
    have hM' : M ≤ Q ^ (j + 1) := hM.trans (Nat.pow_le_pow_right hQ (by omega))
    have h1' : 1 ≤ Q ^ (j + 1) := Nat.one_le_pow _ _ hQ
    have hpow : Q ^ (j + 1) ≤ Q ^ (j + 1 + d) := Nat.pow_le_pow_right hQ (by omega)
    have e2 : j + (d + 1) = j + 1 + d := by omega
    rw [e2]
    calc 10 * (M * A) + 4 * M + 2 + (16 * d * Q ^ (j + 1 + d) + 1)
        ≤ 16 * Q ^ (j + 1) + (16 * d * Q ^ (j + 1 + d) + 1) := by omega
      _ ≤ 16 * Q ^ (j + 1 + d) + (16 * d * Q ^ (j + 1 + d) + 1) := by omega
      _ = 16 * (d + 1) * Q ^ (j + 1 + d) + 1 := by ring

/-- Starting from `1`, compute `A^d` in unary. -/
lemma powN_runs_one (d A Q : ℕ) (hQ : 1 ≤ Q) (hA : A ≤ Q) (a0 a1 a2 a3 a8 a9 a10 : Str) :
    Runs (powN d) (st a0 a1 a2 a3 (rep A) (rep 1) [] [] a8 a9 a10)
      (16 * d * Q ^ d + 1)
      (st a0 a1 a2 a3 (rep A) (rep (A ^ d)) [] [] a8 a9 a10) := by
  have h := powN_runs d 1 A Q 0 hQ hA (by simp) a0 a1 a2 a3 a8 a9 a10
  rwa [Nat.one_mul, Nat.zero_add] at h

end Mac

end KtHardness
