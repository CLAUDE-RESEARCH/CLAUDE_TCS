import KtHardness.VUniversal

/-!
# NP-hardness of `MINKT` for the machines `V_{g,e}`: definitions and building blocks

All notions (polynomial time, NP, many-one reductions) are with respect to the multi-stack
language. The reduction is an explicit program whose correctness and running time are verified.
-/

namespace KtHardness

open P

/-! ### Definitions -/

/-- Polynomial-time computable functions. -/
def PolyTime (f : Str → Str) : Prop :=
  ∃ (c : Cmd) (a d : ℕ), ∀ x, ∃ τ, Runs c (initState x) ((x.length + a) ^ d) τ ∧ τ 1 = f x

/-- The class NP: languages with polynomial-time verifiers and polynomial-size witnesses. The
witnesses have length at most `(|z| + a)^d`, and the verifier takes at most `(|z| + a')^d'` steps
on instances with such witnesses. -/
def InNP (L : Set Str) : Prop :=
  ∃ (v : Cmd) (a d a' d' : ℕ),
    (∀ z w : Str, w.length ≤ (z.length + a) ^ d →
      ∃ τ, Runs v (initState (E z ++ w)) ((z.length + a') ^ d') τ) ∧
    (∀ z, z ∈ L ↔ ∃ w : Str, w.length ≤ (z.length + a) ^ d ∧ Accepts v (E z ++ w))

/-- The minimum time-bounded Kolmogorov complexity problem for a machine `M`: instances
`(1^t, 1^s, x)` with `K^t_M(x) ≤ s`. -/
def MINKT (M : Machine) : Set Str :=
  {y | ∃ t s x, y = unary t ++ (unary s ++ x) ∧ Kt M t x ≤ (s : ℕ∞)}

/-- The version with a fixed time bound `t(|x|)`: instances `(1^s, x)` with `K^{t(|x|)}_M(x) ≤ s`. -/
def MINKTfix (M : Machine) (t : ℕ → ℕ) : Set Str :=
  {y | ∃ s x, y = unary s ++ x ∧ Kt M (t x.length) x ≤ (s : ℕ∞)}

/-- NP-hardness under deterministic polynomial-time many-one reductions. -/
def NPHard (A : Set Str) : Prop :=
  ∀ L, InNP L → ∃ f, PolyTime f ∧ ∀ z, z ∈ L ↔ f z ∈ A

lemma mem_MINKT {M : Machine} {t s : ℕ} {x : Str} :
    unary t ++ (unary s ++ x) ∈ MINKT M ↔ Kt M t x ≤ (s : ℕ∞) := by
  constructor
  · rintro ⟨t', s', x', h, hK⟩
    obtain ⟨e1, e2⟩ := unary_inj h
    obtain ⟨e3, e4⟩ := unary_inj e2
    subst e1; subst e3; subst e4
    exact hK
  · intro h; exact ⟨t, s, x, rfl, h⟩

lemma mem_MINKTfix {M : Machine} {t : ℕ → ℕ} {s : ℕ} {x : Str} :
    unary s ++ x ∈ MINKTfix M t ↔ Kt M (t x.length) x ≤ (s : ℕ∞) := by
  constructor
  · rintro ⟨s', x', h, hK⟩
    obtain ⟨e3, e4⟩ := unary_inj h
    subst e3; subst e4
    exact hK
  · intro h; exact ⟨s, x, rfl, h⟩

/-! ### Polynomially bounded functions -/

/-- `f` is bounded by a polynomial of the form `(n + a)^d`. -/
def PolyBdd (f : ℕ → ℕ) : Prop := ∃ a d : ℕ, ∀ n, f n ≤ (n + a) ^ d

namespace PolyBdd

lemma mono {f g : ℕ → ℕ} (hg : PolyBdd g) (h : ∀ n, f n ≤ g n) : PolyBdd f := by
  obtain ⟨a, d, hd⟩ := hg
  exact ⟨a, d, fun n => (h n).trans (hd n)⟩

lemma const (c : ℕ) : PolyBdd fun _ => c := ⟨c, 1, fun n => by simp⟩

lemma id : PolyBdd fun n => n := ⟨0, 1, fun n => by simp⟩

lemma add {f g : ℕ → ℕ} (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun n => f n + g n := by
  obtain ⟨a, d, hd⟩ := hf
  obtain ⟨b, e, he⟩ := hg
  refine ⟨a + b + 2, d + e + 1, fun n => ?_⟩
  have hX : 1 ≤ n + (a + b + 2) := by omega
  have h1 : f n ≤ (n + (a + b + 2)) ^ (d + e) :=
    (hd n).trans ((Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right hX (by omega)))
  have h2 : g n ≤ (n + (a + b + 2)) ^ (d + e) :=
    (he n).trans ((Nat.pow_le_pow_left (by omega) e).trans (Nat.pow_le_pow_right hX (by omega)))
  calc f n + g n ≤ (n + (a + b + 2)) ^ (d + e) * 2 := by omega
    _ ≤ (n + (a + b + 2)) ^ (d + e) * (n + (a + b + 2)) := Nat.mul_le_mul_left _ (by omega)
    _ = (n + (a + b + 2)) ^ (d + e + 1) := by rw [pow_succ]

lemma mul {f g : ℕ → ℕ} (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun n => f n * g n := by
  obtain ⟨a, d, hd⟩ := hf
  obtain ⟨b, e, he⟩ := hg
  refine ⟨a + b, d + e, fun n => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul ((hd n).trans (Nat.pow_le_pow_left (by omega) d))
    ((he n).trans (Nat.pow_le_pow_left (by omega) e))

lemma pow {f : ℕ → ℕ} (hf : PolyBdd f) (k : ℕ) : PolyBdd fun n => f n ^ k := by
  obtain ⟨a, d, hd⟩ := hf
  refine ⟨a, d * k, fun n => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (hd n) k

end PolyBdd

lemma polyTime_of_runs {f : Str → Str} {c : Cmd} {T : ℕ → ℕ} (hT : PolyBdd T)
    (h : ∀ x, ∃ τ, Runs c (initState x) (T x.length) τ ∧ τ 1 = f x) : PolyTime f := by
  obtain ⟨a, d, hd⟩ := hT
  refine ⟨c, a, d, fun x => ?_⟩
  obtain ⟨τ, h1, h2⟩ := h x
  exact ⟨τ, h1.mono (hd _), h2⟩

namespace R

open Mac

/-! ### The reduction function -/

/-- Length of the public part of the instance. -/
def preLen (v : Cmd) (a d a' d' n : ℕ) : ℕ :=
  (n + a) ^ d + ((n + a') ^ d' + (2 * n + (2 * v.enc.length + 4)))

/-- Public part of the instance. -/
def redPre (v : Cmd) (a d a' d' : ℕ) (z : Str) : Str :=
  preStr ((z.length + a) ^ d) ((z.length + a') ^ d') v.enc z

lemma preLen_eq (v : Cmd) (a d a' d' : ℕ) (z : Str) :
    (redPre v a d a' d' z).length = preLen v a d a' d' z.length := by
  rw [redPre, preStr_length, preLen]; ring

/-- The string produced by the reduction. -/
def redX (g : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) : Str := outStr g (redPre v a d a' d' z)

/-- The threshold produced by the reduction. -/
def redS (v : Cmd) (a d a' d' : ℕ) (z : Str) : ℕ :=
  2 + (redPre v a d a' d' z).length + (z.length + a) ^ d

/-- The reduction to the problem with a fixed time bound. -/
def red (g : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) : Str :=
  unary (redS v a d a' d' z) ++ redX g v a d a' d' z

/-- The reduction to `MINKT`. -/
def redT (g C : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) : Str :=
  unary (C * (redX g v a d a' d' z).length) ++ red g v a d a' d' z

/-! ### Building blocks of the reduction program -/

/-- Reading the input: reverse it, and count it twice. -/
def ph1 : Cmd := .loop 0 (.seq (move 0 2) (.seq (.push 3 true) (.push 4 true)))

lemma ph1_runs (z a2 : Str) (k l : ℕ) :
    Runs ph1 (st z [] a2 (rep k) (rep l) [] [] [] [] [] []) (6 * z.length + 1)
      (st [] [] (z.reverse ++ a2) (rep (k + z.length)) (rep (l + z.length)) [] [] [] [] [] []) := by
  unfold ph1
  induction z generalizing a2 k l with
  | nil => exact Runs.loopE (by simp)
  | cons b z ih =>
    have h := ih (b :: a2) (k + 1) (l + 1)
    have e1 : k + 1 + z.length = k + (b :: z).length := by simp; omega
    have e2 : l + 1 + z.length = l + (b :: z).length := by simp; omega
    have e3 : z.reverse ++ (b :: a2) = (b :: z).reverse ++ a2 := by simp
    rw [e1, e2, e3] at h
    refine Runs.mono (Runs.loopS (T := 5) (by simp) (Runs.plain' (by decide)
      (τ := st z [] (b :: a2) (rep (k + 1)) (rep (l + 1)) [] [] [] [] [] []) ?_ (by decide)) h)
      (by simp; omega)
    cases b <;> simp [move, Cmd.run, rep, List.replicate_succ]

/-- Print `E z` (the reversal of `z` is on stack 2). -/
def printE : Cmd := .seq (.push 1 false) (.loop 2 (.seq (move 2 1) (.push 1 true)))

lemma printE_loop (l acc : Str) (a0 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 2 (.seq (move 2 1) (.push 1 true)))
      (st a0 acc l a3 a4 a5 a6 a7 a8 a9 a10) (5 * l.length + 1)
      (st a0 (encBits l.reverse ++ acc) [] a3 a4 a5 a6 a7 a8 a9 a10) := by
  induction l generalizing acc with
  | nil => exact Runs.loopE (by simp)
  | cons b l ih =>
    have h := ih (true :: b :: acc)
    have e : encBits l.reverse ++ (true :: b :: acc) = encBits (b :: l).reverse ++ acc := by
      simp [encBits]
    rw [e] at h
    refine Runs.mono (Runs.loopS (T := 4) (by simp) (Runs.plain' (by decide)
      (τ := st a0 (true :: b :: acc) l a3 a4 a5 a6 a7 a8 a9 a10) ?_ (by decide)) h)
      (by simp; omega)
    cases b <;> simp [move, Cmd.run]

lemma printE_runs (z o : Str) (a0 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs printE (st a0 o z.reverse a3 a4 a5 a6 a7 a8 a9 a10) (5 * z.length + 2)
      (st a0 (E z ++ o) [] a3 a4 a5 a6 a7 a8 a9 a10) := by
  have h1 : Runs (.push 1 false) (st a0 o z.reverse a3 a4 a5 a6 a7 a8 a9 a10) 1
      (st a0 (false :: o) z.reverse a3 a4 a5 a6 a7 a8 a9 a10) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  have h2 := printE_loop z.reverse (false :: o) a0 a3 a4 a5 a6 a7 a8 a9 a10
  have e : encBits z.reverse.reverse ++ false :: o = E z ++ o := by simp [E]
  rw [e] at h2
  refine Runs.mono (h1.seq h2) ?_
  simp; omega

lemma push1_runs (b : Bool) (o : Str) (a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.push 1 b) (st a0 o a2 a3 a4 a5 a6 a7 a8 a9 a10) 1
      (st a0 (b :: o) a2 a3 a4 a5 a6 a7 a8 a9 a10) :=
  Runs.plain' (by trivial) (by simp [Cmd.run]) (by exact le_rfl)

lemma push5_runs (a0 a1 a2 a3 a4 a6 a7 a8 a9 a10 : Str) :
    Runs (.push 5 true) (st a0 a1 a2 a3 a4 [] a6 a7 a8 a9 a10) 1
      (st a0 a1 a2 a3 a4 (rep 1) a6 a7 a8 a9 a10) :=
  Runs.plain' (by trivial) (by simp [Cmd.run, rep]) (by exact le_rfl)

lemma pushN1_runs (k : ℕ) (o : Str) (a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (pushN 1 true k) (st a0 o a2 a3 a4 a5 a6 a7 a8 a9 a10) (k + 1)
      (st a0 (rep k ++ o) a2 a3 a4 a5 a6 a7 a8 a9 a10) := by
  have h := pushN_runs 1 true k (st a0 o a2 a3 a4 a5 a6 a7 a8 a9 a10)
  rwa [st_u1, st_1] at h

lemma pushN4_runs (k l : ℕ) (a0 a1 a2 a3 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (pushN 4 true k) (st a0 a1 a2 a3 (rep l) a5 a6 a7 a8 a9 a10) (k + 1)
      (st a0 a1 a2 a3 (rep (k + l)) a5 a6 a7 a8 a9 a10) := by
  have h := pushN_runs 4 true k (st a0 a1 a2 a3 (rep l) a5 a6 a7 a8 a9 a10)
  rwa [st_u4, st_4, rep_add] at h

lemma pushRev1_runs (l : Str) (o : Str) (a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (pushRev 1 l.reverse) (st a0 o a2 a3 a4 a5 a6 a7 a8 a9 a10) (l.length + 1)
      (st a0 (l ++ o) a2 a3 a4 a5 a6 a7 a8 a9 a10) := by
  have h := pushRev_runs 1 l (st a0 o a2 a3 a4 a5 a6 a7 a8 a9 a10)
  rwa [st_u1, st_1] at h

lemma move_5_8 (s : ℕ) (a0 a1 a2 a3 a4 a6 a7 a9 a10 : Str) :
    Runs (.loop 5 (move 5 8)) (st a0 a1 a2 a3 a4 (rep s) a6 a7 [] a9 a10) (4 * s + 1)
      (st a0 a1 a2 a3 a4 [] a6 a7 (rep s) a9 a10) := by
  have h := moveLoop_runs (by decide : (5 : ℕ) ≠ 8) (rep s)
    (st a0 a1 a2 a3 a4 (rep s) a6 a7 [] a9 a10) rfl
  simpa [rep] using h

lemma am_4_3_9 (k s l : ℕ) (a0 a1 a2 a5 a6 a7 a8 a10 : Str) :
    Runs (addMul 4 3 9 k) (st a0 a1 a2 (rep s) (rep l) a5 a6 a7 a8 [] a10) ((k + 4) * s + 1)
      (st a0 a1 a2 [] (rep (k * s + l)) a5 a6 a7 a8 (rep s) a10) := by
  have h := addMul_runs (out := 4) (src := 3) (dst := 9) (by decide) (by decide) (by decide)
    k s 0 (st a0 a1 a2 (rep s) (rep l) a5 a6 a7 a8 [] a10) rfl rfl
  rw [st_u3, st_u9, st_u4, st_4, rep_add, Nat.zero_add] at h
  exact h

lemma am_4_8_3 (k s l : ℕ) (a0 a1 a2 a5 a6 a7 a9 a10 : Str) :
    Runs (addMul 4 8 3 k) (st a0 a1 a2 [] (rep l) a5 a6 a7 (rep s) a9 a10) ((k + 4) * s + 1)
      (st a0 a1 a2 (rep s) (rep (k * s + l)) a5 a6 a7 [] a9 a10) := by
  have h := addMul_runs (out := 4) (src := 8) (dst := 3) (by decide) (by decide) (by decide)
    k s 0 (st a0 a1 a2 [] (rep l) a5 a6 a7 (rep s) a9 a10) rfl rfl
  rw [st_u8, st_u3, st_u4, st_4, rep_add, Nat.zero_add] at h
  exact h

lemma am_4_5_8 (k s l : ℕ) (a0 a1 a2 a3 a6 a7 a9 a10 : Str) :
    Runs (addMul 4 5 8 k) (st a0 a1 a2 a3 (rep l) (rep s) a6 a7 [] a9 a10) ((k + 4) * s + 1)
      (st a0 a1 a2 a3 (rep (k * s + l)) [] a6 a7 (rep s) a9 a10) := by
  have h := addMul_runs (out := 4) (src := 5) (dst := 8) (by decide) (by decide) (by decide)
    k s 0 (st a0 a1 a2 a3 (rep l) (rep s) a6 a7 [] a9 a10) rfl rfl
  rw [st_u5, st_u8, st_u4, st_4, rep_add, Nat.zero_add] at h
  exact h

lemma am_4_9_10 (k s l : ℕ) (a0 a1 a2 a3 a5 a6 a7 a8 : Str) :
    Runs (addMul 4 9 10 k) (st a0 a1 a2 a3 (rep l) a5 a6 a7 a8 (rep s) []) ((k + 4) * s + 1)
      (st a0 a1 a2 a3 (rep (k * s + l)) a5 a6 a7 a8 [] (rep s)) := by
  have h := addMul_runs (out := 4) (src := 9) (dst := 10) (by decide) (by decide) (by decide)
    k s 0 (st a0 a1 a2 a3 (rep l) a5 a6 a7 a8 (rep s) []) rfl rfl
  rw [st_u9, st_u10, st_u4, st_4, rep_add, Nat.zero_add] at h
  exact h

lemma am_1_5_9 (k s : ℕ) (o a0 a2 a3 a4 a6 a7 a8 a10 : Str) :
    Runs (addMul 1 5 9 k) (st a0 o a2 a3 a4 (rep s) a6 a7 a8 [] a10) ((k + 4) * s + 1)
      (st a0 (rep (k * s) ++ o) a2 a3 a4 [] a6 a7 a8 (rep s) a10) := by
  have h := addMul_runs (out := 1) (src := 5) (dst := 9) (by decide) (by decide) (by decide)
    k s 0 (st a0 o a2 a3 a4 (rep s) a6 a7 a8 [] a10) rfl rfl
  rw [st_u5, st_u9, st_u1, st_1, Nat.zero_add] at h
  exact h

lemma am_1_8_5 (k s : ℕ) (o a0 a2 a3 a4 a6 a7 a9 a10 : Str) :
    Runs (addMul 1 8 5 k) (st a0 o a2 a3 a4 [] a6 a7 (rep s) a9 a10) ((k + 4) * s + 1)
      (st a0 (rep (k * s) ++ o) a2 a3 a4 (rep s) a6 a7 [] a9 a10) := by
  have h := addMul_runs (out := 1) (src := 8) (dst := 5) (by decide) (by decide) (by decide)
    k s 0 (st a0 o a2 a3 a4 [] a6 a7 (rep s) a9 a10) rfl rfl
  rw [st_u8, st_u5, st_u1, st_1, Nat.zero_add] at h
  exact h

lemma am_1_3_8 (k s : ℕ) (o a0 a2 a4 a5 a6 a7 a9 a10 : Str) :
    Runs (addMul 1 3 8 k) (st a0 o a2 (rep s) a4 a5 a6 a7 [] a9 a10) ((k + 4) * s + 1)
      (st a0 (rep (k * s) ++ o) a2 [] a4 a5 a6 a7 (rep s) a9 a10) := by
  have h := addMul_runs (out := 1) (src := 3) (dst := 8) (by decide) (by decide) (by decide)
    k s 0 (st a0 o a2 (rep s) a4 a5 a6 a7 [] a9 a10) rfl rfl
  rw [st_u3, st_u8, st_u1, st_1, Nat.zero_add] at h
  exact h

lemma am_1_4_3 (k s : ℕ) (o a0 a2 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (addMul 1 4 3 k) (st a0 o a2 [] (rep s) a5 a6 a7 a8 a9 a10) ((k + 4) * s + 1)
      (st a0 (rep (k * s) ++ o) a2 (rep s) [] a5 a6 a7 a8 a9 a10) := by
  have h := addMul_runs (out := 1) (src := 4) (dst := 3) (by decide) (by decide) (by decide)
    k s 0 (st a0 o a2 [] (rep s) a5 a6 a7 a8 a9 a10) rfl rfl
  rw [st_u4, st_u3, st_u1, st_1, Nat.zero_add] at h
  exact h

lemma am_1_8_4 (k s : ℕ) (o a0 a2 a3 a5 a6 a7 a9 a10 : Str) :
    Runs (addMul 1 8 4 k) (st a0 o a2 a3 [] a5 a6 a7 (rep s) a9 a10) ((k + 4) * s + 1)
      (st a0 (rep (k * s) ++ o) a2 a3 (rep s) a5 a6 a7 [] a9 a10) := by
  have h := addMul_runs (out := 1) (src := 8) (dst := 4) (by decide) (by decide) (by decide)
    k s 0 (st a0 o a2 a3 [] a5 a6 a7 (rep s) a9 a10) rfl rfl
  rw [st_u8, st_u4, st_u1, st_1, Nat.zero_add] at h
  exact h

lemma am_1_9_6 (k s : ℕ) (o a0 a2 a3 a4 a5 a7 a8 a10 : Str) :
    Runs (addMul 1 9 6 k) (st a0 o a2 a3 a4 a5 [] a7 a8 (rep s) a10) ((k + 4) * s + 1)
      (st a0 (rep (k * s) ++ o) a2 a3 a4 a5 (rep s) a7 a8 [] a10) := by
  have h := addMul_runs (out := 1) (src := 9) (dst := 6) (by decide) (by decide) (by decide)
    k s 0 (st a0 o a2 a3 a4 a5 [] a7 a8 (rep s) a10) rfl rfl
  rw [st_u9, st_u6, st_u1, st_1, Nat.zero_add] at h
  exact h

end R

end KtHardness
