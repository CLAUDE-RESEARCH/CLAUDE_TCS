import KtHardness.Basic

/-!
# A concrete universal machine

A multi-stack programming language (each instruction is a constant-time operation on the tops of
the stacks, as for multitape Turing machines), with a self-interpretation instruction `eval` and a
clocked version `evalT` of it. Commands have an explicit prefix-free binary encoding `Cmd.enc`. `U` is the resulting universal
machine: on a program string `c.enc ++ w` it runs the command `c` on input `w`.
-/

namespace KtHardness

/-- Commands. Stacks are indexed by natural numbers. -/
inductive Cmd where
  | skip
  | push (r : ℕ) (b : Bool)
  | pop (r : ℕ)
  | seq (c d : Cmd)
  | cond (r : ℕ) (cE c0 c1 : Cmd)
  | loop (r : ℕ) (c : Cmd)
  | eval
  | evalT
  deriving DecidableEq

/-- Memory states: the contents of every stack (head = top). -/
abbrev State := ℕ → Str

/-- Initial state: the input is on stack `0`. -/
def initState (w : Str) : State := fun r => if r = 0 then w else []

/-- Unary encoding of a number. -/
def unary (r : ℕ) : Str := List.replicate r true ++ [false]

lemma unary_inj {r r' : ℕ} {w v : Str} (h : unary r ++ w = unary r' ++ v) : r = r' ∧ w = v := by
  induction r generalizing r' with
  | zero =>
    cases r' with
    | zero => simpa [unary] using h
    | succ r' => simp [unary, List.replicate_succ] at h
  | succ r ih =>
    cases r' with
    | zero => simp [unary, List.replicate_succ] at h
    | succ r' =>
      have h' : unary r ++ w = unary r' ++ v := by
        simpa [unary, List.replicate_succ] using h
      obtain ⟨h1, h2⟩ := ih h'
      exact ⟨by rw [h1], h2⟩

/-- Prefix-free binary encoding of commands. -/
def Cmd.enc : Cmd → Str
  | .skip => [false, false, false]
  | .push r b => [false, false, true] ++ unary r ++ [b]
  | .pop r => [false, true, false] ++ unary r
  | .seq c d => [false, true, true] ++ c.enc ++ d.enc
  | .cond r cE c0 c1 => [true, false, false] ++ unary r ++ cE.enc ++ c0.enc ++ c1.enc
  | .loop r c => [true, false, true] ++ unary r ++ c.enc
  | .eval => [true, true, false]
  | .evalT => [true, true, true]

/-- Unique readability: the encoding of commands is prefix-free. -/
lemma Cmd.enc_inj {c d : Cmd} {w v : Str} (h : c.enc ++ w = d.enc ++ v) : c = d ∧ w = v := by
  induction c generalizing d w v with
  | skip => cases d <;> simp [Cmd.enc] at h ⊢; exact h
  | eval => cases d <;> simp [Cmd.enc] at h ⊢; exact h
  | evalT => cases d <;> simp [Cmd.enc] at h ⊢; exact h
  | push r b =>
    cases d <;> simp [Cmd.enc] at h ⊢
    obtain ⟨h1, h2⟩ := unary_inj h
    simp at h2
    exact ⟨⟨h1, h2.1⟩, h2.2⟩
  | pop r =>
    cases d <;> simp [Cmd.enc] at h ⊢
    exact unary_inj h
  | seq c1 c2 ih1 ih2 =>
    cases d <;> simp [Cmd.enc] at h ⊢
    obtain ⟨h1, h2⟩ := ih1 h
    obtain ⟨h3, h4⟩ := ih2 h2
    exact ⟨⟨h1, h3⟩, h4⟩
  | cond r cE c0 c1 ihE ih0 ih1 =>
    cases d <;> simp [Cmd.enc] at h ⊢
    obtain ⟨h1, h2⟩ := unary_inj h
    obtain ⟨h3, h4⟩ := ihE h2
    obtain ⟨h5, h6⟩ := ih0 h4
    obtain ⟨h7, h8⟩ := ih1 h6
    exact ⟨⟨h1, h3, h5, h7⟩, h8⟩
  | loop r c ih =>
    cases d <;> simp [Cmd.enc] at h ⊢
    obtain ⟨h1, h2⟩ := unary_inj h
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨⟨h1, h3⟩, h4⟩

/-- Parse a program string `c.enc ++ w`. -/
noncomputable def Cmd.parse (s : Str) : Option (Cmd × Str) := by
  classical
  exact if h : ∃ p : Cmd × Str, s = p.1.enc ++ p.2 then some h.choose else none

lemma Cmd.parse_enc (c : Cmd) (w : Str) : Cmd.parse (c.enc ++ w) = some (c, w) := by
  classical
  unfold Cmd.parse
  have h : ∃ p : Cmd × Str, c.enc ++ w = p.1.enc ++ p.2 := ⟨(c, w), rfl⟩
  rw [dif_pos h]
  have h1 := h.choose_spec
  obtain ⟨e1, e2⟩ := Cmd.enc_inj h1
  congr 1
  exact Prod.ext e1.symm e2.symm

lemma Cmd.parse_eq_some {s : Str} {p : Cmd × Str} (h : Cmd.parse s = some p) :
    s = p.1.enc ++ p.2 := by
  classical
  unfold Cmd.parse at h
  split_ifs at h with h1
  · cases h
    exact h1.choose_spec

/-- Result of a run with a clock: discard runs that take more than `K` steps. -/
def clock (K : ℕ) (r : Option (State × ℕ)) : Option (State × ℕ) :=
  r.bind fun p => if p.2 ≤ K then some p else none

/-- Output of the clocked interpreter: `1 y` if the program halts in time with output `y`, and the
empty string otherwise. -/
def evalTOut : Option (State × ℕ) → Str
  | some p => true :: p.1 1
  | none => []

/-- Time charged for the interpreted run of the clocked interpreter with clock `K`. -/
def evalTTime (K : ℕ) : Option (State × ℕ) → ℕ
  | some p => p.2
  | none => K

/-- Step-bounded evaluation: `run T c σ = some (τ, m)` iff `c` started in `σ` halts in state `τ`
after `m ≤ T` steps (see `run_eq_some_iff`). The cost model is:
* `skip`, `push`, `pop` take one step, a test takes one step;
* `eval` interprets stack `0` as a program string `c.enc ++ w`, runs the command `c` on input `w`
  in a fresh memory, empties stack `0` and replaces stack `1` by the output of that run; it costs
  the length of the program string plus the number of steps of the interpreted run plus one;
* `evalT` does the same with the length `K` of stack `2` as a clock: if the interpreted run takes
  more than `K` steps it is aborted (at the cost of `K` steps) and stack `1` becomes empty;
  otherwise stack `1` becomes `1` followed by the output. -/
noncomputable def run : ℕ → Cmd → State → Option (State × ℕ)
  | 0, _, _ => none
  | _ + 1, .skip, σ => some (σ, 1)
  | _ + 1, .push r b, σ => some (Function.update σ r (b :: σ r), 1)
  | _ + 1, .pop r, σ => some (Function.update σ r (σ r).tail, 1)
  | T + 1, .seq c d, σ =>
    (run T c σ).bind fun p => (run T d p.1).bind fun q =>
      if p.2 + q.2 ≤ T + 1 then some (q.1, p.2 + q.2) else none
  | T + 1, .cond r cE c0 c1, σ =>
    match σ r with
    | [] => (run T cE σ).bind fun p => some (p.1, p.2 + 1)
    | false :: _ => (run T c0 σ).bind fun p => some (p.1, p.2 + 1)
    | true :: _ => (run T c1 σ).bind fun p => some (p.1, p.2 + 1)
  | T + 1, .loop r c, σ =>
    if σ r = [] then some (σ, 1)
    else (run T c σ).bind fun p => (run T (.loop r c) p.1).bind fun q =>
      if p.2 + q.2 + 1 ≤ T + 1 then some (q.1, p.2 + q.2 + 1) else none
  | T + 1, .eval, σ =>
    (Cmd.parse (σ 0)).bind fun cw => (run T cw.1 (initState cw.2)).bind fun p =>
      if p.2 + (σ 0).length + 1 ≤ T + 1 then
        some (Function.update (Function.update σ 0 []) 1 (p.1 1), p.2 + (σ 0).length + 1)
      else none
  | T + 1, .evalT, σ =>
    (Cmd.parse (σ 0)).bind fun cw =>
      if evalTTime (σ 2).length (clock (σ 2).length (run T cw.1 (initState cw.2)))
          + (σ 0).length + 1 ≤ T + 1 then
        some (Function.update (Function.update σ 0 []) 1
            (evalTOut (clock (σ 2).length (run T cw.1 (initState cw.2)))),
          evalTTime (σ 2).length (clock (σ 2).length (run T cw.1 (initState cw.2)))
            + (σ 0).length + 1)
      else none

lemma run_pos_le : ∀ (T : ℕ) (c : Cmd) (σ : State) (p : State × ℕ),
    run T c σ = some p → 1 ≤ p.2 ∧ p.2 ≤ T
  | 0, c, σ, p, h => by simp [run] at h
  | T + 1, c, σ, p, h => by
    cases c with
    | skip => simp [run] at h; subst h; simp
    | push r b => simp [run] at h; subst h; simp
    | pop r => simp [run] at h; subst h; simp
    | seq c d =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨p1, h1, p2, h2, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      have := run_pos_le T c σ p1 h1
      simp only; omega
    | cond r cE c0 c1 =>
      simp only [run] at h
      split at h <;>
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p1, h1, h2⟩ := h
        cases h2
        have := run_pos_le T _ σ p1 h1
        simp only; omega
    | loop r c =>
      simp only [run] at h
      split_ifs at h with h0
      · cases h; simp
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p1, h1, p2, h2, h3⟩ := h
        split_ifs at h3 with h4
        cases h3
        simp only; omega
    | eval =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨cw, h1, p2, h2, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      simp only; omega
    | evalT =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨cw, h1, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      simp only; omega

/-- The result of `run` does not depend on the fuel, as long as there is enough of it. -/
lemma run_fuel : ∀ (N T1 T2 : ℕ), T1 ≤ N → T2 ≤ N → ∀ (c : Cmd) (σ : State) (p : State × ℕ),
    run T1 c σ = some p → p.2 ≤ T2 → run T2 c σ = some p
  | 0, T1, T2, h1, h2, c, σ, p, h, hp => by
    obtain rfl : T1 = 0 := by omega
    simp [run] at h
  | N + 1, T1, T2, hT1, hT2, c, σ, p, h, hp => by
    have hpos := run_pos_le T1 c σ p h
    obtain ⟨T1, rfl⟩ : ∃ T, T1 = T + 1 := ⟨T1 - 1, by omega⟩
    obtain ⟨T2, rfl⟩ : ∃ T, T2 = T + 1 := ⟨T2 - 1, by omega⟩
    have ih := fun (T1 T2 : ℕ) (a1 : T1 ≤ N) (a2 : T2 ≤ N) => run_fuel N T1 T2 a1 a2
    cases c with
    | skip => simpa [run] using h
    | push r b => simpa [run] using h
    | pop r => simpa [run] using h
    | seq c d =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨p1, h1, p2, h2, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      have b1 := run_pos_le T1 c σ p1 h1
      have b2 := run_pos_le T1 d p1.1 p2 h2
      simp only at hp
      refine ⟨p1, ih T1 T2 (by omega) (by omega) c σ p1 h1 (by omega), p2,
        ih T1 T2 (by omega) (by omega) d p1.1 p2 h2 (by omega), ?_⟩
      rw [if_pos hp]
    | cond r cE c0 c1 =>
      simp only [run] at h ⊢
      split at h <;>
      · simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨p1, h1, h2⟩ := h
        cases h2
        simp only at hp
        exact ⟨p1, ih T1 T2 (by omega) (by omega) _ σ p1 h1 (by omega), rfl⟩
    | loop r c =>
      simp only [run] at h ⊢
      split_ifs at h ⊢ with h0
      · exact h
      · simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨p1, h1, p2, h2, h3⟩ := h
        split_ifs at h3 with h4
        cases h3
        simp only at hp
        refine ⟨p1, ih T1 T2 (by omega) (by omega) c σ p1 h1 (by omega), p2,
          ih T1 T2 (by omega) (by omega) _ p1.1 p2 h2 (by omega), ?_⟩
        rw [if_pos hp]
    | eval =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨cw, h1, p2, h2, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      simp only at hp
      refine ⟨cw, h1, p2, ih T1 T2 (by omega) (by omega) _ _ p2 h2 (by omega), ?_⟩
      rw [if_pos hp]
    | evalT =>
      simp only [run, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨cw, h1, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      simp only at hp
      -- the clocked inner runs agree
      have key : clock (σ 2).length (run T2 cw.1 (initState cw.2))
          = clock (σ 2).length (run T1 cw.1 (initState cw.2)) := by
        cases hr1 : clock (σ 2).length (run T1 cw.1 (initState cw.2)) with
        | some q =>
          rw [hr1] at hp
          simp only [evalTTime] at hp
          unfold clock at hr1
          rw [Option.bind_eq_some_iff] at hr1
          obtain ⟨q', hq', hq''⟩ := hr1
          split_ifs at hq'' with hK
          cases hq''
          have := ih T1 T2 (by omega) (by omega) _ _ q hq' (by omega)
          unfold clock
          rw [this]
          simp [hK]
        | none =>
          rw [hr1] at hp h4
          simp only [evalTTime] at hp h4
          cases hr2 : clock (σ 2).length (run T2 cw.1 (initState cw.2)) with
          | none => rfl
          | some q =>
            exfalso
            unfold clock at hr2
            rw [Option.bind_eq_some_iff] at hr2
            obtain ⟨q', hq', hq''⟩ := hr2
            split_ifs at hq'' with hK
            cases hq''
            have := ih T2 T1 (by omega) (by omega) _ _ q hq' (by omega)
            unfold clock at hr1
            rw [this] at hr1
            simp [hK] at hr1
      refine ⟨cw, h1, ?_⟩
      rw [key, if_pos hp]

/-- `Exec c σ τ m`: command `c` started in state `σ` halts in state `τ` after `m` steps. See `run`
for an explanation of the cost model. -/
inductive Exec : Cmd → State → State → ℕ → Prop where
  | skip (σ) : Exec .skip σ σ 1
  | push (r b σ) : Exec (.push r b) σ (Function.update σ r (b :: σ r)) 1
  | pop (r σ) : Exec (.pop r) σ (Function.update σ r (σ r).tail) 1
  | seq {c d σ τ ρ m n} : Exec c σ τ m → Exec d τ ρ n → Exec (.seq c d) σ ρ (m + n)
  | condE {r cE c0 c1 σ τ m} : σ r = [] → Exec cE σ τ m → Exec (.cond r cE c0 c1) σ τ (m + 1)
  | cond0 {r cE c0 c1 σ τ m l} : σ r = false :: l → Exec c0 σ τ m →
      Exec (.cond r cE c0 c1) σ τ (m + 1)
  | cond1 {r cE c0 c1 σ τ m l} : σ r = true :: l → Exec c1 σ τ m →
      Exec (.cond r cE c0 c1) σ τ (m + 1)
  | loopE {r c σ} : σ r = [] → Exec (.loop r c) σ σ 1
  | loopS {r c σ τ ρ m n} : σ r ≠ [] → Exec c σ τ m → Exec (.loop r c) τ ρ n →
      Exec (.loop r c) σ ρ (m + n + 1)
  | eval {σ τ w c m} : σ 0 = c.enc ++ w → Exec c (initState w) τ m →
      Exec .eval σ (Function.update (Function.update σ 0 []) 1 (τ 1)) (m + (σ 0).length + 1)
  | evalT {σ w c} : σ 0 = c.enc ++ w →
      Exec .evalT σ
        (Function.update (Function.update σ 0 []) 1
          (evalTOut (run (σ 2).length c (initState w))))
        (evalTTime (σ 2).length (run (σ 2).length c (initState w)) + (σ 0).length + 1)

/-- The semantics is deterministic. -/
lemma Exec.det {c σ τ m} (h : Exec c σ τ m) : ∀ {τ' m'}, Exec c σ τ' m' → τ = τ' ∧ m = m' := by
  induction h with
  | skip σ => intro _ _ h'; cases h'; exact ⟨rfl, rfl⟩
  | push r b σ => intro _ _ h'; cases h'; exact ⟨rfl, rfl⟩
  | pop r σ => intro _ _ h'; cases h'; exact ⟨rfl, rfl⟩
  | seq _ _ ih1 ih2 =>
    intro _ _ h'
    cases h' with
    | seq h1 h2 =>
      obtain ⟨e1, e2⟩ := ih1 h1
      subst e1; subst e2
      obtain ⟨e3, e4⟩ := ih2 h2
      subst e3; subst e4
      exact ⟨rfl, rfl⟩
  | condE hr _ ih =>
    intro _ _ h'
    cases h' with
    | condE _ h1 => obtain ⟨e1, e2⟩ := ih h1; subst e1; subst e2; exact ⟨rfl, rfl⟩
    | cond0 hr' _ => rw [hr] at hr'; cases hr'
    | cond1 hr' _ => rw [hr] at hr'; cases hr'
  | cond0 hr _ ih =>
    intro _ _ h'
    cases h' with
    | condE hr' _ => rw [hr] at hr'; cases hr'
    | cond0 _ h1 => obtain ⟨e1, e2⟩ := ih h1; subst e1; subst e2; exact ⟨rfl, rfl⟩
    | cond1 hr' _ => rw [hr] at hr'; cases hr'
  | cond1 hr _ ih =>
    intro _ _ h'
    cases h' with
    | condE hr' _ => rw [hr] at hr'; cases hr'
    | cond0 hr' _ => rw [hr] at hr'; cases hr'
    | cond1 _ h1 => obtain ⟨e1, e2⟩ := ih h1; subst e1; subst e2; exact ⟨rfl, rfl⟩
  | loopE hr =>
    intro _ _ h'
    cases h' with
    | loopE _ => exact ⟨rfl, rfl⟩
    | loopS hr' _ _ => exact absurd hr hr'
  | loopS hr _ _ ih1 ih2 =>
    intro _ _ h'
    cases h' with
    | loopE hr' => exact absurd hr' hr
    | loopS _ h1 h2 =>
      obtain ⟨e1, e2⟩ := ih1 h1
      subst e1; subst e2
      obtain ⟨e3, e4⟩ := ih2 h2
      subst e3; subst e4
      exact ⟨rfl, rfl⟩
  | eval h0 _ ih =>
    intro _ _ h'
    cases h' with
    | eval h0' h1 =>
      rw [h0] at h0'
      obtain ⟨e1, e2⟩ := Cmd.enc_inj h0'
      subst e1; subst e2
      obtain ⟨e3, e4⟩ := ih h1
      subst e3; subst e4
      exact ⟨rfl, rfl⟩
  | evalT h0 =>
    intro _ _ h'
    cases h' with
    | evalT h0' =>
      rw [h0] at h0'
      obtain ⟨e1, e2⟩ := Cmd.enc_inj h0'
      subst e1; subst e2
      exact ⟨rfl, rfl⟩

lemma clock_run_of_le {K T : ℕ} (hKT : K ≤ T) (c : Cmd) (σ : State) :
    clock K (run T c σ) = run K c σ := by
  cases hr : run K c σ with
  | some p =>
    have h1 := run_pos_le K c σ p hr
    have h2 := run_fuel T K T hKT le_rfl c σ p hr (by omega)
    unfold clock
    rw [h2]
    simp [h1.2]
  | none =>
    cases hr2 : clock K (run T c σ) with
    | none => rfl
    | some q =>
      exfalso
      unfold clock at hr2
      rw [Option.bind_eq_some_iff] at hr2
      obtain ⟨q', hq', hq''⟩ := hr2
      split_ifs at hq'' with hK
      cases hq''
      have := run_fuel T T K le_rfl hKT c σ q hq' hK
      rw [hr] at this
      cases this

lemma clock_run_some {K T : ℕ} {c : Cmd} {σ : State} {p : State × ℕ}
    (h : clock K (run T c σ) = some p) : run K c σ = some p := by
  unfold clock at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨q', hq', hq''⟩ := h
  split_ifs at hq'' with hK
  cases hq''
  exact run_fuel (max T K) T K (le_max_left _ _) (le_max_right _ _) c σ p hq' hK

lemma exec_of_run : ∀ (T : ℕ) (c : Cmd) (σ : State) (p : State × ℕ),
    run T c σ = some p → Exec c σ p.1 p.2
  | 0, c, σ, p, h => by simp [run] at h
  | T + 1, c, σ, p, h => by
    cases c with
    | skip => simp [run] at h; subst h; exact .skip σ
    | push r b => simp [run] at h; subst h; exact .push r b σ
    | pop r => simp [run] at h; subst h; exact .pop r σ
    | seq c d =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨p1, h1, p2, h2, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      exact .seq (exec_of_run T c σ p1 h1) (exec_of_run T d p1.1 p2 h2)
    | cond r cE c0 c1 =>
      simp only [run] at h
      split at h
      · rename_i hr
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p1, h1, h2⟩ := h
        cases h2
        exact .condE hr (exec_of_run T _ σ p1 h1)
      · rename_i hr
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p1, h1, h2⟩ := h
        cases h2
        exact .cond0 hr (exec_of_run T _ σ p1 h1)
      · rename_i hr
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p1, h1, h2⟩ := h
        cases h2
        exact .cond1 hr (exec_of_run T _ σ p1 h1)
    | loop r c =>
      simp only [run] at h
      split_ifs at h with h0
      · cases h; exact .loopE h0
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p1, h1, p2, h2, h3⟩ := h
        split_ifs at h3 with h4
        cases h3
        exact .loopS h0 (exec_of_run T c σ p1 h1) (exec_of_run T _ p1.1 p2 h2)
    | eval =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨cw, h1, p2, h2, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      exact .eval (Cmd.parse_eq_some h1) (exec_of_run T _ _ p2 h2)
    | evalT =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨cw, h1, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      have key : clock (σ 2).length (run T cw.1 (initState cw.2))
          = run (σ 2).length cw.1 (initState cw.2) := by
        cases hr : clock (σ 2).length (run T cw.1 (initState cw.2)) with
        | some q => exact (clock_run_some hr).symm
        | none =>
          rw [hr] at h4
          simp only [evalTTime] at h4
          rw [← hr]
          exact clock_run_of_le (by omega) _ _
      rw [key]
      exact .evalT (Cmd.parse_eq_some h1)

lemma run_of_exec {c : Cmd} {σ τ : State} {m : ℕ} (h : Exec c σ τ m) :
    run m c σ = some (τ, m) := by
  induction h with
  | skip σ => simp [run]
  | push r b σ => simp [run]
  | pop r σ => simp [run]
  | @seq c d σ τ ρ m n h1 h2 ih1 ih2 =>
    have b1 := run_pos_le m c σ _ ih1
    have b2 := run_pos_le n d τ _ ih2
    simp only at b1 b2
    obtain ⟨T, hT⟩ : ∃ T, m + n = T + 1 := ⟨m + n - 1, by omega⟩
    rw [hT]
    simp only [run, Option.bind_eq_some_iff]
    refine ⟨(τ, m), run_fuel T m T (by omega) le_rfl c σ _ ih1 (by simp only; omega), (ρ, n),
      run_fuel T n T (by omega) le_rfl d τ _ ih2 (by simp only; omega), ?_⟩
    simp only [hT, le_refl, if_true]
  | @condE r cE c0 c1 σ τ m hr h1 ih =>
    simp only [run, hr, ih, Option.bind_some]
  | @cond0 r cE c0 c1 σ τ m l hr h1 ih =>
    simp only [run, hr, ih, Option.bind_some]
  | @cond1 r cE c0 c1 σ τ m l hr h1 ih =>
    simp only [run, hr, ih, Option.bind_some]
  | loopE hr => simp [run, hr]
  | @loopS r c σ τ ρ m n hr h1 h2 ih1 ih2 =>
    have b1 := run_pos_le m c σ _ ih1
    have b2 := run_pos_le n _ τ _ ih2
    simp only at b1 b2
    simp only [run, hr, if_false, Option.bind_eq_some_iff]
    refine ⟨(τ, m), run_fuel (m + n) m (m + n) (by omega) le_rfl c σ _ ih1 (by simp only; omega),
      (ρ, n), run_fuel (m + n) n (m + n) (by omega) le_rfl _ τ _ ih2 (by simp only; omega), ?_⟩
    simp
  | @eval σ τ w c m h0 h1 ih =>
    simp only [run, Option.bind_eq_some_iff]
    refine ⟨(c, w), by rw [h0]; exact Cmd.parse_enc c w, (τ, m),
      run_fuel (m + (σ 0).length) m (m + (σ 0).length) (by omega) le_rfl _ _ _ ih
        (by simp only; omega), ?_⟩
    simp
  | @evalT σ w c h0 =>
    simp only [run, Option.bind_eq_some_iff]
    refine ⟨(c, w), by rw [h0]; exact Cmd.parse_enc c w, ?_⟩
    have key : clock (σ 2).length (run (evalTTime (σ 2).length
          (run (σ 2).length c (initState w)) + (σ 0).length) c (initState w))
        = run (σ 2).length c (initState w) := by
      cases hr : run (σ 2).length c (initState w) with
      | none =>
        simp only [evalTTime]
        rw [clock_run_of_le (by omega), hr]
      | some p =>
        simp only [evalTTime]
        have b := run_pos_le _ _ _ _ hr
        have h2 := run_fuel (max (σ 2).length (p.2 + (σ 0).length)) (σ 2).length
          (p.2 + (σ 0).length) (le_max_left _ _) (le_max_right _ _) _ _ p hr (by omega)
        unfold clock
        rw [h2]
        simp [b.2]
    simp only [key]
    simp

/-- `run` is a step-indexed version of `Exec`. -/
theorem run_eq_some_iff {T : ℕ} {c : Cmd} {σ : State} {p : State × ℕ} :
    run T c σ = some p ↔ Exec c σ p.1 p.2 ∧ p.2 ≤ T := by
  constructor
  · intro h
    exact ⟨exec_of_run T c σ p h, (run_pos_le T c σ p h).2⟩
  · rintro ⟨h, hT⟩
    exact run_fuel T p.2 T hT le_rfl c σ p (run_of_exec h) hT

/-- The machine given by a command: run it on the program string as input, output on stack 1. -/
def Cmd.machine (c : Cmd) : Machine where
  out p t x := ∃ τ m, Exec c (initState p) τ m ∧ m ≤ t ∧ τ 1 = x
  det := by
    rintro p t t' x y ⟨τ, m, h, -, rfl⟩ ⟨τ', m', h', -, rfl⟩
    rw [(h.det h').1]
  mono := by
    rintro p t t' x ⟨τ, m, h, hm, hx⟩ htt
    exact ⟨τ, m, h, hm.trans htt, hx⟩

/-- The universal machine: on `c.enc ++ w`, run the command `c` on input `w`. The time is the
number of steps of the described computation. -/
def U : Machine where
  out p t x := ∃ c w τ m, p = Cmd.enc c ++ w ∧ Exec c (initState w) τ m ∧ m ≤ t ∧ τ 1 = x
  det := by
    rintro p t t' x y ⟨c, w, τ, m, hp, h, -, rfl⟩ ⟨c', w', τ', m', hp', h', -, rfl⟩
    obtain ⟨e1, e2⟩ := Cmd.enc_inj (hp.symm.trans hp')
    subst e1; subst e2
    rw [(h.det h').1]
  mono := by
    rintro p t t' x ⟨c, w, τ, m, hp, h, hm, hx⟩ htt
    exact ⟨c, w, τ, m, hp, h, hm.trans htt, hx⟩

theorem Kt_U_le_of_exec {c : Cmd} {w x : Str} {τ : State} {m t : ℕ}
    (h : Exec c (initState w) τ m) (hm : m ≤ t) (hx : τ 1 = x) :
    Kt U t x ≤ ((c.enc.length + w.length : ℕ) : ℕ∞) := by
  rw [Kt_le_iff]
  exact ⟨c.enc ++ w, ⟨c, w, τ, m, rfl, h, hm, hx⟩, by simp⟩

/-- **Invariance.** `U` is additively optimal among all commands, with no time overhead. -/
theorem Kt_U_le_machine (c : Cmd) (t : ℕ) (x : Str) :
    Kt U t x ≤ Kt c.machine t x + (c.enc.length : ℕ∞) := by
  by_cases htop : Kt c.machine t x = ⊤
  · rw [htop]; simp
  · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨p, ⟨τ, m, h, hm, hx⟩, hlen⟩ := Kt_le_iff.mp (le_of_eq hs.symm)
    refine (Kt_U_le_of_exec h hm hx).trans ?_
    rw [← hs]
    have : c.enc.length + p.length ≤ s + c.enc.length := by omega
    exact_mod_cast this

/-- `U` is itself realised by the command `eval`, up to the cost of reading the program. -/
theorem eval_realises_U {p x : Str} {t : ℕ} (h : U.out p t x) :
    Cmd.eval.machine.out p (t + p.length + 1) x := by
  obtain ⟨c, w, τ, m, hp, h, hm, hx⟩ := h
  refine ⟨_, _, Exec.eval (σ := initState p) (by simpa [initState] using hp) h, ?_, ?_⟩
  · simp [initState]; omega
  · simp [hx]

/-! ### Loop-free commands -/

/-- Commands without loops and interpretation. -/
def Cmd.Plain : Cmd → Prop
  | .skip => True
  | .push _ _ => True
  | .pop _ => True
  | .seq c d => c.Plain ∧ d.Plain
  | .cond _ cE c0 c1 => cE.Plain ∧ c0.Plain ∧ c1.Plain
  | .loop _ _ => False
  | .eval => False
  | .evalT => False

instance Cmd.decPlain : (c : Cmd) → Decidable c.Plain
  | .skip => isTrue trivial
  | .push _ _ => isTrue trivial
  | .pop _ => isTrue trivial
  | .seq c d => @instDecidableAnd _ _ (Cmd.decPlain c) (Cmd.decPlain d)
  | .cond _ cE c0 c1 =>
    @instDecidableAnd _ _ (Cmd.decPlain cE)
      (@instDecidableAnd _ _ (Cmd.decPlain c0) (Cmd.decPlain c1))
  | .loop _ _ => isFalse id
  | .eval => isFalse id
  | .evalT => isFalse id

/-- Effect of a loop-free command. -/
def Cmd.run : Cmd → State → State
  | .skip, σ => σ
  | .push r b, σ => Function.update σ r (b :: σ r)
  | .pop r, σ => Function.update σ r (σ r).tail
  | .seq c d, σ => d.run (c.run σ)
  | .cond r cE c0 c1, σ =>
    match σ r with
    | [] => cE.run σ
    | false :: _ => c0.run σ
    | true :: _ => c1.run σ
  | .loop _ _, σ => σ
  | .eval, σ => σ
  | .evalT, σ => σ

/-- Upper bound on the running time of a loop-free command. -/
def Cmd.size : Cmd → ℕ
  | .skip => 1
  | .push _ _ => 1
  | .pop _ => 1
  | .seq c d => c.size + d.size
  | .cond _ cE c0 c1 => max cE.size (max c0.size c1.size) + 1
  | .loop _ c => c.size + 1
  | .eval => 1
  | .evalT => 1

/-- `Runs c σ T τ`: `c` halts from `σ` in state `τ` within `T` steps. -/
def Runs (c : Cmd) (σ : State) (T : ℕ) (τ : State) : Prop := ∃ m, m ≤ T ∧ Exec c σ τ m

lemma Runs.mono {c σ T T' τ} (h : Runs c σ T τ) (hT : T ≤ T') : Runs c σ T' τ := by
  obtain ⟨m, hm, he⟩ := h
  exact ⟨m, hm.trans hT, he⟩

lemma Runs.seq {c d σ τ ρ T T'} (h : Runs c σ T τ) (h' : Runs d τ T' ρ) :
    Runs (.seq c d) σ (T + T') ρ := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨m', hm', he'⟩ := h'
  exact ⟨m + m', Nat.add_le_add hm hm', .seq he he'⟩

lemma Runs.loopE {r c σ} (h : σ r = []) : Runs (.loop r c) σ 1 σ := ⟨1, le_rfl, .loopE h⟩

lemma Runs.loopS {r c σ τ ρ T T'} (hr : σ r ≠ []) (h : Runs c σ T τ)
    (h' : Runs (.loop r c) τ T' ρ) : Runs (.loop r c) σ (T + T' + 1) ρ := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨m', hm', he'⟩ := h'
  exact ⟨m + m' + 1, by omega, .loopS hr he he'⟩

lemma Runs.condE {r cE c0 c1 σ τ T} (hr : σ r = []) (h : Runs cE σ T τ) :
    Runs (.cond r cE c0 c1) σ (T + 1) τ := by
  obtain ⟨m, hm, he⟩ := h
  exact ⟨m + 1, by omega, .condE hr he⟩

lemma Runs.cond0 {r cE c0 c1 σ τ T l} (hr : σ r = false :: l) (h : Runs c0 σ T τ) :
    Runs (.cond r cE c0 c1) σ (T + 1) τ := by
  obtain ⟨m, hm, he⟩ := h
  exact ⟨m + 1, by omega, .cond0 hr he⟩

lemma Runs.cond1 {r cE c0 c1 σ τ T l} (hr : σ r = true :: l) (h : Runs c1 σ T τ) :
    Runs (.cond r cE c0 c1) σ (T + 1) τ := by
  obtain ⟨m, hm, he⟩ := h
  exact ⟨m + 1, by omega, .cond1 hr he⟩

lemma Runs.plain {c : Cmd} (hc : c.Plain) (σ : State) : Runs c σ c.size (c.run σ) := by
  induction c generalizing σ with
  | skip => exact ⟨1, le_rfl, .skip σ⟩
  | push r b => exact ⟨1, le_rfl, .push r b σ⟩
  | pop r => exact ⟨1, le_rfl, .pop r σ⟩
  | seq c d ihc ihd => exact (ihc hc.1 σ).seq (ihd hc.2 _)
  | cond r cE c0 c1 ihE ih0 ih1 =>
    simp only [Cmd.run, Cmd.size]
    cases hr : σ r with
    | nil => exact (Runs.condE hr (ihE hc.1 σ)).mono (by simp)
    | cons b l =>
      cases b with
      | false => exact (Runs.cond0 hr (ih0 hc.2.1 σ)).mono (by simp)
      | true => exact (Runs.cond1 hr (ih1 hc.2.2 σ)).mono (by simp)
  | loop r c _ => exact absurd hc id
  | eval => exact absurd hc id
  | evalT => exact absurd hc id

lemma Runs.plain' {c : Cmd} (hc : c.Plain) {σ τ : State} (h : c.run σ = τ) {T : ℕ}
    (hT : c.size ≤ T) : Runs c σ T τ := by
  subst h
  exact (Runs.plain hc σ).mono hT

end KtHardness
