import KtHardness.VBMain
import KtHardness.LowOrder
import KtHardness.Query

/-!
# Summary of the main results

* Theorem A. `exists_universal_MINKT_NPComplete`: there is a universal machine with linear time
  overhead, given by an explicit program, for which `MINKT` is NP-complete under deterministic
  many-one reductions. `NP_hardness_time_gap`: for suitable efficient universal machines it is
  NP-hard to approximate `K^t`, even with an arbitrary polynomial gap between the time bounds of
  the yes- and no-instances and an almost linear gap between the complexities.
  `machine_dependence` contrasts this with a universal machine with linear time overhead for which
  the same problem is trivial.
* Theorem B. `NP_hardness_additive_all_times` (in `VBMain`): approximating `K^t_V` within a small
  polynomial additive error is NP-hard for *every* time bound `t` simultaneously, for a machine `V`
  that is universal up to an additive `O(|x|^{1/g})`. (`Perturbation.Kt_eq` in `LowOrder` is an exact
  formula of the same flavour for abstract machines.)
* Theorem C. `thr_xor_lower_bound_efficient`: unconditional exponential lower bounds for
  approximating `K^t` by thresholds of parities, for every efficient universal machine, with
  corollaries for threshold degree and unbounded-error query complexity.
* Theorem D. `time_lower_bound_universal` (in `TimeLB`): unconditional running time lower bounds, for
  every universal machine with linear time overhead.
* Theorem E. `sign_rank_lower_bound_efficient`, `sign_rank_MINKT_exponential` (in `UnboundedError`):
  unconditional exponential sign-rank lower bounds, for every efficient universal machine, with the
  corollaries `unbounded_error_communication_lower_bound` and `threshold_circuit_lower_bound` (in
  `Communication`); `one_bit_protocol` (in `Sharpness`) shows that the threshold is sharp.
* Theorem F. `MCSP_sign_rank`, `MCSP_threshold_circuits` (in `MCSP`): the same bounds for circuit size.
* Consequences for P versus NP are in `Consequences`.

*Time overhead.* Time is measured in steps of the multi-stack language, whose instruction `eval`
interprets a program without slowdown (it is charged the number of interpreted steps plus the length
of the program). "Linear time overhead" is relative to this measure: it is the usual convention that
`K^t` counts the steps of the described program, not those of the universal machine simulating it.
-/

namespace KtHardness

open P

/-! ### Efficient universal machines -/

/-- `V` is an efficient universal machine: it simulates every command with a constant overhead
in program length and a polynomial overhead in time. -/
def EfficientUniversal (V : Machine) : Prop :=
  ∀ c : Cmd, ∃ (k : ℕ) (p : ℕ → ℕ), PolyBdd p ∧ ∀ (t s : ℕ) (x : Str),
    Kt c.machine t x ≤ (s : ℕ∞) → Kt V (p (t + x.length + s)) x ≤ ((s + k : ℕ) : ℕ∞)

lemma delayTime_mono (κ e : ℕ) {l l' : ℕ} (h : l ≤ l') :
    V.delayTime κ e l ≤ V.delayTime κ e l' := by
  unfold V.delayTime
  have h1 : (l + 1) ^ e ≤ (l' + 1) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : l ^ e ≤ l' ^ e := Nat.pow_le_pow_left h e
  have h3 : 16 * e * (l + 1) ^ e ≤ 16 * e * (l' + 1) ^ e := Nat.mul_le_mul_left _ h1
  have h4 : (κ + 3) * l ^ e ≤ (κ + 3) * l' ^ e := Nat.mul_le_mul_left _ h2
  omega

lemma delayTime_polyBdd (κ e : ℕ) : PolyBdd (V.delayTime κ e) := by
  unfold V.delayTime
  repeat first
    | with_reducible exact PolyBdd.id
    | with_reducible exact PolyBdd.const _
    | with_reducible refine PolyBdd.add ?_ ?_
    | with_reducible refine PolyBdd.mul ?_ ?_
    | with_reducible refine PolyBdd.pow ?_ _

/-- The machines `V_{g,κ,e}` are efficient universal machines. -/
theorem VM_efficientUniversal (g κ e : ℕ) : EfficientUniversal (VM g κ e) := by
  intro c
  refine ⟨c.enc.length + 1, fun n => n + (c.enc.length + (V.delayTime κ e n + 3)), ?_, ?_⟩
  · exact PolyBdd.id.add ((PolyBdd.const _).add ((delayTime_polyBdd κ e).add (PolyBdd.const _)))
  · intro t s x h
    have h1 : Kt U t x ≤ ((s + c.enc.length : ℕ) : ℕ∞) := by
      refine (Kt_U_le_machine c t x).trans ?_
      calc Kt c.machine t x + (c.enc.length : ℕ∞) ≤ (s : ℕ∞) + (c.enc.length : ℕ∞) := by gcongr
        _ = ((s + c.enc.length : ℕ) : ℕ∞) := by push_cast; rfl
    have h2 := V.Kt_V_le_Kt_U g κ e h1
    refine (Kt_mono_time ?_ x).trans (h2.trans (le_of_eq (by rw [Nat.add_assoc])))
    have h3 := delayTime_mono κ e (show x.length ≤ t + x.length + s by omega)
    dsimp only
    omega

/-- `V` is a universal machine with *linear* time overhead: it simulates every command with a
constant overhead in program length and a constant factor (plus an additive constant) in
`t + |x| + s`. Time is measured in steps of the described programs (see the note above on `eval`). -/
def LinearTimeUniversal (V : Machine) : Prop :=
  ∃ C : ℕ, ∀ c : Cmd, ∃ k : ℕ, ∀ (t s : ℕ) (x : Str),
    Kt c.machine t x ≤ (s : ℕ∞) → Kt V (C * (t + x.length + s) + k) x ≤ ((s + k : ℕ) : ℕ∞)

/-- The machines `V_{g,κ,1}` have linear time overhead. -/
theorem VM_linearTimeUniversal (g κ : ℕ) : LinearTimeUniversal (VM g κ 1) := by
  refine ⟨κ + 31, fun c => ⟨c.enc.length + 30, ?_⟩⟩
  intro t s x h
  have h1 : Kt U t x ≤ ((s + c.enc.length : ℕ) : ℕ∞) := by
    refine (Kt_U_le_machine c t x).trans ?_
    calc Kt c.machine t x + (c.enc.length : ℕ∞) ≤ (s : ℕ∞) + (c.enc.length : ℕ∞) := by gcongr
      _ = ((s + c.enc.length : ℕ) : ℕ∞) := by push_cast; rfl
  have h2 := V.Kt_V_le_Kt_U g κ 1 h1
  refine (Kt_mono_time ?_ x).trans (h2.trans ?_)
  · unfold V.delayTime
    rw [pow_one, pow_one]
    have e1 : (κ + 31) * (t + x.length + s)
        = κ * t + 31 * t + (κ * x.length + 31 * x.length) + (κ * s + 31 * s) := by ring
    have e2 : (κ + 3) * x.length = κ * x.length + 3 * x.length := by ring
    rw [e1, e2]
    have := Nat.zero_le (κ * t)
    have := Nat.zero_le (κ * s)
    omega
  · have h3 : s + c.enc.length + 1 ≤ s + (c.enc.length + 30) := by omega
    exact_mod_cast h3

/-! ### Theorem A -/

/-- NP-completeness under deterministic polynomial-time many-one reductions. -/
def NPComplete (A : Set Str) : Prop := InNP A ∧ NPHard A

/-- **Theorem A (exact version).** There is a universal machine with linear time overhead, given by
an explicit command, for which `MINKT` is NP-complete under deterministic polynomial-time many-one
reductions. -/
theorem exists_universal_MINKT_NPComplete :
    ∃ V : Cmd, LinearTimeUniversal V.machine ∧ EfficientUniversal V.machine ∧
      NPComplete (MINKT V.machine) :=
  ⟨V.vCmd 1 82 1, VM_linearTimeUniversal 1 82, VM_efficientUniversal 1 82 1,
    MINKT_inNP _, MINKT_NPHard_concrete⟩

/-- **Theorem A (gap version).** Let `g ≥ 1`, `e ≥ 1` and `κ ≥ 16g + 66`. There is an efficient
universal machine `V` such that for every `L ∈ NP` there are polynomial-time computable `s` and `x`
with `|z| ≤ |x|`, `s < |x| + 2` and `s ≤ 4 |x|^{1/g}`, and
* `z ∈ L  →  K_V^{(16g+66)|x|}(x) ≤ s`;
* `z ∉ L  →  K_V^{κ|x|^e}(x) ≥ |x| + 2`.
(Every string satisfies `K_V^{8|x|+6}(x) ≤ |x| + 2`.) Note that for these `x` and these time bounds
no program of `V` in universal mode prints `x` in time: hardness concerns time bounds below the
simulation overhead of `V`, which depends on `κ` and `e`. -/
theorem NP_hardness_time_gap (g κ e : ℕ) (hg : 1 ≤ g) (_he : 1 ≤ e) (_hκ : 16 * g + 66 ≤ κ) :
    ∃ V : Cmd, EfficientUniversal V.machine ∧ (e = 1 → LinearTimeUniversal V.machine) ∧
      (∀ x, Kt V.machine (8 * x.length + 6) x ≤ ((x.length + 2 : ℕ) : ℕ∞)) ∧
      ∀ L, InNP L → ∃ (s : Str → ℕ) (x : Str → Str),
        PolyTime (fun z => unary (s z) ++ x z) ∧
        ∀ z, (z.length ≤ (x z).length ∧ s z < (x z).length + 2 ∧
            s z ^ g ≤ 4 ^ g * (x z).length) ∧
          (z ∈ L → Kt V.machine ((16 * g + 66) * (x z).length) (x z) ≤ (s z : ℕ∞)) ∧
          (z ∉ L → (((x z).length + 2 : ℕ) : ℕ∞) ≤
            Kt V.machine (κ * (x z).length ^ e) (x z)) := by
  refine ⟨V.vCmd g κ e, VM_efficientUniversal g κ e, ?_, V.Kt_V_le_length g κ e, ?_⟩
  · rintro rfl; exact VM_linearTimeUniversal g κ
  rintro L ⟨v, a, d, a', d', hv, hL⟩
  refine ⟨R.redS v a d a' d', R.redX g v a d a' d', R.red_polyTime g v a d a' d', fun z =>
    ⟨⟨length_le_redX g v a d a' d' z, redS_lt g hg v a d a' d' z, R.redS_le g v a d a' d' z⟩,
      ?_, ?_⟩⟩
  · intro hz
    exact V.core_yes g κ e (hv z) le_rfl ((hL z).mp hz)
  · intro hz
    refine le_iInf ?_
    rintro ⟨q, hq⟩
    rcases V.fast_lane_inv g κ e (v := v) (z := z) (m := (z.length + a) ^ d)
      (M := (z.length + a') ^ d') le_rfl hq with h | h
    · show (((R.redX g v a d a' d' z).length + 2 : ℕ) : ℕ∞) ≤ (q.length : ℕ∞)
      rw [h]; rfl
    · exact absurd ((hL z).mpr h) hz

/-- The gap version is a genuine hardness statement: whenever `L` has maps `s`, `x` as in
`NP_hardness_time_gap`, it many-one reduces to `MINKTfix V (n ↦ (16g+66) n)`. -/
theorem gap_gives_reduction {V : Machine} {g κ e : ℕ} (he : 1 ≤ e) (hκ : 16 * g + 66 ≤ κ)
    {L : Set Str} {s : Str → ℕ} {x : Str → Str}
    (hpoly : PolyTime (fun z => unary (s z) ++ x z)) (hs : ∀ z, s z < (x z).length + 2)
    (hyes : ∀ z ∈ L, Kt V ((16 * g + 66) * (x z).length) (x z) ≤ (s z : ℕ∞))
    (hno : ∀ z ∉ L, (((x z).length + 2 : ℕ) : ℕ∞) ≤ Kt V (κ * (x z).length ^ e) (x z)) :
    ∃ f, PolyTime f ∧ ∀ z, z ∈ L ↔ f z ∈ MINKTfix V fun n => (16 * g + 66) * n := by
  refine ⟨_, hpoly, fun z => ?_⟩
  rw [mem_MINKTfix]
  constructor
  · intro hz; exact hyes z hz
  · intro hK
    by_contra hz
    have h1 := hno z hz
    have hle : (16 * g + 66) * (x z).length ≤ κ * (x z).length ^ e := by
      rcases Nat.eq_zero_or_pos (x z).length with h0 | h0
      · rw [h0]; simp
      · have h2 : (x z).length ≤ (x z).length ^ e := Nat.le_self_pow (by omega) _
        exact Nat.mul_le_mul hκ h2
    have h3 := (h1.trans (Kt_mono_time hle (x z))).trans hK
    have h4 : (x z).length + 2 ≤ s z := by exact_mod_cast h3
    have := hs z
    omega

/-- The machines `W_{κ,1}` have linear time overhead. -/
theorem W_linearTimeUniversal (κ : ℕ) : LinearTimeUniversal (V.wCmd κ 1).machine := by
  refine ⟨κ + 31, fun c => ⟨c.enc.length + 30, ?_⟩⟩
  intro t s x h
  have h1 : Kt U t x ≤ ((s + c.enc.length : ℕ) : ℕ∞) := by
    refine (Kt_U_le_machine c t x).trans ?_
    calc Kt c.machine t x + (c.enc.length : ℕ∞) ≤ (s : ℕ∞) + (c.enc.length : ℕ∞) := by gcongr
      _ = ((s + c.enc.length : ℕ) : ℕ∞) := by push_cast; rfl
  have h2 := V.Kt_W_le_Kt_U κ 1 h1
  refine (Kt_mono_time ?_ x).trans (h2.trans ?_)
  · unfold V.delayTime
    rw [pow_one, pow_one]
    have e1 : (κ + 31) * (t + x.length + s)
        = κ * t + 31 * t + (κ * x.length + 31 * x.length) + (κ * s + 31 * s) := by ring
    have e2 : (κ + 3) * x.length = κ * x.length + 3 * x.length := by ring
    rw [e1, e2]
    have := Nat.zero_le (κ * t)
    have := Nat.zero_le (κ * s)
    omega
  · have h3 : s + c.enc.length + 1 ≤ s + (c.enc.length + 30) := by omega
    exact_mod_cast h3

/-- **Machine dependence.** For every time bound `t(n) = C n` with `C ≥ 82` there are two universal
machines `V` and `W` with linear time overhead such that deciding `K_V^{C|x|}(x) ≤ s` is NP-hard,
while `K_W^{C|x|}(x) = |x| + 2` for every nonempty `x`. -/
theorem machine_dependence (C : ℕ) (hC : 82 ≤ C) :
    ∃ V W : Cmd, LinearTimeUniversal V.machine ∧ LinearTimeUniversal W.machine ∧
      NPHard (MINKTfix V.machine fun n => C * n) ∧
      ∀ x : Str, x ≠ [] → Kt W.machine (C * x.length) x = ((x.length + 2 : ℕ) : ℕ∞) := by
  refine ⟨V.vCmd 1 C 1, V.wCmd C 1, VM_linearTimeUniversal 1 C, W_linearTimeUniversal C, ?_, ?_⟩
  · refine MINKTfix_NPHard 1 C 1 le_rfl (fun n => C * n) (fun n => ?_) (fun n => ?_)
    · have h1 : V.cg 1 = 82 := rfl
      rw [h1]
      exact Nat.mul_le_mul_right n hC
    · rw [pow_one]
  · intro x hx
    have hpos : 1 ≤ x.length := List.length_pos_iff.mpr hx
    refine V.Kt_W_eq C 1 hx ?_ (by rw [pow_one])
    have h1 : 82 * x.length ≤ C * x.length := Nat.mul_le_mul_right _ hC
    omega

/-! ### Theorem C for all efficient universal machines -/

/-- **Theorem C.** Let `V` be any efficient universal machine. There are a constant `c` and a
polynomially bounded `T` such that for all `0 < k ≤ n`, all time bounds `t ≥ T(n)`, every decompressor
`D` (computable or not) and every real combination `f` of parities with masks in `𝒮`, where
`#𝒮 * n < 2^k`: it is not the case that `f < 0` on all `x` with `K_V^t(x) ≤ 2k + 2 log n + c` and
`f > 0` on all `x` with `K_D(x) ≥ n - k`. -/
theorem thr_xor_lower_bound_efficient (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k n t : ℕ}, k ≠ 0 → k ≤ n → T n ≤ t →
      ∀ (D : Decompressor) (𝒮 : Finset (Fin n → ZMod 2)), 𝒮.card * n < 2 ^ k →
      ∀ f ∈ paritySpan 𝒮,
        ¬ ((∀ x, Kt V t (toStr x) ≤ ((2 * k + 2 * Nat.log 2 n + c : ℕ) : ℕ∞) → f x < 0) ∧
           (∀ x, ((n - k : ℕ) : ℕ∞) ≤ KD D (toStr x) → 0 < f x)) := by
  obtain ⟨κ, p, ⟨a, d, hp⟩, hsim⟩ := hV P.lfsrCmd
  refine ⟨3 + κ, fun n => (40 * (n + 1) * (n + n + 1) + n + (2 * n + 2 * n + 3) + a) ^ d, ?_, ?_⟩
  · refine PolyBdd.pow ?_ d
    repeat first
      | with_reducible exact PolyBdd.id
      | with_reducible exact PolyBdd.const _
      | with_reducible refine PolyBdd.add ?_ ?_
      | with_reducible refine PolyBdd.mul ?_ ?_
  · intro k n t hk hkn ht D 𝒮 h𝒮 f hf
    refine thr_xor_lower_bound_abstract hk hkn V t _ ?_ D 𝒮 h𝒮 f hf
    intro g s hg hs
    obtain ⟨τ, ⟨m, hm, hex⟩, hout⟩ := P.lfsrCmd_runs n g s (hg.trans hs.symm)
    have hlen := P.lfsrInput_length n g s (hg.trans hs.symm)
    have h1 : Kt P.lfsrCmd.machine (40 * (n + 1) * (n + g.length + 1)) (lfsr g n s) ≤
        ((2 * k + 2 * Nat.log 2 n + 3 : ℕ) : ℕ∞) := by
      rw [Kt_le_iff]
      exact ⟨P.lfsrInput n g s, ⟨τ, m, hex, hm, hout⟩, by rw [← hg]; exact hlen⟩
    have h2 := hsim _ _ _ h1
    refine (Kt_mono_time ?_ _).trans (h2.trans (le_of_eq (by rw [Nat.add_assoc])))
    refine le_trans ((hp _).trans (Nat.pow_le_pow_left ?_ d)) ht
    rw [lfsr_length, hg]
    have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have h3 : 40 * (n + 1) * (n + k + 1) ≤ 40 * (n + 1) * (n + n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- Specialisation of Theorem C to `n = 4k` and the concrete universal machine `U`: fewer than
`2^{n/4} / n` parities do not suffice to separate `K_U^t(x) ≤ n/2 + 2 log n + 903`, `t = O(n^2)`,
from `K_D(x) ≥ 3n/4`. -/
theorem thr_xor_lower_bound_quarter {k : ℕ} (hk : k ≠ 0) (D : Decompressor)
    (𝒮 : Finset (Fin (4 * k) → ZMod 2)) (h𝒮 : 𝒮.card * (4 * k) < 2 ^ k)
    (f : (Fin (4 * k) → ZMod 2) → ℝ) (hf : f ∈ paritySpan 𝒮) :
    ¬ ((∀ x, Kt U (40 * (4 * k + 1) * (4 * k + k + 1)) (toStr x) ≤
            ((2 * k + 2 * Nat.log 2 (4 * k) + 903 : ℕ) : ℕ∞) → f x < 0) ∧
       (∀ x, ((3 * k : ℕ) : ℕ∞) ≤ KD D (toStr x) → 0 < f x)) := by
  have h := thr_xor_lower_bound hk (show k ≤ 4 * k by omega) D 𝒮 h𝒮 f hf
  have e : 4 * k - k = 3 * k := by omega
  rw [e] at h
  exact h

/-! ### Corollaries of Theorem C for all efficient universal machines -/

/-- Threshold degree, for every efficient universal machine. -/
theorem threshold_degree_lower_bound_efficient (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k n d t : ℕ}, k ≠ 0 → k ≤ n → T n ≤ t →
      (∑ i ∈ Finset.range (d + 1), n.choose i) * n < 2 ^ k →
      ∀ (D : Decompressor) (P : MvPolynomial (Fin n) ℝ), P.totalDegree ≤ d →
        ¬ ((∀ x, Kt V t (toStr x) ≤ ((2 * k + 2 * Nat.log 2 n + c : ℕ) : ℕ∞) →
              polyFun P x < 0) ∧
           (∀ x, ((n - k : ℕ) : ℕ∞) ≤ KD D (toStr x) → 0 < polyFun P x)) := by
  obtain ⟨c, T, hT, h⟩ := thr_xor_lower_bound_efficient V hV
  refine ⟨c, T, hT, fun {k n d t} hk hkn ht hd D P hP => ?_⟩
  exact h hk hkn ht D (lowMasks n d)
    (lt_of_le_of_lt (Nat.mul_le_mul_right n (card_lowMasks_le n d)) hd) _ (polyFun_mem_lowDeg P hP)

/-- Unbounded-error query complexity, for every efficient universal machine. -/
theorem unbounded_error_query_lower_bound_efficient (V : Machine) (hV : EfficientUniversal V) :
    ∃ (c : ℕ) (T : ℕ → ℕ), PolyBdd T ∧ ∀ {k n d t : ℕ}, k ≠ 0 → k ≤ n → T n ≤ t →
      (∑ i ∈ Finset.range (d + 1), n.choose i) * n < 2 ^ k →
      ∀ (D : Decompressor) {ι : Type} [Fintype ι] (p : ι → ℝ) (Tr : ι → DTree n),
        (∀ i, (Tr i).depth ≤ d) →
        ¬ ((∀ x, Kt V t (toStr x) ≤ ((2 * k + 2 * Nat.log 2 n + c : ℕ) : ℕ∞) →
              1 / 2 < ∑ i, p i * (Tr i).ind x) ∧
           (∀ x, ((n - k : ℕ) : ℕ∞) ≤ KD D (toStr x) → ∑ i, p i * (Tr i).ind x < 1 / 2)) := by
  obtain ⟨c, T, hT, h⟩ := thr_xor_lower_bound_efficient V hV
  refine ⟨c, T, hT, fun {k n d t} hk hkn ht hd D ι _ p Tr hTr => ?_⟩
  rintro ⟨h1, h2⟩
  let f : (Fin n → ZMod 2) → ℝ := (1 / 2 : ℝ) • (1 : (Fin n → ZMod 2) → ℝ) - ∑ i, p i • (Tr i).ind
  have hfx : ∀ x, f x = 1 / 2 - ∑ i, p i * (Tr i).ind x := by
    intro x
    simp [f, Finset.sum_apply]
  have hf : f ∈ lowDeg n d := by
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_mem_lowDeg n d)) ?_
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact lowDeg_mono (hTr i) (Tr i).ind_mem_lowDeg
  refine h hk hkn ht D (lowMasks n d)
    (lt_of_le_of_lt (Nat.mul_le_mul_right n (card_lowMasks_le n d)) hd) f hf ⟨?_, ?_⟩
  · intro x hx
    rw [hfx]; have := h1 x hx; linarith
  · intro x hx
    rw [hfx]; have := h2 x hx; linarith

end KtHardness
