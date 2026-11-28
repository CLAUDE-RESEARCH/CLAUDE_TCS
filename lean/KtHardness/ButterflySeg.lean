import Mathlib

/-!
# Iterated butterflies have no small segregators

Santhanam (CCC 2001, Theorem 2.7) showed: if multi-pushdown graphs had `(o(n), o(n / log n))` segregators — a set `J` of
`o(n / log n)` vertices whose removal leaves every vertex with `o(n)` predecessors — then
`DTIME(n log n) ≠ NTIME(n log n)`. Paul–Pippenger–Szemerédi–Trotter (FOCS 1983, Theorem 2.1) proved
`(n / log* n, n / log* n)` segregators exist and (Theorem 5.1) that cones of size `Ω(n / log n)` cannot be avoided with
`o(n / log n)` removals.

This file proves the combinatorial core of a stronger lower bound: cones of *linear* size cannot be avoided. For `μ ≥ 1`
and `m = 2^μ`, the iterated butterfly has layers `0, …, 2μ`, each a copy of the bit vectors `Fin μ → Bool`. The edges out of
layer `s` go to layer `s + 1` and may change only bit `s mod μ` (straight and cross edges).

`ButterflySeg.main`: for every vertex set `J` with `2|J| < m`, some vertex `v ∉ J` is reached, avoiding `J`, from at least
`(m − 2|J|)(μ + 1)` vertices. That is about `(1 − 2|J|/m) · n / 2` of the `n = (2μ + 1) m` vertices.

So with `|J| ≤ ε n / (2 log₂ n + 1)` some cone has linear size. These graphs embed in six non-crossing pages
(`ButterflyBook`), so the hypothesis of Santhanam's Theorem 2.7 fails for multi-pushdown graphs.
-/

namespace ButterflySeg

open Finset

/-- Indices of one butterfly layer: bit vectors of length `μ`. -/
abbrev Idx (μ : ℕ) := Fin μ → Bool

/-- Vertices: (layer, index), with layers `0, …, 2μ`. -/
abbrev V (μ : ℕ) := Fin (2 * μ + 1) × Idx μ

/-- An edge goes from layer `s` to layer `s + 1` and changes at most bit `s mod μ` of the index. -/
def Edge (μ : ℕ) (u w : V μ) : Prop :=
  (w.1 : ℕ) = (u.1 : ℕ) + 1 ∧ ∀ b : Fin μ, (b : ℕ) ≠ (u.1 : ℕ) % μ → w.2 b = u.2 b

/-- `Reach μ J u v`: there is a directed path from `u` to `v` all of whose vertices avoid `J`. -/
inductive Reach (μ : ℕ) (J : Finset (V μ)) : V μ → V μ → Prop
  | refl (v : V μ) : v ∉ J → Reach μ J v v
  | step (u w v : V μ) : u ∉ J → Edge μ u w → Reach μ J w v → Reach μ J u v

/-- The index at layer `μ + t` of the butterfly path from bottom index `i` to top index `j`: low `t` bits of `j`, the rest
of `i`. -/
def pidx {μ : ℕ} (t : ℕ) (i j : Idx μ) : Idx μ := fun b => if (b : ℕ) < t then j b else i b

/-- The vertex at layer `μ + t` on the path from `(μ, i)` to `(2μ, j)`. -/
def pathV (μ t : ℕ) (ht : t ≤ μ) (i j : Idx μ) : V μ := (⟨μ + t, by omega⟩, pidx t i j)

/-- The top vertex `(2μ, j)`. -/
def top (μ : ℕ) (j : Idx μ) : V μ := (⟨2 * μ, by omega⟩, j)

lemma pathV_top (μ : ℕ) (i j : Idx μ) : pathV μ μ le_rfl i j = top μ j := by
  unfold pathV top pidx
  refine Prod.ext ?_ ?_
  · ext; simp; omega
  · funext b; simp [b.isLt]

lemma pathV_eq_top (μ t : ℕ) (ht : t ≤ μ) (h : t = μ) (i j : Idx μ) : pathV μ t ht i j = top μ j := by
  unfold pathV top pidx
  refine Prod.ext ?_ ?_
  · ext; simp; omega
  · funext b; simp [show (b : ℕ) < t by have := b.isLt; omega]

/-- The butterfly path reaches the top vertex when it avoids `J`. -/
lemma path_reach (μ : ℕ) (J : Finset (V μ)) (i j : Idx μ)
    (hJ : ∀ t (ht : t ≤ μ), pathV μ t ht i j ∉ J) :
    ∀ d t (ht : t ≤ μ), t + d = μ → Reach μ J (pathV μ t ht i j) (top μ j) := by
  intro d
  induction d with
  | zero =>
    intro t ht hd
    have htm : t = μ := by omega
    rw [pathV_eq_top μ t ht htm]
    exact Reach.refl _ (by rw [← pathV_eq_top μ t ht htm i j]; exact hJ t ht)
  | succ d ih =>
    intro t ht hd
    have ht1 : t + 1 ≤ μ := by omega
    refine Reach.step _ (pathV μ (t + 1) ht1 i j) _ (hJ t ht) ?_ (ih (t + 1) ht1 (by omega))
    refine ⟨by simp [pathV]; omega, ?_⟩
    intro b hb
    have hmod : (μ + t) % μ = t := by
      rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
    simp only [pathV] at hb
    rw [hmod] at hb
    simp only [pathV, pidx]
    by_cases h1 : (b : ℕ) < t
    · simp [h1, show (b : ℕ) < t + 1 by omega]
    · have h2 : ¬ (b : ℕ) < t + 1 := by omega
      simp [h1, h2]

/-- Moving down a straight column keeps reachability while the column avoids `J`. -/
lemma column_reach (μ : ℕ) (J : Finset (V μ)) (i : Idx μ) (v : V μ)
    (hcol : ∀ s (hs : s ≤ μ), ((⟨s, by omega⟩ : Fin (2 * μ + 1)), i) ∉ J)
    (htop : Reach μ J (⟨μ, by omega⟩, i) v) :
    ∀ d s (hs : s ≤ μ), s + d = μ → Reach μ J (⟨s, by omega⟩, i) v := by
  intro d
  induction d with
  | zero =>
    intro s hs hd
    have : s = μ := by omega
    subst this
    exact htop
  | succ d ih =>
    intro s hs hd
    refine Reach.step _ (⟨s + 1, by omega⟩, i) _ (hcol s hs) ⟨by simp, fun b _ => rfl⟩ ?_
    exact ih (s + 1) (by omega) (by omega)

/-- The set of (bottom, top) index pairs whose butterfly path passes through `x`. -/
def through (μ : ℕ) (x : V μ) : Finset (Idx μ × Idx μ) :=
  univ.filter (fun p => ∃ t, ∃ ht : t ≤ μ, pathV μ t ht p.1 p.2 = x)

/-- Every vertex lies on at most `2^μ` butterfly paths: the pair is determined by the vertex and the complementary bits. -/
lemma card_through_le (μ : ℕ) (x : V μ) : (through μ x).card ≤ 2 ^ μ := by
  classical
  let f : Idx μ × Idx μ → Idx μ := fun p b => if (b : ℕ) < (x.1 : ℕ) - μ then p.1 b else p.2 b
  have hinj : Set.InjOn f (through μ x : Set (Idx μ × Idx μ)) := by
    intro p hp q hq hpq
    simp only [through, coe_filter, mem_univ, true_and] at hp hq
    obtain ⟨t, ht, hpt⟩ := hp
    obtain ⟨t', ht', hqt⟩ := hq
    have hlay : (x.1 : ℕ) = μ + t := by rw [← hpt]; rfl
    have hlay' : (x.1 : ℕ) = μ + t' := by rw [← hqt]; rfl
    have htt : t = t' := by omega
    subst htt
    have hxt : (x.1 : ℕ) - μ = t := by omega
    have hidx_p : pidx t p.1 p.2 = x.2 := by rw [← hpt]; rfl
    have hidx_q : pidx t q.1 q.2 = x.2 := by rw [← hqt]; rfl
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · by_cases hb : (b : ℕ) < t
      · have := congrFun hpq b; simp only [f, hxt, hb, ite_true] at this; exact this
      · have e1 := congrFun hidx_p b; have e2 := congrFun hidx_q b
        simp only [pidx, hb, ite_false] at e1 e2
        rw [e1, e2]
    · by_cases hb : (b : ℕ) < t
      · have e1 := congrFun hidx_p b; have e2 := congrFun hidx_q b
        simp only [pidx, hb, ite_true] at e1 e2
        rw [e1, e2]
      · have := congrFun hpq b; simp only [f, hxt, hb, ite_false] at this; exact this
  calc (through μ x).card ≤ (univ : Finset (Idx μ)).card :=
        card_le_card_of_injOn f (fun _ _ => mem_coe.2 (mem_univ _)) hinj
    _ = 2 ^ μ := by simp

open Classical in
/-- **Main theorem.** In the iterated butterfly with layers `0, …, 2μ`, every vertex set `J` with `2|J| < 2^μ` leaves a
vertex `v ∉ J` with at least `(2^μ − 2|J|)(μ + 1)` vertices reaching it in `G − J`. -/
theorem main (μ : ℕ) (J : Finset (V μ)) (hJ : 2 * J.card < 2 ^ μ) :
    ∃ v : V μ, v ∉ J ∧ (2 ^ μ - 2 * J.card) * (μ + 1) ≤ (univ.filter (fun u => Reach μ J u v)).card := by
  classical
  -- good pairs: paths avoiding J
  let Good : Finset (Idx μ × Idx μ) := univ.filter (fun p => ∀ t (ht : t ≤ μ), pathV μ t ht p.1 p.2 ∉ J)
  have hbad : (univ \ Good).card ≤ J.card * 2 ^ μ := by
    have hsub : univ \ Good ⊆ J.biUnion (fun x => through μ x) := by
      intro p hp
      simp only [Good, mem_sdiff, mem_univ, mem_filter, true_and, not_forall, not_not] at hp
      obtain ⟨t, ht, hmem⟩ := hp
      exact mem_biUnion.2 ⟨_, hmem, by simp [through]; exact ⟨t, ht, rfl⟩⟩
    calc (univ \ Good).card ≤ (J.biUnion (fun x => through μ x)).card := card_le_card hsub
      _ ≤ ∑ x ∈ J, (through μ x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ J, 2 ^ μ := sum_le_sum (fun x _ => card_through_le μ x)
      _ = J.card * 2 ^ μ := by simp
  have hgood : 2 ^ μ * 2 ^ μ ≤ Good.card + J.card * 2 ^ μ := by
    have h1 : (univ : Finset (Idx μ × Idx μ)).card = 2 ^ μ * 2 ^ μ := by simp
    have h2 := card_sdiff_add_card_eq_card (subset_univ Good)
    omega
  -- fibers over the top index
  have hfib : Good.card = ∑ j : Idx μ, (Good.filter (fun p => p.2 = j)).card :=
    card_eq_sum_card_fiberwise (fun p _ => mem_univ p.2)
  obtain ⟨j, hj⟩ : ∃ j : Idx μ, 2 ^ μ - J.card ≤ (Good.filter (fun p => p.2 = j)).card := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ j : Idx μ, (Good.filter (fun p => p.2 = j)).card < ∑ _j : Idx μ, (2 ^ μ - J.card) :=
      sum_lt_sum_of_nonempty univ_nonempty (fun j _ => hcon j)
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul] at hlt
    have : 2 ^ μ * (2 ^ μ - J.card) + J.card * 2 ^ μ = 2 ^ μ * 2 ^ μ := by
      rw [Nat.mul_sub, Nat.mul_comm J.card]
      have : J.card * 2 ^ μ ≤ 2 ^ μ * 2 ^ μ := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm J.card] at this
      omega
    omega
  -- the good bottom indices for this j
  let S : Finset (Idx μ) := univ.filter (fun i => (i, j) ∈ Good)
  have hS : 2 ^ μ - J.card ≤ S.card := by
    have : (Good.filter (fun p => p.2 = j)).card = S.card := by
      refine card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter] at hp
        simp only [S, mem_filter, mem_univ, true_and]
        rw [← hp.2]; exact hp.1
      · intro p hp q hq hpq
        simp only [mem_filter] at hp hq
        exact Prod.ext hpq (hp.2.trans hq.2.symm)
      · intro i hi
        simp only [S, mem_filter, mem_univ, true_and] at hi
        exact ⟨(i, j), by simp [hi], rfl⟩
    omega
  have hSpos : 0 < S.card := by omega
  obtain ⟨i0, hi0⟩ := card_pos.1 hSpos
  have hgoodS : ∀ i ∈ S, ∀ t (ht : t ≤ μ), pathV μ t ht i j ∉ J := by
    intro i hi
    simp only [S, Good, mem_filter, mem_univ, true_and] at hi
    exact hi
  have hvJ : top μ j ∉ J := by
    rw [← pathV_top μ i0 j]; exact hgoodS i0 hi0 μ le_rfl
  refine ⟨top μ j, hvJ, ?_⟩
  -- columns of S not hit by J in layers ≤ μ
  let H : Finset (Idx μ) := J.image Prod.snd
  let C : Finset (Idx μ) := S \ H
  have hC : 2 ^ μ - 2 * J.card ≤ C.card := by
    have h1 : H.card ≤ J.card := card_image_le
    have h2 : S.card ≤ C.card + H.card := by
      have := card_le_card_sdiff_add_card (s := S) (t := H)
      omega
    omega
  -- every (s, i) with i ∈ C and s ≤ μ reaches the top vertex
  have hreach : ∀ i ∈ C, ∀ s (hs : s ≤ μ), Reach μ J (⟨s, by omega⟩, i) (top μ j) := by
    intro i hi s hs
    simp only [C, mem_sdiff] at hi
    have hcol : ∀ s (hs : s ≤ μ), ((⟨s, by omega⟩ : Fin (2 * μ + 1)), i) ∉ J := by
      intro s' _ hmem
      exact hi.2 (mem_image.2 ⟨_, hmem, rfl⟩)
    have hbase : Reach μ J (⟨μ, by omega⟩, i) (top μ j) := by
      have := path_reach μ J i j (hgoodS i hi.1) μ 0 (Nat.zero_le _) (by omega)
      have hp0 : pathV μ 0 (Nat.zero_le _) i j = (⟨μ, by omega⟩, i) := by
        unfold pathV pidx
        refine Prod.ext (by ext; simp) (funext fun b => by simp)
      rwa [hp0] at this
    exact column_reach μ J i (top μ j) hcol hbase (μ - s) s hs (by omega)
  -- count
  let F : Idx μ × ℕ → V μ := fun p => (⟨min p.2 μ, by omega⟩, p.1)
  have hsub : (C ×ˢ range (μ + 1)).image F ⊆ univ.filter (fun u => Reach μ J u (top μ j)) := by
    intro u hu
    simp only [mem_image, mem_product, mem_range] at hu
    obtain ⟨⟨i, s⟩, ⟨hi, hs⟩, rfl⟩ := hu
    simp only [mem_filter, mem_univ, true_and, F]
    have := hreach i hi (min s μ) (min_le_right _ _)
    exact this
  have hinjF : Set.InjOn F ((C ×ˢ range (μ + 1) : Finset _) : Set (Idx μ × ℕ)) := by
    intro p hp q hq hpq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    simp only [F, Prod.mk.injEq, Fin.mk.injEq] at hpq
    refine Prod.ext hpq.2 ?_
    have h1 := hpq.1
    rw [min_eq_left (by omega), min_eq_left (by omega)] at h1
    exact h1
  calc (2 ^ μ - 2 * J.card) * (μ + 1) ≤ C.card * (μ + 1) := Nat.mul_le_mul_right _ hC
    _ = (C ×ˢ range (μ + 1)).card := by simp [card_product]
    _ = ((C ×ˢ range (μ + 1)).image F).card := (card_image_of_injOn hinjF).symm
    _ ≤ _ := card_le_card hsub

end ButterflySeg
