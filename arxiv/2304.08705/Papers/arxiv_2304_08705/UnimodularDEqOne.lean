module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, "The chain control set of discrete-time linear system on the affine two-dimensional
   Lie group", arXiv:2304.08705 (v1), https://arxiv.org/abs/2304.08705. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08705.AffineGroupSystem
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Controllability Sets and Chain Controllability in the Unimodular Case $d = 1$

This module formalizes Section 5 (case $d = 1$) of Cavalheiro, Santana, and Cossich
(`arXiv:2304.08705v4`) for the fiber-preserving discrete-time linear control system on
`AffTwoPos` over a compact connected control space $U$. All results are proved under standard
Lean axioms.

## Main declarations

- `fiberSet`, `fiberSet_def`, `mem_fiberSet_iff`, `fiberSet_nonempty`, `isClosed_fiberSet`,
  `reachableSet_affFiberStep_subset_fiberSet`, `fiberSet_maximality`: vertical fibers
  $\{x\} \times \mathbb{R}$ in `AffTwoPos`, reachability confinement, and maximality.
- `segPt`, `segPt_fst_val`, `segPt_snd`, `segPt_zero`, `segPt_one`,
  `isChainControllable_of_seg_fixed`: affine segment interpolation and chain controllability from
  periodic segment points (shared with the case $d = -1$).
- `reachableSet_eq_fiberSet_of_d_eq_one`, `isControlSet_fiberSet_of_d_eq_one` (Proposition 13):
  when $d = 1$ and $m(x) < 0 < M(x)$, every point of $\{x\} \times \mathbb{R}$ reaches the entire
  fiber and $\{x\} \times \mathbb{R}$ is a control set.
- `not_nontrivial_isControlSet_of_d_eq_one_maxDrift_nonpos`,
  `not_isControlSet_of_d_eq_one_maxDrift_neg`, `counterexample_maximalitychaind1_boundary`
  (Proposition 14, boundary witness): non-existence of non-trivial
  control sets in $\{x\} \times \mathbb{R}$ when $M(x) \le 0$ (and of any control set when
  $M(x) < 0$), together with a boundary singleton control-set witness at $M(x) = 0$.
- `not_nontrivial_isControlSet_of_d_eq_one_minDrift_nonneg`,
  `not_isControlSet_of_d_eq_one_minDrift_pos` (Proposition 15): non-existence of non-trivial
  control sets in $\{x\} \times \mathbb{R}$ when $m(x) \ge 0$ (and of any control set when
  $m(x) > 0$).
- `chainStripD1`, `fiberSet_subset_chainStripD1_of_isControlSet`,
  `bddAbove_strictFibers_iff_mul_pos`, `isBounded_strictFibers_iff_mul_pos`,
  `counterexample_strictFibers_bounded_empty`, `chainStripD1_eq_of_extrema_pos`,
  `chainStripD1_eq_of_extrema_neg`, `chainStripD1_invariant_and_chainControllable`,
  `exists_bounded_chainStripD1_witness` (Figure 3, Proposition 16,
  empty-set boundary note): strip geometry, boundedness characterization under nonemptiness (with an
  empty-set
  counterexample at $a = 0$), bi-infinite invariance, and chain controllability of
  $G_0 = \{(x, y) \in \mathbb{R}_+ \times \mathbb{R} \mid m(x) \le 0 \le M(x)\}$.
-/

open scoped ContDiff

public section

namespace Papers.arxiv_2304_08705

/-! ### 1. Vertical fibers and shared geometric segment helpers -/

/-- The vertical fiber $\{x\} \times \mathbb{R}$ over $x \in \mathbb{R}_+$ in `AffTwoPos`. -/
@[expose] def fiberSet (x : PosReal) : Set AffTwoPos :=
  {p | p.1 = x}

/-- Definitional unfolding of `fiberSet`. -/
lemma fiberSet_def (x : PosReal) : fiberSet x = {p : AffTwoPos | p.1 = x} :=
  rfl

/-- Membership characterization for `fiberSet`. -/
@[simp, grind =]
lemma mem_fiberSet_iff (x : PosReal) (p : AffTwoPos) :
    p ∈ fiberSet x ↔ p.1 = x :=
  Iff.rfl

/-- Every vertical fiber `fiberSet x` is nonempty. -/
lemma fiberSet_nonempty (x : PosReal) : (fiberSet x).Nonempty :=
  ⟨⟨x, 0⟩, rfl⟩

/-- Every vertical fiber `fiberSet x` is closed in `AffTwoPos`. -/
theorem isClosed_fiberSet (x : PosReal) : IsClosed (fiberSet x) :=
  isClosed_singleton.preimage continuous_affTwoPos_fst

/-- Every positive-time reachable set under `affFiberStep` stays inside the initial vertical
fiber `fiberSet p.1`. -/
theorem reachableSet_affFiberStep_subset_fiberSet {U : Type*} (a d : ℝ) (hd : d ≠ 0)
    (g : U → ℝ) (p : AffTwoPos) :
    Dynamics.reachableSet (affFiberStep a d hd g) p ⊆ fiberSet p.1 := by
  intro q hq
  rw [mem_fiberSet_iff]
  have hsub := reachableSet_affFiberStep_subset_fiber a d hd g p.1 p.2
  have hp : (⟨p.1, p.2⟩ : AffTwoPos) = p := rfl
  rw [hp] at hsub
  exact hsub hq

/-- Any approximately controllable superset `D'` of `fiberSet x` under `affFiberStep` coincides
with `fiberSet x`. -/
theorem fiberSet_maximality {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) (x : PosReal)
    (D' : Set AffTwoPos) (hsub : fiberSet x ⊆ D')
    (hctrl : ∀ p ∈ D', D' ⊆ closure (Dynamics.reachableSet (affFiberStep a d hd g) p)) :
    D' = fiberSet x := by
  apply Set.Subset.antisymm _ hsub
  intro q hq
  have hp : (⟨x, 0⟩ : AffTwoPos) ∈ fiberSet x := rfl
  have hcl : q ∈ closure (Dynamics.reachableSet (affFiberStep a d hd g) ⟨x, 0⟩) :=
    hctrl ⟨x, 0⟩ (hsub hp) hq
  have hreach_sub : Dynamics.reachableSet (affFiberStep a d hd g) ⟨x, 0⟩ ⊆ fiberSet x :=
    reachableSet_affFiberStep_subset_fiberSet a d hd g ⟨x, 0⟩
  exact (isClosed_fiberSet x).closure_subset_iff.mpr hreach_sub hcl

/-- Affine segment interpolation `(1 - t) • p + t • q` in coordinates on `AffTwoPos` (defaulting
to `p` outside the right half-plane `x > 0`). -/
@[expose] noncomputable def segPt (p q : AffTwoPos) (t : ℝ) : AffTwoPos :=
  if h : 0 < (1 - t) * p.1.1 + t * q.1.1 then
    ⟨⟨(1 - t) * p.1.1 + t * q.1.1, h⟩, (1 - t) * p.2 + t * q.2⟩
  else
    p

private lemma segPt_pos {p q : AffTwoPos} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * p.1.1 + t * q.1.1 := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · linarith [p.1.2]
  · have h1 : 0 ≤ (1 - t) * p.1.1 := mul_nonneg (sub_nonneg.mpr ht1) p.1.2.le
    have h2 : 0 < t * q.1.1 := mul_pos hpos q.1.2
    linarith

/-- First coordinate value of `segPt p q t` for `0 ≤ t ≤ 1`. -/
lemma segPt_fst_val {p q : AffTwoPos} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((segPt p q t).1 : PosReal).1 = (1 - t) * p.1.1 + t * q.1.1 := by
  have hpos : 0 < (1 - t) * p.1.1 + t * q.1.1 := segPt_pos ht0 ht1
  dsimp only [segPt]
  split_ifs
  rfl

/-- Second coordinate of `segPt p q t` for `0 ≤ t ≤ 1`. -/
lemma segPt_snd {p q : AffTwoPos} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (segPt p q t).2 = (1 - t) * p.2 + t * q.2 := by
  have hpos : 0 < (1 - t) * p.1.1 + t * q.1.1 := segPt_pos ht0 ht1
  dsimp only [segPt]
  split_ifs
  rfl

/-- Endpoint `segPt p q 0 = p`. -/
lemma segPt_zero (p q : AffTwoPos) : segPt p q 0 = p := by
  apply affTwoPos_ext
  · rw [segPt_fst_val le_rfl zero_le_one]; ring
  · rw [segPt_snd le_rfl zero_le_one]; ring

/-- Endpoint `segPt p q 1 = q`. -/
lemma segPt_one (p q : AffTwoPos) : segPt p q 1 = q := by
  apply affTwoPos_ext
  · rw [segPt_fst_val zero_le_one le_rfl]; ring
  · rw [segPt_snd zero_le_one le_rfl]; ring

private lemma dist_segPt_le (p q : AffTwoPos) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (segPt p q s) (segPt p q t) ≤ |s - t| * (|q.1.1 - p.1.1| + |q.2 - p.2|) := by
  have h1 : ((segPt p q s).1 : PosReal).1 - ((segPt p q t).1 : PosReal).1 =
      (s - t) * (q.1.1 - p.1.1) := by
    rw [segPt_fst_val hs0 hs1, segPt_fst_val ht0 ht1]; ring
  have h2 : (segPt p q s).2 - (segPt p q t).2 = (s - t) * (q.2 - p.2) := by
    rw [segPt_snd hs0 hs1, segPt_snd ht0 ht1]; ring
  calc
    dist (segPt p q s) (segPt p q t)
        ≤ |((segPt p q s).1 : PosReal).1 - ((segPt p q t).1 : PosReal).1| +
            |(segPt p q s).2 - (segPt p q t).2| :=
          dist_le_abs_add_abs (segPt p q s) (segPt p q t)
    _ = |s - t| * (|q.1.1 - p.1.1| + |q.2 - p.2|) := by
          rw [h1, h2, abs_mul, abs_mul]; ring

/-- If every point on the coordinate segment between `p` and `q` is `(c * k)`-periodic under
suitable controls for every `k ≥ 1`, then `p` and `q` are chain controllable. -/
theorem isChainControllable_of_seg_fixed {U : Type*} (f : U → AffTwoPos ≃ AffTwoPos)
    (p q : AffTwoPos) (c : ℕ) (hc : 1 ≤ c)
    (hfix : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      ∃ u : ℤ → U, Dynamics.biTrajectory f (segPt p q t) u (c * k) = segPt p q t) :
    Dynamics.IsChainControllable f p q := by
  intro ε hε k hk
  let L : ℝ := |q.1.1 - p.1.1| + |q.2 - p.2|
  obtain ⟨N0, hN0⟩ := exists_nat_gt (L / ε)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hNgt : L / ε < (N : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_right 1 N0))
  have hLlt : L < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hNgt
  let xs : Fin (N + 1) → AffTwoPos := fun i ↦ segPt p q ((i.1 : ℝ) / (N : ℝ))
  have htmem : ∀ i : Fin N, ((i.1 : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨div_nonneg (Nat.cast_nonneg i.1) hNpos.le,
      (div_le_one hNpos).mpr (Nat.cast_le.mpr i.2.le)⟩
  choose us hus using fun i : Fin N ↦ hfix ((i.1 : ℝ) / (N : ℝ)) (htmem i) k hk
  have hck : k ≤ c * k := Nat.le_mul_of_pos_left k (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  refine ⟨N, hN1, xs, us, fun _ ↦ c * k, ?_, ?_, fun _ ↦ hck, fun i ↦ ?_⟩
  · simp [xs, segPt_zero]
  · have hdiv : ((N : ℝ) / (N : ℝ)) = 1 := div_self hNpos.ne'
    simp [xs, hdiv, segPt_one]
  · change dist (Dynamics.biTrajectory f (segPt p q ((i.1 : ℝ) / (N : ℝ))) (us i) (c * k))
      (segPt p q (((i.1 + 1 : ℕ) : ℝ) / (N : ℝ))) < ε
    rw [hus i]
    have hsucc : (((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).mpr (Nat.cast_le.mpr i.2)⟩
    have hdiff : ((i.1 : ℝ) / (N : ℝ)) - (((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 / (N : ℝ)) := by
      push_cast; ring
    calc
      dist (segPt p q ((i.1 : ℝ) / (N : ℝ))) (segPt p q (((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)))
          ≤ |((i.1 : ℝ) / (N : ℝ)) - (((i.1 + 1 : ℕ) : ℝ) / (N : ℝ))| * L :=
            dist_segPt_le p q (htmem i).1 (htmem i).2 hsucc.1 hsucc.2
      _ = L / (N : ℝ) := by
            rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hNpos)]; ring
      _ < ε := (div_lt_iff₀' hNpos).mpr hLlt

private lemma not_mem_closure_reachableSet_of_sep {U : Type*} {a : ℝ} {g : U → ℝ} {x : PosReal}
    {p q : AffTwoPos} (hp : p.1 = x) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ (k : ℕ) (_ : 1 ≤ k) (u : ℤ → U),
      ε ≤ |affFiberSum a 1 g x.1 u k + p.2 - q.2|) :
    q ∉ closure (Dynamics.reachableSet (affFiberStep a 1 one_ne_zero g) p) := by
  intro hcl
  obtain ⟨r, hr_reach, hr_dist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  rw [Dynamics.mem_reachableSet_iff] at hr_reach
  obtain ⟨k, hk1, u, rfl⟩ := hr_reach
  have hpx : p = ⟨x, p.2⟩ := AffTwoPos.ext hp rfl
  rw [hpx] at hr_dist
  change dist q (biTrajectory (affFiberStep a 1 one_ne_zero g) ⟨x, p.2⟩ u k) < ε at hr_dist
  rw [biTrajectory_affFiberStep_natCast, dist_comm, one_pow, one_mul] at hr_dist
  have hle := abs_snd_sub_le_dist ⟨x, affFiberSum a 1 g x.1 u k + p.2⟩ q
  linarith [hsep k hk1 u]

/-! ### 2. Case $d = 1$: fiber control sets (Prop. 13) and non-existence (Props. 14–15) -/

section CaseDOne

variable {U : Type*} [TopologicalSpace U]

private lemma affFiberSum_one_bounds (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ)
    {g : U → ℝ} (hg : Continuous g) (x : ℝ) (u : ℤ → U) (k : ℕ) :
    (k : ℝ) * minDrift a g x ≤ affFiberSum a 1 g x u k ∧
      affFiberSum a 1 g x u k ≤ (k : ℝ) * maxDrift a g x := by
  rw [affFiberSum_def]
  simp only [one_pow, one_mul]
  constructor
  · calc
      (k : ℝ) * minDrift a g x = ∑ _j ∈ Finset.range k, minDrift a g x := by simp
      _ ≤ ∑ j ∈ Finset.range k, drift a g (u j) x :=
          Finset.sum_le_sum fun j _ ↦ minDrift_le_drift hUcomp a hg x (u j)
  · calc
      ∑ j ∈ Finset.range k, drift a g (u j) x
          ≤ ∑ _j ∈ Finset.range k, maxDrift a g x :=
          Finset.sum_le_sum fun j _ ↦ drift_le_maxDrift hUcomp a hg x (u j)
      _ = (k : ℝ) * maxDrift a g x := by simp

/-- Exact positive-time reachable set for $d = 1$ (Proposition 13): when
$m(x) < 0 < M(x)$, every state $p \in \{x\} \times \mathbb{R}$ satisfies
$\mathcal{R}(p) = \{x\} \times \mathbb{R}$. -/
theorem reachableSet_eq_fiberSet_of_d_eq_one [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd : d = 1) {g : U → ℝ} (hg : Continuous g) (x : PosReal)
    (hm : minDrift a g x.1 < 0) (hM : 0 < maxDrift a g x.1)
    {p : AffTwoPos} (hp : p ∈ fiberSet x) :
    Dynamics.reachableSet (affFiberStep a d (by rw [hd]; exact one_ne_zero) g) p = fiberSet x := by
  have hd1 : d ≠ 0 := by rw [hd]; exact one_ne_zero
  apply Set.Subset.antisymm
  · have hsub := reachableSet_affFiberStep_subset_fiberSet a d hd1 g p
    rw [hp] at hsub
    exact hsub
  · intro q hq
    rw [Dynamics.mem_reachableSet_iff]
    let Δ : ℝ := q.2 - p.2
    have hneg_m : 0 < -minDrift a g x.1 := neg_pos.mpr hm
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|Δ| / (-minDrift a g x.1))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|Δ| / maxDrift a g x.1)
    let k : ℕ := max 1 (max N₁ N₂)
    have hk1 : 1 ≤ k := le_max_left 1 _
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hk_gt₁ : |Δ| / (-minDrift a g x.1) < (k : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_left N₁ N₂).trans (le_max_right 1 _)))
    have hk_gt₂ : |Δ| / maxDrift a g x.1 < (k : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_right 1 _)))
    have hlow : minDrift a g x.1 ≤ Δ / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      linarith [(div_lt_iff₀ hneg_m).mp hk_gt₁, neg_abs_le Δ]
    have hhigh : Δ / (k : ℝ) ≤ maxDrift a g x.1 := by
      rw [div_le_iff₀ hkpos]
      linarith [(div_lt_iff₀ hM).mp hk_gt₂, le_abs_self Δ]
    have hmem_range : Δ / (k : ℝ) ∈ Set.range (fun u ↦ drift a g u x.1) := by
      rw [range_drift_eq_Icc hUcomp hUconn a hg x.1]
      exact ⟨hlow, hhigh⟩
    obtain ⟨u_star, hu_star⟩ := hmem_range
    dsimp only at hu_star
    refine ⟨k, hk1, fun _ ↦ u_star, ?_⟩
    have hpx : p = ⟨x, p.2⟩ := AffTwoPos.ext hp rfl
    rw [hpx]
    change biTrajectory (affFiberStep a d hd1 g) ⟨x, p.2⟩ (fun _ ↦ u_star) k = q
    rw [biTrajectory_affFiberStep_natCast]
    subst hd
    rw [affFiberSum_const_one, hu_star, mul_div_cancel₀ Δ hkpos.ne', one_pow, one_mul]
    exact affTwoPos_ext (congrArg Subtype.val hq.symm) (by dsimp [Δ]; ring)

/-- Proposition 13: for $d = 1$ and any $x \in \mathbb{R}_+$
satisfying $m(x) < 0 < M(x)$, the vertical fiber $\{x\} \times \mathbb{R}$ is a control set of
the fiber-preserving affine system. -/
theorem isControlSet_fiberSet_of_d_eq_one [Nonempty U] (hUcomp : IsCompact (Set.univ : Set U))
    (hUconn : IsConnected (Set.univ : Set U)) (a d : ℝ) (hd : d = 1) {g : U → ℝ}
    (hg : Continuous g) (x : PosReal) (hm : minDrift a g x.1 < 0) (hM : 0 < maxDrift a g x.1) :
    Dynamics.IsControlSet (affFiberStep a d (by rw [hd]; exact one_ne_zero) g) (fiberSet x) := by
  have hd1 : d ≠ 0 := by rw [hd]; exact one_ne_zero
  refine ⟨fiberSet_nonempty x, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨u₀⟩ := ‹Nonempty U›
    refine ⟨fun _ ↦ u₀, fun k _ ↦ ?_⟩
    have hpx : p = ⟨x, p.2⟩ := AffTwoPos.ext hp rfl
    rw [mem_fiberSet_iff, hpx]
    change (biTrajectory (affFiberStep a d hd1 g) ⟨x, p.2⟩ (fun _ ↦ u₀) k).1 = x
    rw [biTrajectory_affFiberStep_natCast]
  · intro p hp q hq
    rw [reachableSet_eq_fiberSet_of_d_eq_one hUcomp hUconn a d hd hg x hm hM hp]
    exact subset_closure hq
  · intro D' hsub _ hctrl
    exact fiberSet_maximality a d hd1 g x D' hsub hctrl

/-- Proposition 14 (`\label{maximalitychaind=1}`, sharp form): when $d = 1$ and $M(x) \le 0$, the
fiber $\{x\} \times \mathbb{R}$ contains no non-trivial control set (having at least two
distinct states). -/
theorem not_nontrivial_isControlSet_of_d_eq_one_maxDrift_nonpos
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd : d = 1) {g : U → ℝ}
    (hg : Continuous g) (x : PosReal) (hM : maxDrift a g x.1 ≤ 0) (D : Set AffTwoPos)
    (hDsub : D ⊆ fiberSet x) (hnt : ∃ p ∈ D, ∃ q ∈ D, p ≠ q) :
    ¬ Dynamics.IsControlSet (affFiberStep a d (by rw [hd]; exact one_ne_zero) g) D := by
  subst hd
  intro hcs
  obtain ⟨p, hpD, q, hqD, hpq⟩ := hnt
  have hsnd_ne : p.2 ≠ q.2 := fun h ↦ hpq (AffTwoPos.ext ((hDsub hpD).trans (hDsub hqD).symm) h)
  suffices horder : ∀ a₀ ∈ D, ∀ b₀ ∈ D, a₀.2 < b₀.2 → False by
    rcases lt_or_gt_of_ne hsnd_ne with hlt | hgt
    · exact horder p hpD q hqD hlt
    · exact horder q hqD p hpD hgt
  intro a₀ ha₀ b₀ hb₀ hab
  refine not_mem_closure_reachableSet_of_sep (hDsub ha₀) (sub_pos.mpr hab)
    (fun k _ u ↦ ?_) (hcs.2.2.1 a₀ ha₀ hb₀)
  have hsum : affFiberSum a 1 g x.1 u k ≤ 0 :=
    (affFiberSum_one_bounds hUcomp a hg x.1 u k).2.trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hM)
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  linarith

/-- Strict form of Proposition 14: when $d = 1$ and $M(x) < 0$ strictly, the fiber
$\{x\} \times \mathbb{R}$ contains no control set at all (not even a singleton). -/
theorem not_isControlSet_of_d_eq_one_maxDrift_neg
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd : d = 1) {g : U → ℝ}
    (hg : Continuous g) (x : PosReal) (hM : maxDrift a g x.1 < 0) (D : Set AffTwoPos)
    (hDsub : D ⊆ fiberSet x) :
    ¬ Dynamics.IsControlSet (affFiberStep a d (by rw [hd]; exact one_ne_zero) g) D := by
  subst hd
  intro hcs
  obtain ⟨p, hpD⟩ := hcs.1
  refine not_mem_closure_reachableSet_of_sep (hDsub hpD) (neg_pos.mpr hM)
    (fun k hk1 u ↦ ?_) (hcs.2.2.1 p hpD hpD)
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hsum : affFiberSum a 1 g x.1 u k ≤ maxDrift a g x.1 :=
    (affFiberSum_one_bounds hUcomp a hg x.1 u k).2.trans
      (by simpa using mul_le_mul_of_nonpos_right hk_ge hM.le)
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  linarith

/-- Proposition 15: when $d = 1$ and $m(x) \ge 0$, the fiber $\{x\} \times \mathbb{R}$ contains
no non-trivial control set (having at least two distinct states). -/
theorem not_nontrivial_isControlSet_of_d_eq_one_minDrift_nonneg
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd : d = 1) {g : U → ℝ}
    (hg : Continuous g) (x : PosReal) (hm : 0 ≤ minDrift a g x.1) (D : Set AffTwoPos)
    (hDsub : D ⊆ fiberSet x) (hnt : ∃ p ∈ D, ∃ q ∈ D, p ≠ q) :
    ¬ Dynamics.IsControlSet (affFiberStep a d (by rw [hd]; exact one_ne_zero) g) D := by
  subst hd
  intro hcs
  obtain ⟨p, hpD, q, hqD, hpq⟩ := hnt
  have hsnd_ne : p.2 ≠ q.2 := fun h ↦ hpq (AffTwoPos.ext ((hDsub hpD).trans (hDsub hqD).symm) h)
  suffices horder : ∀ a₀ ∈ D, ∀ b₀ ∈ D, a₀.2 < b₀.2 → False by
    rcases lt_or_gt_of_ne hsnd_ne with hlt | hgt
    · exact horder p hpD q hqD hlt
    · exact horder q hqD p hpD hgt
  intro a₀ ha₀ b₀ hb₀ hab
  refine not_mem_closure_reachableSet_of_sep (hDsub hb₀) (sub_pos.mpr hab)
    (fun k _ u ↦ ?_) (hcs.2.2.1 b₀ hb₀ ha₀)
  have hsum : 0 ≤ affFiberSum a 1 g x.1 u k :=
    (mul_nonneg (Nat.cast_nonneg k) hm).trans (affFiberSum_one_bounds hUcomp a hg x.1 u k).1
  rw [abs_of_pos (by linarith)]
  linarith

/-- Strict form of Proposition 15: when $d = 1$ and $m(x) > 0$ strictly, the fiber
$\{x\} \times \mathbb{R}$ contains no control set at all (not even a singleton). -/
theorem not_isControlSet_of_d_eq_one_minDrift_pos
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd : d = 1) {g : U → ℝ}
    (hg : Continuous g) (x : PosReal) (hm : 0 < minDrift a g x.1) (D : Set AffTwoPos)
    (hDsub : D ⊆ fiberSet x) :
    ¬ Dynamics.IsControlSet (affFiberStep a d (by rw [hd]; exact one_ne_zero) g) D := by
  subst hd
  intro hcs
  obtain ⟨p, hpD⟩ := hcs.1
  refine not_mem_closure_reachableSet_of_sep (hDsub hpD) hm
    (fun k hk1 u ↦ ?_) (hcs.2.2.1 p hpD hpD)
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hsum : minDrift a g x.1 ≤ affFiberSum a 1 g x.1 u k := by
    have hmul : 1 * minDrift a g x.1 ≤ (k : ℝ) * minDrift a g x.1 :=
      mul_le_mul_of_nonneg_right hk_ge hm.le
    linarith [(affFiberSum_one_bounds hUcomp a hg x.1 u k).1]
  rw [abs_of_pos (by linarith)]
  linarith

end CaseDOne

/-- Boundary singleton witness at $d = 1$ and $M(x) = 0$ (`\label{maximalitychaind=1}`,
`article.tex:621`): for $U = [-1, 1]$, $g(u) = -u^2$, $a = 0$, $d = 1$, and $x = 1$, all standing
hypotheses hold, $M(1) = 0 \le 0$, and the singleton $\{\langle 1, 0 \rangle\} \subseteq
\{1\} \times \mathbb{R}$ is a valid control set, showing that non-triviality ($|D| \ge 2$) is
required at $M(x) = 0$. -/
theorem counterexample_maximalitychaind1_boundary :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := fun u ↦ -((u : ℝ) ^ 2)
    let x : PosReal := ⟨1, zero_lt_one⟩
    IsCompact U ∧
    Convex ℝ U ∧
    (0 : ℝ) ∈ interior U ∧
    ContDiff ℝ ⊤ (fun t : ℝ ↦ -(t ^ 2)) ∧
    g (⟨0, ⟨by norm_num, by norm_num⟩⟩ : U) = 0 ∧
    minDrift (0 : ℝ) g 1 < maxDrift (0 : ℝ) g 1 ∧
    maxDrift (0 : ℝ) g 1 = 0 ∧
    maxDrift (0 : ℝ) g 1 ≤ 0 ∧
    ({⟨x, (0 : ℝ)⟩} : Set AffTwoPos) ⊆ fiberSet x ∧
    Dynamics.IsControlSet (affFiberStep 0 1 one_ne_zero g) ({⟨x, (0 : ℝ)⟩} : Set AffTwoPos) := by
  intro U g x
  let p₀ : AffTwoPos := ⟨x, (0 : ℝ)⟩
  let u₀ : U := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  let u₁ : U := ⟨1, ⟨by norm_num, by norm_num⟩⟩
  have hUcomp : IsCompact (Set.univ : Set U) := isCompact_iff_isCompact_univ.mp isCompact_Icc
  have hg : Continuous g := (continuous_subtype_val.pow 2).neg
  have hdrift_eq : ∀ u : U, drift (0 : ℝ) g u 1 = -((u : ℝ) ^ 2) := fun u ↦ by
    rw [drift_def]; simp [g]
  have hmin_lt : minDrift (0 : ℝ) g 1 < 0 := by
    calc
      minDrift (0 : ℝ) g 1 ≤ drift (0 : ℝ) g u₁ 1 := minDrift_le_drift hUcomp 0 hg 1 u₁
      _ = -1 := by rw [hdrift_eq]; norm_num [u₁]
      _ < 0 := by norm_num
  have hne_rng : (Set.range (fun u : U ↦ drift (0 : ℝ) g u 1)).Nonempty :=
    ⟨0, u₀, by simp [hdrift_eq, u₀]⟩
  have hbdd_rng : BddAbove (Set.range (fun u : U ↦ drift (0 : ℝ) g u 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [hdrift_eq]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hmax : maxDrift (0 : ℝ) g 1 = 0 := by
    rw [maxDrift_def]
    refine le_antisymm (csSup_le hne_rng ?_) (le_csSup hbdd_rng ⟨u₀, by simp [hdrift_eq, u₀]⟩)
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [hdrift_eq]
    exact neg_nonpos.mpr (sq_nonneg _)
  refine ⟨isCompact_Icc, convex_Icc (-1 : ℝ) 1, ?_, (contDiff_id.pow 2).neg,
    by dsimp [g]; norm_num, hmin_lt.trans_eq hmax.symm, hmax, hmax.le,
    Set.singleton_subset_iff.mpr rfl, Set.singleton_nonempty p₀, ?_, ?_, ?_⟩
  · rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  · intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨fun _ ↦ u₀, fun k _ ↦ ?_⟩
    rw [Set.mem_singleton_iff]
    change biTrajectory (affFiberStep 0 1 one_ne_zero g) ⟨x, 0⟩ (fun _ ↦ u₀) k = p₀
    rw [biTrajectory_affFiberStep_natCast, affFiberSum_const_one, hdrift_eq]
    simp [p₀, u₀]
  · intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [Set.singleton_subset_iff]
    apply subset_closure
    rw [Dynamics.mem_reachableSet_iff]
    refine ⟨1, le_rfl, fun _ ↦ u₀, ?_⟩
    change biTrajectory (affFiberStep 0 1 one_ne_zero g) ⟨x, 0⟩ (fun _ ↦ u₀) ((1 : ℕ) : ℤ) = p₀
    rw [biTrajectory_affFiberStep_natCast, affFiberSum_const_one, hdrift_eq]
    simp [p₀, u₀]
  · intro D' hsub _ hctrl
    apply Set.Subset.antisymm _ hsub
    intro q hq
    rw [Set.mem_singleton_iff]
    have hq_fst : q.1 = x := by
      have hcl : q ∈ closure (Dynamics.reachableSet (affFiberStep 0 1 one_ne_zero g) p₀) :=
        hctrl p₀ (hsub rfl) hq
      have hreach_sub : Dynamics.reachableSet (affFiberStep 0 1 one_ne_zero g) p₀ ⊆ fiberSet x :=
        reachableSet_affFiberStep_subset_fiberSet 0 1 one_ne_zero g p₀
      exact (isClosed_fiberSet x).closure_subset_iff.mpr hreach_sub hcl
    have hq_snd : q.2 = 0 := by
      have hsum_nonpos : ∀ (u : ℤ → U) (k : ℕ), affFiberSum 0 1 g x.1 u k ≤ 0 := by
        intro u k
        rw [affFiberSum_def]
        simp only [one_pow, one_mul]
        calc
          ∑ j ∈ Finset.range k, drift 0 g (u j) x.1
              ≤ ∑ _j ∈ Finset.range k, (0 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                change drift 0 g (u j) 1 ≤ 0
                rw [hdrift_eq]
                exact neg_nonpos.mpr (sq_nonneg _)
          _ = 0 := by simp
      rcases lt_trichotomy q.2 0 with hlt | heq | hgt
      · exfalso
        refine not_mem_closure_reachableSet_of_sep hq_fst (neg_pos.mpr hlt) (fun k _ u ↦ ?_)
          (hctrl q hq (hsub rfl))
        have hs := hsum_nonpos u k
        rw [abs_sub_comm, abs_of_pos (by dsimp [p₀]; linarith)]
        dsimp [p₀]; linarith
      · exact heq
      · exfalso
        refine not_mem_closure_reachableSet_of_sep rfl hgt (fun k _ u ↦ ?_)
          (hctrl p₀ (hsub rfl) hq)
        have hs := hsum_nonpos u k
        rw [abs_sub_comm, abs_of_pos (by dsimp [p₀]; linarith)]
        dsimp [p₀]; linarith
    exact affTwoPos_ext (congrArg Subtype.val hq_fst) hq_snd

/-! ### 3. Case $d = 1$: boundedness and chain controllability of $G_0$ (Prop. 16) -/

/-- The invariant chain-controllable vertical strip
$G_0 = \{(x, y) \in \mathbb{R}_+ \times \mathbb{R} \mid m(x) \le 0 \le M(x)\}$ for $d = 1$. -/
@[expose] def chainStripD1 {U : Type*} (a : ℝ) (g : U → ℝ) : Set AffTwoPos :=
  {p | minDrift a g p.1.1 ≤ 0 ∧ 0 ≤ maxDrift a g p.1.1}

/-- Definitional unfolding of `chainStripD1`. -/
lemma chainStripD1_def {U : Type*} (a : ℝ) (g : U → ℝ) :
    chainStripD1 a g = {p : AffTwoPos | minDrift a g p.1.1 ≤ 0 ∧ 0 ≤ maxDrift a g p.1.1} :=
  rfl

/-- Membership characterization for `chainStripD1`. -/
@[simp, grind =]
lemma mem_chainStripD1_iff {U : Type*} (a : ℝ) (g : U → ℝ) (p : AffTwoPos) :
    p ∈ chainStripD1 a g ↔ minDrift a g p.1.1 ≤ 0 ∧ 0 ≤ maxDrift a g p.1.1 :=
  Iff.rfl

section ChainStripD1

variable {U : Type*} [TopologicalSpace U]

/-- If $d = 1$ and the full vertical fiber $\{x\} \times \mathbb{R}$ is a control set, then
$m(x) < 0 < M(x)$ and $\{x\} \times \mathbb{R} \subseteq G_0$ (combining Propositions 14 and 15). -/
theorem fiberSet_subset_chainStripD1_of_isControlSet
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd : d = 1) {g : U → ℝ}
    (hg : Continuous g) (x : PosReal)
    (hcs : Dynamics.IsControlSet (affFiberStep a d (by rw [hd]; exact one_ne_zero) g)
      (fiberSet x)) :
    minDrift a g x.1 < 0 ∧ 0 < maxDrift a g x.1 ∧ fiberSet x ⊆ chainStripD1 a g := by
  have hnt : ∃ p ∈ fiberSet x, ∃ q ∈ fiberSet x, p ≠ q :=
    ⟨⟨x, 0⟩, rfl, ⟨x, 1⟩, rfl, fun h ↦ by
      have h01 : (0 : ℝ) = 1 := congrArg AffTwoPos.snd h
      norm_num at h01⟩
  have hm : minDrift a g x.1 < 0 := by
    by_contra h
    push Not at h
    exact not_nontrivial_isControlSet_of_d_eq_one_minDrift_nonneg hUcomp a d hd hg x h
      (fiberSet x) (Set.Subset.refl _) hnt hcs
  have hM : 0 < maxDrift a g x.1 := by
    by_contra h
    push Not at h
    exact not_nontrivial_isControlSet_of_d_eq_one_maxDrift_nonpos hUcomp a d hd hg x h
      (fiberSet x) (Set.Subset.refl _) hnt hcs
  refine ⟨hm, hM, fun p hp ↦ ?_⟩
  rw [mem_fiberSet_iff] at hp
  rw [mem_chainStripD1_iff, hp]
  exact ⟨hm.le, hM.le⟩

variable [Nonempty U]

/-- When the strict controllability region $S = \{x > 0 \mid m(x) < 0 < M(x)\}$ is nonempty,
it is bounded above if and only if $(a + g(u_m))(a + g(u_M)) > 0$. -/
theorem bddAbove_strictFibers_iff_mul_pos (hUcomp : IsCompact (Set.univ : Set U))
    (a : ℝ) {g : U → ℝ} (hg : Continuous g)
    {u_m u_M : U} (hum : g u_m = sInf (Set.range g)) (huM : g u_M = sSup (Set.range g))
    (hS : {x : ℝ | 0 < x ∧ minDrift a g x < 0 ∧ 0 < maxDrift a g x}.Nonempty) :
    BddAbove {x : ℝ | 0 < x ∧ minDrift a g x < 0 ∧ 0 < maxDrift a g x} ↔
      0 < (a + g u_m) * (a + g u_M) := by
  let S := {x : ℝ | 0 < x ∧ minDrift a g x < 0 ∧ 0 < maxDrift a g x}
  let α : ℝ := a + g u_m
  let β : ℝ := a + g u_M
  have hmem_iff : ∀ x : ℝ, x ∈ S ↔ 0 < x ∧ α * x < a ∧ a < β * x := by
    intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with ⟨hx0, hmin, hmax⟩
      rw [minDrift_eq_of_pos hUcomp a hg hx0 hum] at hmin
      rw [maxDrift_eq_of_pos hUcomp a hg hx0 huM] at hmax
      exact ⟨hx0, sub_lt_zero.mp hmin, sub_pos.mp hmax⟩
    · rcases hx with ⟨hx0, hαx, hβx⟩
      refine ⟨hx0, ?_, ?_⟩
      · rw [minDrift_eq_of_pos hUcomp a hg hx0 hum]
        exact sub_lt_zero.mpr hαx
      · rw [maxDrift_eq_of_pos hUcomp a hg hx0 huM]
        exact sub_pos.mpr hβx
  constructor
  · intro hbdd
    obtain ⟨x₀, hx₀⟩ := hS
    rw [hmem_iff] at hx₀
    rcases hx₀ with ⟨hx₀_pos, hαx₀, hβx₀⟩
    have hαβ_lt : α < β := by nlinarith
    by_contra hmul_nonpos
    push Not at hmul_nonpos
    have hα_nonpos : α ≤ 0 := by
      by_contra hα_pos
      push Not at hα_pos
      linarith [mul_pos hα_pos (hα_pos.trans hαβ_lt)]
    have hβ_nonneg : 0 ≤ β := by
      by_contra hβ_neg
      push Not at hβ_neg
      linarith [mul_pos_of_neg_of_neg (hαβ_lt.trans hβ_neg) hβ_neg]
    have hIci_sub : Set.Ici x₀ ⊆ S := by
      intro x hx
      rw [Set.mem_Ici] at hx
      rw [hmem_iff]
      exact ⟨lt_of_lt_of_le hx₀_pos hx,
        (mul_le_mul_of_nonpos_left hx hα_nonpos).trans_lt hαx₀,
        hβx₀.trans_le (mul_le_mul_of_nonneg_left hx hβ_nonneg)⟩
    exact not_bddAbove_Ici x₀ (hbdd.mono hIci_sub)
  · intro hmul_pos
    rcases mul_pos_iff.mp hmul_pos with ⟨hα_pos, _⟩ | ⟨_, hβ_neg⟩
    · refine ⟨a / α, fun x hx ↦ ?_⟩
      rw [hmem_iff] at hx
      exact ((lt_div_iff₀' hα_pos).mpr hx.2.1).le
    · refine ⟨a / β, fun x hx ↦ ?_⟩
      rw [hmem_iff] at hx
      have hdiv : x < a / β := by
        rw [lt_div_iff_of_neg hβ_neg]; linarith [hx.2.2]
      exact hdiv.le

/-- When the strict controllability region $S = \{x > 0 \mid m(x) < 0 < M(x)\}$ is nonempty,
it is metric-bounded in $\mathbb{R}$ if and only if $(a + g(u_m))(a + g(u_M)) > 0$. -/
theorem isBounded_strictFibers_iff_mul_pos (hUcomp : IsCompact (Set.univ : Set U))
    (a : ℝ) {g : U → ℝ} (hg : Continuous g)
    {u_m u_M : U} (hum : g u_m = sInf (Set.range g)) (huM : g u_M = sSup (Set.range g))
    (hS : {x : ℝ | 0 < x ∧ minDrift a g x < 0 ∧ 0 < maxDrift a g x}.Nonempty) :
    Bornology.IsBounded {x : ℝ | 0 < x ∧ minDrift a g x < 0 ∧ 0 < maxDrift a g x} ↔
      0 < (a + g u_m) * (a + g u_M) := by
  have hbelow : BddBelow {x : ℝ | 0 < x ∧ minDrift a g x < 0 ∧ 0 < maxDrift a g x} :=
    ⟨0, fun _ hx ↦ hx.1.le⟩
  rw [isBounded_iff_bddBelow_bddAbove]
  exact ⟨fun h ↦ (bddAbove_strictFibers_iff_mul_pos hUcomp a hg hum huM hS).mp h.2,
    fun h ↦ ⟨hbelow, (bddAbove_strictFibers_iff_mul_pos hUcomp a hg hum huM hS).mpr h⟩⟩

/-- Explicit closed-strip description of $G_0$ (Figure 3, `img4.jpeg`) when $a + g(u_m) > 0$:
$G_0 = \{(x, y) \in \mathrm{Aff}(2,\mathbb{R})_+ \mid a/(a + g(u_M)) \le x \le a/(a + g(u_m))\}$. -/
theorem chainStripD1_eq_of_extrema_pos (hUcomp : IsCompact (Set.univ : Set U))
    (a : ℝ) {g : U → ℝ} (hg : Continuous g)
    {u_m u_M : U} (hum : g u_m = sInf (Set.range g)) (huM : g u_M = sSup (Set.range g))
    (hα : 0 < a + g u_m) :
    chainStripD1 a g = {p : AffTwoPos | a / (a + g u_M) ≤ p.1.1 ∧ p.1.1 ≤ a / (a + g u_m)} := by
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]; exact hUcomp.image hg
  have hle_g : g u_m ≤ g u_M := by
    rw [hum, huM]
    exact csInf_le_csSup (Set.range_nonempty g) hcomp_g.bddBelow hcomp_g.bddAbove
  have hβ : 0 < a + g u_M := by linarith
  ext p
  rw [mem_chainStripD1_iff, minDrift_eq_of_pos hUcomp a hg p.1.2 hum,
    maxDrift_eq_of_pos hUcomp a hg p.1.2 huM]
  simp only [Set.mem_ofPred_eq, sub_nonpos, sub_nonneg]
  rw [mul_comm (a + g u_m), ← le_div_iff₀ hα, mul_comm (a + g u_M), ← div_le_iff₀ hβ]
  exact and_comm

/-- Explicit closed-strip description of $G_0$ when $a + g(u_M) < 0$:
$G_0 = \{(x, y) \in \mathrm{Aff}(2,\mathbb{R})_+ \mid a/(a + g(u_m)) \le x \le a/(a + g(u_M))\}$. -/
theorem chainStripD1_eq_of_extrema_neg (hUcomp : IsCompact (Set.univ : Set U))
    (a : ℝ) {g : U → ℝ} (hg : Continuous g)
    {u_m u_M : U} (hum : g u_m = sInf (Set.range g)) (huM : g u_M = sSup (Set.range g))
    (hβ : a + g u_M < 0) :
    chainStripD1 a g = {p : AffTwoPos | a / (a + g u_m) ≤ p.1.1 ∧ p.1.1 ≤ a / (a + g u_M)} := by
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]; exact hUcomp.image hg
  have hle_g : g u_m ≤ g u_M := by
    rw [hum, huM]
    exact csInf_le_csSup (Set.range_nonempty g) hcomp_g.bddBelow hcomp_g.bddAbove
  have hα : a + g u_m < 0 := by linarith
  ext p
  rw [mem_chainStripD1_iff, minDrift_eq_of_pos hUcomp a hg p.1.2 hum,
    maxDrift_eq_of_pos hUcomp a hg p.1.2 huM]
  simp only [Set.mem_ofPred_eq, sub_nonpos, sub_nonneg]
  rw [mul_comm (a + g u_m), ← div_le_iff_of_neg hα, mul_comm (a + g u_M), ← le_div_iff_of_neg hβ]

private lemma exists_const_control_fix_of_mem_chainStripD1
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd : d = 1) {g : U → ℝ} (hg : Continuous g) {p : AffTwoPos}
    (hp : p ∈ chainStripD1 a g) :
    ∃ u₀ : U, ∀ k : ℤ,
      Dynamics.biTrajectory (affFiberStep a d (by rw [hd]; exact one_ne_zero) g) p
        (fun _ ↦ u₀) k = p := by
  have hd1 : d ≠ 0 := by rw [hd]; exact one_ne_zero
  let f := affFiberStep a d hd1 g
  have hzero_mem : (0 : ℝ) ∈ Set.range (fun u ↦ drift a g u p.1.1) := by
    rw [range_drift_eq_Icc hUcomp hUconn a hg p.1.1]
    exact hp
  obtain ⟨u₀, hu₀⟩ := hzero_mem
  dsimp only at hu₀
  have hstep : f u₀ p = p := by
    rcases p with ⟨x, y⟩
    apply affTwoPos_ext
    · simp [f]
    · simp only [f, affFiberStep_apply]
      rw [hd, drift_def] at *; linarith
  have hsymm : (f u₀).symm p = p := by
    have h := (f u₀).symm_apply_apply p
    rw [hstep] at h; exact h
  refine ⟨u₀, fun k ↦ ?_⟩
  induction k using Int.induction_on with
  | zero => exact Dynamics.biTrajectory_zero f p (fun _ ↦ u₀)
  | succ k ih => rw [Dynamics.biTrajectory_add_one, ih]; exact hstep
  | pred k ih => rw [Dynamics.biTrajectory_sub_one, ih]; exact hsymm

private lemma segPt_mem_chainStripD1 (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ)
    {g : U → ℝ} (hg : Continuous g) {p q : AffTwoPos}
    (hp : p ∈ chainStripD1 a g) (hq : q ∈ chainStripD1 a g) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segPt p q t ∈ chainStripD1 a g := by
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]; exact hUcomp.image hg
  obtain ⟨u_m, hum⟩ := hcomp_g.sInf_mem (Set.range_nonempty g)
  obtain ⟨u_M, huM⟩ := hcomp_g.sSup_mem (Set.range_nonempty g)
  have hxt_pos : 0 < (segPt p q t).1.1 := (segPt p q t).1.2
  have hxt_val : (segPt p q t).1.1 = (1 - t) * p.1.1 + t * q.1.1 := segPt_fst_val ht0 ht1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [mem_chainStripD1_iff] at hp hq ⊢
  constructor
  · rw [minDrift_eq_of_pos hUcomp a hg hxt_pos hum, hxt_val]
    have hpm : (a + g u_m) * p.1.1 - a ≤ 0 := by
      rw [← minDrift_eq_of_pos hUcomp a hg p.1.2 hum]; exact hp.1
    have hqm : (a + g u_m) * q.1.1 - a ≤ 0 := by
      rw [← minDrift_eq_of_pos hUcomp a hg q.1.2 hum]; exact hq.1
    have hlin : (a + g u_m) * ((1 - t) * p.1.1 + t * q.1.1) - a =
        (1 - t) * ((a + g u_m) * p.1.1 - a) + t * ((a + g u_m) * q.1.1 - a) := by ring
    rw [hlin]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1t hpm, mul_nonpos_of_nonneg_of_nonpos ht0 hqm]
  · rw [maxDrift_eq_of_pos hUcomp a hg hxt_pos huM, hxt_val]
    have hpM : 0 ≤ (a + g u_M) * p.1.1 - a := by
      rw [← maxDrift_eq_of_pos hUcomp a hg p.1.2 huM]; exact hp.2
    have hqM : 0 ≤ (a + g u_M) * q.1.1 - a := by
      rw [← maxDrift_eq_of_pos hUcomp a hg q.1.2 huM]; exact hq.2
    have hlin : (a + g u_M) * ((1 - t) * p.1.1 + t * q.1.1) - a =
        (1 - t) * ((a + g u_M) * p.1.1 - a) + t * ((a + g u_M) * q.1.1 - a) := by ring
    rw [hlin]
    linarith [mul_nonneg h1t hpM, mul_nonneg ht0 hqM]

/-- Proposition 16: for $d = 1$ with $g(0) = 0$, the vertical strip
$G_0 = \{(x, y) \in \mathbb{R}_+ \times \mathbb{R} \mid m(x) \le 0 \le M(x)\}$ is nonempty,
bi-invariantly controlled, and mutually chain controllable. -/
theorem chainStripD1_invariant_and_chainControllable
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    [Zero U] (a d : ℝ) (hd : d = 1) {g : U → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    let f := affFiberStep a d (by rw [hd]; exact one_ne_zero) g
    (chainStripD1 a g).Nonempty ∧
    (∀ p ∈ chainStripD1 a g, ∃ u : ℤ → U,
      ∀ k : ℤ, Dynamics.biTrajectory f p u k ∈ chainStripD1 a g) ∧
    (∀ p ∈ chainStripD1 a g, ∀ q ∈ chainStripD1 a g, Dynamics.IsChainControllable f p q) := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⟨1, zero_lt_one⟩, 0⟩, ?_⟩
    rw [mem_chainStripD1_iff]
    have hdr0 : drift a g 0 1 = 0 := by rw [drift_def, hg0]; ring
    exact ⟨(minDrift_le_drift hUcomp a hg 1 0).trans_eq hdr0,
      hdr0.symm.trans_le (drift_le_maxDrift hUcomp a hg 1 0)⟩
  · intro p hp
    obtain ⟨u₀, hu₀⟩ := exists_const_control_fix_of_mem_chainStripD1 hUcomp hUconn a d hd hg hp
    exact ⟨fun _ ↦ u₀, fun k ↦ by rw [hu₀ k]; exact hp⟩
  · intro p hp q hq
    refine isChainControllable_of_seg_fixed f p q 1 le_rfl fun t ht k _ ↦ ?_
    have htmem : segPt p q t ∈ chainStripD1 a g :=
      segPt_mem_chainStripD1 hUcomp a hg hp hq ht.1 ht.2
    obtain ⟨u₀, hu₀⟩ := exists_const_control_fix_of_mem_chainStripD1 hUcomp hUconn a d hd hg htmem
    exact ⟨fun _ ↦ u₀, by simpa using hu₀ (k : ℤ)⟩

end ChainStripD1

/-- Empty-set boundary witness (`article.tex:683-714`): for $U = [-1, 1]$, $g(u) = u^2$, and
$a = 0$, all standing hypotheses hold ($g$ is non-constant with $m(x) < M(x)$ for all $x > 0$),
yet $S = \{x > 0 \mid m(x) < 0 < M(x)\} = \emptyset$ is vacuously bounded while
$(a + g(u_m))(a + g(u_M)) = 0 \not> 0$. -/
theorem counterexample_strictFibers_bounded_empty :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := fun u ↦ (u : ℝ) ^ 2
    let u_m : U := ⟨0, ⟨by norm_num, by norm_num⟩⟩
    let u_M : U := ⟨1, ⟨by norm_num, by norm_num⟩⟩
    let S := {x : ℝ | 0 < x ∧ minDrift (0 : ℝ) g x < 0 ∧ 0 < maxDrift (0 : ℝ) g x}
    IsCompact U ∧
    Convex ℝ U ∧
    (0 : ℝ) ∈ interior U ∧
    ContDiff ℝ ⊤ (fun t : ℝ ↦ t ^ 2) ∧
    g (⟨0, ⟨by norm_num, by norm_num⟩⟩ : U) = 0 ∧
    (∀ x : ℝ, 0 < x → minDrift (0 : ℝ) g x < maxDrift (0 : ℝ) g x) ∧
    g u_m = sInf (Set.range g) ∧
    g u_M = sSup (Set.range g) ∧
    S = ∅ ∧
    Bornology.IsBounded S ∧
    BddAbove S ∧
    ¬ (0 < ((0 : ℝ) + g u_m) * ((0 : ℝ) + g u_M)) := by
  intro U g u_m u_M S
  have : Nonempty U := ⟨u_m⟩
  have hUcomp : IsCompact (Set.univ : Set U) := isCompact_iff_isCompact_univ.mp isCompact_Icc
  have hg : Continuous g := continuous_subtype_val.pow 2
  have hne_g : (Set.range g).Nonempty := ⟨0, u_m, by dsimp [g, u_m]; norm_num⟩
  have hbelow_g : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨u, rfl⟩; exact sq_nonneg (u : ℝ)⟩
  have habove_g : BddAbove (Set.range g) := ⟨1, by
    rintro _ ⟨u, rfl⟩; dsimp only [g]; nlinarith [u.2.1, u.2.2]⟩
  have hum : g u_m = sInf (Set.range g) :=
    le_antisymm (le_csInf hne_g (by rintro _ ⟨u, rfl⟩; simpa [g, u_m] using sq_nonneg (u : ℝ)))
      (csInf_le hbelow_g ⟨u_m, by dsimp [g, u_m]⟩)
  have huM : g u_M = sSup (Set.range g) :=
    le_antisymm (le_csSup habove_g ⟨u_M, by dsimp [g, u_M]⟩)
      (csSup_le hne_g (by rintro _ ⟨u, rfl⟩; dsimp [g, u_M]; nlinarith [u.2.1, u.2.2]))
  have hstrict : ∀ x : ℝ, 0 < x → minDrift (0 : ℝ) g x < maxDrift (0 : ℝ) g x := by
    intro x hx
    rw [minDrift_eq_of_pos hUcomp 0 hg hx hum, maxDrift_eq_of_pos hUcomp 0 hg hx huM]
    dsimp [g, u_m, u_M]; linarith
  have hS_empty : S = ∅ := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hmin
    rw [minDrift_eq_of_pos hUcomp 0 hg hx hum] at hmin
    dsimp [g, u_m] at hmin; linarith
  have hmul_not_pos : ¬ (0 < ((0 : ℝ) + g u_m) * ((0 : ℝ) + g u_M)) := by
    dsimp [g, u_m, u_M]; norm_num
  refine ⟨isCompact_Icc, convex_Icc (-1 : ℝ) 1, ?_, contDiff_id.pow 2,
    by dsimp [g]; norm_num, hstrict, hum, huM, hS_empty, ?_, ?_, hmul_not_pos⟩
  · rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩
  · rw [hS_empty]; exact Bornology.isBounded_empty
  · rw [hS_empty]; exact bddAbove_empty

/-- Figure 3 and Propositions 13 & 16 concrete witness ($0 < (a + g(u_m))(a + g(u_M))$): for
$U = [-1, 1]$, $g(u) = u$, $a = 2$, and $d = 1$, we have $(a + g(u_m))(a + g(u_M)) = 3 > 0$,
$G_0 = [2/3, 2] \times \mathbb{R}$, $\{1\} \times \mathbb{R}$ is a fiber control set, and $G_0$
is nonempty, bi-invariantly controlled, and mutually chain controllable. -/
theorem exists_bounded_chainStripD1_witness :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := fun u ↦ (u : ℝ)
    let u_m : U := ⟨-1, ⟨by norm_num, by norm_num⟩⟩
    let u_M : U := ⟨1, ⟨by norm_num, by norm_num⟩⟩
    let S := {x : ℝ | 0 < x ∧ minDrift (2 : ℝ) g x < 0 ∧ 0 < maxDrift (2 : ℝ) g x}
    let f := affFiberStep 2 1 one_ne_zero g
    g u_m = sInf (Set.range g) ∧
    g u_M = sSup (Set.range g) ∧
    0 < ((2 : ℝ) + g u_m) * ((2 : ℝ) + g u_M) ∧
    BddAbove S ∧
    Bornology.IsBounded S ∧
    chainStripD1 (2 : ℝ) g = {p : AffTwoPos | (2 : ℝ) / 3 ≤ p.1.1 ∧ p.1.1 ≤ 2} ∧
    Dynamics.IsControlSet f (fiberSet ⟨1, zero_lt_one⟩) ∧
    (chainStripD1 (2 : ℝ) g).Nonempty ∧
    (∀ p ∈ chainStripD1 (2 : ℝ) g, ∃ u : ℤ → U,
      ∀ k : ℤ, Dynamics.biTrajectory f p u k ∈ chainStripD1 (2 : ℝ) g) ∧
    (∀ p ∈ chainStripD1 (2 : ℝ) g, ∀ q ∈ chainStripD1 (2 : ℝ) g,
      Dynamics.IsChainControllable f p q) := by
  intro U g u_m u_M S f
  have : Nonempty U := ⟨u_m⟩
  let _ : Zero U := ⟨⟨0, ⟨by norm_num, by norm_num⟩⟩⟩
  have hUcomp : IsCompact (Set.univ : Set U) := isCompact_iff_isCompact_univ.mp isCompact_Icc
  have hUconn : IsConnected (Set.univ : Set U) :=
    @isConnected_univ U _
      (isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)))
  have hg : Continuous g := continuous_subtype_val
  have hne_g : (Set.range g).Nonempty := ⟨-1, u_m, rfl⟩
  have hbelow_g : BddBelow (Set.range g) := ⟨-1, by rintro _ ⟨u, rfl⟩; exact u.2.1⟩
  have habove_g : BddAbove (Set.range g) := ⟨1, by rintro _ ⟨u, rfl⟩; exact u.2.2⟩
  have hum : g u_m = sInf (Set.range g) :=
    le_antisymm (le_csInf hne_g (by rintro _ ⟨u, rfl⟩; exact u.2.1))
      (csInf_le hbelow_g ⟨u_m, rfl⟩)
  have huM : g u_M = sSup (Set.range g) :=
    le_antisymm (le_csSup habove_g ⟨u_M, rfl⟩)
      (csSup_le hne_g (by rintro _ ⟨u, rfl⟩; exact u.2.2))
  have hmul : 0 < ((2 : ℝ) + g u_m) * ((2 : ℝ) + g u_M) := by dsimp [g, u_m, u_M]; norm_num
  have hS_ne : S.Nonempty := ⟨1, zero_lt_one,
    by rw [minDrift_eq_of_pos hUcomp 2 hg zero_lt_one hum]; dsimp [g, u_m]; norm_num,
    by rw [maxDrift_eq_of_pos hUcomp 2 hg zero_lt_one huM]; dsimp [g, u_M]; norm_num⟩
  have hbdd : BddAbove S :=
    (bddAbove_strictFibers_iff_mul_pos hUcomp 2 hg hum huM hS_ne).mpr hmul
  have hbounded : Bornology.IsBounded S :=
    (isBounded_strictFibers_iff_mul_pos hUcomp 2 hg hum huM hS_ne).mpr hmul
  have hstrip : chainStripD1 (2 : ℝ) g = {p : AffTwoPos | (2 : ℝ) / 3 ≤ p.1.1 ∧ p.1.1 ≤ 2} := by
    have heq := chainStripD1_eq_of_extrema_pos hUcomp 2 hg hum huM (by dsimp [g, u_m]; norm_num)
    convert heq using 3
    dsimp [g, u_m, u_M]; norm_num
  have hm1 : minDrift (2 : ℝ) g 1 < 0 := by
    rw [minDrift_eq_of_pos hUcomp 2 hg zero_lt_one hum]; dsimp [g, u_m]; norm_num
  have hM1 : 0 < maxDrift (2 : ℝ) g 1 := by
    rw [maxDrift_eq_of_pos hUcomp 2 hg zero_lt_one huM]; dsimp [g, u_M]; norm_num
  have hcs1 : Dynamics.IsControlSet f (fiberSet ⟨1, zero_lt_one⟩) :=
    isControlSet_fiberSet_of_d_eq_one hUcomp hUconn 2 1 rfl hg ⟨1, zero_lt_one⟩ hm1 hM1
  obtain ⟨hne_strip, hinv_strip, hchain_strip⟩ :=
    chainStripD1_invariant_and_chainControllable hUcomp hUconn 2 1 rfl hg
      (by change ((0 : U) : ℝ) = 0; rfl)
  exact ⟨hum, huM, hmul, hbdd, hbounded, hstrip, hcs1, hne_strip, hinv_strip, hchain_strip⟩

end Papers.arxiv_2304_08705
