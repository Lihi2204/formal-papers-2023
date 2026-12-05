module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.WalkMeasures
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree

import PaperLib.Probability.TreeHeatKernel.Boundary

/-!
# Process-Coupling Counterexample on Regular Trees

Formalizes the Section 1.3 process-coupling counterexample of Angel–Richey–Spinka–Yehudayoff
(`arXiv:2302.00760`, lines 247–256): on any $d$-regular tree ($d \ge 2$) rooted at $v_0$,
applying the identity at $t = 1, 2$ and an automorphism $\pi_3$ swapping a neighbor $w_0$
with $v_0$ at $t = 3$ yields
$$
\mathbb{P}[|X_2| + |X_3| \le 2] = \frac{1}{d+1} + \frac{4d}{(d+1)^3}
  < \frac{1}{d+1} + \frac{5d-1}{(d+1)^3} = \mathbb{P}[|Y_2| + |Y_3| \le 2],
$$
ruling out any process coupling with $|X_t| \le |Y_t|$ simultaneously for all $t$.

## Main declarations

* `Papers.arxiv_2302_00760.regularTreeBranchSwapAut`,
  `Papers.arxiv_2302_00760.exists_adj_and_aut_swap`,
  `Papers.arxiv_2302_00760.counterexamplePerm`.
* `Papers.arxiv_2302_00760.lazyWalkMeasure_dist_two_add_three`,
  `Papers.arxiv_2302_00760.permutedLazyWalkMeasure_dist_two_add_three`,
  `Papers.arxiv_2302_00760.lazyWalkMeasure_dist_two_add_three_lt_permuted`,
  `Papers.arxiv_2302_00760.not_exists_processCoupling_le_dist`,
  `Papers.arxiv_2302_00760.exists_permutedLazyWalkMeasure_not_exists_processCoupling_le_dist`.

## Source correspondence

* `permuted-RW-20.tex` Section 1.3 (lines 247–256).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators
open Filter Finset MeasureTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section Counterexample

private def regularTreeBranchSwapFun (q : ℕ) : RegularTreeBranch q → RegularTreeBranch q
  | .base => .branch 0 []
  | .branch j l => if hj : j = 0 then
      if hl : l = [] then .base else .branch (l.getLast hl).succ l.dropLast
    else .branch 0 (l ++ [j.pred hj])

private lemma regularTreeBranchSwapFun_involutive (q : ℕ) :
    Function.Involutive (regularTreeBranchSwapFun q) := by
  rintro (_ | ⟨j, l⟩)
  · simp [regularTreeBranchSwapFun]
  · by_cases hj : j = 0
    · subst hj; by_cases hl : l = [] <;> simp [regularTreeBranchSwapFun, hl,
        List.dropLast_append_getLast]
    · simp [regularTreeBranchSwapFun, hj]

private lemma regularTreeBranchSwapFun_adj_of_parent {q : ℕ} {u v : RegularTreeBranch q}
    (hp : v.parent = some u) : (regularTreeBranchGraph q).Adj (regularTreeBranchSwapFun q u)
      (regularTreeBranchSwapFun q v) := by
  rcases v with _ | ⟨j, _ | ⟨c, l'⟩⟩
  · simp at hp
  · simp only [RegularTreeBranch.parent_branch_nil, Option.some.injEq] at hp; subst hp
    by_cases hj : j = 0 <;> simp [regularTreeBranchSwapFun, hj]
  · simp only [RegularTreeBranch.parent_branch_cons, Option.some.injEq] at hp; subst hp
    by_cases hj : j = 0
    · subst hj; rcases l' with _ | ⟨c', l''⟩
      · simp [regularTreeBranchSwapFun]
      · have hne : c' :: l'' ≠ [] := List.cons_ne_nil _ _
        simp only [regularTreeBranchSwapFun, ↓reduceDIte, hne, List.cons_ne_nil,
          List.getLast_cons hne, List.dropLast_cons_of_ne_nil hne]
        exact regularTreeBranchGraph_adj.mpr (Or.inl rfl)
    · simp only [regularTreeBranchSwapFun, hj, ↓reduceDIte, List.cons_append]
      exact regularTreeBranchGraph_adj.mpr (Or.inl rfl)

/-- Involution graph automorphism of `regularTreeBranchGraph q` swapping `.base` and
`.branch 0 []`. -/
def regularTreeBranchSwapAut (q : ℕ) : regularTreeBranchGraph q ≃g regularTreeBranchGraph q where
  toEquiv := (regularTreeBranchSwapFun_involutive q).toPerm _
  map_rel_iff' {u v} := by
    change (regularTreeBranchGraph q).Adj (regularTreeBranchSwapFun q u)
      (regularTreeBranchSwapFun q v) ↔ (regularTreeBranchGraph q).Adj u v
    have hfor : ∀ a b, (regularTreeBranchGraph q).Adj a b → (regularTreeBranchGraph q).Adj
        (regularTreeBranchSwapFun q a) (regularTreeBranchSwapFun q b) := fun a b hab ↦
      (regularTreeBranchGraph_adj.mp hab).elim regularTreeBranchSwapFun_adj_of_parent
        fun ha ↦ (regularTreeBranchSwapFun_adj_of_parent ha).symm
    refine ⟨fun h ↦ ?_, hfor u v⟩
    have h2 := hfor _ _ h
    rwa [regularTreeBranchSwapFun_involutive q u, regularTreeBranchSwapFun_involutive q v] at h2

@[simp] theorem regularTreeBranchSwapAut_base (q : ℕ) :
    regularTreeBranchSwapAut q .base = .branch 0 [] := by
  change regularTreeBranchSwapFun q .base = _; rfl

@[simp] theorem regularTreeBranchSwapAut_branch_zero (q : ℕ) :
    regularTreeBranchSwapAut q (.branch 0 []) = .base := by
  change regularTreeBranchSwapFun q (.branch 0 []) = .base; simp [regularTreeBranchSwapFun]

/-- Any locally finite $d$-regular tree ($d \ge 1$) rooted at $v_0$ admits a neighbor $w_0$ of
$v_0$ and a graph automorphism $\pi_3 : T \simeq_g T$ swapping $w_0$ and $v_0$. -/
theorem exists_adj_and_aut_swap {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] {d : ℕ}
    (hd : 1 ≤ d) (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    ∃ (w₀ : V) (π₃ : T ≃g T), T.Adj v₀ w₀ ∧ π₃ w₀ = v₀ ∧ π₃ v₀ = w₀ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨φ, hφ0⟩ := exists_iso_regularTreeBranchGraph T hTree hReg v₀
  refine ⟨φ (.branch 0 []), (φ.symm.trans (regularTreeBranchSwapAut q)).trans φ, ?_, ?_, ?_⟩
  · rw [← hφ0, φ.map_rel_iff]; exact regularTreeBranchGraph_adj.mpr (Or.inl rfl)
  · simp [hφ0]
  · simp [← hφ0]

/-- Permutation schedule for the Section 1.3 counterexample: identity at all times except $t = 3$,
where $\pi_3$ is applied. -/
def counterexamplePerm {V : Type*} {T : SimpleGraph V} (π₃ : T ≃g T) (t : ℕ) : Equiv.Perm V :=
  if t = 3 then π₃.toEquiv else Equiv.refl V

theorem counterexamplePerm_def {V : Type*} {T : SimpleGraph V} (π₃ : T ≃g T) (t : ℕ) :
    counterexamplePerm π₃ t = if t = 3 then π₃.toEquiv else Equiv.refl V := by
  rw [counterexamplePerm]

private lemma lintegral_eval_succ_inhomogWalkMeasure {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (K : ℕ → V → PMF V) (v₀ : V) (t : ℕ)
    (h : V → ℝ≥0∞) : ∫⁻ x, h (x (t + 1)) ∂(inhomogWalkMeasure K v₀) =
      ∫⁻ x, (∑' z : V, K t (x t) z * h z) ∂(inhomogWalkMeasure K v₀) := by
  have h1 := lintegral_inhomogWalkMeasure_frestrictLe_succ K v₀ t (fun _ z ↦ h z)
  rwa [lintegral_map (measurable_of_countable _) (Preorder.measurable_frestrictLe t)] at h1

private lemma lintegral_two_three_inhomogWalkMeasure {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (K : ℕ → V → PMF V) (v₀ : V) (g : V → V → ℝ≥0∞) :
    ∫⁻ x, g (x 2) (x 3) ∂(inhomogWalkMeasure K v₀) =
      ∑' x₁ : V, K 0 v₀ x₁ * ∑' x₂ : V, K 1 x₁ x₂ * ∑' x₃ : V, K 2 x₂ x₃ * g x₂ x₃ := by
  let h₂ := fun x₂ ↦ ∑' x₃, K 2 x₂ x₃ * g x₂ x₃; let h₁ := fun x₁ ↦ ∑' x₂, K 1 x₁ x₂ * h₂ x₂
  have h3 := lintegral_inhomogWalkMeasure_frestrictLe_succ K v₀ 2
    (fun y z ↦ g (y ⟨2, Finset.mem_Iic.mpr le_rfl⟩) z)
  rw [lintegral_map (measurable_of_countable _) (Preorder.measurable_frestrictLe 2)] at h3
  have h0 : ∫⁻ x, (∑' x₁, K 0 (x 0) x₁ * h₁ x₁) ∂(inhomogWalkMeasure K v₀) =
      ∑' x₁, K 0 v₀ x₁ * h₁ x₁ := by
    rw [← lintegral_map (Measurable.of_discrete (f := fun v ↦ ∑' x₁, K 0 v x₁ * h₁ x₁))
      (measurable_pi_apply 0), map_eval_inhomogWalkMeasure, inhomogDist_zero,
      PMF.toMeasure_pure, lintegral_dirac]
  exact h3.trans ((lintegral_eval_succ_inhomogWalkMeasure K v₀ 1 h₂).trans
    ((lintegral_eval_succ_inhomogWalkMeasure K v₀ 0 h₁).trans h0))

private lemma tsum_lazyStep_mul {V : Type*} [DecidableEq V] (T : SimpleGraph V) [T.LocallyFinite]
    {d : ℕ} (hReg : T.IsRegularOfDegree d) (u : V) (h : V → ℝ≥0∞) :
    ∑' z : V, lazyStep T u z * h z = ((d + 1 : ℝ≥0∞))⁻¹ * ∑ z ∈ closedNhd T u, h z := by
  rw [show (fun z ↦ lazyStep T u z * h z) = fun z ↦ if z ∈ closedNhd T u then
      ((d + 1 : ℝ≥0∞))⁻¹ * h z else 0 from funext fun z ↦ by
      rw [lazyStep_apply, card_closedNhd_of_regular T hReg u]; split_ifs <;> simp,
    tsum_eq_sum (s := closedNhd T u) (fun z hz ↦ by simp [hz]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun z hz ↦ by simp [hz]

private lemma tsum_permute_lazyStep_mul {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] {d : ℕ} (hReg : T.IsRegularOfDegree d) (σ : Equiv.Perm V) (u : V)
    (h : V → ℝ≥0∞) : ∑' z : V, permutePMF σ (lazyStep T u) z * h z =
      ((d + 1 : ℝ≥0∞))⁻¹ * ∑ z ∈ closedNhd T u, h (σ z) := by
  simp_rw [permutePMF_apply]; rw [← Equiv.tsum_eq σ (fun c ↦ lazyStep T u (σ.symm c) * h c)]
  simp only [Equiv.symm_apply_apply]; exact tsum_lazyStep_mul T hReg u (fun z ↦ h (σ z))

private lemma isChild_of_adj_root {V : Type*} (T : SimpleGraph V) (hTree : T.IsTree) {v₀ u : V}
    (hadj : T.Adj v₀ u) : hTree.IsChild v₀ v₀ u :=
  hTree.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by rw [T.dist_self, T.dist_eq_one_iff_adj.mpr hadj]⟩

private lemma neighborFinset_eq_insert_childrenFinset {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [T.LocallyFinite] (hTree : T.IsTree) {v₀ u y : V}
    (hy : hTree.IsChild v₀ u y) : T.neighborFinset y = insert u (hTree.childrenFinset v₀ y) ∧
      u ∉ hTree.childrenFinset v₀ y ∧ y ∉ insert u (hTree.childrenFinset v₀ y) := by
  have hnot : u ∉ hTree.childrenFinset v₀ y := fun hc ↦ by
    have := hy.vertexLength_eq; have := (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq; omega
  refine ⟨by ext z; simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
             exact ⟨fun hz ↦ ((hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hz).elim Or.inr
               fun hp ↦ Or.inl (hp.unique_parent hy), fun h ↦ h.elim (· ▸ hy.adj.symm) (·.adj)⟩,
    hnot, by simp only [Finset.mem_insert, hTree.mem_childrenFinset_iff, not_or]
             exact ⟨hy.ne.symm, fun hc ↦ hc.ne rfl⟩⟩

private lemma sum_closedNhd_of_isChild {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) {v₀ u y : V} (hy : hTree.IsChild v₀ u y) (f : V → ℝ≥0∞) :
    ∑ z ∈ closedNhd T y, f z = f y + f u + ∑ z ∈ hTree.childrenFinset v₀ y, f z := by
  obtain ⟨heq, hnot_u, hnot_y⟩ := neighborFinset_eq_insert_childrenFinset T hTree hy
  rw [closedNhd_def, heq, Finset.sum_insert hnot_y, Finset.sum_insert hnot_u, add_assoc]

private lemma dist_eq_one_add_of_adj_ne_isAncestor {V : Type*} (T : SimpleGraph V)
    (hTree : T.IsTree) {v₀ w₀ u z : V} (hw₀ : T.Adj v₀ w₀) (hu : T.Adj v₀ u)
    (hne : u ≠ w₀) (hz : hTree.IsAncestor v₀ u z) : T.dist w₀ z = 1 + T.dist v₀ z := by
  have hmet := hTree.dist_add_two_mul_dist_confluent v₀ w₀ z
  have hdw := hTree.isAncestor_iff_dist_add_dist_eq.mp (hTree.confluent_isAncestor_left v₀ w₀ z)
  have hcomm : T.dist (hTree.confluent v₀ w₀ z) w₀ = T.dist w₀ (hTree.confluent v₀ w₀ z) :=
    T.dist_comm
  rw [T.dist_eq_one_iff_adj.mpr hw₀] at hmet hdw; rw [hcomm] at hdw
  have hc0 : hTree.confluent v₀ w₀ z = v₀ := by
    by_contra hcv; have := hTree.connected.pos_dist_of_ne (Ne.symm hcv)
    have hceqw := hTree.connected.dist_eq_zero_iff.mp
      (by omega : T.dist w₀ (hTree.confluent v₀ w₀ z) = 0)
    exact hne (hTree.eq_of_isAncestor_of_dist_eq (hceqw ▸ hTree.confluent_isAncestor_right v₀ w₀ z)
      hz (by rw [T.dist_eq_one_iff_adj.mpr hw₀, T.dist_eq_one_iff_adj.mpr hu])).symm
  rwa [hc0, T.dist_self, mul_zero, add_zero] at hmet

private lemma measurableSet_dist_two_add_three {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (T : SimpleGraph V) (v₀ : V) :
    MeasurableSet {x : ℕ → V | T.dist v₀ (x 2) + T.dist v₀ (x 3) ≤ 2} :=
  (MeasurableSet.of_discrete (s := {n : ℕ | n ≤ 2})).preimage <|
    ((Measurable.of_discrete (f := fun v : V ↦ T.dist v₀ v)).comp (measurable_pi_apply 2)).add
      ((Measurable.of_discrete (f := fun v : V ↦ T.dist v₀ v)).comp (measurable_pi_apply 3))

private lemma inv_pow_three_mul_ennreal_eq {d : ℕ} (k : ℕ) :
    (((d + 1 : ℝ≥0∞))⁻¹ ^ 3 * (k : ℝ≥0∞)).toReal = (k : ℝ) / (d + 1 : ℝ) ^ 3 := by
  rw [show (d + 1 : ℝ≥0∞) = ((d + 1 : ℕ) : ℝ≥0∞) by norm_cast]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast; field_simp [show (d + 1 : ℝ) ≠ 0 by positivity]

private lemma tsum_lazyStep_two_three {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] {d : ℕ} (hReg : T.IsRegularOfDegree d) (v₀ : V) (S : V → ℝ≥0∞) :
    (∑' x₁ : V, lazyStep T v₀ x₁ * ∑' x₂ : V, lazyStep T x₁ x₂ * (((d + 1 : ℝ≥0∞))⁻¹ * S x₂)) =
      ((d + 1 : ℝ≥0∞))⁻¹ ^ 3 * ((∑ x₂ ∈ closedNhd T v₀, S x₂) +
        ∑ x₁ ∈ T.neighborFinset v₀, ∑ x₂ ∈ closedNhd T x₁, S x₂) := by
  have h1 : ∀ x₁, (∑' x₂, lazyStep T x₁ x₂ * (((d + 1 : ℝ≥0∞))⁻¹ * S x₂)) =
      ((d + 1 : ℝ≥0∞))⁻¹ ^ 2 * ∑ x₂ ∈ closedNhd T x₁, S x₂ := fun x₁ ↦ by
    rw [show (fun x₂ ↦ lazyStep T x₁ x₂ * (((d + 1 : ℝ≥0∞))⁻¹ * S x₂)) = fun x₂ ↦
      ((d + 1 : ℝ≥0∞))⁻¹ * (lazyStep T x₁ x₂ * S x₂) from funext fun _ ↦ by ring,
      ENNReal.tsum_mul_left, tsum_lazyStep_mul T hReg x₁ S, ← mul_assoc, sq]
  simp_rw [h1, show ∀ x₁, lazyStep T v₀ x₁ * (((d + 1 : ℝ≥0∞))⁻¹ ^ 2 * ∑ x₂ ∈ closedNhd T x₁,
      S x₂) = ((d + 1 : ℝ≥0∞))⁻¹ ^ 2 * (lazyStep T v₀ x₁ * ∑ x₂ ∈ closedNhd T x₁, S x₂) from
    fun _ ↦ by ring, ENNReal.tsum_mul_left, tsum_lazyStep_mul T hReg v₀]
  conv_lhs => rw [closedNhd_def T v₀, Finset.sum_insert (T.notMem_neighborFinset_self v₀)]
  ring

private lemma dist_le_one_of_mem_closedNhd {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] {u z : V} (hz : z ∈ closedNhd T u) : T.dist u z ≤ 1 := by
  rcases (mem_closedNhd_iff T).mp hz with rfl | h <;> [simp; simp [T.dist_eq_one_iff_adj.mpr h]]

private lemma dist_isChild_of_adj {V : Type*} (T : SimpleGraph V) (hTree : T.IsTree)
    {v₀ u y : V} (hu : T.Adj v₀ u) (hy : hTree.IsChild v₀ u y) : T.dist v₀ y = 2 := by
  rw [(hTree.isChild_iff_adj_and_dist_eq.mp hy).2, T.dist_eq_one_iff_adj.mpr hu]

private lemma measureReal_dist_two_add_three_eq {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) (K : ℕ → V → PMF V) (v₀ : V) :
    (inhomogWalkMeasure K v₀).real {x : ℕ → V | T.dist v₀ (x 2) + T.dist v₀ (x 3) ≤ 2} =
      (∑' x₁ : V, K 0 v₀ x₁ * ∑' x₂ : V, K 1 x₁ x₂ * ∑' x₃ : V, K 2 x₂ x₃ *
        if T.dist v₀ x₂ + T.dist v₀ x₃ ≤ 2 then (1 : ℝ≥0∞) else 0).toReal := by
  rw [measureReal_def, ← lintegral_indicator_one (measurableSet_dist_two_add_three T v₀)]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [lintegral_two_three_inhomogWalkMeasure K v₀
    (fun a b ↦ if T.dist v₀ a + T.dist v₀ b ≤ 2 then (1 : ℝ≥0∞) else 0)]

/-- Exact value of $\mathbb{P}[|X_2| + |X_3| \le 2]$ for the standard lazy random walk on any
locally finite $d$-regular tree. -/
theorem lazyWalkMeasure_dist_two_add_three {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite] {d : ℕ}
    (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    (lazyWalkMeasure T v₀).real {x : ℕ → V | T.dist v₀ (x 2) + T.dist v₀ (x 3) ≤ 2} =
      1 / (d + 1 : ℝ) + 4 * (d : ℝ) / (d + 1 : ℝ) ^ 3 := by
  let g : V → V → ℝ≥0∞ := fun a b ↦ if T.dist v₀ a + T.dist v₀ b ≤ 2 then 1 else 0
  let S : V → ℝ≥0∞ := fun a ↦ ∑ b ∈ closedNhd T a, g a b
  have hS_v0 : S v₀ = (d + 1 : ℝ≥0∞) := by
    have h1 : ∀ b ∈ closedNhd T v₀, g v₀ b = 1 := fun b hb ↦ by
      have := dist_le_one_of_mem_closedNhd T hb; dsimp [g]; simp [show T.dist v₀ b ≤ 2 by omega]
    dsimp [S]; rw [Finset.sum_congr rfl h1, Finset.sum_const,
      card_closedNhd_of_regular T hReg v₀, nsmul_eq_mul, mul_one]; simp
  have hS_adj : ∀ u, T.Adj v₀ u → S u = 2 := fun u hu ↦ by
    have hdu := T.dist_eq_one_iff_adj.mpr hu
    have hch : ∑ y ∈ hTree.childrenFinset v₀ u, g u y = 0 := Finset.sum_eq_zero fun y hy ↦ by
      simp [g, hdu, dist_isChild_of_adj T hTree hu (hTree.mem_childrenFinset_iff.mp hy)]
    dsimp [S]; rw [sum_closedNhd_of_isChild T hTree (isChild_of_adj_root T hTree hu), hch, add_zero]
    simp [g, hdu, one_add_one_eq_two]
  have hS_child : ∀ u y, T.Adj v₀ u → hTree.IsChild v₀ u y → S y = 0 := fun u y hu hy ↦ by
    have hdy := dist_isChild_of_adj T hTree hu hy
    have hch : ∑ z ∈ hTree.childrenFinset v₀ y, g y z = 0 := Finset.sum_eq_zero fun z hz ↦ by
      simp [g, hdy, (hTree.isChild_iff_adj_and_dist_eq.mp (hTree.mem_childrenFinset_iff.mp hz)).2]
    dsimp [S]; rw [sum_closedNhd_of_isChild T hTree hy, hch, add_zero]
    simp [g, T.dist_eq_one_iff_adj.mpr hu, hdy]
  rw [lazyWalkMeasure_def, measureReal_dist_two_add_three_eq]
  simp_rw [show ∀ x₂ x₃, (if T.dist v₀ x₂ + T.dist v₀ x₃ ≤ 2 then (1 : ℝ≥0∞) else 0) = g x₂ x₃
    from fun _ _ ↦ rfl, fun x₂ ↦ tsum_lazyStep_mul T hReg x₂ (g x₂),
    show ∀ x₂, ∑ b ∈ closedNhd T x₂, g x₂ b = S x₂ from fun _ ↦ rfl,
    tsum_lazyStep_two_three T hReg v₀ S]
  have hsum_v0 : ∑ x₂ ∈ closedNhd T v₀, S x₂ = (d + 1 : ℝ≥0∞) + 2 * (d : ℝ≥0∞) := by
    rw [closedNhd_def, Finset.sum_insert (T.notMem_neighborFinset_self v₀), hS_v0,
      Finset.sum_congr rfl fun x₂ hx₂ ↦ hS_adj x₂ ((T.mem_neighborFinset v₀ x₂).mp hx₂),
      Finset.sum_const, T.card_neighborFinset_eq_degree, hReg v₀, nsmul_eq_mul, mul_comm]
  have hsum_nb : ∑ x₁ ∈ T.neighborFinset v₀, ∑ x₂ ∈ closedNhd T x₁, S x₂ =
      (d : ℝ≥0∞) * ((d + 1 : ℝ≥0∞) + 2) := by
    rw [Finset.sum_congr rfl (fun x₁ hx₁ ↦ by
        have ha := (T.mem_neighborFinset v₀ x₁).mp hx₁
        rw [sum_closedNhd_of_isChild T hTree (isChild_of_adj_root T hTree ha), hS_adj x₁ ha, hS_v0,
          Finset.sum_eq_zero fun y hy ↦ hS_child x₁ y ha (hTree.mem_childrenFinset_iff.mp hy),
          add_zero, add_comm]),
      Finset.sum_const, T.card_neighborFinset_eq_degree, hReg v₀, nsmul_eq_mul]
  rw [show (∑ x₂ ∈ closedNhd T v₀, S x₂) + ∑ x₁ ∈ T.neighborFinset v₀, ∑ x₂ ∈ closedNhd T x₁, S x₂ =
      (((d + 1) ^ 2 + 4 * d : ℕ) : ℝ≥0∞) by rw [hsum_v0, hsum_nb]; push_cast; ring,
    inv_pow_three_mul_ennreal_eq ((d + 1) ^ 2 + 4 * d)]
  push_cast; field_simp [show (d + 1 : ℝ) ≠ 0 by positivity]

private lemma dist_ne_zero_of_dist_ne_one {V : Type*} (T : SimpleGraph V) (hTree : T.IsTree)
    {v₀ w₀ x : V} (hadj : T.Adj v₀ w₀) (hdx : T.dist v₀ x ≠ 1) : T.dist w₀ x ≠ 0 := fun h0 ↦ by
  rw [T.dist_comm, hTree.connected.dist_eq_zero_iff] at h0
  exact hdx (h0 ▸ T.dist_eq_one_iff_adj.mpr hadj)

/-- Exact value of $\mathbb{P}[|Y_2| + |Y_3| \le 2]$ for the permuted lazy walk using
`counterexamplePerm π₃` when $\pi_3$ maps a neighbor $w_0$ of $v_0$ to $v_0$. -/
theorem permutedLazyWalkMeasure_dist_two_add_three {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite] {d : ℕ}
    (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) {v₀ w₀ : V} (hadj : T.Adj v₀ w₀)
    {π₃ : T ≃g T} (hπ : π₃ w₀ = v₀) : (permutedLazyWalkMeasure T (counterexamplePerm π₃) v₀).real
      {x : ℕ → V | T.dist v₀ (x 2) + T.dist v₀ (x 3) ≤ 2} =
      1 / (d + 1 : ℝ) + (5 * (d : ℝ) - 1) / (d + 1 : ℝ) ^ 3 := by
  let f : V → V → ℝ≥0∞ := fun a z ↦ if T.dist v₀ a + T.dist w₀ z ≤ 2 then 1 else 0
  let S : V → ℝ≥0∞ := fun a ↦ ∑ z ∈ closedNhd T a, f a z
  rw [permutedLazyWalkMeasure_def, measureReal_dist_two_add_three_eq]
  have hK01 : ∀ t ≤ 1, ∀ v, permutePMF (counterexamplePerm π₃ (t + 1)) (lazyStep T v) =
      lazyStep T v := fun t _ v ↦ by
    ext z; rw [counterexamplePerm_def]; simp [permutePMF_apply, show t + 1 ≠ 3 by omega]
  simp_rw [hK01 0 (by omega), hK01 1 (by omega), show ∀ v : V,
    permutePMF (counterexamplePerm π₃ (2 + 1)) (lazyStep T v) = permutePMF π₃.toEquiv (lazyStep T v)
    from fun _ ↦ rfl]
  have hinner : ∀ x₂, ∑' x₃, permutePMF π₃.toEquiv (lazyStep T x₂) x₃ *
      (if T.dist v₀ x₂ + T.dist v₀ x₃ ≤ 2 then (1 : ℝ≥0∞) else 0) =
      ((d + 1 : ℝ≥0∞))⁻¹ * S x₂ := fun x₂ ↦ by
    rw [tsum_permute_lazyStep_mul T hReg π₃.toEquiv x₂]
    exact congrArg _ (Finset.sum_congr rfl fun z _ ↦ by
      change (if T.dist v₀ x₂ + T.dist v₀ (π₃ z) ≤ 2 then (1 : ℝ≥0∞) else 0) = f x₂ z
      dsimp [f]; rw [← hπ, π₃.dist_eq])
  simp_rw [hinner]; rw [tsum_lazyStep_two_three T hReg v₀ S]
  have hS_full : ∀ a, (∀ z ∈ closedNhd T a, T.dist v₀ a + T.dist w₀ z ≤ 2) →
      S a = (d + 1 : ℝ≥0∞) := fun a ha ↦ by
    dsimp [S]; rw [Finset.sum_congr rfl fun z hz ↦ show f a z = 1 from ite_eq_left_iff.mpr
      fun h ↦ absurd (ha z hz) h, Finset.sum_const, card_closedNhd_of_regular T hReg a,
      nsmul_eq_mul, mul_one]; simp
  have hS_v0 : S v₀ = (d + 1 : ℝ≥0∞) := hS_full v₀ fun z hz ↦ by
    have := dist_le_one_of_mem_closedNhd T hz
    have := hTree.connected.dist_triangle (u := w₀) (v := v₀) (w := z)
    rw [T.dist_eq_one_iff_adj.mpr hadj.symm] at this; simp only [T.dist_self, zero_add]; omega
  have hS_w0 : S w₀ = (d + 1 : ℝ≥0∞) := hS_full w₀ fun z hz ↦ by
    have := dist_le_one_of_mem_closedNhd T hz; rw [T.dist_eq_one_iff_adj.mpr hadj]; omega
  have hS_other_adj : ∀ u, T.Adj v₀ u → u ≠ w₀ → S u = 1 := fun u hu hne ↦ by
    have hdu := T.dist_eq_one_iff_adj.mpr hu
    have hdw_u := (dist_eq_one_add_of_adj_ne_isAncestor T hTree hadj hu hne
      (hTree.isAncestor_refl v₀ u)).trans (congrArg (1 + ·) hdu)
    have hch : ∑ z ∈ hTree.childrenFinset v₀ u, f u z = 0 := Finset.sum_eq_zero fun z hz ↦ by
      have hcz := hTree.mem_childrenFinset_iff.mp hz
      have hdwz := (dist_eq_one_add_of_adj_ne_isAncestor T hTree hadj hu hne
        hcz.isAncestor).trans (congrArg (1 + ·) (dist_isChild_of_adj T hTree hu hcz))
      dsimp [f]; simp [hdu, hdwz]
    dsimp [S, f]; rw [sum_closedNhd_of_isChild T hTree (isChild_of_adj_root T hTree hu), hch]
    simp [hdu, hdw_u, T.dist_eq_one_iff_adj.mpr hadj.symm]
  have hS_cz : ∀ u y, T.Adj v₀ u → hTree.IsChild v₀ u y →
      ∑ z ∈ hTree.childrenFinset v₀ y, f y z = 0 := fun u y hu hy ↦ by
    have hdy := dist_isChild_of_adj T hTree hu hy; refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hdz : T.dist v₀ z = 3 := by
      rw [(hTree.isChild_iff_adj_and_dist_eq.mp (hTree.mem_childrenFinset_iff.mp hz)).2, hdy]
    dsimp [f]; simp [hdy, dist_ne_zero_of_dist_ne_one T hTree hadj (by omega : T.dist v₀ z ≠ 1)]
  have hS_cw : ∀ y, hTree.IsChild v₀ w₀ y → S y = 1 := fun y hy ↦ by
    dsimp [S, f]; rw [sum_closedNhd_of_isChild T hTree hy, hS_cz w₀ y hadj hy, add_zero,
      dist_isChild_of_adj T hTree hadj hy]; simp [T.dist_eq_one_iff_adj.mpr hy.adj]
  have hS_co : ∀ u y, T.Adj v₀ u → u ≠ w₀ → hTree.IsChild v₀ u y → S y = 0 := fun u y hu hne hy ↦ by
    have hdy := dist_isChild_of_adj T hTree hu hy
    have hdw_u : T.dist w₀ u ≠ 0 := fun h0 ↦ hne (hTree.connected.dist_eq_zero_iff.mp h0).symm
    dsimp [S, f]; rw [sum_closedNhd_of_isChild T hTree hy, hS_cz u y hu hy, add_zero, hdy]
    simp [dist_ne_zero_of_dist_ne_one T hTree hadj (by omega : T.dist v₀ y ≠ 1), hdw_u]
  have hw0_mem : w₀ ∈ T.neighborFinset v₀ := (T.mem_neighborFinset v₀ w₀).mpr hadj
  have hd_pos : 1 ≤ d := by
    have := Finset.card_pos.mpr ⟨w₀, hw0_mem⟩
    rwa [T.card_neighborFinset_eq_degree, hReg v₀] at this
  have hcard_er : ((T.neighborFinset v₀).erase w₀).card = d - 1 := by
    rw [Finset.card_erase_of_mem hw0_mem, T.card_neighborFinset_eq_degree, hReg v₀]
  have hsum_v0 : ∑ x₂ ∈ closedNhd T v₀, S x₂ =
      (d + 1 : ℝ≥0∞) + (d + 1 : ℝ≥0∞) + ((d - 1 : ℕ) : ℝ≥0∞) := by
    rw [closedNhd_def, Finset.sum_insert (T.notMem_neighborFinset_self v₀), hS_v0,
      ← Finset.add_sum_erase _ S hw0_mem, hS_w0, Finset.sum_congr rfl fun x₂ hx₂ ↦ hS_other_adj x₂
        ((T.mem_neighborFinset v₀ x₂).mp (Finset.mem_of_mem_erase hx₂))
        (Finset.ne_of_mem_erase hx₂), Finset.sum_const, hcard_er, nsmul_eq_mul, mul_one]; ring
  have hcard_ch : (hTree.childrenFinset v₀ w₀).card = d - 1 := by
    obtain ⟨heq, hnot, _⟩ :=
      neighborFinset_eq_insert_childrenFinset T hTree (isChild_of_adj_root T hTree hadj)
    have hcard := (T.card_neighborFinset_eq_degree w₀).trans (hReg w₀)
    rw [heq, Finset.card_insert_of_notMem hnot] at hcard; omega
  have hsum_nb : ∑ x₁ ∈ T.neighborFinset v₀, ∑ x₂ ∈ closedNhd T x₁, S x₂ =
      ((d + 1 : ℝ≥0∞) + (d + 1 : ℝ≥0∞) + ((d - 1 : ℕ) : ℝ≥0∞)) +
        ((d - 1 : ℕ) : ℝ≥0∞) * ((d + 1 : ℝ≥0∞) + 1) := by
    rw [← Finset.add_sum_erase _ _ hw0_mem,
      sum_closedNhd_of_isChild T hTree (isChild_of_adj_root T hTree hadj), hS_w0, hS_v0,
      Finset.sum_congr rfl fun y hy ↦ hS_cw y (hTree.mem_childrenFinset_iff.mp hy),
      Finset.sum_const, hcard_ch, nsmul_eq_mul, mul_one]; congr 1
    rw [Finset.sum_congr rfl (fun x₁ hx₁ ↦ by
      have ha := (T.mem_neighborFinset v₀ x₁).mp (Finset.mem_of_mem_erase hx₁)
      have hne1 := Finset.ne_of_mem_erase hx₁
      rw [sum_closedNhd_of_isChild T hTree (isChild_of_adj_root T hTree ha), hS_other_adj x₁ ha
        hne1, hS_v0, Finset.sum_eq_zero fun y hy ↦ hS_co x₁ y ha hne1
        (hTree.mem_childrenFinset_iff.mp hy), add_zero, add_comm]),
      Finset.sum_const, hcard_er, nsmul_eq_mul]
  let k_nat : ℕ := (2 * (d + 1) + (d - 1)) + ((2 * (d + 1) + (d - 1)) + (d - 1) * (d + 2))
  rw [show (∑ x₂ ∈ closedNhd T v₀, S x₂) + ∑ x₁ ∈ T.neighborFinset v₀, ∑ x₂ ∈ closedNhd T x₁, S x₂ =
      (k_nat : ℝ≥0∞) by rw [hsum_v0, hsum_nb]; dsimp [k_nat]; push_cast; ring,
    inv_pow_three_mul_ennreal_eq k_nat, show (k_nat : ℝ) = (d + 1 : ℝ) ^ 2 + 5 * (d : ℝ) - 1 by
      dsimp [k_nat]; push_cast [Nat.cast_sub hd_pos]; ring]
  field_simp [show (d + 1 : ℝ) ≠ 0 by positivity]; ring

/-- Strict inequality $\mathbb{P}[|X_2| + |X_3| \le 2] < \mathbb{P}[|Y_2| + |Y_3| \le 2]$ for
$d \ge 2$ and `counterexamplePerm π₃`. -/
theorem lazyWalkMeasure_dist_two_add_three_lt_permuted {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V)
    [T.LocallyFinite] {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d)
    {v₀ w₀ : V} (hadj : T.Adj v₀ w₀) {π₃ : T ≃g T} (hπ : π₃ w₀ = v₀) :
    (lazyWalkMeasure T v₀).real {x : ℕ → V | T.dist v₀ (x 2) + T.dist v₀ (x 3) ≤ 2} <
      (permutedLazyWalkMeasure T (counterexamplePerm π₃) v₀).real
        {x : ℕ → V | T.dist v₀ (x 2) + T.dist v₀ (x 3) ≤ 2} := by
  rw [lazyWalkMeasure_dist_two_add_three T hTree hReg v₀,
    permutedLazyWalkMeasure_dist_two_add_three T hTree hReg hadj hπ]
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact add_lt_add_right (div_lt_div_of_pos_right (by linarith) (by positivity)) _

/-- No process coupling of the standard lazy walk and `permutedLazyWalkMeasure T (counterexamplePerm
π₃) v₀` on a $d$-regular tree ($d \ge 2$) satisfies $|X_t| \le |Y_t|$ almost surely for all
$t \in \mathbb{N}$. -/
theorem not_exists_processCoupling_le_dist {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite] {d : ℕ}
    (hd : 2 ≤ d) (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) {v₀ w₀ : V}
    (hadj : T.Adj v₀ w₀) {π₃ : T ≃g T} (hπ : π₃ w₀ = v₀) :
    ¬ ∃ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℕ → V),
        IsProcessCoupling P (lazyWalkMeasure T v₀)
          (permutedLazyWalkMeasure T (counterexamplePerm π₃) v₀) X Y ∧
        ∀ᵐ ω ∂P, ∀ t : ℕ, T.dist v₀ (X ω t) ≤ T.dist v₀ (Y ω t) := by
  rintro ⟨Ω, _, P, X, Y, hC, hle⟩
  obtain ⟨_, hX, hY, hmapX, hmapY⟩ := (isProcessCoupling_iff P _ _ X Y).mp hC
  have hs := measurableSet_dist_two_add_three T v₀
  have hmono : P.real (Y ⁻¹' {x : ℕ → V | T.dist v₀ (x 2) + T.dist v₀ (x 3) ≤ 2}) ≤
      P.real (X ⁻¹' {x : ℕ → V | T.dist v₀ (x 2) + T.dist v₀ (x 3) ≤ 2}) := by
    simp only [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (hle.mono fun ω hω
      (hYω : T.dist v₀ (Y ω 2) + T.dist v₀ (Y ω 3) ≤ 2) ↦
        show T.dist v₀ (X ω 2) + T.dist v₀ (X ω 3) ≤ 2 from
          (add_le_add (hω 2) (hω 3)).trans hYω))
  rw [← map_measureReal_apply hY hs, hmapY, ← map_measureReal_apply hX hs, hmapX] at hmono
  exact (lazyWalkMeasure_dist_two_add_three_lt_permuted T hd hTree hReg hadj hπ).not_ge hmono

/-- Existence form of the Section 1.3 counterexample on any locally finite $d$-regular tree
($d \ge 2$) rooted at $v_0$. -/
theorem exists_permutedLazyWalkMeasure_not_exists_processCoupling_le_dist {V : Type*}
    [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
    (T : SimpleGraph V) [T.LocallyFinite] {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    ∃ π : ℕ → Equiv.Perm V,
      ¬ ∃ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℕ → V),
          IsProcessCoupling P (lazyWalkMeasure T v₀) (permutedLazyWalkMeasure T π v₀) X Y ∧
          ∀ᵐ ω ∂P, ∀ t : ℕ, T.dist v₀ (X ω t) ≤ T.dist v₀ (Y ω t) := by
  obtain ⟨w₀, π₃, hadj, hπ, _⟩ := exists_adj_and_aut_swap T (by omega) hTree hReg v₀
  exact ⟨counterexamplePerm π₃, not_exists_processCoupling_le_dist T hd hTree hReg hadj hπ⟩

end Counterexample

end Papers.arxiv_2302_00760
