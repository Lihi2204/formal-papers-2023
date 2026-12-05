module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Albshri, Ali Alzubaidi, Ellis
   Solaiman, "A Model-Based Machine Learning Approach for Assessing the Performance of
   Blockchain Applications", arXiv:2309.11205, https://arxiv.org/abs/2309.11205. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11205.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rough-Set Goodness Function and ISO Update Dynamics (`arXiv:2309.11205`, Section 3.3)

Formalizes the Improved Salp Optimization (ISO) decay parameter `r = 2 exp(-4m/L)`, leader
update Eq. (2), non-leader mean difference Eq. (3), and Definition 1's
rough-set approximations and goodness function (`main.tex:280-321`).

In addition to proving the sharp Pawlak rough-set laws on genuine equivalence relations
(including `isoEqvRel = Relation.EqvGen (isoLiteralRel pos D)`) and reflexive tolerance
relations, this module proves formal disproofs of three literal claims in Section 3.3:
1. Definition 1 Eq. (4)'s literal strict relation `l(S_i, S_k) < (1/2) ‖D_i - D_k‖` is
   irreflexive (hence never an equivalence relation on any nonempty swarm) and non-transitive
   (even under `≤`), and breaks the Pawlak inclusion `lowerApprox ⊆ upperApprox`.
2. When coupled with Eq. (3) and `|r₁| ≤ 2` (in particular for
   `r = 2 exp(-4m/L)` with `m ≥ 0, L > 0`), Eq. (4) collapses to empty neighborhoods for
   every salp, making `lowerApprox = univ`, `upperApprox = ∅`, `boundaryApprox = ∅`, and
   `goodness = 1` independently of the good set `S`.
3. Eq. (2)'s leader update strictly increases coordinates when `0 ≤ lb < ub` and `r > 0`,
   and can exit `[lb, ub]` in a single step.

## Main results

* `isoDecay_pos`, `isoDecay_le_two`, `isoDecay_lt_two`, `isoDecay_strictAnti`,
  `isoDecay_tendsto_zero`: properties of `r = 2 exp(-4m/L)`.
* `isoLeaderUpdate_iterate`, `isoLeaderUpdate_escapes_box`: exact trajectory and box-escape
  behavior of Eq. (2).
* `isoMeanDiff_eq_sub_centroid`, `isoMeanDiff_sub_eq`, `dist_isoMeanDiff_eq`: exact affine
  reduction of Eq. (3).
* `isoLiteralRel_not_equivalence`, `isoLiteralRel_not_transitive_witness`,
  `isoTolRel_not_transitive_witness`, `isoLiteral_approx_collapse_of_isoDecay`,
  `isoLiteralRel_iff_ne_of_meanDiff_gt_two`,
  `isoLiteral_lowerApprox_not_subset_upperApprox_witness`: formalization notes and refutations
  for literal Definition 1.
* `lowerApprox_subset_self`, `self_subset_upperApprox`, `lowerApprox_subset_upperApprox`,
  `crisp_iff_boundary_empty`, `lowerApprox_compl`, `lowerApprox_lowerApprox`,
  `upperApprox_upperApprox`, `lowerApprox_upperApprox`, `upperApprox_lowerApprox`,
  `crisp_iff_saturated`, `biUnion_classLowerApprox_eq_lowerApprox`,
  `sdiff_boundaryApprox_eq_lowerApprox`, `goodness_antimono_rel`: complete Pawlak rough-set
  theory and boundary-deletion semantics for Definition 1.
-/

public section

namespace Papers.arxiv_2309_11205

/-! ### Section 3.3: Decay Parameter `r = 2 exp(-4m / L)` -/

/-- The ISO decay coefficient `r = 2 exp(-4m / L)` is strictly positive for all real `m, L`. -/
theorem isoDecay_pos (m L : ℝ) : 0 < isoDecay m L := by
  rw [isoDecay_eq]
  positivity

/-- At `m = 0`, the ISO decay coefficient equals `2`. -/
@[simp]
theorem isoDecay_zero (L : ℝ) : isoDecay 0 L = 2 := by
  rw [isoDecay_eq]
  simp

/-- For `m ≥ 0` and `L > 0`, the ISO decay coefficient satisfies `r ≤ 2`. -/
theorem isoDecay_le_two {m L : ℝ} (hm : 0 ≤ m) (hL : 0 < L) : isoDecay m L ≤ 2 := by
  rw [isoDecay_eq]
  have hexp : Real.exp (-(4 * m / L)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by linarith) hL.le))
  linarith

/-- For `m > 0` and `L > 0`, the ISO decay coefficient satisfies `r < 2`. -/
theorem isoDecay_lt_two {m L : ℝ} (hm : 0 < m) (hL : 0 < L) : isoDecay m L < 2 := by
  rw [isoDecay_eq]
  have hexp : Real.exp (-(4 * m / L)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (by linarith) hL))
  linarith

/-- For fixed `L > 0`, `isoDecay m L` is strictly decreasing in `m`. -/
theorem isoDecay_strictAnti {L : ℝ} (hL : 0 < L) {m₁ m₂ : ℝ} (h : m₁ < m₂) :
    isoDecay m₂ L < isoDecay m₁ L := by
  rw [isoDecay_eq, isoDecay_eq]
  have harg : -(4 * m₂ / L) < -(4 * m₁ / L) := by
    apply neg_lt_neg
    exact div_lt_div_of_pos_right (by linarith) hL
  have hexp : Real.exp (-(4 * m₂ / L)) < Real.exp (-(4 * m₁ / L)) := Real.exp_lt_exp.mpr harg
  linarith

/-- For fixed `L > 0`, `isoDecay m L → 0` as `m → ∞`. -/
theorem isoDecay_tendsto_zero {L : ℝ} (hL : 0 < L) :
    Filter.Tendsto (fun m : ℝ ↦ isoDecay m L) Filter.atTop (nhds 0) := by
  have hfun : (fun m : ℝ ↦ isoDecay m L) = fun m ↦ 2 * Real.exp (-(4 / L * m)) := by
    funext m
    rw [isoDecay_eq]
    congr 2
    ring
  rw [hfun]
  have hpos : 0 < (4 / L) := div_pos (by norm_num) hL
  have hmul : Filter.Tendsto (fun m : ℝ ↦ (4 / L) * m) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hpos Filter.tendsto_id
  have hlin : Filter.Tendsto (fun m : ℝ ↦ -(4 / L * m)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hmul
  have hexp : Filter.Tendsto (fun m : ℝ ↦ Real.exp (-(4 / L * m))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using hexp.const_mul 2

/-! ### Section 3.3: Leader Update Eq. (2) and Box-Escape Formalization Note -/

/-- Exact closed-form trajectory of Eq. (2) after `t` iterations with constant parameter `r`. -/
theorem isoLeaderUpdate_iterate {d : ℕ} (s₀ lb ub : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (t : ℕ) (c : Fin d) :
    (((fun s ↦ isoLeaderUpdate s lb ub r)^[t] s₀) c) =
      s₀ c + (t : ℝ) * (r ^ 2 * (ub c - lb c) + r * lb c) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', isoLeaderUpdate_apply, ih]
    push_cast
    ring

/-- Whenever `r > 0` and `0 ≤ lb c < ub c`, Eq. (2) strictly increases coordinate `c`. -/
theorem isoLeaderUpdate_gt_of_pos {d : ℕ} (s lb ub : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) {c : Fin d} (hlb : 0 ≤ lb c) (hlu : lb c < ub c) :
    s c < (isoLeaderUpdate s lb ub r) c := by
  rw [isoLeaderUpdate_apply]
  have h1 : 0 < r ^ 2 * (ub c - lb c) := mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hlu)
  have h2 : 0 ≤ r * lb c := mul_nonneg hr.le hlb
  linarith

/-- Formalization note on Eq. (2) (`main.tex:280-282`): starting from a feasible position
`s c = ub c` inside `[lb c, ub c]` with `0 ≤ lb c < ub c` and `r > 0`, a single Eq. (2)
update strictly exceeds `ub c` (violating box bounds unless clamped). -/
theorem isoLeaderUpdate_escapes_box {d : ℕ} (s lb ub : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) {c : Fin d} (hlb : 0 ≤ lb c) (hlu : lb c < ub c) (hs : s c = ub c) :
    ub c < (isoLeaderUpdate s lb ub r) c := by
  rw [← hs]
  exact isoLeaderUpdate_gt_of_pos s lb ub hr hlb hlu

/-- Concrete witness using Table 1's node-count bounds `P₁ ∈ [3, 15]` (`main.tex:417`):
Eq. (2) strictly exceeds the upper bound `15` in one step. -/
theorem isoLeaderUpdate_escapes_box_witness :
    let lb : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    let ub : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![15]
    ub 0 < (isoLeaderUpdate ub lb ub (isoDecay 1 10)) 0 := by
  intro lb ub
  exact isoLeaderUpdate_escapes_box ub lb ub (isoDecay_pos 1 10)
    (by simp [lb]) (by simp [lb, ub]; norm_num) rfl

/-! ### Section 3.3: Non-Leader Mean Difference Eq. (3) -/

/-- When `leaders` is nonempty, Eq. (3) simplifies to `r₁ • s - centroid`,
where `centroid = (1 / |leaders|) • ∑ j ∈ leaders, pos j`. -/
theorem isoMeanDiff_eq_sub_centroid {P d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (r₁ : ℝ)
    {leaders : Finset (Fin P)} (hne : leaders.Nonempty)
    (pos : Fin P → EuclideanSpace ℝ (Fin d)) :
    isoMeanDiff s r₁ leaders pos =
      r₁ • s - (1 / (leaders.card : ℝ)) • ∑ j ∈ leaders, pos j := by
  rw [isoMeanDiff_eq_smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
  have hcard : (leaders.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [one_div_mul_cancel hcard, one_smul]

/-- For a fixed nonempty leader set and scaling `r₁`, the difference between two non-leader
Eq. (3) vectors is exactly `r₁` times the difference of their position vectors. -/
theorem isoMeanDiff_sub_eq {P d : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin d)) (r₁ : ℝ)
    {leaders : Finset (Fin P)} (hne : leaders.Nonempty)
    (pos : Fin P → EuclideanSpace ℝ (Fin d)) :
    isoMeanDiff s₁ r₁ leaders pos - isoMeanDiff s₂ r₁ leaders pos = r₁ • (s₁ - s₂) := by
  rw [isoMeanDiff_eq_sub_centroid s₁ r₁ hne pos, isoMeanDiff_eq_sub_centroid s₂ r₁ hne pos,
    sub_sub_sub_cancel_right, ← smul_sub]

/-- Consequently, the Euclidean distance between Eq. (3) difference vectors scales exact
position distance by `|r₁|`. -/
theorem dist_isoMeanDiff_eq {P d : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin d)) (r₁ : ℝ)
    {leaders : Finset (Fin P)} (hne : leaders.Nonempty)
    (pos : Fin P → EuclideanSpace ℝ (Fin d)) :
    dist (isoMeanDiff s₁ r₁ leaders pos) (isoMeanDiff s₂ r₁ leaders pos) = |r₁| * dist s₁ s₂ := by
  rw [dist_eq_norm, isoMeanDiff_sub_eq s₁ s₂ r₁ hne pos, norm_smul, Real.norm_eq_abs, dist_eq_norm]

/-! ### Section 3.3: Formalization Notes and Refutations for Literal Definition 1 -/

/-- Literal Eq. (4) (`main.tex:300`) is strictly irreflexive for every salp `i`. -/
theorem isoLiteralRel_irrefl {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) (i : Fin P) :
    ¬ isoLiteralRel pos D i i := by
  rw [isoLiteralRel_iff, dist_self, dist_self, mul_zero]
  exact lt_irrefl 0

/-- Literal Eq. (4) (`main.tex:300`) is symmetric. -/
theorem isoLiteralRel_symm {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) (i k : Fin P) :
    isoLiteralRel pos D i k ↔ isoLiteralRel pos D k i := by
  simp only [isoLiteralRel_iff, dist_comm]

/-- Disproof of the literal claim in Definition 1 (`main.tex:298-301`) that Eq. (4) defines an
equivalence relation: on every nonempty swarm (`0 < P`), `isoLiteralRel pos D` is NEVER an
equivalence relation because reflexivity fails for every element. -/
theorem isoLiteralRel_not_equivalence {P d : ℕ} (hP : 0 < P)
    (pos D : Fin P → EuclideanSpace ℝ (Fin d)) :
    ¬ Equivalence (isoLiteralRel pos D) := by
  intro heqv
  exact isoLiteralRel_irrefl pos D ⟨0, hP⟩ (heqv.refl ⟨0, hP⟩)

/-- The non-strict tolerance relaxation `isoTolRel` (`≤`) is reflexive and symmetric. -/
theorem isoTolRel_refl {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) (i : Fin P) :
    isoTolRel pos D i i := by
  rw [isoTolRel_iff, dist_self, dist_self, mul_zero]

/-- Symmetry of the non-strict tolerance relation `isoTolRel`. -/
theorem isoTolRel_symm {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) (i k : Fin P) :
    isoTolRel pos D i k ↔ isoTolRel pos D k i := by
  simp only [isoTolRel_iff, dist_comm]

/-- Concrete 3-salp counterexample showing that transitivity fails for BOTH the literal strict
Eq. (4) relation (`isoLiteralRel`) and its non-strict `≤` relaxation (`isoTolRel`). -/
theorem isoLiteralRel_and_isoTolRel_not_transitive_witness :
    ∃ (pos D : Fin 3 → EuclideanSpace ℝ (Fin 1)),
      isoLiteralRel pos D 0 1 ∧ isoLiteralRel pos D 1 2 ∧
      ¬ isoLiteralRel pos D 0 2 ∧ ¬ isoTolRel pos D 0 2 := by
  let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x]
  let pos : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![pt 0, pt 1, pt 2]
  let D : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![pt 0, pt 10, pt 0]
  have hdist : ∀ a b : ℝ, dist (pt a) (pt b) = |a - b| := by
    intro a b
    rw [EuclideanSpace.dist_eq]
    simp [pt, Real.dist_eq, Real.sqrt_sq_eq_abs]
  refine ⟨pos, D, ?_, ?_, ?_, ?_⟩
  · rw [isoLiteralRel_iff]
    change dist (pt 0) (pt 1) < (1 / 2 : ℝ) * dist (pt 0) (pt 10)
    rw [hdist, hdist]
    norm_num
  · rw [isoLiteralRel_iff]
    change dist (pt 1) (pt 2) < (1 / 2 : ℝ) * dist (pt 10) (pt 0)
    rw [hdist, hdist]
    norm_num
  · rw [isoLiteralRel_iff]
    change ¬ (dist (pt 0) (pt 2) < (1 / 2 : ℝ) * dist (pt 0) (pt 0))
    rw [hdist, hdist]
    norm_num
  · rw [isoTolRel_iff]
    change ¬ (dist (pt 0) (pt 2) ≤ (1 / 2 : ℝ) * dist (pt 0) (pt 0))
    rw [hdist, hdist]
    norm_num

/-- Coupled Eq. (3) + Eq. (4) collapse: when `D_i` is computed by Eq. (3) (`isoMeanDiff`)
with `|r₁| ≤ 2`, the literal Eq. (4) relation is identically false for all pairs `(i, k)`. -/
theorem isoLiteralRel_false_of_meanDiff_abs_le_two {P d : ℕ}
    (pos : Fin P → EuclideanSpace ℝ (Fin d)) {r₁ : ℝ} (hr : |r₁| ≤ 2)
    {leaders : Finset (Fin P)} (hne : leaders.Nonempty) (i k : Fin P) :
    ¬ isoLiteralRel pos (fun j ↦ isoMeanDiff (pos j) r₁ leaders pos) i k := by
  rw [isoLiteralRel_iff, dist_isoMeanDiff_eq _ _ r₁ hne pos]
  have hle : (1 / 2 : ℝ) * (|r₁| * dist (pos i) (pos k)) ≤ dist (pos i) (pos k) := by
    have hd : 0 ≤ dist (pos i) (pos k) := dist_nonneg
    nlinarith
  linarith

/-- Specialization to the paper's exact decay formula `r = 2 exp(-4m/L)` (`main.tex:292`):
for every `m ≥ 0` and `L > 0`, every literal Eq. (4) neighborhood is empty, so
`lowerApprox = univ`, `upperApprox = ∅`, `boundaryApprox = ∅`, `goodness = 1` (for `P > 0`),
and `classLowerApprox = {∅}` while `classUpperApprox = ∅`, regardless of `S`. -/
theorem isoLiteral_approx_collapse_of_isoDecay {P d : ℕ} (hP : 0 < P)
    (pos : Fin P → EuclideanSpace ℝ (Fin d)) {m L : ℝ} (hm : 0 ≤ m) (hL : 0 < L)
    {leaders : Finset (Fin P)} (hne : leaders.Nonempty) (S : Finset (Fin P)) :
    let D := fun j ↦ isoMeanDiff (pos j) (isoDecay m L) leaders pos
    let R := isoLiteralRel pos D
    (∀ i : Fin P, relNeighborhood R i = ∅) ∧
    lowerApprox R S = Finset.univ ∧
    upperApprox R S = ∅ ∧
    boundaryApprox R S = ∅ ∧
    goodness R S = 1 ∧
    classLowerApprox R S = {∅} ∧
    classUpperApprox R S = ∅ := by
  intro D R
  have habs : |isoDecay m L| ≤ 2 := by
    rw [abs_of_pos (isoDecay_pos m L)]
    exact isoDecay_le_two hm hL
  have hnbhd : ∀ i : Fin P, relNeighborhood R i = ∅ := by
    intro i
    ext k
    simp only [mem_relNeighborhood_iff, Finset.notMem_empty, iff_false]
    exact isoLiteralRel_false_of_meanDiff_abs_le_two pos habs hne i k
  have hlow : lowerApprox R S = Finset.univ := by
    ext i
    simp [mem_lowerApprox_iff, hnbhd i]
  have hup : upperApprox R S = ∅ := by
    ext i
    simp [mem_upperApprox_iff, hnbhd i]
  have hbnd : boundaryApprox R S = ∅ := by
    ext i
    simp [mem_boundaryApprox_iff, hup]
  have hgood : goodness R S = 1 := by
    rw [goodness_eq_card_div, hlow, Finset.card_univ, Fintype.card_fin]
    exact div_self (Nat.cast_ne_zero.mpr hP.ne')
  have hclsLow : classLowerApprox R S = {∅} := by
    ext E
    rw [mem_classLowerApprox_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi⟩, _⟩
      rw [← hi, hnbhd i]
    · rintro rfl
      exact ⟨⟨⟨0, hP⟩, hnbhd ⟨0, hP⟩⟩, Finset.empty_subset S⟩
  have hclsUp : classUpperApprox R S = ∅ := by
    ext E
    simp only [mem_classUpperApprox_iff, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨i, rfl⟩
    simp [hnbhd i]
  exact ⟨hnbhd, hlow, hup, hbnd, hgood, hclsLow, hclsUp⟩

/-- Dichotomy for `|r₁| > 2`: when `D_i` is given by Eq. (3) with `|r₁| > 2`, literal Eq. (4)
reduces to position inequality `pos i ≠ pos k`. -/
theorem isoLiteralRel_iff_ne_of_meanDiff_gt_two {P d : ℕ}
    (pos : Fin P → EuclideanSpace ℝ (Fin d)) {r₁ : ℝ} (hr : 2 < |r₁|)
    {leaders : Finset (Fin P)} (hne : leaders.Nonempty) (i k : Fin P) :
    isoLiteralRel pos (fun j ↦ isoMeanDiff (pos j) r₁ leaders pos) i k ↔ pos i ≠ pos k := by
  rw [isoLiteralRel_iff, dist_isoMeanDiff_eq _ _ r₁ hne pos]
  constructor
  · intro hlt heq
    rw [heq, dist_self, mul_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  · intro hne_pos
    have hd : 0 < dist (pos i) (pos k) := dist_pos.mpr hne_pos
    nlinarith

/-- Concrete 3-salp refutation of the Pawlak rough-set inclusion `lowerApprox ⊆ upperApprox`
for literal Definition 1 Eq. (4): `lowerApprox` is strictly nonempty while `upperApprox = ∅`. -/
theorem isoLiteral_lowerApprox_not_subset_upperApprox_witness :
    ∃ (pos : Fin 3 → EuclideanSpace ℝ (Fin 2)) (leaders : Finset (Fin 3)) (S : Finset (Fin 3)),
      leaders.Nonempty ∧
      let D := fun j ↦ isoMeanDiff (pos j) (isoDecay 1 10) leaders pos
      ¬ (lowerApprox (isoLiteralRel pos D) S ⊆ upperApprox (isoLiteralRel pos D) S) ∧
      ¬ (classLowerApprox (isoLiteralRel pos D) S ⊆
        classUpperApprox (isoLiteralRel pos D) S) := by
  let pos : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![
    WithLp.toLp 2 ![3, 100],
    WithLp.toLp 2 ![9, 500],
    WithLp.toLp 2 ![15, 1000]
  ]
  let leaders : Finset (Fin 3) := {0, 1}
  have hne : leaders.Nonempty := ⟨0, by simp [leaders]⟩
  refine ⟨pos, leaders, {0}, hne, ?_, ?_⟩
  · have hcol := isoLiteral_approx_collapse_of_isoDecay (by decide : 0 < 3) pos
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 10) hne {0}
    rw [hcol.2.1, hcol.2.2.1]
    intro hsub
    exact Finset.notMem_empty (0 : Fin 3) (hsub (Finset.mem_univ 0))
  · have hcol := isoLiteral_approx_collapse_of_isoDecay (by decide : 0 < 3) pos
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 10) hne {0}
    rw [hcol.2.2.2.2.2.1, hcol.2.2.2.2.2.2]
    intro hsub
    exact Finset.notMem_empty (∅ : Finset (Fin 3)) (hsub (Finset.mem_singleton_self ∅))

/-! ### Section 3.3: Sharp Pawlak Rough-Set Theory Repair (Reflexive & Equivalence Relations) -/

section ReflexiveRoughSets

variable {P : ℕ} {R : Fin P → Fin P → Prop}

/-- For any reflexive relation `R` (such as `isoTolRel` or `isoEqvRel`), the lower
approximation is contained in `S`. -/
theorem lowerApprox_subset_self (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    lowerApprox R S ⊆ S := by
  intro i hi
  rw [mem_lowerApprox_iff] at hi
  exact hi ((mem_relNeighborhood_iff R i i).mpr (hRefl i))

/-- For any reflexive relation `R`, `S` is contained in its upper approximation. -/
theorem self_subset_upperApprox (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    S ⊆ upperApprox R S := by
  intro i hi
  rw [mem_upperApprox_iff]
  exact ⟨i, Finset.mem_inter.mpr ⟨(mem_relNeighborhood_iff R i i).mpr (hRefl i), hi⟩⟩

/-- Fundamental Pawlak inclusion `lowerApprox R S ⊆ upperApprox R S` restored for every
reflexive relation `R`. -/
theorem lowerApprox_subset_upperApprox (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    lowerApprox R S ⊆ upperApprox R S :=
  (lowerApprox_subset_self hRefl S).trans (self_subset_upperApprox hRefl S)

/-- Lower approximation and boundary region are disjoint. -/
theorem disjoint_lowerApprox_boundaryApprox (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    Disjoint (lowerApprox R S) (boundaryApprox R S) := by
  rw [Finset.disjoint_left]
  intro i hi hb
  exact ((mem_boundaryApprox_iff R S i).mp hb).2 hi

/-- For any reflexive relation `R`, `lowerApprox R S` and `boundaryApprox R S` partition
`upperApprox R S`. -/
theorem lowerApprox_union_boundaryApprox (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    lowerApprox R S ∪ boundaryApprox R S = upperApprox R S := by
  ext i
  simp only [Finset.mem_union, mem_boundaryApprox_iff]
  constructor
  · rintro (hi | ⟨hup, _⟩)
    · exact lowerApprox_subset_upperApprox hRefl S hi
    · exact hup
  · intro hup
    by_cases hlow : i ∈ lowerApprox R S
    · exact Or.inl hlow
    · exact Or.inr ⟨hup, hlow⟩

/-- Exact cardinality decomposition `|upperApprox| = |lowerApprox| + |boundaryApprox|`. -/
theorem card_upperApprox_eq_add_boundary (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    (upperApprox R S).card = (lowerApprox R S).card + (boundaryApprox R S).card := by
  rw [← lowerApprox_union_boundaryApprox hRefl S,
    Finset.card_union_of_disjoint (disjoint_lowerApprox_boundaryApprox R S)]

/-- Empty set has empty lower approximation under any reflexive relation. -/
theorem lowerApprox_empty (hRefl : ∀ i, R i i) : lowerApprox R ∅ = ∅ :=
  Finset.subset_empty.mp (lowerApprox_subset_self hRefl ∅)

/-- Empty set has empty upper approximation under any relation. -/
theorem upperApprox_empty (R : Fin P → Fin P → Prop) : upperApprox R ∅ = ∅ := by
  ext i
  simp [mem_upperApprox_iff]

/-- Full universe has full lower approximation under any relation. -/
theorem lowerApprox_univ (R : Fin P → Fin P → Prop) : lowerApprox R Finset.univ = Finset.univ := by
  ext i
  simp [mem_lowerApprox_iff]

/-- Full universe has full upper approximation under any reflexive relation. -/
theorem upperApprox_univ (hRefl : ∀ i, R i i) : upperApprox R Finset.univ = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun i ↦
    self_subset_upperApprox hRefl Finset.univ (Finset.mem_univ i)

/-- Monotonicity of lower approximation in the target set `S`. -/
theorem lowerApprox_mono (R : Fin P → Fin P → Prop) {S T : Finset (Fin P)} (hST : S ⊆ T) :
    lowerApprox R S ⊆ lowerApprox R T := by
  intro i hi
  rw [mem_lowerApprox_iff] at hi ⊢
  exact hi.trans hST

/-- Monotonicity of upper approximation in the target set `S`. -/
theorem upperApprox_mono (R : Fin P → Fin P → Prop) {S T : Finset (Fin P)} (hST : S ⊆ T) :
    upperApprox R S ⊆ upperApprox R T := by
  intro i hi
  rw [mem_upperApprox_iff] at hi ⊢
  obtain ⟨k, hk⟩ := hi
  exact ⟨k, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk).1, hST (Finset.mem_inter.mp hk).2⟩⟩

/-- Goodness `γ = |lowerApprox R S| / P` is always nonnegative. -/
theorem goodness_nonneg (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    0 ≤ goodness R S := by
  rw [goodness_eq_card_div]
  positivity

/-- Goodness `γ` is bounded above by `|S| / P` for every reflexive relation. -/
theorem goodness_le_card_div (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    goodness R S ≤ (S.card : ℝ) / (P : ℝ) := by
  rw [goodness_eq_card_div]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (lowerApprox_subset_self hRefl S)))
    (Nat.cast_nonneg P)

/-- Goodness `γ` always lies in `[0, 1]`. -/
theorem goodness_mem_Icc (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    goodness R S ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨goodness_nonneg R S, ?_⟩
  rw [goodness_eq_card_div]
  by_cases hP : P = 0
  · subst hP
    simp
  · have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
    rw [div_le_one hPpos]
    have hcard : (lowerApprox R S).card ≤ P := by
      simpa using Finset.card_le_univ (lowerApprox R S)
    exact Nat.cast_le.mpr hcard

/-- Empty good set has goodness `0` under any reflexive relation. -/
theorem goodness_empty (hRefl : ∀ i, R i i) : goodness R ∅ = 0 := by
  rw [goodness_eq_card_div, lowerApprox_empty hRefl, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Full good set has goodness `1` on every nonempty swarm (`0 < P`). -/
theorem goodness_univ (R : Fin P → Fin P → Prop) (hP : 0 < P) :
    goodness R Finset.univ = 1 := by
  rw [goodness_eq_card_div, lowerApprox_univ R, Finset.card_univ, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hP.ne')

/-- Goodness is monotone in `S`. -/
theorem goodness_mono (R : Fin P → Fin P → Prop) {S T : Finset (Fin P)} (hST : S ⊆ T) :
    goodness R S ≤ goodness R T := by
  rw [goodness_eq_card_div, goodness_eq_card_div]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (lowerApprox_mono R hST)))
    (Nat.cast_nonneg P)

/-- Crisp-set characterization from Section 1 (`main.tex:152`): "If the lower and upper
approximations are identical, RST provides a crisp set" — equivalent to an empty boundary. -/
theorem crisp_iff_boundary_empty (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    lowerApprox R S = upperApprox R S ↔ boundaryApprox R S = ∅ := by
  constructor
  · intro heq
    ext i
    simp [mem_boundaryApprox_iff, heq]
  · intro hbnd
    have hunion := lowerApprox_union_boundaryApprox hRefl S
    rw [hbnd, Finset.union_empty] at hunion
    exact hunion

/-- A set is crisp (`lowerApprox R S = upperApprox R S`) if and only if both approximations
equal `S` itself. -/
theorem crisp_iff_eq_self (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    lowerApprox R S = upperApprox R S ↔ lowerApprox R S = S ∧ upperApprox R S = S := by
  constructor
  · intro heq
    have h1 : lowerApprox R S = S :=
      Finset.Subset.antisymm (lowerApprox_subset_self hRefl S)
        (heq.symm ▸ self_subset_upperApprox hRefl S)
    exact ⟨h1, heq.symm.trans h1⟩
  · rintro ⟨h1, h2⟩
    exact h1.trans h2.symm

/-- Deleting boundary salps from the upper approximation yields exactly the unambiguous lower
approximation (Algorithm 2, `main.tex:350,370,384`). -/
theorem upperApprox_sdiff_boundaryApprox (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    upperApprox R S \ boundaryApprox R S = lowerApprox R S := by
  ext i
  simp only [Finset.mem_sdiff, mem_boundaryApprox_iff]
  constructor
  · rintro ⟨hup, hnot⟩
    by_contra hnotlow
    exact hnot ⟨hup, hnotlow⟩
  · intro hlow
    exact ⟨lowerApprox_subset_upperApprox hRefl S hlow, fun h ↦ h.2 hlow⟩

/-- Deleting boundary salps from the good set `S` leaves exactly the unambiguous lower
approximation `lowerApprox R S`. -/
theorem sdiff_boundaryApprox_eq_lowerApprox (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    S \ boundaryApprox R S = lowerApprox R S := by
  ext i
  simp only [Finset.mem_sdiff, mem_boundaryApprox_iff]
  constructor
  · rintro ⟨hS, hnot⟩
    by_contra hnotlow
    exact hnot ⟨self_subset_upperApprox hRefl S hS, hnotlow⟩
  · intro hlow
    exact ⟨lowerApprox_subset_self hRefl S hlow, fun h ↦ h.2 hlow⟩

end ReflexiveRoughSets

section EquivalenceRoughSets

variable {P : ℕ} {R : Fin P → Fin P → Prop}

/-- Equivalent elements share the exact same equivalence class `relNeighborhood R`. -/
theorem relNeighborhood_eq_of_rel (hEqv : Equivalence R) {i k : Fin P} (hik : R i k) :
    relNeighborhood R i = relNeighborhood R k := by
  ext j
  simp only [mem_relNeighborhood_iff]
  exact ⟨fun hij ↦ hEqv.trans (hEqv.symm hik) hij, fun hkj ↦ hEqv.trans hik hkj⟩

/-- Pawlak complement duality: lower approximation of `Sᶜ` equals complement of upper
approximation of `S` (holds for any relation `R`). -/
theorem lowerApprox_compl (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    lowerApprox R Sᶜ = (upperApprox R S)ᶜ := by
  ext i
  simp only [mem_lowerApprox_iff, Finset.mem_compl, mem_upperApprox_iff, Finset.Nonempty,
    Finset.mem_inter, not_exists, not_and]
  constructor
  · intro hsub k hk hS
    exact (Finset.mem_compl.mp (hsub hk)) hS
  · intro hdisj k hk
    exact Finset.mem_compl.mpr (hdisj k hk)

/-- Pawlak complement duality: upper approximation of `Sᶜ` equals complement of lower
approximation of `S` (holds for any relation `R`). -/
theorem upperApprox_compl (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    upperApprox R Sᶜ = (lowerApprox R S)ᶜ := by
  have h := lowerApprox_compl R Sᶜ
  rw [compl_compl] at h
  rw [h, compl_compl]

/-- Pawlak idempotence law: `lowerApprox R (lowerApprox R S) = lowerApprox R S`. -/
theorem lowerApprox_lowerApprox (hEqv : Equivalence R) (S : Finset (Fin P)) :
    lowerApprox R (lowerApprox R S) = lowerApprox R S := by
  apply Finset.Subset.antisymm (lowerApprox_subset_self hEqv.refl _)
  intro i hi
  rw [mem_lowerApprox_iff] at hi ⊢
  intro k hk
  rw [mem_relNeighborhood_iff] at hk
  rw [mem_lowerApprox_iff, ← relNeighborhood_eq_of_rel hEqv hk]
  exact hi

/-- Pawlak idempotence law: `upperApprox R (upperApprox R S) = upperApprox R S`. -/
theorem upperApprox_upperApprox (hEqv : Equivalence R) (S : Finset (Fin P)) :
    upperApprox R (upperApprox R S) = upperApprox R S := by
  apply Finset.Subset.antisymm _ (self_subset_upperApprox hEqv.refl _)
  intro i hi
  rw [mem_upperApprox_iff] at hi ⊢
  obtain ⟨k, hk⟩ := hi
  obtain ⟨hk_nb, hk_up⟩ := Finset.mem_inter.mp hk
  rw [mem_relNeighborhood_iff] at hk_nb
  rw [mem_upperApprox_iff, ← relNeighborhood_eq_of_rel hEqv hk_nb] at hk_up
  exact hk_up

/-- Pawlak S5 modal identity: `lowerApprox R (upperApprox R S) = upperApprox R S`. -/
theorem lowerApprox_upperApprox (hEqv : Equivalence R) (S : Finset (Fin P)) :
    lowerApprox R (upperApprox R S) = upperApprox R S := by
  apply Finset.Subset.antisymm (lowerApprox_subset_self hEqv.refl _)
  intro i hi
  rw [mem_lowerApprox_iff]
  intro k hk
  rw [mem_relNeighborhood_iff] at hk
  rw [mem_upperApprox_iff, ← relNeighborhood_eq_of_rel hEqv hk]
  exact (mem_upperApprox_iff R S i).mp hi

/-- Pawlak S5 modal identity: `upperApprox R (lowerApprox R S) = lowerApprox R S`. -/
theorem upperApprox_lowerApprox (hEqv : Equivalence R) (S : Finset (Fin P)) :
    upperApprox R (lowerApprox R S) = lowerApprox R S := by
  apply Finset.Subset.antisymm _ (self_subset_upperApprox hEqv.refl _)
  intro i hi
  rw [mem_upperApprox_iff] at hi
  obtain ⟨k, hk⟩ := hi
  obtain ⟨hk_nb, hk_low⟩ := Finset.mem_inter.mp hk
  rw [mem_relNeighborhood_iff] at hk_nb
  rw [mem_lowerApprox_iff, ← relNeighborhood_eq_of_rel hEqv hk_nb] at hk_low
  exact (mem_lowerApprox_iff R S i).mpr hk_low

/-- Lower approximation distributes over binary intersection. -/
theorem lowerApprox_inter (R : Fin P → Fin P → Prop) (S T : Finset (Fin P)) :
    lowerApprox R (S ∩ T) = lowerApprox R S ∩ lowerApprox R T := by
  ext i
  simp only [mem_lowerApprox_iff, Finset.mem_inter, Finset.subset_inter_iff]

/-- Upper approximation distributes over binary union. -/
theorem upperApprox_union (R : Fin P → Fin P → Prop) (S T : Finset (Fin P)) :
    upperApprox R (S ∪ T) = upperApprox R S ∪ upperApprox R T := by
  ext i
  simp only [mem_upperApprox_iff, Finset.mem_union, Finset.inter_union_distrib_left]
  constructor
  · rintro ⟨k, hk⟩
    rcases Finset.mem_union.mp hk with h1 | h2
    · exact Or.inl ⟨k, h1⟩
    · exact Or.inr ⟨k, h2⟩
  · rintro (⟨k, h1⟩ | ⟨k, h2⟩)
    · exact ⟨k, Finset.mem_union_left _ h1⟩
    · exact ⟨k, Finset.mem_union_right _ h2⟩

/-- A subset `S` is crisp (`lowerApprox R S = upperApprox R S`) if and only if `S` is saturated
with respect to the equivalence relation `R`. -/
theorem crisp_iff_saturated (hEqv : Equivalence R) (S : Finset (Fin P)) :
    lowerApprox R S = upperApprox R S ↔ ∀ i k : Fin P, R i k → (i ∈ S ↔ k ∈ S) := by
  rw [crisp_iff_eq_self hEqv.refl]
  constructor
  · rintro ⟨hlow, _⟩ i k hik
    constructor
    · intro hi
      rw [← hlow, mem_lowerApprox_iff] at hi
      exact hi ((mem_relNeighborhood_iff R i k).mpr hik)
    · intro hk
      rw [← hlow, mem_lowerApprox_iff] at hk
      exact hk ((mem_relNeighborhood_iff R k i).mpr (hEqv.symm hik))
  · intro hsat
    refine ⟨Finset.Subset.antisymm (lowerApprox_subset_self hEqv.refl S) ?_,
      Finset.Subset.antisymm ?_ (self_subset_upperApprox hEqv.refl S)⟩
    · intro i hi
      rw [mem_lowerApprox_iff]
      intro k hk
      exact (hsat i k ((mem_relNeighborhood_iff R i k).mp hk)).mp hi
    · intro i hi
      rw [mem_upperApprox_iff] at hi
      obtain ⟨k, hk⟩ := hi
      obtain ⟨hk_nb, hk_S⟩ := Finset.mem_inter.mp hk
      exact (hsat i k ((mem_relNeighborhood_iff R i k).mp hk_nb)).mpr hk_S

/-- Refinement anti-monotonicity: coarser relations (`R₁ ≤ R₂`) yield smaller lower
approximations and smaller goodness values. -/
theorem lowerApprox_antimono_rel {R₁ R₂ : Fin P → Fin P → Prop}
    (hle : ∀ i k, R₁ i k → R₂ i k) (S : Finset (Fin P)) :
    lowerApprox R₂ S ⊆ lowerApprox R₁ S := by
  intro i hi
  rw [mem_lowerApprox_iff] at hi ⊢
  intro k hk
  exact hi ((mem_relNeighborhood_iff R₂ i k).mpr (hle i k ((mem_relNeighborhood_iff R₁ i k).mp hk)))

/-- Coarser relations yield smaller or equal goodness `γ`. -/
theorem goodness_antimono_rel {R₁ R₂ : Fin P → Fin P → Prop}
    (hle : ∀ i k, R₁ i k → R₂ i k) (S : Finset (Fin P)) :
    goodness R₂ S ≤ goodness R₁ S := by
  rw [goodness_eq_card_div, goodness_eq_card_div]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (lowerApprox_antimono_rel hle S)))
    (Nat.cast_nonneg P)

/-- Class-family Pawlak inclusion restored for every reflexive relation `R`:
`classLowerApprox R S ⊆ classUpperApprox R S`. -/
theorem classLowerApprox_subset_classUpperApprox (hRefl : ∀ i, R i i) (S : Finset (Fin P)) :
    classLowerApprox R S ⊆ classUpperApprox R S := by
  intro E hE
  rw [mem_classLowerApprox_iff] at hE
  obtain ⟨⟨i, rfl⟩, hsub⟩ := hE
  rw [mem_classUpperApprox_iff]
  refine ⟨⟨i, rfl⟩, ⟨i, Finset.mem_inter.mpr ⟨?_, hsub ?_⟩⟩⟩
  · exact (mem_relNeighborhood_iff R i i).mpr (hRefl i)
  · exact (mem_relNeighborhood_iff R i i).mpr (hRefl i)

/-- The union of all equivalence classes in `classLowerApprox R S` equals `lowerApprox R S`,
bridging literal Eq. (5) to the point-level lower approximation. -/
theorem biUnion_classLowerApprox_eq_lowerApprox (hEqv : Equivalence R) (S : Finset (Fin P)) :
    (classLowerApprox R S).biUnion id = lowerApprox R S := by
  ext i
  simp only [Finset.mem_biUnion, id_eq, mem_classLowerApprox_iff, mem_lowerApprox_iff]
  constructor
  · rintro ⟨E, ⟨⟨j, rfl⟩, hsub⟩, hiE⟩
    have hji : R j i := (mem_relNeighborhood_iff R j i).mp hiE
    rw [← relNeighborhood_eq_of_rel hEqv hji]
    exact hsub
  · intro hsub
    exact ⟨relNeighborhood R i, ⟨⟨i, rfl⟩, hsub⟩, (mem_relNeighborhood_iff R i i).mpr (hEqv.refl i)⟩

/-- The union of all equivalence classes in `classUpperApprox R S` equals `upperApprox R S`,
bridging literal Eq. (6) to the point-level upper approximation. -/
theorem biUnion_classUpperApprox_eq_upperApprox (hEqv : Equivalence R) (S : Finset (Fin P)) :
    (classUpperApprox R S).biUnion id = upperApprox R S := by
  ext i
  simp only [Finset.mem_biUnion, id_eq, mem_classUpperApprox_iff, mem_upperApprox_iff]
  constructor
  · rintro ⟨E, ⟨⟨j, rfl⟩, hne⟩, hiE⟩
    have hji : R j i := (mem_relNeighborhood_iff R j i).mp hiE
    rw [← relNeighborhood_eq_of_rel hEqv hji]
    exact hne
  · intro hne
    exact ⟨relNeighborhood R i, ⟨⟨i, rfl⟩, hne⟩, (mem_relNeighborhood_iff R i i).mpr (hEqv.refl i)⟩

/-- The union of all equivalence classes in `classBoundaryApprox R S` equals
`boundaryApprox R S`, bridging literal Eq. (7) to the point-level boundary region. -/
theorem biUnion_classBoundaryApprox_eq_boundaryApprox (hEqv : Equivalence R)
    (S : Finset (Fin P)) :
    (classBoundaryApprox R S).biUnion id = boundaryApprox R S := by
  ext i
  simp only [Finset.mem_biUnion, id_eq, mem_classBoundaryApprox_iff, mem_classUpperApprox_iff,
    mem_classLowerApprox_iff, mem_boundaryApprox_iff, mem_upperApprox_iff, mem_lowerApprox_iff]
  constructor
  · rintro ⟨E, ⟨⟨⟨j, rfl⟩, hne⟩, hnotlow⟩, hiE⟩
    have hji : R j i := (mem_relNeighborhood_iff R j i).mp hiE
    rw [← relNeighborhood_eq_of_rel hEqv hji]
    exact ⟨hne, fun hsub ↦ hnotlow ⟨⟨j, rfl⟩, hsub⟩⟩
  · rintro ⟨hne, hnotlow⟩
    exact ⟨relNeighborhood R i, ⟨⟨⟨i, rfl⟩, hne⟩, fun h ↦ hnotlow h.2⟩,
      (mem_relNeighborhood_iff R i i).mpr (hEqv.refl i)⟩

/-- Class-family goodness never exceeds point-level goodness (`|classLowerApprox| ≤ |lowerApprox|`)
and always lies in `[0, 1]`. -/
theorem classGoodness_le_goodness (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    classGoodness R S ≤ goodness R S := by
  rw [classGoodness_eq_card_div, goodness_eq_card_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg P)
  have hsub : classLowerApprox R S ⊆ (lowerApprox R S).image (relNeighborhood R) := by
    intro E hE
    rw [mem_classLowerApprox_iff] at hE
    obtain ⟨⟨i, rfl⟩, hsub⟩ := hE
    exact Finset.mem_image.mpr ⟨i, (mem_lowerApprox_iff R S i).mpr hsub, rfl⟩
  have hcard : (classLowerApprox R S).card ≤ (lowerApprox R S).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  exact Nat.cast_le.mpr hcard

/-- Class-family goodness `classGoodness R S` lies in `[0, 1]`. -/
theorem classGoodness_mem_Icc (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    classGoodness R S ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, (classGoodness_le_goodness R S).trans (goodness_mem_Icc R S).2⟩
  rw [classGoodness_eq_card_div]
  positivity

end EquivalenceRoughSets

/-! ### Non-Degenerate Intended-Domain Witness for Repaired Definition 1 -/

/-- Concrete 4-salp witness for the repaired equivalence-relation rough-set framework
(`isoEqvRel`): two distinct nontrivial equivalence classes `{0, 1}` (pure good) and `{2, 3}`
(mixed boundary), yielding `lowerApprox = {0, 1}`, `boundaryApprox = {2, 3}`,
`upperApprox = univ`, and `goodness = 1/2`. -/
theorem rough_set_iso_nonvacuity_witness :
    ∃ (pos D : Fin 4 → EuclideanSpace ℝ (Fin 1)) (S : Finset (Fin 4)),
      Equivalence (isoEqvRel pos D) ∧
      lowerApprox (isoEqvRel pos D) S = {0, 1} ∧
      boundaryApprox (isoEqvRel pos D) S = {2, 3} ∧
      upperApprox (isoEqvRel pos D) S = Finset.univ ∧
      goodness (isoEqvRel pos D) S = (1 / 2 : ℝ) := by
  let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x]
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun i ↦
    pt (if i.val < 2 then (i.val : ℝ) else (i.val : ℝ) + 98)
  let D : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun i ↦
    pt (if i.val % 2 = 0 then 0 else 4)
  let S : Finset (Fin 4) := {0, 1, 2}
  have hdist : ∀ a b : ℝ, dist (pt a) (pt b) = |a - b| := by
    intro a b
    rw [EuclideanSpace.dist_eq]
    simp [pt, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have h01 : isoLiteralRel pos D 0 1 := by
    rw [isoLiteralRel_iff]
    dsimp only [pos, D]
    rw [hdist, hdist]
    norm_num
  have h23 : isoLiteralRel pos D 2 3 := by
    rw [isoLiteralRel_iff]
    dsimp only [pos, D]
    rw [hdist, hdist]
    norm_num
  -- Show no literal edges cross between `{0, 1}` and `{2, 3}`.
  let block : Fin 4 → Bool := fun i ↦ decide (i.val < 2)
  have hcross : ∀ i k : Fin 4, isoLiteralRel pos D i k → block i = block k := by
    intro i k hik
    rw [isoLiteralRel_iff] at hik
    by_contra hne
    dsimp only [pos, D] at hik
    rw [hdist, hdist] at hik
    have hD_le : |((if i.val % 2 = 0 then (0 : ℝ) else 4) -
        (if k.val % 2 = 0 then (0 : ℝ) else 4))| ≤ 4 := by
      split_ifs <;> norm_num
    have hpos_ge : 99 ≤ |(if i.val < 2 then (i.val : ℝ) else (i.val : ℝ) + 98) -
        (if k.val < 2 then (k.val : ℝ) else (k.val : ℝ) + 98)| := by
      by_cases hi : i.val < 2 <;> by_cases hk : k.val < 2
      · exfalso
        exact hne (by dsimp only [block]; rw [decide_eq_true hi, decide_eq_true hk])
      · simp only [hi, hk, ↓reduceIte]
        have hi_le : (i.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hi
        have hk_ge : (2 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast not_lt.mp hk
        rw [abs_of_nonpos (by linarith)]
        linarith
      · simp only [hi, hk, ↓reduceIte]
        have hk_le : (k.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hk
        have hi_ge : (2 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast not_lt.mp hi
        rw [abs_of_nonneg (by linarith)]
        linarith
      · exfalso
        exact hne (by dsimp only [block]; rw [decide_eq_false hi, decide_eq_false hk])
    linarith
  have heqv_block : ∀ i k : Fin 4, isoEqvRel pos D i k → block i = block k := by
    intro i k h
    rw [isoEqvRel_iff] at h
    induction h with
    | rel x y hxy => exact hcross x y hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have heqv := isoEqvRel_equivalence pos D
  have h01_eqv : isoEqvRel pos D 0 1 := (isoEqvRel_iff pos D 0 1).mpr (Relation.EqvGen.rel 0 1 h01)
  have h23_eqv : isoEqvRel pos D 2 3 := (isoEqvRel_iff pos D 2 3).mpr (Relation.EqvGen.rel 2 3 h23)
  have hnbhd0 : relNeighborhood (isoEqvRel pos D) 0 = {0, 1} := by
    ext k
    rw [mem_relNeighborhood_iff]
    fin_cases k
    · exact iff_of_true (heqv.refl 0) (by decide)
    · exact iff_of_true h01_eqv (by decide)
    · exact iff_of_false (fun h ↦ by have hb := heqv_block 0 2 h; simp [block] at hb) (by decide)
    · exact iff_of_false (fun h ↦ by have hb := heqv_block 0 3 h; simp [block] at hb) (by decide)
  have hnbhd2 : relNeighborhood (isoEqvRel pos D) 2 = {2, 3} := by
    ext k
    rw [mem_relNeighborhood_iff]
    fin_cases k
    · exact iff_of_false (fun h ↦ by have hb := heqv_block 2 0 h; simp [block] at hb) (by decide)
    · exact iff_of_false (fun h ↦ by have hb := heqv_block 2 1 h; simp [block] at hb) (by decide)
    · exact iff_of_true (heqv.refl 2) (by decide)
    · exact iff_of_true h23_eqv (by decide)
  have hnbhd1 : relNeighborhood (isoEqvRel pos D) 1 = {0, 1} :=
    (relNeighborhood_eq_of_rel heqv h01_eqv).symm.trans hnbhd0
  have hnbhd3 : relNeighborhood (isoEqvRel pos D) 3 = {2, 3} :=
    (relNeighborhood_eq_of_rel heqv h23_eqv).symm.trans hnbhd2
  have hlow : lowerApprox (isoEqvRel pos D) S = {0, 1} := by
    ext k
    rw [mem_lowerApprox_iff]
    match k with
    | ⟨0, _⟩ => change relNeighborhood (isoEqvRel pos D) 0 ⊆ S ↔ (0 : Fin 4) ∈ ({0, 1} : Finset _)
                rw [hnbhd0]; exact iff_of_true (by decide) (by decide)
    | ⟨1, _⟩ => change relNeighborhood (isoEqvRel pos D) 1 ⊆ S ↔ (1 : Fin 4) ∈ ({0, 1} : Finset _)
                rw [hnbhd1]; exact iff_of_true (by decide) (by decide)
    | ⟨2, _⟩ => change relNeighborhood (isoEqvRel pos D) 2 ⊆ S ↔ (2 : Fin 4) ∈ ({0, 1} : Finset _)
                rw [hnbhd2]; exact iff_of_false (by decide) (by decide)
    | ⟨3, _⟩ => change relNeighborhood (isoEqvRel pos D) 3 ⊆ S ↔ (3 : Fin 4) ∈ ({0, 1} : Finset _)
                rw [hnbhd3]; exact iff_of_false (by decide) (by decide)
  have hup : upperApprox (isoEqvRel pos D) S = Finset.univ := by
    ext k
    rw [mem_upperApprox_iff]
    match k with
    | ⟨0, _⟩ => change (relNeighborhood (isoEqvRel pos D) 0 ∩ S).Nonempty ↔ _
                rw [hnbhd0]; exact iff_of_true ⟨0, by decide⟩ (Finset.mem_univ _)
    | ⟨1, _⟩ => change (relNeighborhood (isoEqvRel pos D) 1 ∩ S).Nonempty ↔ _
                rw [hnbhd1]; exact iff_of_true ⟨0, by decide⟩ (Finset.mem_univ _)
    | ⟨2, _⟩ => change (relNeighborhood (isoEqvRel pos D) 2 ∩ S).Nonempty ↔ _
                rw [hnbhd2]; exact iff_of_true ⟨2, by decide⟩ (Finset.mem_univ _)
    | ⟨3, _⟩ => change (relNeighborhood (isoEqvRel pos D) 3 ∩ S).Nonempty ↔ _
                rw [hnbhd3]; exact iff_of_true ⟨2, by decide⟩ (Finset.mem_univ _)
  have hbnd : boundaryApprox (isoEqvRel pos D) S = {2, 3} := by
    ext k
    rw [mem_boundaryApprox_iff, hlow, hup]
    fin_cases k <;> simp
  have hgood : goodness (isoEqvRel pos D) S = (1 / 2 : ℝ) := by
    rw [goodness_eq_card_div, hlow]
    norm_num
  exact ⟨pos, D, S, heqv, hlow, hbnd, hup, hgood⟩

end Papers.arxiv_2309_11205
