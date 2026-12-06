module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang,
"Tail bounds for Multivariate Random Tensor Means", arXiv:2308.06478 (v1),
https://arxiv.org/abs/2308.06478. Original paper copyright (c) 2023 Shih-Yu Chang,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated, verified, and formalized in Lean 4 (with statement repairs documented in
README.md#formalization-notes); no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

import PaperLib.Topology.FixedPoint.Kakutani
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Abstract Prederivative Implicit Function Framework

Section 4 of Shih-Yu Chang,
*Tail bounds for Multivariate Random Tensor Means* (`arXiv:2308.06478v1`), formalizing the
Páles (1997) prederivative implicit function theorem via Ekeland's variational principle and
Kakutani's fixed-point theorem.

## Main declarations

- Noncompactness measure: `noncompactMeasure`,
  `noncompactMeasure_def`, `noncompactMeasure_nonneg`, `noncompactMeasure_empty`,
  `noncompactMeasure_singleton`, `noncompactMeasure_eq_zero_of_isCompact`,
  `hausdorffNoncompactness_le_noncompactMeasure`,
  `exists_finset_subset_biUnion_ball_of_noncompactMeasure_lt`.
- Surjectivity measure: `surjectivityMeasure`,
  `surjectivityMeasure_def`, `setSurjectivityMeasure`, `setSurjectivityMeasure_def`,
  `surjectivityMeasure_nonneg`, `bddAbove_surjectivityMeasure_set`, `surjectivityMeasure_le_opNorm`,
  `closedBall_subset_image_of_lt_surjectivityMeasure`,
  `exists_apply_eq_and_norm_le_div_of_lt_surjectivityMeasure`,
  `surjective_of_surjectivityMeasure_pos`, `surjectivityMeasure_pos_of_equiv`,
  `setSurjectivityMeasure_singleton`, `le_surjectivityMeasure_of_mem`.
- Lemma 5: `surjectivityMeasure_mul_norm_le_norm`,
  `norm_symm_le_div_of_le_surjectivityMeasure`.
- Strict prederivative: `HasStrictPrederivAt`,
  `hasStrictPrederivAt_def`, `hasStrictPrederivAt_singleton_of_continuousOn_fderiv`.
- Abstract Lemma 4 / Páles Theorem 3:
  `exists_implicit_sol_mem_of_hasStrictPrederivAt`, `exists_implicit_sol_of_hasStrictPrederivAt`.
- Abstract Theorem 2 / Páles Theorem 4:
  `exists_unique_implicit_prederiv_of_hasStrictPrederivAt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_06478

open Bornology Filter Metric Set Topology

/-! ### Noncompactness Measure $\beta$ -/

section NoncompactMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- Internal (intrinsic) measure of noncompactness $\beta(S)$ from
Eq. (36): the infimum of positive radii $r > 0$ such that $S$ is covered
by finitely many open $r$-balls centered at points of $S$. -/
@[nolint defsWithUnderscore]
def noncompactMeasure (S : Set X) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ t : Finset X, (t : Set X) ⊆ S ∧ S ⊆ ⋃ a ∈ t, ball a r}

/-- Definitional unfolding of `noncompactMeasure`. -/
lemma noncompactMeasure_def (S : Set X) :
    noncompactMeasure S =
      sInf {r : ℝ | 0 < r ∧ ∃ t : Finset X, (t : Set X) ⊆ S ∧ S ⊆ ⋃ a ∈ t, ball a r} := by
  rfl

private lemma bddBelow_noncompactMeasure_set (S : Set X) :
    BddBelow {r : ℝ | 0 < r ∧ ∃ t : Finset X, (t : Set X) ⊆ S ∧ S ⊆ ⋃ a ∈ t, ball a r} :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

private lemma nonempty_noncompactMeasure_set {S : Set X} (hS : IsBounded S) :
    {r : ℝ | 0 < r ∧ ∃ t : Finset X, (t : Set X) ⊆ S ∧ S ⊆ ⋃ a ∈ t, ball a r}.Nonempty := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, ∅, by simp, by simp⟩
  · obtain ⟨R, hR⟩ := hS.subset_closedBall x₀
    refine ⟨max R 0 + 1, by positivity, {x₀}, by simpa, fun x hx ↦ ?_⟩
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, mem_ball]
    have hle : dist x x₀ ≤ R := mem_closedBall.mp (hR hx)
    linarith [le_max_left R 0]

/-- The noncompactness measure $\beta(S)$ is always nonnegative. -/
theorem noncompactMeasure_nonneg (S : Set X) : 0 ≤ noncompactMeasure S :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Every compact set has noncompactness measure `0`. -/
theorem noncompactMeasure_eq_zero_of_isCompact {S : Set X} (hS : IsCompact S) :
    noncompactMeasure S = 0 := by
  refine le_antisymm ?_ (noncompactMeasure_nonneg S)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨t, ht_sub, ht_cov⟩ :=
    hS.elim_nhds_subcover (fun a ↦ ball a ε) (fun a _ ↦ ball_mem_nhds a hε)
  exact csInf_le (bddBelow_noncompactMeasure_set S)
    ⟨hε, t, fun a ha ↦ ht_sub a (Finset.mem_coe.mp ha), ht_cov⟩

/-- The empty set has noncompactness measure `0`. -/
@[simp]
theorem noncompactMeasure_empty : noncompactMeasure (∅ : Set X) = 0 :=
  noncompactMeasure_eq_zero_of_isCompact isCompact_empty

/-- Every singleton has noncompactness measure `0`. -/
@[simp]
theorem noncompactMeasure_singleton (x : X) : noncompactMeasure ({x} : Set X) = 0 :=
  noncompactMeasure_eq_zero_of_isCompact isCompact_singleton

/-- The Hausdorff measure of noncompactness is bounded above by the internal noncompactness
measure $\beta(S)$. -/
theorem hausdorffNoncompactness_le_noncompactMeasure (S : Set X) :
    hausdorffNoncompactness S ≤ noncompactMeasure S := by
  by_cases hS : IsBounded S
  · refine csInf_le_csInf (bddBelow_setOf_hasFiniteEpsNet S) (nonempty_noncompactMeasure_set hS) ?_
    rintro r ⟨hr, t, -, hcov⟩
    exact ⟨hr, (t : Set X), t.finite_toSet, isEpsNet_iff_subset_biUnion_ball.mpr hcov⟩
  · have hempty : {ε : ℝ | 0 < ε ∧ HasFiniteEpsNet ε S} = ∅ := by
      ext ε
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun _ hnet ↦ hS hnet.isBounded
    rw [hausdorffNoncompactness_def, hempty, Real.sInf_empty]
    exact noncompactMeasure_nonneg S

/-- If $S$ is nonempty and bounded and $\beta(S) < \tau$, then there exist a radius
$0 < r < \tau$ and a nonempty finite subset $t \subseteq S$ whose open $r$-balls cover $S$. -/
theorem exists_finset_subset_biUnion_ball_of_noncompactMeasure_lt {S : Set X}
    (hne : S.Nonempty) (hS : IsBounded S) {τ : ℝ} (hτ : noncompactMeasure S < τ) :
    ∃ r : ℝ, 0 < r ∧ r < τ ∧ ∃ t : Finset X, t.Nonempty ∧
      (t : Set X) ⊆ S ∧ S ⊆ ⋃ a ∈ t, ball a r := by
  obtain ⟨r, ⟨hr, t, ht_sub, ht_cov⟩, hr_lt⟩ :=
    (csInf_lt_iff (bddBelow_noncompactMeasure_set S) (nonempty_noncompactMeasure_set hS)).mp hτ
  have ht_ne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a, ha, -⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact ⟨a, ha⟩
  exact ⟨r, hr, hr_lt, t, ht_ne, ht_sub, ht_cov⟩

end NoncompactMeasure

/-! ### Surjectivity Measure $\gamma$ and Lemma 5 -/

section SurjectivityMeasureSeminormed

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Surjectivity measure $\gamma(A)$ of a continuous linear operator $A : E \to_L F$ from
Eq. (37): the supremum of radii $r \ge 0$ such that the closed
$r$-ball in $F$ is contained in the image of the closed unit ball of $E$ under $A$. -/
@[nolint defsWithUnderscore]
def surjectivityMeasure (A : E →L[ℝ] F) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ closedBall (0 : F) r ⊆ A '' closedBall (0 : E) 1}

/-- Definitional unfolding of `surjectivityMeasure`. -/
lemma surjectivityMeasure_def (A : E →L[ℝ] F) :
    surjectivityMeasure A =
      sSup {r : ℝ | 0 ≤ r ∧ closedBall (0 : F) r ⊆ A '' closedBall (0 : E) 1} := by
  rfl

/-- Surjectivity measure $\gamma(S) = \inf_{A \in S} \gamma(A)$ of a set of operators from
Section 4 (following Eq. 37). -/
@[nolint defsWithUnderscore]
def setSurjectivityMeasure (S : Set (E →L[ℝ] F)) : ℝ :=
  sInf (surjectivityMeasure '' S)

/-- Definitional unfolding of `setSurjectivityMeasure`. -/
lemma setSurjectivityMeasure_def (S : Set (E →L[ℝ] F)) :
    setSurjectivityMeasure S = sInf (surjectivityMeasure '' S) := by
  rfl

/-- The surjectivity measure $\gamma(A)$ is always nonnegative. -/
theorem surjectivityMeasure_nonneg (A : E →L[ℝ] F) : 0 ≤ surjectivityMeasure A :=
  Real.sSup_nonneg fun _ hr ↦ hr.1

/-- If $r < \gamma(A)$, then the closed $r$-ball in $F$ is contained in $A(\overline{B}(0, 1))$. -/
theorem closedBall_subset_image_of_lt_surjectivityMeasure {A : E →L[ℝ] F} {r : ℝ}
    (hr : r < surjectivityMeasure A) :
    closedBall (0 : F) r ⊆ A '' closedBall (0 : E) 1 := by
  by_cases hr_neg : r < 0
  · intro y hy
    rw [mem_closedBall_zero_iff] at hy
    linarith [norm_nonneg y]
  · push Not at hr_neg
    have hpos : 0 < surjectivityMeasure A := hr_neg.trans_lt hr
    have hne : {s : ℝ | 0 ≤ s ∧ closedBall (0 : F) s ⊆ A '' closedBall (0 : E) 1}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [surjectivityMeasure_def, hempty, Real.sSup_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨s, ⟨-, hs_sub⟩, hrs⟩ := exists_lt_of_lt_csSup hne hr
    exact (closedBall_subset_closedBall hrs.le).trans hs_sub

/-- On a singleton set of operators, `setSurjectivityMeasure` reduces to `surjectivityMeasure`. -/
@[simp]
theorem setSurjectivityMeasure_singleton (A : E →L[ℝ] F) :
    setSurjectivityMeasure ({A} : Set (E →L[ℝ] F)) = surjectivityMeasure A := by
  simp [setSurjectivityMeasure_def]

/-- Every member $A \in S$ satisfies $\gamma(S) \le \gamma(A)$. -/
theorem le_surjectivityMeasure_of_mem {S : Set (E →L[ℝ] F)} {A : E →L[ℝ] F} (hA : A ∈ S) :
    setSurjectivityMeasure S ≤ surjectivityMeasure A :=
  csInf_le ⟨0, by rintro _ ⟨B, -, rfl⟩; exact surjectivityMeasure_nonneg B⟩
    (mem_image_of_mem _ hA)

end SurjectivityMeasureSeminormed

section SurjectivityMeasureNormedCodomain

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma le_opNorm_of_closedBall_subset [Nontrivial F] {A : E →L[ℝ] F} {r : ℝ}
    (hr : 0 ≤ r) (hsub : closedBall (0 : F) r ⊆ A '' closedBall (0 : E) 1) : r ≤ ‖A‖ := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  let y : F := (r / ‖y₀‖) • y₀
  have hy_norm : ‖y‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hy₀_pos.le),
      div_mul_cancel₀ r hy₀_pos.ne']
  obtain ⟨x, hx_ball, hAx⟩ := hsub (by rw [mem_closedBall_zero_iff, hy_norm])
  have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx_ball
  calc
    r = ‖y‖ := hy_norm.symm
    _ = ‖A x‖ := by rw [hAx]
    _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hx_le (norm_nonneg A)
    _ = ‖A‖ := mul_one ‖A‖

/-- For a nontrivial normed codomain `F`, the set of radii defining `surjectivityMeasure A` is
bounded above by `‖A‖`. -/
theorem bddAbove_surjectivityMeasure_set [Nontrivial F] (A : E →L[ℝ] F) :
    BddAbove {r : ℝ | 0 ≤ r ∧ closedBall (0 : F) r ⊆ A '' closedBall (0 : E) 1} :=
  ⟨‖A‖, fun _ hr ↦ le_opNorm_of_closedBall_subset hr.1 hr.2⟩

/-- On a nontrivial normed codomain `F`, $\gamma(A) \le \|A\|$. -/
theorem surjectivityMeasure_le_opNorm [Nontrivial F] (A : E →L[ℝ] F) :
    surjectivityMeasure A ≤ ‖A‖ :=
  Real.sSup_le (fun _ hr ↦ le_opNorm_of_closedBall_subset hr.1 hr.2) (norm_nonneg A)

/-- If $0 < r < \gamma(A)$, every $y \in F$ admits a preimage $x \in E$ with $Ax = y$ and
$\|x\| \le \|y\| / r$. -/
theorem exists_apply_eq_and_norm_le_div_of_lt_surjectivityMeasure
    {A : E →L[ℝ] F} {r : ℝ} (hr0 : 0 < r) (hr : r < surjectivityMeasure A) (y : F) :
    ∃ x : E, A x = y ∧ ‖x‖ ≤ ‖y‖ / r := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy], by simp [hy]⟩
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let y' : F := (r / ‖y‖) • y
    have hy'_mem : y' ∈ closedBall (0 : F) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hy_pos.le),
        div_mul_cancel₀ r hy_pos.ne']
    obtain ⟨u, hu_ball, hAu⟩ := closedBall_subset_image_of_lt_surjectivityMeasure hr hy'_mem
    refine ⟨(‖y‖ / r) • u, ?_, ?_⟩
    · rw [map_smul, hAu, smul_smul, div_mul_div_cancel₀ hr0.ne', div_self hy_pos.ne', one_smul]
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hy_pos.le hr0.le)]
      have hu_le : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu_ball
      calc
        ‖y‖ / r * ‖u‖ ≤ ‖y‖ / r * 1 :=
          mul_le_mul_of_nonneg_left hu_le (div_nonneg hy_pos.le hr0.le)
        _ = ‖y‖ / r := mul_one _

/-- Any operator $A : E \to_L F$ with $\gamma(A) > 0$ into a normed space $F$ is surjective. -/
theorem surjective_of_surjectivityMeasure_pos {A : E →L[ℝ] F}
    (hpos : 0 < surjectivityMeasure A) : Function.Surjective A := fun y ↦ by
  obtain ⟨x, hx, -⟩ := exists_apply_eq_and_norm_le_div_of_lt_surjectivityMeasure
    (half_pos hpos) (half_lt_self hpos) y
  exact ⟨x, hx⟩

end SurjectivityMeasureNormedCodomain

section SurjectivityMeasureNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a continuous linear equivalence $e : E \simeq_L F$ with nontrivial normed codomain $F$,
$0 < \|e^{-1}\|^{-1} \le \gamma(e)$. -/
theorem surjectivityMeasure_pos_of_equiv [Nontrivial F] (e : E ≃L[ℝ] F) :
    0 < ‖(e.symm : F →L[ℝ] E)‖⁻¹ ∧
      ‖(e.symm : F →L[ℝ] E)‖⁻¹ ≤ surjectivityMeasure (e : E →L[ℝ] F) := by
  have hsymm_ne : (e.symm : F →L[ℝ] E) ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := exists_ne (0 : F)
    have h1 : e.symm y = 0 := congrArg (fun L : F →L[ℝ] E ↦ L y) h0
    exact hy (by simpa using congrArg e h1)
  have hsymm_pos : 0 < ‖(e.symm : F →L[ℝ] E)‖ := norm_pos_iff.mpr hsymm_ne
  refine ⟨inv_pos.mpr hsymm_pos,
    le_csSup (bddAbove_surjectivityMeasure_set (e : E →L[ℝ] F))
      ⟨(inv_pos.mpr hsymm_pos).le, fun y hy ↦ ⟨e.symm y, ?_, by simp⟩⟩⟩
  rw [mem_closedBall_zero_iff] at hy ⊢
  calc
    ‖e.symm y‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖y‖ := (e.symm : F →L[ℝ] E).le_opNorm y
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖(e.symm : F →L[ℝ] E)‖⁻¹ :=
      mul_le_mul_of_nonneg_left hy hsymm_pos.le
    _ = 1 := mul_inv_cancel₀ hsymm_pos.ne'

/-- **Lemma 5**: For every injective continuous linear
operator $A : E \to_L F$ between normed spaces and every $x \in E$,
$\gamma(A)\|x\| \le \|Ax\|$. -/
theorem surjectivityMeasure_mul_norm_le_norm {A : E →L[ℝ] F} (hA : Function.Injective A) (x : E) :
    surjectivityMeasure A * ‖x‖ ≤ ‖A x‖ := by
  by_contra hlt
  push Not at hlt
  have hx_ne : x ≠ 0 := fun hx0 ↦ by simp [hx0] at hlt
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hAx_pos : 0 < ‖A x‖ := norm_pos_iff.mpr fun h0 ↦ hx_ne (hA (by simpa using h0))
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between ((div_lt_iff₀ hx_pos).mpr hlt)
  have hc_pos : 0 < c := (div_pos hAx_pos hx_pos).trans hc_gt
  have hAx_lt_cx : ‖A x‖ < c * ‖x‖ := (div_lt_iff₀ hx_pos).mp hc_gt
  have hy_mem : (c / ‖A x‖) • A x ∈ closedBall (0 : F) c := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hc_pos.le hAx_pos.le),
      div_mul_cancel₀ c hAx_pos.ne']
  obtain ⟨xtilde, hxtilde_ball, hAxtilde⟩ :=
    closedBall_subset_image_of_lt_surjectivityMeasure hc_lt hy_mem
  have heq : (c / ‖A x‖) • x = xtilde := hA (by rw [map_smul, hAxtilde])
  have hnorm_le : ‖xtilde‖ ≤ 1 := mem_closedBall_zero_iff.mp hxtilde_ball
  have hnorm_gt : 1 < ‖xtilde‖ := by
    rw [← heq, norm_smul, Real.norm_of_nonneg (div_nonneg hc_pos.le hAx_pos.le),
      div_mul_eq_mul_div, one_lt_div hAx_pos]
    exact hAx_lt_cx
  linarith

/-- Inverse norm bound for a continuous linear equivalence $e : E \simeq_L F$: if
$0 < c \le \gamma(e)$, then $\|e^{-1} y\| \le \|y\| / c$ for all $y \in F$. -/
theorem norm_symm_le_div_of_le_surjectivityMeasure {e : E ≃L[ℝ] F} {c : ℝ}
    (hc : 0 < c) (hle : c ≤ surjectivityMeasure (e : E →L[ℝ] F)) (y : F) :
    ‖e.symm y‖ ≤ ‖y‖ / c := by
  rw [le_div_iff₀ hc, mul_comm]
  calc
    c * ‖e.symm y‖ ≤ surjectivityMeasure (e : E →L[ℝ] F) * ‖e.symm y‖ :=
      mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ ≤ ‖e (e.symm y)‖ := surjectivityMeasure_mul_norm_le_norm e.injective (e.symm y)
    _ = ‖y‖ := by simp

end SurjectivityMeasureNormed

/-! ### Strict Prederivative Predicate -/

section StrictPrederivative

/-- Strict prederivative of $f : \Lambda \to E \to F$ at $(\lambda_0, x_0)$ on $D \subseteq E$
with respect to a set of operators $\mathfrak{A} \subseteq E \to_L F$. -/
@[nolint defsWithUnderscore]
def HasStrictPrederivAt {Λ E F : Type*} [TopologicalSpace Λ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Λ → E → F) (lam₀ : Λ) (x₀ : E) (D : Set E) (Aset : Set (E →L[ℝ] F)) : Prop :=
  ∀ ε > 0, ∃ W : Set (Λ × E), IsOpen W ∧ (lam₀, x₀) ∈ W ∧ W ⊆ univ ×ˢ D ∧
    ∀ lam x' x'', (lam, x') ∈ W → (lam, x'') ∈ W →
      ∃ A ∈ Aset, ∃ B : F, ‖B‖ ≤ 1 ∧ f lam x' - f lam x'' = A (x' - x'') + (ε * ‖x' - x''‖) • B

/-- Definitional unfolding of `HasStrictPrederivAt`. -/
lemma hasStrictPrederivAt_def {Λ E F : Type*} [TopologicalSpace Λ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Λ → E → F) (lam₀ : Λ) (x₀ : E) (D : Set E) (Aset : Set (E →L[ℝ] F)) :
    HasStrictPrederivAt f lam₀ x₀ D Aset ↔
      ∀ ε > 0, ∃ W : Set (Λ × E), IsOpen W ∧ (lam₀, x₀) ∈ W ∧ W ⊆ univ ×ˢ D ∧
        ∀ lam x' x'', (lam, x') ∈ W → (lam, x'') ∈ W →
          ∃ A ∈ Aset, ∃ B : F, ‖B‖ ≤ 1 ∧
            f lam x' - f lam x'' = A (x' - x'') + (ε * ‖x' - x''‖) • B :=
  Iff.rfl

/-- If $f(\lambda, x)$ admits a partial Fréchet derivative $D_2 f(\lambda, x)$ on an open product
$U_\Lambda \times D$ containing $(\lambda_0, x_0)$ which is continuous at $(\lambda_0, x_0)$, then
$f$ has the singleton strict prederivative $\{D_2 f(\lambda_0, x_0)\}$ at $(\lambda_0, x_0)$. -/
theorem hasStrictPrederivAt_singleton_of_continuousOn_fderiv {Λ E F : Type*}
    [TopologicalSpace Λ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Λ → E → F} {D₂f : Λ × E → (E →L[ℝ] F)} {U_Λ : Set Λ} {D : Set E}
    {lam₀ : Λ} {x₀ : E}
    (hU_open : IsOpen U_Λ) (hlam₀ : lam₀ ∈ U_Λ) (hD_open : IsOpen D) (hx₀ : x₀ ∈ D)
    (hderiv : ∀ lam ∈ U_Λ, ∀ x ∈ D, HasFDerivAt (f lam) (D₂f (lam, x)) x)
    (hcont : ContinuousAt D₂f (lam₀, x₀)) :
    HasStrictPrederivAt f lam₀ x₀ D {D₂f (lam₀, x₀)} := by
  intro ε hε
  have hprod : (U_Λ ×ˢ D) ∩ D₂f ⁻¹' ball (D₂f (lam₀, x₀)) ε ∈ 𝓝 (lam₀, x₀) :=
    Filter.inter_mem ((hU_open.prod hD_open).mem_nhds ⟨hlam₀, hx₀⟩)
      (hcont (ball_mem_nhds _ hε))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod
  obtain ⟨S, hS_nhds, T, hT_nhds, hST_sub⟩ := hprod
  obtain ⟨U₁, hU₁_sub, hU₁_open, hlam₀_U₁⟩ := _root_.mem_nhds_iff.mp hS_nhds
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hT_nhds
  refine ⟨U₁ ×ˢ ball x₀ r, hU₁_open.prod isOpen_ball, ⟨hlam₀_U₁, mem_ball_self hr_pos⟩,
    fun p hp ↦ ⟨mem_univ _, (hST_sub ⟨hU₁_sub hp.1, hball_sub hp.2⟩).1.2⟩, ?_⟩
  intro lam x' x'' hx' hx''
  have hg_deriv : ∀ x ∈ ball x₀ r,
      HasFDerivWithinAt (fun z ↦ f lam z - D₂f (lam₀, x₀) z)
        (D₂f (lam, x) - D₂f (lam₀, x₀)) (ball x₀ r) x := fun x hx ↦ by
    have hp : (lam, x) ∈ S ×ˢ T := ⟨hU₁_sub hx'.1, hball_sub hx⟩
    have hmem := (hST_sub hp).1
    exact ((hderiv lam hmem.1 x hmem.2).sub (D₂f (lam₀, x₀)).hasFDerivAt).hasFDerivWithinAt
  have hg_bound : ∀ x ∈ ball x₀ r, ‖D₂f (lam, x) - D₂f (lam₀, x₀)‖ ≤ ε := fun x hx ↦ by
    have hp : (lam, x) ∈ S ×ˢ T := ⟨hU₁_sub hx'.1, hball_sub hx⟩
    exact (mem_ball_iff_norm.mp (hST_sub hp).2).le
  have hmvt :
      ‖(f lam x' - f lam x'') - D₂f (lam₀, x₀) (x' - x'')‖ ≤ ε * ‖x' - x''‖ := by
    have h := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hg_deriv hg_bound hx''.2 hx'.2
    have hdiff :
        (f lam x' - D₂f (lam₀, x₀) x') - (f lam x'' - D₂f (lam₀, x₀) x'') =
          (f lam x' - f lam x'') - D₂f (lam₀, x₀) (x' - x'') := by
      rw [map_sub]; abel
    rwa [hdiff] at h
  refine ⟨D₂f (lam₀, x₀), mem_singleton _, ?_⟩
  by_cases hxeq : x' = x''
  · subst hxeq; exact ⟨0, by simp, by simp⟩
  · have hcoef_pos : 0 < ε * ‖x' - x''‖ := mul_pos hε (norm_pos_iff.mpr (sub_ne_zero.mpr hxeq))
    let rvec : F := (f lam x' - f lam x'') - D₂f (lam₀, x₀) (x' - x'')
    refine ⟨(ε * ‖x' - x''‖)⁻¹ • rvec, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcoef_pos.le),
        inv_mul_le_iff₀ hcoef_pos, mul_one]
      exact hmvt
    · rw [smul_smul, mul_inv_cancel₀ hcoef_pos.ne', one_smul]; simp [rvec]

end StrictPrederivative

/-! ### Continuous Right-Inverse Selection on a Compact Set of Surjective Operators -/

section ContinuousSelection

/-- Partition-of-unity approximation step on a compact set `K` of uniformly surjective operators:
given continuous `s` on `K` with residual `‖A (s A) - y‖ ≤ ε_in`, constructs continuous `s'` on
`K` with step size `‖s' A - s A‖ ≤ ε_in / c'` and residual `‖A (s' A) - y‖ ≤ ε_out`. -/
private lemma exists_continuousOn_approx_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (E →L[ℝ] F)} (hK_compact : IsCompact K)
    {c' : ℝ} (hc'_pos : 0 < c') (hc'_lt : ∀ A ∈ K, c' < surjectivityMeasure A) (y : F)
    {s : (E →L[ℝ] F) → E} (hs_cont : ContinuousOn s K) {ε_in ε_out : ℝ}
    (_hε_in : 0 ≤ ε_in) (hε_out : 0 < ε_out) (hs_err : ∀ A ∈ K, ‖A (s A) - y‖ ≤ ε_in) :
    ∃ s' : (E →L[ℝ] F) → E, ContinuousOn s' K ∧
      (∀ A ∈ K, ‖s' A - s A‖ ≤ ε_in / c') ∧
      (∀ A ∈ K, ‖A (s' A) - y‖ ≤ ε_out) := by
  classical
  have hv_all : ∀ A ∈ K, ∃ v : E, A v = y - A (s A) ∧ ‖v‖ ≤ ε_in / c' := fun A hA ↦ by
    obtain ⟨v, hAv, hv_norm⟩ := exists_apply_eq_and_norm_le_div_of_lt_surjectivityMeasure
      hc'_pos (hc'_lt A hA) (y - A (s A))
    refine ⟨v, hAv, hv_norm.trans (div_le_div_of_nonneg_right ?_ hc'_pos.le)⟩
    rw [norm_sub_rev]; exact hs_err A hA
  let v : (E →L[ℝ] F) → E := fun A ↦ if hA : A ∈ K then (hv_all A hA).choose else 0
  have hv_eq : ∀ A ∈ K, A (v A) = y - A (s A) := fun A hA ↦ by
    simp only [v, hA, ↓reduceDIte]; exact (hv_all A hA).choose_spec.1
  have hv_norm : ∀ A ∈ K, ‖v A‖ ≤ ε_in / c' := fun A hA ↦ by
    simp only [v, hA, ↓reduceDIte]; exact (hv_all A hA).choose_spec.2
  have hr_all : ∀ A₀ ∈ K, ∃ r > 0, ∀ A ∈ K, A ∈ ball A₀ r → ‖A (s A + v A₀) - y‖ < ε_out :=
    fun A₀ hA₀ ↦ by
      let g : (E →L[ℝ] F) → F := fun A ↦ A (s A + v A₀) - y
      have hg_cont : ContinuousOn g K :=
        (isBoundedBilinearMap_apply.continuous.comp_continuousOn
          (continuousOn_id.prodMk (hs_cont.add continuousOn_const))).sub continuousOn_const
      have hg_A₀ : g A₀ = 0 := by
        simp only [g, map_add, hv_eq A₀ hA₀]; abel
      have hnhds : {A | ‖g A‖ < ε_out} ∈ 𝓝[K] A₀ :=
        (continuous_norm.continuousAt.tendsto.comp (hg_cont.continuousWithinAt hA₀)).eventually
          (gt_mem_nhds (by simpa [hg_A₀] using hε_out))
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨r, hr_pos, hr_sub⟩ := hnhds
      exact ⟨r, hr_pos, fun A hA hball ↦ hr_sub ⟨hball, hA⟩⟩
  let r : (E →L[ℝ] F) → ℝ := fun A ↦ if hA : A ∈ K then (hr_all A hA).choose else 1
  have hr_pos : ∀ A ∈ K, 0 < r A := fun A hA ↦ by
    simp only [r, hA, ↓reduceDIte]; exact (hr_all A hA).choose_spec.1
  have hr_spec : ∀ A₀ ∈ K, ∀ A ∈ K, A ∈ ball A₀ (r A₀) → ‖A (s A + v A₀) - y‖ < ε_out :=
    fun A₀ hA₀ ↦ by simp only [r, hA₀, ↓reduceDIte]; exact (hr_all A₀ hA₀).choose_spec.2
  obtain ⟨t, ht_sub, ht_cov⟩ :=
    hK_compact.elim_nhds_subcover (fun A ↦ ball A (r A)) (fun A hA ↦ ball_mem_nhds A (hr_pos A hA))
  let w : (E →L[ℝ] F) → (E →L[ℝ] F) → ℝ := fun A B ↦ max 0 (r A - dist B A)
  have hw_cont : ∀ A, Continuous (w A) := fun A ↦
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hw_nonneg : ∀ A B, 0 ≤ w A B := fun A B ↦ le_max_left _ _
  have hw_eq_zero : ∀ A B, B ∉ ball A (r A) → w A B = 0 := fun A B hB ↦
    max_eq_left (sub_nonpos.mpr (not_lt.mp (by simpa [mem_ball] using hB)))
  let W : (E →L[ℝ] F) → ℝ := fun B ↦ ∑ A ∈ t, w A B
  have hW_cont : Continuous W := continuous_finsetSum t fun A _ ↦ hw_cont A
  have hW_pos : ∀ B ∈ K, 0 < W B := fun B hB ↦ by
    obtain ⟨A₀, hA₀_t, hB_ball⟩ := mem_iUnion₂.mp (ht_cov hB)
    refine Finset.sum_pos' (fun A _ ↦ hw_nonneg A B) ⟨A₀, hA₀_t, ?_⟩
    exact lt_max_of_lt_right (sub_pos.mpr (mem_ball.mp hB_ball))
  let corr : (E →L[ℝ] F) → E := fun B ↦ ∑ A ∈ t, (w A B / W B) • v A
  have hcorr_cont : ContinuousOn corr K :=
    continuousOn_finsetSum t fun A _ B hB ↦
      (((hw_cont A).continuousAt.div hW_cont.continuousAt (hW_pos B hB).ne').smul
        continuousAt_const).continuousWithinAt
  let s' : (E →L[ℝ] F) → E := fun B ↦ s B + corr B
  refine ⟨s', hs_cont.add hcorr_cont, fun B hB ↦ ?_, fun B hB ↦ ?_⟩
  · have hW_B_pos : 0 < W B := hW_pos B hB
    have hsum_w : ∑ A ∈ t, w A B / W B = 1 := by rw [← Finset.sum_div, div_self hW_B_pos.ne']
    rw [show s' B - s B = corr B by simp [s']]
    calc
      ‖corr B‖ ≤ ∑ A ∈ t, ‖(w A B / W B) • v A‖ := norm_sum_le _ _
      _ ≤ ∑ A ∈ t, (w A B / W B) * (ε_in / c') := by
        refine Finset.sum_le_sum fun A hAt ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hw_nonneg A B) hW_B_pos.le)]
        exact mul_le_mul_of_nonneg_left (hv_norm A (ht_sub A hAt))
          (div_nonneg (hw_nonneg A B) hW_B_pos.le)
      _ = (∑ A ∈ t, w A B / W B) * (ε_in / c') := (Finset.sum_mul _ _ _).symm
      _ = ε_in / c' := by rw [hsum_w, one_mul]
  · have hW_B_pos : 0 < W B := hW_pos B hB
    have hsum_w : ∑ A ∈ t, w A B / W B = 1 := by rw [← Finset.sum_div, div_self hW_B_pos.ne']
    have hdiff : B (s' B) - y = ∑ A ∈ t, (w A B / W B) • (B (s B + v A) - y) := by
      simp only [s', corr, map_add, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hsum_w, one_smul]
      have hsplit : ∑ A ∈ t, (w A B / W B) • (B (s B) + B (v A)) =
          (∑ A ∈ t, (w A B / W B) • B (s B)) + ∑ A ∈ t, (w A B / W B) • B (v A) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ smul_add _ _ _
      rw [hsplit, ← Finset.sum_smul, hsum_w, one_smul]
    rw [hdiff]
    calc
      ‖∑ A ∈ t, (w A B / W B) • (B (s B + v A) - y)‖
          ≤ ∑ A ∈ t, ‖(w A B / W B) • (B (s B + v A) - y)‖ := norm_sum_le _ _
      _ ≤ ∑ A ∈ t, (w A B / W B) * ε_out := by
        refine Finset.sum_le_sum fun A hAt ↦ ?_
        by_cases hB_ball : B ∈ ball A (r A)
        · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hw_nonneg A B) hW_B_pos.le)]
          exact mul_le_mul_of_nonneg_left (hr_spec A (ht_sub A hAt) B hB hB_ball).le
            (div_nonneg (hw_nonneg A B) hW_B_pos.le)
        · simp [hw_eq_zero A B hB_ball]
      _ = (∑ A ∈ t, w A B / W B) * ε_out := (Finset.sum_mul _ _ _).symm
      _ = ε_out := by rw [hsum_w, one_mul]

/-- Global continuous right-inverse selection on a compact subset $K \subseteq E \to_L F$:
if $0 < c < c' < \gamma(A)$ for all $A \in K$ with `CompleteSpace E`, then for any $y \in F$ there
exists a continuous map $x : (E \to_L F) \to E$ on $K$ satisfying $A (x A) = y$ and
$\|x A\| \le \|y\| / c$ on $K$. -/
private lemma exists_continuousOn_rightInverse_of_isCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (E →L[ℝ] F)} (hK_compact : IsCompact K)
    {c c' : ℝ} (hc_pos : 0 < c) (hcc' : c < c') (hc'_lt : ∀ A ∈ K, c' < surjectivityMeasure A)
    (y : F) :
    ∃ x : (E →L[ℝ] F) → E, ContinuousOn x K ∧
      ∀ A ∈ K, A (x A) = y ∧ ‖x A‖ ≤ ‖y‖ / c := by
  classical
  by_cases hy : y = 0
  · exact ⟨fun _ ↦ 0, continuousOn_const, fun A _ ↦ ⟨by simp [hy], by simp [hy]⟩⟩
  · have hc'_pos : 0 < c' := hc_pos.trans hcc'
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let ε₀ : ℝ := (‖y‖ / c - ‖y‖ / c') * c' / 4
    have hε₀_pos : 0 < ε₀ := by
      have hsub : 0 < ‖y‖ / c - ‖y‖ / c' := sub_pos.mpr (div_lt_div_of_pos_left hy_pos hc_pos hcc')
      positivity
    let S : ℕ → Type _ := fun k ↦
      {s : (E →L[ℝ] F) → E // ContinuousOn s K ∧ ∀ A ∈ K, ‖A (s A) - y‖ ≤ ε₀ * (1 / 2 : ℝ) ^ k}
    have hs0_ex := exists_continuousOn_approx_add hK_compact hc'_pos hc'_lt y
      (s := fun _ ↦ 0) continuousOn_const (norm_nonneg y) hε₀_pos
      (fun A _ ↦ by simp [norm_neg])
    let hs0 : S 0 := ⟨hs0_ex.choose, hs0_ex.choose_spec.1,
      fun A hA ↦ by simpa using hs0_ex.choose_spec.2.2 A hA⟩
    have hs0_norm : ∀ A ∈ K, ‖hs0.1 A‖ ≤ ‖y‖ / c' := fun A hA ↦ by
      simpa [hs0] using hs0_ex.choose_spec.2.1 A hA
    let nextStep : ∀ (k : ℕ) (sk : S k), {sk' : S (k + 1) //
        ∀ A ∈ K, ‖sk'.1 A - sk.1 A‖ ≤ (ε₀ / c') * (1 / 2 : ℝ) ^ k} := fun k sk ↦
      let hnext := exists_continuousOn_approx_add hK_compact hc'_pos hc'_lt y
        sk.2.1 (by positivity) (by positivity) sk.2.2
      ⟨⟨hnext.choose, hnext.choose_spec.1, hnext.choose_spec.2.2⟩,
        fun A hA ↦ (hnext.choose_spec.2.1 A hA).trans_eq (by ring)⟩
    let build : (k : ℕ) → S k := Nat.rec hs0 (fun k sk ↦ (nextStep k sk).1)
    have hdiff_k : ∀ (k : ℕ) (A : E →L[ℝ] F), A ∈ K →
        dist ((build k).1 A) ((build (k + 1)).1 A) ≤ ((2 * ε₀ / c') / 2) / 2 ^ k :=
      fun k A hA ↦ by
        rw [dist_comm, dist_eq_norm]
        refine ((nextStep k (build k)).2 A hA).trans_eq ?_
        rw [one_div, inv_pow, ← div_eq_mul_inv]
        ring
    have hx_lim : ∀ A ∈ K, ∃ xA : E, Tendsto (fun k ↦ (build k).1 A) atTop (𝓝 xA) :=
      fun A hA ↦ cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric_two (hdiff_k · A hA))
    let x : (E →L[ℝ] F) → E := fun A ↦ if hA : A ∈ K then (hx_lim A hA).choose else 0
    have hx_tendsto : ∀ A ∈ K, Tendsto (fun k ↦ (build k).1 A) atTop (𝓝 (x A)) :=
      fun A hA ↦ by simpa only [x, hA, ↓reduceDIte] using (hx_lim A hA).choose_spec
    have hx_unif : TendstoUniformlyOn (fun k A ↦ (build k).1 A) x atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      have hrate : Tendsto (fun N : ℕ ↦ (2 * ε₀ / c') * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * ε₀ / c')
      obtain ⟨N, hN⟩ := (hrate.eventually (gt_mem_nhds hδ)).exists
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk A hA ↦ ?_⟩
      have hdist := dist_le_of_le_geometric_two_of_tendsto (hdiff_k · A hA) (hx_tendsto A hA) k
      have hk_pow : (2 * ε₀ / c') / 2 ^ k ≤ (2 * ε₀ / c') * (1 / 2 : ℝ) ^ N := by
        rw [div_eq_mul_inv, show (2 ^ k : ℝ)⁻¹ = (1 / 2 : ℝ) ^ k by rw [one_div, inv_pow]]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)
      exact (dist_comm (x A) ((build k).1 A) ▸ hdist).trans_lt (hk_pow.trans_lt hN)
    refine ⟨x, hx_unif.continuousOn (Filter.Eventually.of_forall fun k ↦ (build k).2.1).frequently,
      fun A hA ↦ ⟨?_, ?_⟩⟩
    · have hA_lim : Tendsto (fun k ↦ ‖A ((build k).1 A) - y‖) atTop (𝓝 ‖A (x A) - y‖) :=
        ((A.continuous.tendsto (x A)).comp (hx_tendsto A hA)).sub tendsto_const_nhds |>.norm
      have herr_lim : Tendsto (fun k : ℕ ↦ ε₀ * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ε₀
      have hle0 : ‖A (x A) - y‖ ≤ 0 := le_of_tendsto_of_tendsto hA_lim herr_lim
        (Filter.Eventually.of_forall fun k ↦ (build k).2.2 A hA)
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
    · have h0_dist : dist (hs0.1 A) (x A) ≤ 2 * ε₀ / c' :=
        dist_le_of_le_geometric_two_of_tendsto₀ (hdiff_k · A hA) (hx_tendsto A hA)
      calc
        ‖x A‖ ≤ ‖hs0.1 A‖ + ‖x A - hs0.1 A‖ := by
          calc ‖x A‖ = ‖hs0.1 A + (x A - hs0.1 A)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        _ = ‖hs0.1 A‖ + dist (hs0.1 A) (x A) := by rw [dist_comm, dist_eq_norm]
        _ ≤ ‖y‖ / c' + 2 * ε₀ / c' := add_le_add (hs0_norm A hA) h0_dist
        _ = (‖y‖ / c' + ‖y‖ / c) / 2 := by dsimp [ε₀]; field_simp [hc_pos.ne', hc'_pos.ne']; ring
        _ ≤ ‖y‖ / c := by
          linarith [div_lt_div_of_pos_left hy_pos hc_pos hcc']

end ContinuousSelection

/-! ### Abstract Lemma 4 (Páles Theorem 3) and Abstract Theorem 2 (Páles Theorem 4) -/

section PrederivativeImplicit

/-- **Abstract Lemma 4 / Páles Theorem 3 with target neighborhood constraint**: given any open
neighborhood $W_0$ of
$(\lambda_0, x_0)$, there exist an open neighborhood $U$ of $(\lambda_0, x_0, f(\lambda_0, x_0))$
and a map $\varphi : \Lambda \times E \times F \to E$ such that for all $(\lambda, x, y) \in U$:
1. $(\lambda, \varphi(\lambda, x, y)) \in W_0$ and $\varphi(\lambda, x, y) \in D$,
2. $f(\lambda, \varphi(\lambda, x, y)) = y$, and
3. $\|x - \varphi(\lambda, x, y)\| \le \|f(\lambda, x) - y\| / (\tau_2 - \tau_1)$. -/
theorem exists_implicit_sol_mem_of_hasStrictPrederivAt {Λ E F : Type*}
    [TopologicalSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Λ → E → F} {U₀ : Set Λ} {D : Set E} {lam₀ : Λ} {x₀ : E}
    {Aset : Set (E →L[ℝ] F)} {τ₁ τ₂ : ℝ} {W₀ : Set (Λ × E)}
    (hU₀_open : IsOpen U₀) (hlam₀ : lam₀ ∈ U₀)
    (hD_open : IsOpen D) (hx₀ : x₀ ∈ D)
    (hf_cont : ContinuousOn (Function.uncurry f) (U₀ ×ˢ D))
    (hA_ne : Aset.Nonempty) (hA_bdd : IsBounded Aset) (hA_conv : Convex ℝ Aset)
    (hprederiv : HasStrictPrederivAt f lam₀ x₀ D Aset)
    (hβ : noncompactMeasure Aset < τ₁) (hτ : τ₁ < τ₂)
    (hγ : τ₂ < setSurjectivityMeasure Aset)
    (hW₀_open : IsOpen W₀) (hW₀_mem : (lam₀, x₀) ∈ W₀) :
    ∃ U : Set (Λ × E × F), IsOpen U ∧ (lam₀, x₀, f lam₀ x₀) ∈ U ∧
      ∃ φ : Λ × E × F → E, ∀ p ∈ U,
        (p.1, φ p) ∈ W₀ ∧ φ p ∈ D ∧ f p.1 (φ p) = p.2.2 ∧
        ‖p.2.1 - φ p‖ ≤ ‖f p.1 p.2.1 - p.2.2‖ / (τ₂ - τ₁) := by
  classical
  -- Step 1: Cover `Aset` by finitely many `r`-balls (`0 < r < τ₁`) and form compact convex `Υ`.
  obtain ⟨r, -, hr_lt, t, ht_ne, ht_sub, ht_cov⟩ :=
    exists_finset_subset_biUnion_ball_of_noncompactMeasure_lt hA_ne hA_bdd hβ
  let Υ : Set (E →L[ℝ] F) := convexHull ℝ (t : Set (E →L[ℝ] F))
  have hΥ_sub : Υ ⊆ Aset := convexHull_min ht_sub hA_conv
  have hΥ_ne : Υ.Nonempty := convexHull_nonempty_iff.mpr ht_ne.to_set
  have hΥ_compact : IsCompact Υ := t.finite_toSet.isCompact_convexHull ℝ
  have hΥ_convex : Convex ℝ Υ := convex_convexHull ℝ (t : Set (E →L[ℝ] F))
  -- Step 2: Obtain `W₁` for `ε₁ = τ₁ - r > 0` and pick `c < c'` in `(τ₂, γ(Aset))`.
  set ε₁ : ℝ := τ₁ - r
  have hε₁_pos : 0 < ε₁ := sub_pos.mpr hr_lt
  obtain ⟨W₁, hW₁_open, hW₁_mem, -, hW₁_prederiv⟩ := hprederiv ε₁ hε₁_pos
  obtain ⟨c, hτ₂_lt_c, hc_lt_γ⟩ := exists_between hγ
  obtain ⟨c', hcc', hc'_lt_γ⟩ := exists_between hc_lt_γ
  have hτ₁_pos : 0 < τ₁ := (noncompactMeasure_nonneg Aset).trans_lt hβ
  have hc_pos : 0 < c := (hτ₁_pos.trans hτ).trans hτ₂_lt_c
  have hΥ_lt_γ : ∀ υ ∈ Υ, c' < surjectivityMeasure υ := fun υ hυ ↦
    hc'_lt_γ.trans_le (le_surjectivityMeasure_of_mem (hΥ_sub hυ))
  -- Step 3: Build product neighborhood `U_Λ × closedBall x₀ δ ⊆ W₁ ∩ W₀ ∩ (U₀ ×ˢ D)` and open `U`.
  set ε₂ : ℝ := τ₂ - τ₁
  have hε₂_pos : 0 < ε₂ := sub_pos.mpr hτ
  have hW_all : W₁ ∩ W₀ ∩ (U₀ ×ˢ D) ∈ 𝓝 (lam₀, x₀) :=
    Filter.inter_mem
      (Filter.inter_mem (hW₁_open.mem_nhds hW₁_mem) (hW₀_open.mem_nhds hW₀_mem))
      ((hU₀_open.prod hD_open).mem_nhds ⟨hlam₀, hx₀⟩)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_all
  obtain ⟨S_Λ, hS_Λ_nhds, T_E, hT_E_nhds, hST_sub⟩ := hW_all
  obtain ⟨U_Λ, hU_Λ_sub, hU_Λ_open, hlam₀_U_Λ⟩ := _root_.mem_nhds_iff.mp hS_Λ_nhds
  obtain ⟨δ₀, hδ₀_pos, hball_T⟩ := Metric.mem_nhds_iff.mp hT_E_nhds
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_lt_δ₀ : δ < δ₀ := half_lt_self hδ₀_pos
  have hclosedBall_sub : ∀ lam ∈ U_Λ, ∀ z ∈ closedBall x₀ δ,
      (lam, z) ∈ W₁ ∧ (lam, z) ∈ W₀ ∧ lam ∈ U₀ ∧ z ∈ D := fun lam hlam z hz ↦ by
    have hz_ball : z ∈ ball x₀ δ₀ := (mem_closedBall.mp hz).trans_lt hδ_lt_δ₀
    have hp := hST_sub (show (lam, z) ∈ S_Λ ×ˢ T_E from ⟨hU_Λ_sub hlam, hball_T hz_ball⟩)
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  let U : Set (Λ × E × F) :=
    {p : Λ × E × F | p.1 ∈ U_Λ ∧ p.2.1 ∈ ball x₀ (δ / 3) ∧
      ‖f p.1 p.2.1 - p.2.2‖ < ε₂ * δ / 3}
  have hU_mem : (lam₀, x₀, f lam₀ x₀) ∈ U :=
    ⟨hlam₀_U_Λ, mem_ball_self (by positivity), by simp only [sub_self, norm_zero]; positivity⟩
  have hU_open : IsOpen U := by
    have hV_open : IsOpen (U_Λ ×ˢ ball x₀ (δ / 3) ×ˢ (univ : Set F)) :=
      hU_Λ_open.prod (isOpen_ball.prod isOpen_univ)
    have hmaps : MapsTo (fun p : Λ × E × F ↦ (p.1, p.2.1))
        (U_Λ ×ˢ ball x₀ (δ / 3) ×ˢ (univ : Set F)) (U₀ ×ˢ D) := fun p hp ↦ by
      have hz : p.2.1 ∈ closedBall x₀ δ := by
        have hlt : dist p.2.1 x₀ < δ / 3 := mem_ball.mp hp.2.1
        rw [mem_closedBall]; linarith
      have h := hclosedBall_sub p.1 hp.1 p.2.1 hz
      exact ⟨h.2.2.1, h.2.2.2⟩
    have hsub_cont : ContinuousOn (fun p : Λ × E × F ↦ ‖f p.1 p.2.1 - p.2.2‖)
        (U_Λ ×ˢ ball x₀ (δ / 3) ×ˢ (univ : Set F)) :=
      ((hf_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        hmaps).sub (continuous_snd.comp continuous_snd).continuousOn).norm
    have hU_eq : U = (U_Λ ×ˢ ball x₀ (δ / 3) ×ˢ (univ : Set F)) ∩
        (fun p : Λ × E × F ↦ ‖f p.1 p.2.1 - p.2.2‖) ⁻¹' Iio (ε₂ * δ / 3) := by
      ext ⟨lam, x, y⟩; simp [U, and_assoc]
    rw [hU_eq]
    exact hsub_cont.isOpen_inter_preimage hV_open isOpen_Iio
  -- Step 4: Set up the finite-dimensional span `M = span ℝ t` and compact convex `K_M ⊆ M`.
  let M : Submodule ℝ (E →L[ℝ] F) := Submodule.span ℝ (t : Set (E →L[ℝ] F))
  have : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ t.finite_toSet
  have hΥ_sub_M : Υ ⊆ (M : Set (E →L[ℝ] F)) :=
    convexHull_min (fun _ ha ↦ Submodule.subset_span ha) M.convex
  let K_M : Set M := (Subtype.val : M → E →L[ℝ] F) ⁻¹' Υ
  have hK_M_ne : K_M.Nonempty := by obtain ⟨υ, hυ⟩ := hΥ_ne; exact ⟨⟨υ, hΥ_sub_M hυ⟩, hυ⟩
  have hK_M_compact : IsCompact K_M :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hΥ_compact (by simpa using hΥ_sub_M)
  have hK_M_convex : Convex ℝ K_M := hΥ_convex.linear_preimage M.subtype
  -- Step 5: Ekeland on `closedBall x₀ δ` + continuous right-inverse + Kakutani on `K_M`.
  have hexists : ∀ p ∈ U, ∃ z : E,
      (p.1, z) ∈ W₀ ∧ z ∈ D ∧ f p.1 z = p.2.2 ∧
      ‖p.2.1 - z‖ ≤ ‖f p.1 p.2.1 - p.2.2‖ / ε₂ := by
    rintro ⟨lam, x, y⟩ ⟨hlam_U, hx_ball, hfx_lt⟩
    let B : Set E := closedBall x₀ δ
    have : CompleteSpace B := isClosed_closedBall.completeSpace_coe
    let g : B → ℝ := fun z ↦ ‖f lam z.1 - y‖
    have hg_cont : Continuous g := by
      have hmaps : MapsTo (fun z : E ↦ (lam, z)) B (U₀ ×ˢ D) := fun z hz ↦
        let h := hclosedBall_sub lam hlam_U z hz
        ⟨h.2.2.1, h.2.2.2⟩
      have hf_lam : ContinuousOn (fun z : E ↦ f lam z) B :=
        hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
      exact ((hf_lam.comp_continuous continuous_subtype_val fun z ↦ z.2).sub continuous_const).norm
    have hx_B : x ∈ B := by
      have hlt : dist x x₀ < δ / 3 := mem_ball.mp hx_ball
      rw [mem_closedBall]; linarith
    obtain ⟨zB, hz_ek1, hz_ek2⟩ :=
      hg_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
        ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ hε₂_pos ⟨x, hx_B⟩
    let z : E := zB.1
    have hz_B : z ∈ B := zB.2
    have hzek1 : ‖f lam z - y‖ + ε₂ * ‖x - z‖ ≤ ‖f lam x - y‖ := by
      have hdist : dist zB ⟨x, hx_B⟩ = ‖x - z‖ := by
        rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
      simpa [g, z, hdist] using hz_ek1
    have hzek2 : ∀ w ∈ B, ‖f lam z - y‖ ≤ ‖f lam w - y‖ + ε₂ * ‖w - z‖ := fun w hw ↦ by
      by_cases hwz : w = z
      · simp [hwz]
      · have hlt := hz_ek2 ⟨w, hw⟩ fun heq ↦ hwz (congrArg Subtype.val heq)
        have hdist : dist (⟨w, hw⟩ : B) zB = ‖w - z‖ := by rw [Subtype.dist_eq, dist_eq_norm]
        simpa [g, z, hdist] using hlt.le
    have hxz_le : ‖x - z‖ ≤ ‖f lam x - y‖ / ε₂ := by
      rw [le_div_iff₀ hε₂_pos, mul_comm]; linarith [norm_nonneg (f lam z - y)]
    have hz_dist_x₀ : ‖z - x₀‖ ≤ 2 * δ / 3 := by
      have h1 : ‖x - z‖ < δ / 3 := hxz_le.trans_lt ((div_lt_iff₀ hε₂_pos).mpr (by linarith))
      have h2 : ‖x - x₀‖ < δ / 3 := by simpa [mem_ball, dist_eq_norm] using hx_ball
      calc
        ‖z - x₀‖ = ‖(x - x₀) - (x - z)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x - z‖ := norm_sub_le _ _
        _ ≤ 2 * δ / 3 := by linarith
    have hfz_sub_lt : ‖y - f lam z‖ < ε₂ * δ / 3 := by
      rw [norm_sub_rev]
      have h1 : ‖f lam z - y‖ ≤ ‖f lam x - y‖ := by
        linarith [mul_nonneg hε₂_pos.le (norm_nonneg (x - z))]
      exact h1.trans_lt hfx_lt
    obtain ⟨xSel, hxSel_cont, hxSel_spec⟩ :=
      exists_continuousOn_rightInverse_of_isCompact hΥ_compact hc_pos hcc' hΥ_lt_γ (y - f lam z)
    have hzxSel_B : ∀ υ ∈ Υ, z + xSel υ ∈ B := fun υ hυ ↦ by
      have hxSel_lt : ‖xSel υ‖ < δ / 3 := calc
        ‖xSel υ‖ ≤ ‖y - f lam z‖ / c := (hxSel_spec υ hυ).2
        _ < (ε₂ * δ / 3) / c := div_lt_div_of_pos_right hfz_sub_lt hc_pos
        _ = (ε₂ / c) * (δ / 3) := by ring
        _ < 1 * (δ / 3) :=
          mul_lt_mul_of_pos_right ((div_lt_one hc_pos).mpr (by linarith)) (by positivity)
        _ = δ / 3 := one_mul _
      rw [mem_closedBall, dist_eq_norm]
      calc
        ‖z + xSel υ - x₀‖ = ‖(z - x₀) + xSel υ‖ := by congr 1; abel
        _ ≤ ‖z - x₀‖ + ‖xSel υ‖ := norm_add_le _ _
        _ ≤ 2 * δ / 3 + δ / 3 := add_le_add hz_dist_x₀ hxSel_lt.le
        _ = δ := by ring
    let Φ_M : M → Set M := fun υ ↦
      {ρ ∈ K_M | ‖f lam (z + xSel υ.1) - f lam z - ρ.1 (xSel υ.1)‖ ≤ τ₁ * ‖xSel υ.1‖}
    have hΦ_ne : ∀ υ ∈ K_M, (Φ_M υ).Nonempty := fun υ hυ ↦ by
      obtain ⟨A, hA_mem, Bvec, hB_le, hpred⟩ := hW₁_prederiv lam (z + xSel υ.1) z
        (hclosedBall_sub lam hlam_U (z + xSel υ.1) (hzxSel_B υ.1 hυ)).1
        (hclosedBall_sub lam hlam_U z hz_B).1
      rw [add_sub_cancel_left] at hpred
      obtain ⟨a, ha_t, hAa_lt⟩ := mem_iUnion₂.mp (ht_cov hA_mem)
      have ha_Υ : a ∈ Υ := subset_convexHull ℝ (t : Set (E →L[ℝ] F)) ha_t
      refine ⟨⟨a, hΥ_sub_M ha_Υ⟩, ha_Υ, ?_⟩
      have hAa_norm : ‖A - a‖ ≤ r := by
        simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hAa_lt).le
      have hdiff : f lam (z + xSel υ.1) - f lam z - a (xSel υ.1) =
          (A - a) (xSel υ.1) + (ε₁ * ‖xSel υ.1‖) • Bvec := by
        rw [hpred, sub_apply]; abel
      rw [hdiff]
      calc
        ‖(A - a) (xSel υ.1) + (ε₁ * ‖xSel υ.1‖) • Bvec‖
            ≤ ‖(A - a) (xSel υ.1)‖ + ‖(ε₁ * ‖xSel υ.1‖) • Bvec‖ := norm_add_le _ _
        _ ≤ ‖A - a‖ * ‖xSel υ.1‖ + (ε₁ * ‖xSel υ.1‖) * ‖Bvec‖ :=
          add_le_add ((A - a).le_opNorm _) (by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hε₁_pos.le (norm_nonneg _))])
        _ ≤ r * ‖xSel υ.1‖ + (ε₁ * ‖xSel υ.1‖) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hAa_norm (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hB_le (mul_nonneg hε₁_pos.le (norm_nonneg _)))
        _ = τ₁ * ‖xSel υ.1‖ := by simp only [ε₁]; ring
    have hΦ_convex : ∀ υ ∈ K_M, Convex ℝ (Φ_M υ) := fun υ _ ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ by
      refine ⟨hK_M_convex hρ₁.1 hρ₂.1 ha hb hab, ?_⟩
      have hcomb :
          f lam (z + xSel υ.1) - f lam z - (a • ρ₁ + b • ρ₂).1 (xSel υ.1) =
            a • (f lam (z + xSel υ.1) - f lam z - ρ₁.1 (xSel υ.1)) +
            b • (f lam (z + xSel υ.1) - f lam z - ρ₂.1 (xSel υ.1)) := by
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, add_apply, smul_apply]
        have h1 : a • (f lam (z + xSel υ.1) - f lam z) +
            b • (f lam (z + xSel υ.1) - f lam z) = f lam (z + xSel υ.1) - f lam z := by
          rw [← add_smul, hab, one_smul]
        calc
          f lam (z + xSel υ.1) - f lam z - (a • ρ₁.1 (xSel υ.1) + b • ρ₂.1 (xSel υ.1))
              = (a • (f lam (z + xSel υ.1) - f lam z) + b • (f lam (z + xSel υ.1) - f lam z)) -
                (a • ρ₁.1 (xSel υ.1) + b • ρ₂.1 (xSel υ.1)) := by rw [h1]
          _ = a • (f lam (z + xSel υ.1) - f lam z - ρ₁.1 (xSel υ.1)) +
              b • (f lam (z + xSel υ.1) - f lam z - ρ₂.1 (xSel υ.1)) := by
            simp only [smul_sub]; abel
      rw [hcomb]
      calc
        ‖a • (f lam (z + xSel υ.1) - f lam z - ρ₁.1 (xSel υ.1)) +
            b • (f lam (z + xSel υ.1) - f lam z - ρ₂.1 (xSel υ.1))‖
            ≤ ‖a • (f lam (z + xSel υ.1) - f lam z - ρ₁.1 (xSel υ.1))‖ +
              ‖b • (f lam (z + xSel υ.1) - f lam z - ρ₂.1 (xSel υ.1))‖ := norm_add_le _ _
        _ = a * ‖f lam (z + xSel υ.1) - f lam z - ρ₁.1 (xSel υ.1)‖ +
            b * ‖f lam (z + xSel υ.1) - f lam z - ρ₂.1 (xSel υ.1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (τ₁ * ‖xSel υ.1‖) + b * (τ₁ * ‖xSel υ.1‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hρ₁.2 ha) (mul_le_mul_of_nonneg_left hρ₂.2 hb)
        _ = τ₁ * ‖xSel υ.1‖ := by rw [← add_mul, hab, one_mul]
    have hΦ_closed : HasClosedGraphOn K_M Φ_M := by
      rw [hasClosedGraphOn_def, correspondenceSubspaceGraph_def]
      have hxSel_sub : Continuous (fun p : K_M × K_M ↦ xSel p.1.1.1) :=
        hxSel_cont.comp_continuous (continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_fst)) fun p ↦ p.1.2
      have hf_sub : Continuous (fun p : K_M × K_M ↦ f lam (z + xSel p.1.1.1)) :=
        hf_cont.comp_continuous (continuous_const.prodMk (continuous_const.add hxSel_sub)) fun p ↦
          let h := hclosedBall_sub lam hlam_U (z + xSel p.1.1.1) (hzxSel_B p.1.1.1 p.1.2)
          ⟨h.2.2.1, h.2.2.2⟩
      have heval_sub : Continuous (fun p : K_M × K_M ↦ p.2.1.1 (xSel p.1.1.1)) :=
        isBoundedBilinearMap_apply.continuous.comp
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            hxSel_sub)
      have hset_eq : {p : K_M × K_M | (p.2 : M) ∈ Φ_M (p.1 : M)} =
          {p : K_M × K_M |
            ‖f lam (z + xSel p.1.1.1) - f lam z - p.2.1.1 (xSel p.1.1.1)‖ ≤
              τ₁ * ‖xSel p.1.1.1‖} := by
        ext p; simp [Φ_M]
      rw [hset_eq]
      exact isClosed_le (((hf_sub.sub continuous_const).sub heval_sub).norm)
        (continuous_const.mul hxSel_sub.norm)
    obtain ⟨υStar, hυStar_K, hυStar_fix⟩ :=
      exists_isKakutaniFixedPtOn_of_isCompact_of_convex hK_M_ne hK_M_compact hK_M_convex
        hΦ_closed hΦ_ne hΦ_convex (fun _ _ _ hρ ↦ hρ.1)
    have hsel_eq : υStar.1 (xSel υStar.1) = y - f lam z := (hxSel_spec υStar.1 hυStar_K).1
    have hsel_norm : ‖xSel υStar.1‖ ≤ ‖y - f lam z‖ / c := (hxSel_spec υStar.1 hυStar_K).2
    have hek_apply := hzek2 (z + xSel υStar.1) (hzxSel_B υStar.1 hυStar_K)
    rw [add_sub_cancel_left,
      show f lam (z + xSel υStar.1) - y =
        f lam (z + xSel υStar.1) - f lam z - υStar.1 (xSel υStar.1) by rw [hsel_eq]; abel]
      at hek_apply
    have hfz_le : ‖f lam z - y‖ ≤ (τ₂ / c) * ‖f lam z - y‖ := calc
      ‖f lam z - y‖ ≤ ‖f lam (z + xSel υStar.1) - f lam z - υStar.1 (xSel υStar.1)‖ +
          ε₂ * ‖xSel υStar.1‖ := hek_apply
      _ ≤ τ₁ * ‖xSel υStar.1‖ + ε₂ * ‖xSel υStar.1‖ := add_le_add hυStar_fix.2 le_rfl
      _ = τ₂ * ‖xSel υStar.1‖ := by simp only [ε₂]; ring
      _ ≤ τ₂ * (‖y - f lam z‖ / c) :=
        mul_le_mul_of_nonneg_left hsel_norm (hτ₁_pos.trans hτ).le
      _ = (τ₂ / c) * ‖f lam z - y‖ := by rw [norm_sub_rev]; ring
    have hfz_zero : ‖f lam z - y‖ = 0 := by
      by_contra hne0
      have hpos : 0 < ‖f lam z - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
      have hlt_strict : (τ₂ / c) * ‖f lam z - y‖ < 1 * ‖f lam z - y‖ :=
        mul_lt_mul_of_pos_right ((div_lt_one hc_pos).mpr hτ₂_lt_c) hpos
      linarith
    have hmem_all := hclosedBall_sub lam hlam_U z hz_B
    exact ⟨z, hmem_all.2.1, hmem_all.2.2.2, sub_eq_zero.mp (norm_eq_zero.mp hfz_zero), hxz_le⟩
  refine ⟨U, hU_open, hU_mem, fun p ↦ if hp : p ∈ U then (hexists p hp).choose else x₀, ?_⟩
  intro p hp
  simp only [hp, ↓reduceDIte]
  exact (hexists p hp).choose_spec

/-- **Abstract Lemma 4 / Páles Theorem 3**: there exist an open neighborhood $U$ of $(\lambda_0,
x_0, f(\lambda_0, x_0))$
and $\varphi : \Lambda \times E \times F \to E$ such that for all $(\lambda, x, y) \in U$,
$\varphi(\lambda, x, y) \in D$, $f(\lambda, \varphi(\lambda, x, y)) = y$, and
$\|x - \varphi(\lambda, x, y)\| \le \|f(\lambda, x) - y\| / (\tau_2 - \tau_1)$. -/
theorem exists_implicit_sol_of_hasStrictPrederivAt {Λ E F : Type*}
    [TopologicalSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Λ → E → F} {U₀ : Set Λ} {D : Set E} {lam₀ : Λ} {x₀ : E}
    {Aset : Set (E →L[ℝ] F)} {τ₁ τ₂ : ℝ}
    (hU₀_open : IsOpen U₀) (hlam₀ : lam₀ ∈ U₀)
    (hD_open : IsOpen D) (hx₀ : x₀ ∈ D)
    (hf_cont : ContinuousOn (Function.uncurry f) (U₀ ×ˢ D))
    (hA_ne : Aset.Nonempty) (hA_bdd : IsBounded Aset) (hA_conv : Convex ℝ Aset)
    (hprederiv : HasStrictPrederivAt f lam₀ x₀ D Aset)
    (hβ : noncompactMeasure Aset < τ₁) (hτ : τ₁ < τ₂)
    (hγ : τ₂ < setSurjectivityMeasure Aset) :
    ∃ U : Set (Λ × E × F), IsOpen U ∧ (lam₀, x₀, f lam₀ x₀) ∈ U ∧
      ∃ φ : Λ × E × F → E, ∀ p ∈ U,
        φ p ∈ D ∧ f p.1 (φ p) = p.2.2 ∧
        ‖p.2.1 - φ p‖ ≤ ‖f p.1 p.2.1 - p.2.2‖ / (τ₂ - τ₁) := by
  obtain ⟨U, hU_open, hU_mem, φ, hφ⟩ :=
    exists_implicit_sol_mem_of_hasStrictPrederivAt hU₀_open hlam₀ hD_open hx₀ hf_cont
      hA_ne hA_bdd hA_conv hprederiv hβ hτ hγ isOpen_univ (mem_univ _)
  exact ⟨U, hU_open, hU_mem, φ, fun p hp ↦ ⟨(hφ p hp).2.1, (hφ p hp).2.2.1, (hφ p hp).2.2.2⟩⟩

/-- **Abstract Theorem 2 / Páles Theorem 4**:
under the hypotheses of Abstract Lemma 4 together with injectivity of every operator in
$\mathfrak{A}$, there exist open neighborhoods $V$ of $(\lambda_0, f(\lambda_0, x_0))$ and $W_0$
of $(\lambda_0, x_0)$ and a uniquely determined implicit function $\psi : \Lambda \times F \to E$
solving $f(\lambda, \psi(\lambda, y)) = y$ inside $W_0$, continuous in $\lambda$ at $\lambda_0$
for $y = f(\lambda_0, x_0)$, and admitting the inverse prederivative $\mathfrak{A}^{-1}$. -/
theorem exists_unique_implicit_prederiv_of_hasStrictPrederivAt {Λ E F : Type*}
    [TopologicalSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Λ → E → F} {U₀ : Set Λ} {D : Set E} {lam₀ : Λ} {x₀ : E}
    {Aset : Set (E →L[ℝ] F)}
    (hU₀_open : IsOpen U₀) (hlam₀ : lam₀ ∈ U₀)
    (hD_open : IsOpen D) (hx₀ : x₀ ∈ D)
    (hf_cont : ContinuousOn (Function.uncurry f) (U₀ ×ˢ D))
    (hA_ne : Aset.Nonempty) (hA_bdd : IsBounded Aset) (hA_conv : Convex ℝ Aset)
    (hprederiv : HasStrictPrederivAt f lam₀ x₀ D Aset)
    (hβγ : noncompactMeasure Aset < setSurjectivityMeasure Aset)
    (hA_inj : ∀ A ∈ Aset, Function.Injective A) :
    ∃ V : Set (Λ × F), IsOpen V ∧ (lam₀, f lam₀ x₀) ∈ V ∧
      ∃ W₀ : Set (Λ × E), IsOpen W₀ ∧ (lam₀, x₀) ∈ W₀ ∧
      ∃ ψ : Λ × F → E,
        (∀ p ∈ V, (p.1, ψ p) ∈ W₀ ∧ ψ p ∈ D ∧ f p.1 (ψ p) = p.2) ∧
        (∀ p ∈ V, ∀ x : E, (p.1, x) ∈ W₀ → f p.1 x = p.2 → x = ψ p) ∧
        ContinuousAt (fun lam ↦ ψ (lam, f lam₀ x₀)) lam₀ ∧
        ∀ ε > 0, ∃ Vε : Set (Λ × F), IsOpen Vε ∧ (lam₀, f lam₀ x₀) ∈ Vε ∧ Vε ⊆ V ∧
          ∀ lam y' y'', (lam, y') ∈ Vε → (lam, y'') ∈ Vε →
            ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) ∈ Aset ∧ ∃ B : E, ‖B‖ ≤ 1 ∧
              ψ (lam, y') - ψ (lam, y'') = e.symm (y' - y'') + (ε * ‖y' - y''‖) • B := by
  classical
  obtain ⟨τ₁, hβ, hτ₁_lt⟩ := exists_between hβγ
  obtain ⟨τ₂, hτ, hγ⟩ := exists_between hτ₁_lt
  have hτ₁_pos : 0 < τ₁ := (noncompactMeasure_nonneg Aset).trans_lt hβ
  have hτ₂_pos : 0 < τ₂ := hτ₁_pos.trans hτ
  have hε₂_pos : 0 < τ₂ - τ₁ := sub_pos.mpr hτ
  -- Step 1: Pick `0 < ε₁ < setSurjectivityMeasure Aset` and obtain `W₀` where `f lam` is injective.
  obtain ⟨r, hr_pos, hr_lt⟩ := exists_between hτ₁_pos
  set ε₁ : ℝ := τ₁ - r
  have hε₁_pos : 0 < ε₁ := sub_pos.mpr hr_lt
  have hε₁_lt_γ : ε₁ < setSurjectivityMeasure Aset := by linarith
  obtain ⟨W₀, hW₀_open, hW₀_mem, -, hW₀_prederiv⟩ := hprederiv ε₁ hε₁_pos
  have hf_inj_W₀ : ∀ lam x' x'', (lam, x') ∈ W₀ → (lam, x'') ∈ W₀ →
      f lam x' = f lam x'' → x' = x'' := fun lam x' x'' hx' hx'' hfeq ↦ by
    obtain ⟨A, hA_mem, B, hB_le, hpred⟩ := hW₀_prederiv lam x' x'' hx' hx''
    rw [hfeq, sub_self] at hpred
    have hAx_eq : A (x' - x'') = -((ε₁ * ‖x' - x''‖) • B) := eq_neg_of_add_eq_zero_left hpred.symm
    have hγA : ε₁ < surjectivityMeasure A :=
      hε₁_lt_γ.trans_le (le_surjectivityMeasure_of_mem hA_mem)
    have hineq : surjectivityMeasure A * ‖x' - x''‖ ≤ ε₁ * ‖x' - x''‖ := calc
      surjectivityMeasure A * ‖x' - x''‖ ≤ ‖A (x' - x'')‖ :=
        surjectivityMeasure_mul_norm_le_norm (hA_inj A hA_mem) (x' - x'')
      _ = (ε₁ * ‖x' - x''‖) * ‖B‖ := by
        rw [hAx_eq, norm_neg, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hε₁_pos.le (norm_nonneg _))]
      _ ≤ (ε₁ * ‖x' - x''‖) * 1 :=
        mul_le_mul_of_nonneg_left hB_le (mul_nonneg hε₁_pos.le (norm_nonneg _))
      _ = ε₁ * ‖x' - x''‖ := mul_one _
    by_contra hne
    have hstrict := mul_lt_mul_of_pos_right hγA (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    linarith
  -- Step 2: Apply Abstract Lemma 4 targeting `W₀` and project `U` onto `V ⊆ Λ × F`.
  obtain ⟨U, hU_open, hU_mem, φ, hφ⟩ :=
    exists_implicit_sol_mem_of_hasStrictPrederivAt hU₀_open hlam₀ hD_open hx₀ hf_cont
      hA_ne hA_bdd hA_conv hprederiv hβ hτ hγ hW₀_open hW₀_mem
  let proj : Λ × E × F → Λ × F := fun p ↦ (p.1, p.2.2)
  let V : Set (Λ × F) := proj '' U
  have hV_open : IsOpen V := (IsOpenMap.id.prodMap isOpenMap_snd) U hU_open
  have hV_mem : (lam₀, f lam₀ x₀) ∈ V := ⟨(lam₀, x₀, f lam₀ x₀), hU_mem, rfl⟩
  let ψ : Λ × F → E := fun q ↦
    if hq : q ∈ V then φ (q.1, ((mem_image _ _ _).mp hq).choose.2.1, q.2) else x₀
  have hψ_eq_φ : ∀ lam x y, (lam, x, y) ∈ U → ψ (lam, y) = φ (lam, x, y) := fun lam x y hmem ↦ by
    have hq : (lam, y) ∈ V := ⟨(lam, x, y), hmem, rfl⟩
    simp only [ψ, hq, ↓reduceDIte]
    set p₀ := ((mem_image _ _ _).mp hq).choose
    have hp₀_U : p₀ ∈ U := ((mem_image _ _ _).mp hq).choose_spec.1
    have hp₀_proj : (p₀.1, p₀.2.2) = (lam, y) := ((mem_image _ _ _).mp hq).choose_spec.2
    have hp₀_eq : (lam, p₀.2.1, y) = p₀ := by
      rcases p₀ with ⟨l', x', y'⟩
      simp only [Prod.mk.injEq] at hp₀_proj
      simp [hp₀_proj.1, hp₀_proj.2]
    have h1 := hφ (lam, p₀.2.1, y) (hp₀_eq.symm ▸ hp₀_U)
    have h2 := hφ (lam, x, y) hmem
    exact hf_inj_W₀ lam _ _ h1.1 h2.1 (by rw [h1.2.2.1, h2.2.2.1])
  have hψ_sol : ∀ q ∈ V, (q.1, ψ q) ∈ W₀ ∧ ψ q ∈ D ∧ f q.1 (ψ q) = q.2 := by
    rintro ⟨lam, y⟩ ⟨⟨l', x', y'⟩, hmem, hproj_eq⟩
    simp only [proj, Prod.mk.injEq] at hproj_eq
    rcases hproj_eq with ⟨rfl, rfl⟩
    rw [hψ_eq_φ l' x' y' hmem]
    have h := hφ (l', x', y') hmem
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hψ_uniq : ∀ q ∈ V, ∀ x : E, (q.1, x) ∈ W₀ → f q.1 x = q.2 → x = ψ q :=
    fun q hq x hx_W₀ hfx ↦
      let hsol := hψ_sol q hq
      hf_inj_W₀ q.1 x (ψ q) hx_W₀ hsol.1 (by rw [hfx, hsol.2.2])
  have hψ_at0 : ψ (lam₀, f lam₀ x₀) = x₀ := (hψ_uniq _ hV_mem x₀ hW₀_mem rfl).symm
  -- Step 3: Joint continuity of `ψ` at `(lam₀, f lam₀ x₀)` (giving Eq. (71) too).
  have hψ_cont_joint : ContinuousAt ψ (lam₀, f lam₀ x₀) := by
    have hq_ev : {q : Λ × F | (q.1, x₀, q.2) ∈ U} ∈ 𝓝 (lam₀, f lam₀ x₀) :=
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousAt
        |>.preimage_mem_nhds (hU_open.mem_nhds hU_mem)
    have hf_cont_q : ContinuousAt (fun q : Λ × F ↦ f q.1 x₀ - q.2) (lam₀, f lam₀ x₀) := by
      let π : Λ × F → Λ × E := fun q ↦ (q.1, x₀)
      have h1 : ContinuousAt (Function.uncurry f) (π (lam₀, f lam₀ x₀)) :=
        hf_cont.continuousAt ((hU₀_open.prod hD_open).mem_nhds ⟨hlam₀, hx₀⟩)
      have h2 : ContinuousAt π (lam₀, f lam₀ x₀) :=
        (continuous_fst.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (g := Function.uncurry f) (f := π) h1 h2).sub
        continuous_snd.continuousAt
    rw [ContinuousAt, hψ_at0, Metric.tendsto_nhds]
    intro η hη
    have hf_ev : ∀ᶠ q in 𝓝 (lam₀, f lam₀ x₀), ‖f q.1 x₀ - q.2‖ < η * (τ₂ - τ₁) := by
      simpa [sub_self, dist_zero_right] using
        Metric.tendsto_nhds.mp hf_cont_q (η * (τ₂ - τ₁)) (mul_pos hη hε₂_pos)
    filter_upwards [hq_ev, hf_ev] with q hmem_U hnorm_f
    rw [dist_comm, dist_eq_norm, hψ_eq_φ q.1 x₀ q.2 hmem_U]
    calc
      ‖x₀ - φ (q.1, x₀, q.2)‖ ≤ ‖f q.1 x₀ - q.2‖ / (τ₂ - τ₁) :=
        (hφ (q.1, x₀, q.2) hmem_U).2.2.2
      _ < (η * (τ₂ - τ₁)) / (τ₂ - τ₁) := div_lt_div_of_pos_right hnorm_f hε₂_pos
      _ = η := mul_div_cancel_right₀ η hε₂_pos.ne'
  have hψ_cont_lam : ContinuousAt (fun lam ↦ ψ (lam, f lam₀ x₀)) lam₀ :=
    hψ_cont_joint.comp (f := fun lam ↦ (lam, f lam₀ x₀))
      (continuous_id.prodMk continuous_const).continuousAt
  -- Extract an open box `U_Λ₁ ×ˢ U_E₁ ×ˢ U_F₁ ⊆ U` around `(lam₀, x₀, f lam₀ x₀)`.
  have hU_nhds : U ∈ 𝓝 (lam₀, x₀, f lam₀ x₀) := hU_open.mem_nhds hU_mem
  rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at hU_nhds
  obtain ⟨S₁, hS₁_nhds, T₁, hT₁_nhds, hST₁_sub⟩ := hU_nhds
  obtain ⟨U_Λ₁, hU_Λ₁_sub, hU_Λ₁_open, hlam₀_U_Λ₁⟩ := _root_.mem_nhds_iff.mp hS₁_nhds
  rw [Filter.mem_prod_iff] at hT₁_nhds
  obtain ⟨S₂, hS₂_nhds, T₂, hT₂_nhds, hST₂_sub⟩ := hT₁_nhds
  obtain ⟨U_E₁, hU_E₁_sub, hU_E₁_open, hx₀_U_E₁⟩ := _root_.mem_nhds_iff.mp hS₂_nhds
  obtain ⟨U_F₁, hU_F₁_sub, hU_F₁_open, hy₀_U_F₁⟩ := _root_.mem_nhds_iff.mp hT₂_nhds
  have hbox_sub_U : U_Λ₁ ×ˢ U_E₁ ×ˢ U_F₁ ⊆ U := fun p hp ↦
    hST₁_sub ⟨hU_Λ₁_sub hp.1, hST₂_sub ⟨hU_E₁_sub hp.2.1, hU_F₁_sub hp.2.2⟩⟩
  -- Step 4: Inverse prederivative property.
  refine ⟨V, hV_open, hV_mem, W₀, hW₀_open, hW₀_mem, ψ, hψ_sol, hψ_uniq, hψ_cont_lam, ?_⟩
  intro ε hε
  set ε' : ℝ := ε * τ₂ * (τ₂ - τ₁)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨Wε, hWε_open, hWε_mem, -, hWε_prederiv⟩ := hprederiv ε' hε'_pos
  have hmap_cont : ContinuousAt (fun q : Λ × F ↦ (q.1, ψ q)) (lam₀, f lam₀ x₀) :=
    continuous_fst.continuousAt.prodMk hψ_cont_joint
  have hnhds_Vε :
      V ∩ (U_Λ₁ ×ˢ U_F₁) ∩ ((fun q : Λ × F ↦ (q.1, ψ q)) ⁻¹' (Wε ∩ (univ ×ˢ U_E₁))) ∈
        𝓝 (lam₀, f lam₀ x₀) :=
    Filter.inter_mem
      (Filter.inter_mem (hV_open.mem_nhds hV_mem)
        ((hU_Λ₁_open.prod hU_F₁_open).mem_nhds ⟨hlam₀_U_Λ₁, hy₀_U_F₁⟩))
      (hmap_cont.preimage_mem_nhds ((hWε_open.inter (isOpen_univ.prod hU_E₁_open)).mem_nhds
        ⟨by simpa [hψ_at0] using hWε_mem, ⟨mem_univ _, by simpa [hψ_at0] using hx₀_U_E₁⟩⟩))
  obtain ⟨Vε, hVε_sub, hVε_open, hVε_mem⟩ := _root_.mem_nhds_iff.mp hnhds_Vε
  refine ⟨Vε, hVε_open, hVε_mem, fun q hq ↦ (hVε_sub hq).1.1, ?_⟩
  intro lam y' y'' hy' hy''
  have hy'_all := hVε_sub hy'
  have hy''_all := hVε_sub hy''
  -- Lipschitz estimate Eq. (78) via Eq. (47) at `(lam, ψ(lam, y'), y'') ∈ U`.
  have hbox_mem : (lam, ψ (lam, y'), y'') ∈ U :=
    hbox_sub_U ⟨hy'_all.1.2.1, hy'_all.2.2.2, hy''_all.1.2.2⟩
  have hlip : ‖ψ (lam, y') - ψ (lam, y'')‖ ≤ ‖y' - y''‖ / (τ₂ - τ₁) := by
    have h := (hφ (lam, ψ (lam, y'), y'') hbox_mem).2.2.2
    rw [← hψ_eq_φ lam (ψ (lam, y')) y'' hbox_mem, (hψ_sol (lam, y') hy'_all.1.1).2.2] at h
    exact h
  obtain ⟨A, hA_mem, B_F, hBF_le, hpred⟩ :=
    hWε_prederiv lam (ψ (lam, y')) (ψ (lam, y'')) hy'_all.2.1 hy''_all.2.1
  rw [(hψ_sol (lam, y') hy'_all.1.1).2.2, (hψ_sol (lam, y'') hy''_all.1.1).2.2] at hpred
  have hA_γ_gt : τ₂ < surjectivityMeasure A := hγ.trans_le (le_surjectivityMeasure_of_mem hA_mem)
  let eLin : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective (A : E →ₗ[ℝ] F)
    ⟨hA_inj A hA_mem, surjective_of_surjectivityMeasure_pos (hτ₂_pos.trans hA_γ_gt)⟩
  have heLin_inv_bound : ∀ y : F, ‖eLin.symm y‖ ≤ τ₂⁻¹ * ‖y‖ := fun y ↦ by
    have hmul : τ₂ * ‖eLin.symm y‖ ≤ ‖y‖ := calc
      τ₂ * ‖eLin.symm y‖ ≤ surjectivityMeasure A * ‖eLin.symm y‖ :=
        mul_le_mul_of_nonneg_right hA_γ_gt.le (norm_nonneg _)
      _ ≤ ‖A (eLin.symm y)‖ := surjectivityMeasure_mul_norm_le_norm (hA_inj A hA_mem) (eLin.symm y)
      _ = ‖y‖ := by rw [show A (eLin.symm y) = eLin (eLin.symm y) from rfl, eLin.apply_symm_apply]
    rwa [inv_mul_eq_div, le_div_iff₀ hτ₂_pos, mul_comm]
  let e : E ≃L[ℝ] F :=
    { toLinearEquiv := eLin
      continuous_toFun := A.continuous
      continuous_invFun := (eLin.symm.toLinearMap.mkContinuous τ₂⁻¹ heLin_inv_bound).continuous }
  have he_eq : (e : E →L[ℝ] F) = A := by ext v; rfl
  refine ⟨e, he_eq ▸ hA_mem, ?_⟩
  by_cases hy_eq : y' = y''
  · subst hy_eq; exact ⟨0, by simp, by simp⟩
  · have hcoef_pos : 0 < ε * ‖y' - y''‖ := mul_pos hε (norm_pos_iff.mpr (sub_ne_zero.mpr hy_eq))
    let rem : E := -(e.symm ((ε' * ‖ψ (lam, y') - ψ (lam, y'')‖) • B_F))
    have hrem_eq : ψ (lam, y') - ψ (lam, y'') = e.symm (y' - y'') + rem := by
      have h1 := congrArg e.symm hpred
      simp only [map_add, show ∀ v : E, e.symm (A v) = v from fun v ↦ e.symm_apply_apply v] at h1
      simp only [rem]; rw [h1]; abel
    have hrem_norm : ‖rem‖ ≤ ε * ‖y' - y''‖ := by
      simp only [rem, norm_neg]
      calc
        ‖e.symm ((ε' * ‖ψ (lam, y') - ψ (lam, y'')‖) • B_F)‖
            ≤ ‖(ε' * ‖ψ (lam, y') - ψ (lam, y'')‖) • B_F‖ / τ₂ :=
          norm_symm_le_div_of_le_surjectivityMeasure (e := e) hτ₂_pos (he_eq ▸ hA_γ_gt.le) _
        _ = (ε' * ‖ψ (lam, y') - ψ (lam, y'')‖ * ‖B_F‖) / τ₂ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hε'_pos.le (norm_nonneg _))]
        _ ≤ (ε' * ‖ψ (lam, y') - ψ (lam, y'')‖ * 1) / τ₂ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBF_le (mul_nonneg hε'_pos.le (norm_nonneg _))) hτ₂_pos.le
        _ = ε * (τ₂ - τ₁) * ‖ψ (lam, y') - ψ (lam, y'')‖ := by
          simp only [ε', mul_one]; field_simp [hτ₂_pos.ne']
        _ ≤ ε * (τ₂ - τ₁) * (‖y' - y''‖ / (τ₂ - τ₁)) :=
          mul_le_mul_of_nonneg_left hlip (mul_nonneg hε.le hε₂_pos.le)
        _ = ε * ‖y' - y''‖ := by field_simp [hε₂_pos.ne']
    refine ⟨(ε * ‖y' - y''‖)⁻¹ • rem, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcoef_pos.le),
        inv_mul_le_iff₀ hcoef_pos, mul_one]
      exact hrem_norm
    · rw [smul_smul, mul_inv_cancel₀ hcoef_pos.ne', one_smul]; exact hrem_eq

end PrederivativeImplicit

end Papers.arxiv_2308_06478
