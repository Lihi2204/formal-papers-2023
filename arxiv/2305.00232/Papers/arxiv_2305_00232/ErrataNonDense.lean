module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_00232.DiscrepancyPrinciple
public import Papers.arxiv_2305_00232.Example

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Counterexamples When `u† ∉ closure (range G)` (Two-Ball Domain on `L^∞(0, 1)`)

This module records the two-ball `L^∞(0, 1)` counterexamples to literal statements in
`HKP_arxiv.tex` (`arXiv:2305.00232v1`) that omit the standing
density condition $u^\dagger \in \overline{\mathcal{R}(G)}$:

* **Assumption `\ref{th:main_assump}` (lines 254--306)** does not require
  $u^\dagger \in \overline{\mathcal{R}(G)}$, and the preambles of **Lemma `\ref{th:upardel_lemma}`**
  (Section 7.5, lines 1510--1542), **Proposition `\ref{th:misfit-behavior}`** (lines 465--477),
  **Remark 9(b) (`\ref{th:discrepancy-def}`, lines 512--518)**, and the **Section 6 sequential
  discrepancy rule** (lines 773--780) state their conclusions under Assumption
  `\ref{th:main_assump}` alone (even though the proof of Lemma `\ref{th:upardel_lemma}` at
  line 1542 begins with $u^\dagger \in \overline{\mathcal{R}(G)}$).
* On the Section 5 space $X = Y = L^\infty(0, 1)$ with $Z = L^1(0, 1)$ and $G$ the Volterra
  integration operator, $\overline{\mathcal{R}(G)} = C_0[0, 1] \subsetneq L^\infty(0, 1)$. With
  $F(u) = \exp(Gu)$, $u^\dagger = 1 \notin C_0[0, 1]$, and
  $\mathcal{D}(F) = \overline{B}(0, 1/4) \cup \overline{B}(1, 1/4)$, all hypotheses of
  `MainAssumptions` hold (`erratumLinfTwoBallAssumptions`), while $\|F(u) - f^\dagger\| \ge 1/2$
  for every $u \in \mathcal{D}(F) \cap \mathcal{R}(G)$ (`erratumLinfTwoBall_misfit_ge`), refuting
  literal Lemma `\ref{th:upardel_lemma}`, Proposition `\ref{th:misfit-behavior}`, Remark 9(b)
  feasibility, and Section 6 sequential discrepancy correctness.

See also `Papers.arxiv_2305_00232.Errata` (Section 7.3(d) and Theorem `\ref{th:apriori}`,
item 3).

## Main declarations

* `Papers.arxiv_2305_00232.isSeqWeakStarClosed_closedBall`
* `Papers.arxiv_2305_00232.isSeqWeakStarClosed_union`
* `Papers.arxiv_2305_00232.erratumLinfOne`,
  `Papers.arxiv_2305_00232.erratumLinfOne_def`,
  `Papers.arxiv_2305_00232.erratumLinfOne_not_mem_closure_range`
* `Papers.arxiv_2305_00232.erratumLinfTwoBallDF`,
  `Papers.arxiv_2305_00232.erratumLinfTwoBallDF_def`,
  `Papers.arxiv_2305_00232.erratumLinfTwoBallAssumptions`
* `Papers.arxiv_2305_00232.erratumLinfTwoBall_norm_le_quarter`,
  `Papers.arxiv_2305_00232.erratumLinfTwoBall_misfit_ge`
* `Papers.arxiv_2305_00232.erratumLinfTwoBall_not_upardel_lemma`,
  `Papers.arxiv_2305_00232.erratumLinfTwoBall_not_misfit_behavior`,
  `Papers.arxiv_2305_00232.erratumLinfTwoBall_not_exists_discrepancyParam`,
  `Papers.arxiv_2305_00232.erratumLinfTwoBall_not_sequentialDiscrepancy`

## Formalization notes

See `Papers/arxiv_2305_00232/README.md` (`## Formalization Notes`, Item 3).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_00232

section NonDenseRangeErratum

local notation "μ01" => volume.restrict (Icc (0 : ℝ) 1)

local instance instSeparableSpaceL101NonDense : TopologicalSpace.SeparableSpace L101 :=
  separableSpace_L1_Icc01

/-- Every closed norm ball `Metric.closedBall x₀ R` (`0 ≤ R`) is sequentially weak\* closed. -/
theorem isSeqWeakStarClosed_closedBall {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) (x₀ : X) {R : ℝ} (hR : 0 ≤ R) :
    IsSeqWeakStarClosed eZ (Metric.closedBall x₀ R) := by
  rw [isSeqWeakStarClosed_iff]
  intro u u₀ hu_mem hu_tend
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsub : WeakStarTendsto eZ (fun n ↦ u n - x₀) (u₀ - x₀) :=
    weakStarTendsto_sub hu_tend (weakStarTendsto_const eZ x₀)
  refine norm_le_of_weakStarTendsto hR hsub (Filter.Eventually.of_forall fun n ↦ ?_)
  have hn := hu_mem n
  rwa [Metric.mem_closedBall, dist_eq_norm] at hn

/-- The finite union of two sequentially weak\* closed sets is sequentially weak\* closed. -/
theorem isSeqWeakStarClosed_union {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) {S₁ S₂ : Set X}
    (h₁ : IsSeqWeakStarClosed eZ S₁) (h₂ : IsSeqWeakStarClosed eZ S₂) :
    IsSeqWeakStarClosed eZ (S₁ ∪ S₂) := by
  rw [isSeqWeakStarClosed_iff]
  intro u u₀ hu_mem hu_tend
  rcases Nat.exists_subseq_of_forall_mem_union u hu_mem with ⟨φ, hφ_mem | hφ_mem⟩
  · exact Or.inl ((isSeqWeakStarClosed_iff.mp h₁) (u ∘ φ) u₀ hφ_mem (hu_tend.comp φ.strictMono))
  · exact Or.inr ((isSeqWeakStarClosed_iff.mp h₂) (u ∘ φ) u₀ hφ_mem (hu_tend.comp φ.strictMono))

private lemma isWeakStarToWeakSeqContOn_mono {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) {F : X → Y} {S₁ S₂ : Set X}
    (hsub : S₁ ⊆ S₂) (hF : IsWeakStarToWeakSeqContOn eZ F S₂) :
    IsWeakStarToWeakSeqContOn eZ F S₁ :=
  isWeakStarToWeakSeqContOn_iff.mpr fun u u₀ hu hu₀ hu_tend ↦
    (isWeakStarToWeakSeqContOn_iff.mp hF) u u₀ (fun n ↦ hsub (hu n)) (hsub hu₀) hu_tend

/-- Constant-`1` function `u† = 1` in `L^∞(0, 1)`. -/
def erratumLinfOne : Linf01 :=
  Lp.const ∞ μ01 (1 : ℝ)

/-- Definitional unfolding of `erratumLinfOne`. -/
theorem erratumLinfOne_def : erratumLinfOne = Lp.const ∞ μ01 (1 : ℝ) := by
  rw [erratumLinfOne]

/-- `u† = 1` does not belong to `closure (range volterraLinf)` (`C_0[0, 1]`). -/
theorem erratumLinfOne_not_mem_closure_range :
    erratumLinfOne ∉ closure (volterraLinf.range : Set Linf01) :=
  const_one_not_mem_closure_range_volterraLinf

/-- Disconnected weak\*-closed domain `DF = closedBall 0 (1 / 4) ∪ closedBall 1 (1 / 4)` in
`L^∞(0, 1)` containing `ubar = 0` and containing `u† = 1` in its interior. -/
def erratumLinfTwoBallDF : Set Linf01 :=
  Metric.closedBall (0 : Linf01) (1 / 4) ∪ Metric.closedBall erratumLinfOne (1 / 4)

/-- Definitional unfolding of `erratumLinfTwoBallDF`. -/
theorem erratumLinfTwoBallDF_def :
    erratumLinfTwoBallDF =
      Metric.closedBall (0 : Linf01) (1 / 4) ∪ Metric.closedBall erratumLinfOne (1 / 4) := by
  rw [erratumLinfTwoBallDF]

/-- Every hypothesis of Assumption `\ref{th:main_assump}` holds on `L^∞(0, 1)` with
`G = volterraLinf`, `F = volterraExpF`, `DF = closedBall 0 (1 / 4) ∪ closedBall 1 (1 / 4)`,
`u† = 1 ∉ closure (range G)`, `ubar = 0`, `r = 1`, and `a = 1`. -/
def erratumLinfTwoBallAssumptions :
    MainAssumptions (X := Linf01) (Y := Linf01) (Z := L101) (Lp.dualOneEquiv ℝ μ01) :=
  let base := volterraExpMainAssumptions erratumLinfOne 0 one_pos (Submodule.zero_mem _)
  { G := base.G
    κ := base.κ
    isPositiveType_G := base.isPositiveType_G
    injective_G := base.injective_G
    unboundedInv_G := base.unboundedInv_G
    infiniteDim_X := base.infiniteDim_X
    preadjoint_G := base.preadjoint_G
    F := base.F
    DF := erratumLinfTwoBallDF
    weakStarToWeakCont_F := isWeakStarToWeakSeqContOn_mono (Lp.dualOneEquiv ℝ μ01)
      (Set.subset_univ _)
      (by
        dsimp only [base]
        have h := (volterraExpMainAssumptions erratumLinfOne 0 one_pos
          (Submodule.zero_mem _)).weakStarToWeakCont_F
        rwa [volterraExpMainAssumptions_DF] at h)
    seqWeakStarClosed_DF := isSeqWeakStarClosed_union (Lp.dualOneEquiv ℝ μ01)
      (isSeqWeakStarClosed_closedBall (Lp.dualOneEquiv ℝ μ01) 0 (by norm_num))
      (isSeqWeakStarClosed_closedBall (Lp.dualOneEquiv ℝ μ01) erratumLinfOne (by norm_num))
    r := base.r
    r_pos := base.r_pos
    u_dag := base.u_dag
    f_dag := base.f_dag
    eq_u_dag := base.eq_u_dag
    u_dag_mem_interior := (interior_mono Set.subset_union_right)
      (by
        dsimp only [base]
        rw [volterraExpMainAssumptions_u_dag]
        exact Metric.ball_subset_interior_closedBall
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
    ubar := base.ubar
    ubar_mem_DF := Or.inl (by
      dsimp only [base]
      rw [volterraExpMainAssumptions_ubar]
      exact Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))
    ubar_mem_range := base.ubar_mem_range
    a := base.a
    c_a := base.c_a
    c_b := base.c_b
    c₀ := base.c₀
    c₁ := base.c₁
    a_pos := base.a_pos
    c_a_pos := base.c_a_pos
    c_a_le_c_b := base.c_a_le_c_b
    c₀_pos := base.c₀_pos
    c₁_pos := base.c₁_pos
    norm_sub_le_upper := fun u _ hu_range hsmall ↦
      base.norm_sub_le_upper u (by
        dsimp only [base]
        rw [volterraExpMainAssumptions_DF]
        trivial) hu_range hsmall
    lower_le_norm_sub := fun u _ hu_range hsmall ↦
      base.lower_le_norm_sub u (by
        dsimp only [base]
        rw [volterraExpMainAssumptions_DF]
        trivial) hu_range hsmall }

/-- Field equation `erratumLinfTwoBallAssumptions.G = volterraLinf`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_G :
    erratumLinfTwoBallAssumptions.G = volterraLinf := by
  rw [erratumLinfTwoBallAssumptions, volterraExpMainAssumptions_G]

/-- Field equation `erratumLinfTwoBallAssumptions.F = volterraExpF`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_F :
    erratumLinfTwoBallAssumptions.F = volterraExpF := by
  rw [erratumLinfTwoBallAssumptions, volterraExpMainAssumptions_F]

/-- Field equation `erratumLinfTwoBallAssumptions.DF = erratumLinfTwoBallDF`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_DF :
    erratumLinfTwoBallAssumptions.DF = erratumLinfTwoBallDF := by
  rw [erratumLinfTwoBallAssumptions]

/-- Field equation `erratumLinfTwoBallAssumptions.r = 1`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_r :
    erratumLinfTwoBallAssumptions.r = 1 := by
  rw [erratumLinfTwoBallAssumptions, volterraExpMainAssumptions_r]

/-- Field equation `erratumLinfTwoBallAssumptions.u_dag = erratumLinfOne`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_u_dag :
    erratumLinfTwoBallAssumptions.u_dag = erratumLinfOne := by
  rw [erratumLinfTwoBallAssumptions, volterraExpMainAssumptions_u_dag]

/-- Field equation `erratumLinfTwoBallAssumptions.f_dag = volterraExpF erratumLinfOne`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_f_dag :
    erratumLinfTwoBallAssumptions.f_dag = volterraExpF erratumLinfOne := by
  rw [erratumLinfTwoBallAssumptions, volterraExpMainAssumptions_f_dag]

/-- Field equation `erratumLinfTwoBallAssumptions.ubar = 0`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_ubar :
    erratumLinfTwoBallAssumptions.ubar = 0 := by
  rw [erratumLinfTwoBallAssumptions, volterraExpMainAssumptions_ubar]

/-- Field equation `erratumLinfTwoBallAssumptions.a = 1`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_a :
    erratumLinfTwoBallAssumptions.a = 1 := by
  rw [erratumLinfTwoBallAssumptions, volterraExpMainAssumptions_a]

/-- Every element `u ∈ erratumLinfTwoBallDF ∩ range volterraLinf` lies in the ball
`closedBall 0 (1 / 4)` and therefore satisfies `‖u‖ ≤ 1 / 4`. -/
theorem erratumLinfTwoBall_norm_le_quarter {u : Linf01}
    (hu_DF : u ∈ erratumLinfTwoBallAssumptions.DF)
    (hu_range : u ∈ LinearMap.range (erratumLinfTwoBallAssumptions.G : Linf01 →ₗ[ℝ] Linf01)) :
    ‖u‖ ≤ 1 / 4 := by
  rw [erratumLinfTwoBallAssumptions_DF, erratumLinfTwoBallDF_def] at hu_DF
  rw [erratumLinfTwoBallAssumptions_G] at hu_range
  rcases hu_DF with hu0 | hu1
  · rwa [Metric.mem_closedBall, dist_zero_right] at hu0
  · exfalso
    obtain ⟨w, hw⟩ := hu_range
    have h1 : (1 : ℝ) ≤ ‖erratumLinfOne - volterraLinf w‖ := by
      rw [erratumLinfOne_def]
      exact one_le_norm_const_one_sub_volterraLinf w
    have hu_eq : volterraLinf w = u := hw
    rw [← hu_eq, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hu1
    linarith

/-- Uniform misfit lower bound in `erratumLinfTwoBallAssumptions`: every Tikhonov competitor
`u ∈ DF ∩ range G` satisfies `1 / 2 ≤ ‖F u - f†‖`. -/
theorem erratumLinfTwoBall_misfit_ge {u : Linf01}
    (hu_DF : u ∈ erratumLinfTwoBallAssumptions.DF)
    (hu_range : u ∈ LinearMap.range (erratumLinfTwoBallAssumptions.G : Linf01 →ₗ[ℝ] Linf01)) :
    (1 / 2 : ℝ) ≤ ‖erratumLinfTwoBallAssumptions.F u - erratumLinfTwoBallAssumptions.f_dag‖ := by
  rw [erratumLinfTwoBallAssumptions_F, erratumLinfTwoBallAssumptions_f_dag]
  have hu_norm : ‖u‖ ≤ 1 / 4 := erratumLinfTwoBall_norm_le_quarter hu_DF hu_range
  by_contra hlt
  push Not at hlt
  have hsub : Ioo (15 / 16 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
  have hae : ∀ᵐ x ∂μ01, |volterraExpFun u x - volterraExpFun erratumLinfOne x| < 1 / 2 := by
    filter_upwards [Lp.coeFn_sub (volterraExpF u) (volterraExpF erratumLinfOne),
      volterraExpF_coeFn_ae u, volterraExpF_coeFn_ae erratumLinfOne,
      Lp.ae_norm_le_norm_top (volterraExpF u - volterraExpF erratumLinfOne)] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs] at h4
    exact h4.trans_lt hlt
  have hbad : Ioo (15 / 16 : ℝ) 1 ⊆
      {x | ¬ |volterraExpFun u x - volterraExpFun erratumLinfOne x| < 1 / 2} := fun x hx ↦ by
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := hsub hx
    have hvu_abs : |volterraFun u x| ≤ 1 / 4 := by
      have h2 : |volterraFun u x| ≤ ‖u‖ * x := abs_volterraFun_le_mul u hxIcc
      have h3 : ‖u‖ * x ≤ (1 / 4 : ℝ) * 1 :=
        mul_le_mul hu_norm hx.2.le hxIcc.1 (by norm_num)
      linarith
    have hvu_ge : -(1 / 4 : ℝ) ≤ volterraFun u x := (abs_le.mp hvu_abs).1
    have hvu_le : volterraFun u x ≤ 1 / 4 := (abs_le.mp hvu_abs).2
    have hv1 : volterraFun erratumLinfOne x = x := by
      rw [erratumLinfOne_def, volterraFun_def]
      have hcgr : ∫ ξ in (0 : ℝ)..x, ((Lp.const ∞ μ01 (1 : ℝ) : ℝ → ℝ) ξ) =
          ∫ _ξ in (0 : ℝ)..x, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
          (Lp.coeFn_const ∞ μ01 (1 : ℝ))] with ξ hξ hm
        rw [uIoc_of_le hxIcc.1] at hm
        simpa [Function.const_apply] using hξ ⟨hm.1.le, hm.2.trans hxIcc.2⟩
      rw [hcgr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hexpy : (3 / 4 : ℝ) ≤ Real.exp (volterraFun u x) := by
      have h1 : (-1 / 4 : ℝ) + 1 ≤ Real.exp (-1 / 4 : ℝ) := Real.add_one_le_exp (-1 / 4 : ℝ)
      have h2 : Real.exp (-1 / 4 : ℝ) ≤ Real.exp (volterraFun u x) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hd_ge : (11 / 16 : ℝ) ≤ volterraFun erratumLinfOne x - volterraFun u x := by
      rw [hv1]
      linarith [hx.1]
    have hexpd : (11 / 16 : ℝ) ≤
        Real.exp (volterraFun erratumLinfOne x - volterraFun u x) - 1 := by
      have h := Real.add_one_le_exp (volterraFun erratumLinfOne x - volterraFun u x)
      linarith
    have hprod : (33 / 64 : ℝ) ≤
        Real.exp (volterraFun u x) *
          (Real.exp (volterraFun erratumLinfOne x - volterraFun u x) - 1) := by
      calc (33 / 64 : ℝ) = (3 / 4 : ℝ) * (11 / 16 : ℝ) := by norm_num
        _ ≤ Real.exp (volterraFun u x) *
              (Real.exp (volterraFun erratumLinfOne x - volterraFun u x) - 1) :=
            mul_le_mul hexpy hexpd (by norm_num) (Real.exp_nonneg _)
    have hexp_eq :
        Real.exp (volterraFun u x) *
          (Real.exp (volterraFun erratumLinfOne x - volterraFun u x) - 1) =
        Real.exp (volterraFun erratumLinfOne x) - Real.exp (volterraFun u x) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have hdiff_gt : (1 / 2 : ℝ) ≤ volterraExpFun erratumLinfOne x - volterraExpFun u x := by
      rw [volterraExpFun_def, volterraExpFun_def]
      linarith
    exact not_lt.mpr (hdiff_gt.trans (by rw [abs_sub_comm]; exact le_abs_self _))
  have hnull : μ01 (Ioo (15 / 16 : ℝ) 1) = 0 := measure_mono_null hbad (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
    Real.volume_Ioo] at hnull
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 15 / 16)).ne' hnull

/-- Refutation of literal Lemma `\ref{th:upardel_lemma}` without `u† ∈ closure (range G)`:
in `erratumLinfTwoBallAssumptions`, no `(α₀, f₂)` with `0 < α₀` and `f₂` bounded on `(0, α₀]`
satisfies Lemma `\ref{th:upardel_lemma}` at `δ = 1 / 8 > 0`, `fδ = f†`
(`1 / 2 ≤ ‖F u - f†‖ > f₂(α) α^(1/2) + 1 / 8` for small `α`). -/
theorem erratumLinfTwoBall_not_upardel_lemma :
    ¬ ∃ α₀ : ℝ, ∃ f₂ : ℝ → ℝ, 0 < α₀ ∧
      (∃ M : ℝ, ∀ ⦃α : ℝ⦄, 0 < α → α ≤ α₀ → |f₂ α| ≤ M) ∧
      (∀ ⦃α δ : ℝ⦄ ⦃fδ u : Linf01⦄, 0 < α → α ≤ α₀ → 0 < δ →
        ‖fδ - erratumLinfTwoBallAssumptions.f_dag‖ ≤ δ →
        IsTikhonovMinimizer erratumLinfTwoBallAssumptions.G erratumLinfTwoBallAssumptions.F
          erratumLinfTwoBallAssumptions.DF erratumLinfTwoBallAssumptions.r α
          erratumLinfTwoBallAssumptions.ubar fδ u →
          max ‖erratumLinfTwoBallAssumptions.F u - fδ‖
            (α ^ (1 / erratumLinfTwoBallAssumptions.r) *
              erratumLinfTwoBallAssumptions.G.posTypeScaleNorm 1
                (u - erratumLinfTwoBallAssumptions.ubar)) ≤
            f₂ α * α ^ (kappaParam erratumLinfTwoBallAssumptions.r
              erratumLinfTwoBallAssumptions.a * erratumLinfTwoBallAssumptions.a) +
            erConst erratumLinfTwoBallAssumptions.r * δ) := by
  classical
  rintro ⟨α₀, f₂, hα₀, ⟨M, hM⟩, hbd⟩
  have hκa : kappaParam erratumLinfTwoBallAssumptions.r erratumLinfTwoBallAssumptions.a *
      erratumLinfTwoBallAssumptions.a = 1 / 2 := by
    rw [erratumLinfTwoBallAssumptions_r, erratumLinfTwoBallAssumptions_a, kappaParam_def]
    norm_num
  have hprod_lim : Tendsto (fun α : ℝ ↦ M * α ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
        (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto
      have h' := h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h'
    simpa only [mul_zero] using hpow.const_mul M
  obtain ⟨α, hα_mem, hα_lt⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT hα₀)
    (hprod_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  obtain ⟨u, -, _, hu_min⟩ :=
    erratumLinfTwoBallAssumptions.exists_tikhonovMinimizer hα_mem.1
      erratumLinfTwoBallAssumptions.f_dag
  have hu_DF : u ∈ erratumLinfTwoBallAssumptions.DF := (isTikhonovMinimizer_iff.mp hu_min).1
  have hu_range : u ∈ LinearMap.range (erratumLinfTwoBallAssumptions.G : Linf01 →ₗ[ℝ] Linf01) :=
    hu_min.mem_range erratumLinfTwoBallAssumptions.injective_G
      erratumLinfTwoBallAssumptions.r_pos hα_mem.1 erratumLinfTwoBallAssumptions.ubar_mem_DF
      erratumLinfTwoBallAssumptions.ubar_mem_range
  have hmis_ge := erratumLinfTwoBall_misfit_ge hu_DF hu_range
  have hmax_le := (le_max_left _ _).trans
    (hbd hα_mem.1 hα_mem.2 (by norm_num : (0 : ℝ) < 1 / 8) (by simp) hu_min)
  have hf₂_le : f₂ α ≤ M := (le_abs_self (f₂ α)).trans (hM hα_mem.1 hα_mem.2)
  have hterm_le : f₂ α * α ^ (kappaParam erratumLinfTwoBallAssumptions.r
      erratumLinfTwoBallAssumptions.a * erratumLinfTwoBallAssumptions.a) ≤
      M * α ^ (1 / 2 : ℝ) := by
    rw [hκa]
    exact mul_le_mul_of_nonneg_right hf₂_le (Real.rpow_nonneg hα_mem.1.le _)
  have her : erConst erratumLinfTwoBallAssumptions.r = 1 := by
    rw [erratumLinfTwoBallAssumptions_r, erConst_of_one_le le_rfl]
  rw [her] at hmax_le
  linarith

/-- Refutation of literal Proposition `\ref{th:misfit-behavior}` without
`u† ∈ closure (range G)`: at `δ = 1 / 8` and `fδ = f†`, the `α → 0⁺` limit of the misfit
satisfies `L ≥ 1 / 2 > 1 / 8 = e_r δ`. -/
theorem erratumLinfTwoBall_not_misfit_behavior :
    let δ : ℝ := 1 / 8
    let fδ : Linf01 := erratumLinfTwoBallAssumptions.f_dag
    0 < δ ∧ ‖fδ - erratumLinfTwoBallAssumptions.f_dag‖ ≤ δ ∧
      ∃ u : ℝ → Linf01,
        (∀ α > 0, IsTikhonovMinimizer erratumLinfTwoBallAssumptions.G
          erratumLinfTwoBallAssumptions.F erratumLinfTwoBallAssumptions.DF
          erratumLinfTwoBallAssumptions.r α erratumLinfTwoBallAssumptions.ubar fδ (u α)) ∧
        ∀ L : ℝ, Tendsto (fun α : ℝ ↦ ‖erratumLinfTwoBallAssumptions.F (u α) - fδ‖)
          (𝓝[>] 0) (𝓝 L) → ¬ L ≤ erConst erratumLinfTwoBallAssumptions.r * δ := by
  classical
  dsimp only
  refine ⟨by norm_num, by simp, ?_⟩
  let u : ℝ → Linf01 := fun α ↦
    if hα : 0 < α then
      (erratumLinfTwoBallAssumptions.exists_tikhonovMinimizer hα
        erratumLinfTwoBallAssumptions.f_dag).choose
    else 0
  have hu : ∀ α > 0, IsTikhonovMinimizer erratumLinfTwoBallAssumptions.G
      erratumLinfTwoBallAssumptions.F erratumLinfTwoBallAssumptions.DF
      erratumLinfTwoBallAssumptions.r α erratumLinfTwoBallAssumptions.ubar
      erratumLinfTwoBallAssumptions.f_dag (u α) := fun α hα ↦ by
    dsimp only [u]; rw [dite_eq_left hα]
    exact (erratumLinfTwoBallAssumptions.exists_tikhonovMinimizer hα
      erratumLinfTwoBallAssumptions.f_dag).choose_spec.2.2
  refine ⟨u, hu, fun L hL hL_le ↦ ?_⟩
  have hge : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℝ) ≤
        ‖erratumLinfTwoBallAssumptions.F (u α) - erratumLinfTwoBallAssumptions.f_dag‖ := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hmin := hu α hα
    exact erratumLinfTwoBall_misfit_ge (isTikhonovMinimizer_iff.mp hmin).1
      (hmin.mem_range erratumLinfTwoBallAssumptions.injective_G
        erratumLinfTwoBallAssumptions.r_pos hα erratumLinfTwoBallAssumptions.ubar_mem_DF
        erratumLinfTwoBallAssumptions.ubar_mem_range)
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hL_ge : 1 / 2 ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds hL hge
  have her : erConst erratumLinfTwoBallAssumptions.r = 1 := by
    rw [erratumLinfTwoBallAssumptions_r, erConst_of_one_le le_rfl]
  rw [her] at hL_le
  linarith

/-- Refutation of literal Remark 9(b) (Algorithm `\ref{th:discrepancy-def}` feasibility) without
`u† ∈ closure (range G)`: for `b = 2 > 1 = e_r`, `c = 2 > 1`, `δ = 1 / 8`, and `fδ = f†`, no
`αstar` and `ustar` satisfy `IsDiscrepancyParam` because `‖F u - f†‖ ≥ 1 / 2 > b * δ = 1 / 4`
for all `u ∈ DF ∩ range G`. -/
theorem erratumLinfTwoBall_not_exists_discrepancyParam :
    let δ : ℝ := 1 / 8
    let b : ℝ := 2
    let c : ℝ := 2
    let fδ : Linf01 := erratumLinfTwoBallAssumptions.f_dag
    0 < δ ∧ erConst erratumLinfTwoBallAssumptions.r < b ∧ 1 < c ∧
      ‖fδ - erratumLinfTwoBallAssumptions.f_dag‖ ≤ δ ∧
      ¬ ∃ (αstar : WithTop ℝ) (ustar : Linf01),
        IsDiscrepancyParam erratumLinfTwoBallAssumptions.G erratumLinfTwoBallAssumptions.F
          erratumLinfTwoBallAssumptions.DF erratumLinfTwoBallAssumptions.r
          erratumLinfTwoBallAssumptions.ubar fδ δ b c αstar ustar := by
  have her : erConst erratumLinfTwoBallAssumptions.r = 1 := by
    rw [erratumLinfTwoBallAssumptions_r, erConst_of_one_le le_rfl]
  refine ⟨by norm_num, by rw [her]; norm_num, by norm_num, by simp, ?_⟩
  rintro ⟨αstar, ustar, hdisc⟩
  have hustar_DF : ustar ∈ erratumLinfTwoBallAssumptions.DF :=
    hdisc.mem_DF erratumLinfTwoBallAssumptions.ubar_mem_DF
  have hustar_range : ustar ∈
      LinearMap.range (erratumLinfTwoBallAssumptions.G : Linf01 →ₗ[ℝ] Linf01) :=
    hdisc.mem_range erratumLinfTwoBallAssumptions.injective_G
      erratumLinfTwoBallAssumptions.r_pos erratumLinfTwoBallAssumptions.ubar_mem_DF
      erratumLinfTwoBallAssumptions.ubar_mem_range
  have hmis_ge := erratumLinfTwoBall_misfit_ge hustar_DF hustar_range
  have hmis_le := hdisc.misfit_le
  linarith

/-- Refutation of literal Section 6 sequential discrepancy correctness without
`u† ∈ closure (range G)`: for `b = 2 > e_r`, `θ = 2 > 1`, `α₀ = 1`, `δ = 1 / 8`, and `fδ = f†`,
the sequential discrepancy loop returns `⊤` with `ustar = ubar = 0`, violating `IsDiscrepancyParam`
(`‖F ubar - f†‖ ≥ 1 / 2 > b * δ = 1 / 4`). -/
theorem erratumLinfTwoBall_not_sequentialDiscrepancy :
    let δ : ℝ := 1 / 8
    let b : ℝ := 2
    let θ : ℝ := 2
    let α₀ : ℝ := 1
    let fδ : Linf01 := erratumLinfTwoBallAssumptions.f_dag
    0 < δ ∧ erConst erratumLinfTwoBallAssumptions.r < b ∧ 1 < θ ∧ 0 < α₀ ∧
      ‖fδ - erratumLinfTwoBallAssumptions.f_dag‖ ≤ δ ∧
      ∃ u : ℝ → Linf01,
        (∀ α > 0, IsTikhonovMinimizer erratumLinfTwoBallAssumptions.G
          erratumLinfTwoBallAssumptions.F erratumLinfTwoBallAssumptions.DF
          erratumLinfTwoBallAssumptions.r α erratumLinfTwoBallAssumptions.ubar fδ (u α)) ∧
        let αstar := sequentialDiscrepancy erratumLinfTwoBallAssumptions.F
          erratumLinfTwoBallAssumptions.ubar fδ δ b θ α₀ u
        ¬ IsDiscrepancyParam erratumLinfTwoBallAssumptions.G erratumLinfTwoBallAssumptions.F
          erratumLinfTwoBallAssumptions.DF erratumLinfTwoBallAssumptions.r
          erratumLinfTwoBallAssumptions.ubar fδ δ b θ αstar
          (discrepancyApprox erratumLinfTwoBallAssumptions.ubar u αstar) := by
  classical
  have her : erConst erratumLinfTwoBallAssumptions.r = 1 := by
    rw [erratumLinfTwoBallAssumptions_r, erConst_of_one_le le_rfl]
  refine ⟨by norm_num, by rw [her]; norm_num, by norm_num, one_pos, by simp, ?_⟩
  let u : ℝ → Linf01 := fun α ↦
    if hα : 0 < α then
      (erratumLinfTwoBallAssumptions.exists_tikhonovMinimizer hα
        erratumLinfTwoBallAssumptions.f_dag).choose
    else 0
  have hu : ∀ α > 0, IsTikhonovMinimizer erratumLinfTwoBallAssumptions.G
      erratumLinfTwoBallAssumptions.F erratumLinfTwoBallAssumptions.DF
      erratumLinfTwoBallAssumptions.r α erratumLinfTwoBallAssumptions.ubar
      erratumLinfTwoBallAssumptions.f_dag (u α) := fun α hα ↦ by
    dsimp only [u]; rw [dite_eq_left hα]
    exact (erratumLinfTwoBallAssumptions.exists_tikhonovMinimizer hα
      erratumLinfTwoBallAssumptions.f_dag).choose_spec.2.2
  refine ⟨u, hu, fun hdisc ↦ ?_⟩
  have hmis_ge := erratumLinfTwoBall_misfit_ge
    (hdisc.mem_DF erratumLinfTwoBallAssumptions.ubar_mem_DF)
    (hdisc.mem_range erratumLinfTwoBallAssumptions.injective_G
      erratumLinfTwoBallAssumptions.r_pos erratumLinfTwoBallAssumptions.ubar_mem_DF
      erratumLinfTwoBallAssumptions.ubar_mem_range)
  have hmis_le := hdisc.misfit_le
  linarith

end NonDenseRangeErratum

end Papers.arxiv_2305_00232
