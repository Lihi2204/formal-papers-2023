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

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Counterexamples When `u† ∉ closure (range G)` on `L^∞(0, 1)`

This module records the `L^∞(0, 1)` counterexamples to literal statements in `HKP_arxiv.tex`
(`arXiv:2305.00232v1`) that omit the standing density condition
$u^\dagger \in \overline{\mathcal{R}(G)}$:

* **Assumption 1 (`HKP_arxiv.tex:254-306`)** does not require
  $u^\dagger \in \overline{\mathcal{R}(G)}$, and the preambles of **Theorem 5** (lines 368--391),
  **Proposition 7** (lines 465--477), **Remark 9(b) (Algorithm 8, lines 512--518)**, the
  **Section 6 sequential discrepancy rule** (lines 773--780), and **Lemma 18** (Section 7.5,
  lines 1510--1542) state their conclusions under Assumption 1 alone (even though the proof of
  Lemma 18 at line 1542 begins with $u^\dagger \in \overline{\mathcal{R}(G)}$).
* On the Section 5 space $X = Y = L^\infty(0, 1)$ with $Z = L^1(0, 1)$ and $G$ the Volterra
  integration operator, $\overline{\mathcal{R}(G)} = C_0[0, 1] \subsetneq L^\infty(0, 1)$. With
  $F(u) = \exp(Gu)$, $u^\dagger = 1 \notin C_0[0, 1]$, and
  $\mathcal{D}(F) = \overline{B}(0, 1/4) \cup \overline{B}(1, 1/4)$, all hypotheses of
  `MainAssumptions` hold (`erratumLinfTwoBallAssumptions`), while $\|F(u) - f^\dagger\| \ge 1/2$
  for every $u \in \mathcal{D}(F) \cap \mathcal{R}(G)$ (`erratumLinfTwoBall_misfit_ge`), refuting
  literal Lemma 18, Proposition 7, Remark 9(b) feasibility, and Section 6 sequential discrepancy
  correctness.
* With the unbounded sequentially weak\*-closed domain
  $\mathcal{D}(F) = \overline{B}(1, 1/4) \cup \{ t v_0 : t \ge 0 \}$ ($v_0 = G(1)$) and a piecewise
  weak\*-to-norm continuous $F$ satisfying $F(1) = 0$ and
  $F(t v_0) = \frac{1}{2} + (1 + t)^{-1}$, all hypotheses of `MainAssumptions` hold
  (`erratumLinfRayAssumptions`), while Tikhonov minimizers drift to infinity along the ray as
  $\alpha \to 0^+$ with $\delta = \alpha^2$ and $f^\delta = 0$, refuting literal Theorem 5
  (`erratumLinfRay_not_upardel_esti`).

See also `Papers.arxiv_2305_00232.Errata` (Section 7.3(d) and Theorem 6, item 3).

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
* `Papers.arxiv_2305_00232.erratumLinfRaySet`, `Papers.arxiv_2305_00232.erratumLinfRaySet_def`,
  `Papers.arxiv_2305_00232.erratumLinfRayDF`, `Papers.arxiv_2305_00232.erratumLinfRayDF_def`,
  `Papers.arxiv_2305_00232.erratumLinfRayF`, `Papers.arxiv_2305_00232.erratumLinfRayF_def`,
  `Papers.arxiv_2305_00232.erratumLinfRayAssumptions`,
  `Papers.arxiv_2305_00232.erratumLinfRay_not_upardel_esti`

## Formalization notes

See `README.md` (`## Formalization Notes`, Item 3).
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

/-- Every hypothesis of Assumption 1 holds on `L^∞(0, 1)` with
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
    uDag := base.uDag
    fDag := base.fDag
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
    cA := base.cA
    cB := base.cB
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

/-- Field equation `erratumLinfTwoBallAssumptions.uDag = erratumLinfOne`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_u_dag :
    erratumLinfTwoBallAssumptions.uDag = erratumLinfOne := by
  rw [erratumLinfTwoBallAssumptions, volterraExpMainAssumptions_u_dag]

/-- Field equation `erratumLinfTwoBallAssumptions.fDag = volterraExpF erratumLinfOne`. -/
@[simp]
theorem erratumLinfTwoBallAssumptions_f_dag :
    erratumLinfTwoBallAssumptions.fDag = volterraExpF erratumLinfOne := by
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
    (1 / 2 : ℝ) ≤ ‖erratumLinfTwoBallAssumptions.F u - erratumLinfTwoBallAssumptions.fDag‖ := by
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

/-- Refutation of literal Lemma 18 without `u† ∈ closure (range G)`:
in `erratumLinfTwoBallAssumptions`, no `(α₀, f₂)` with `0 < α₀` and `f₂` bounded on `(0, α₀]`
satisfies Lemma 18 at `δ = 1 / 8 > 0`, `fδ = f†`
(`1 / 2 ≤ ‖F u - f†‖ > f₂(α) α^(1/2) + 1 / 8` for small `α`). -/
theorem erratumLinfTwoBall_not_upardel_lemma :
    ¬ ∃ α₀ : ℝ, ∃ f₂ : ℝ → ℝ, 0 < α₀ ∧
      (∃ M : ℝ, ∀ ⦃α : ℝ⦄, 0 < α → α ≤ α₀ → |f₂ α| ≤ M) ∧
      (∀ ⦃α δ : ℝ⦄ ⦃fδ u : Linf01⦄, 0 < α → α ≤ α₀ → 0 < δ →
        ‖fδ - erratumLinfTwoBallAssumptions.fDag‖ ≤ δ →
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
      erratumLinfTwoBallAssumptions.fDag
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

/-- Refutation of literal Proposition 7 without `u† ∈ closure (range G)`: at `δ = 1 / 8` and
`fδ = f†`, the `α → 0⁺` limit of the misfit satisfies `L ≥ 1 / 2 > 1 / 8 = e_r δ`. -/
theorem erratumLinfTwoBall_not_misfit_behavior :
    let δ : ℝ := 1 / 8
    let fδ : Linf01 := erratumLinfTwoBallAssumptions.fDag
    0 < δ ∧ ‖fδ - erratumLinfTwoBallAssumptions.fDag‖ ≤ δ ∧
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
        erratumLinfTwoBallAssumptions.fDag).choose
    else 0
  have hu : ∀ α > 0, IsTikhonovMinimizer erratumLinfTwoBallAssumptions.G
      erratumLinfTwoBallAssumptions.F erratumLinfTwoBallAssumptions.DF
      erratumLinfTwoBallAssumptions.r α erratumLinfTwoBallAssumptions.ubar
      erratumLinfTwoBallAssumptions.fDag (u α) := fun α hα ↦ by
    dsimp only [u]; rw [dite_eq_left hα]
    exact (erratumLinfTwoBallAssumptions.exists_tikhonovMinimizer hα
      erratumLinfTwoBallAssumptions.fDag).choose_spec.2.2
  refine ⟨u, hu, fun L hL hL_le ↦ ?_⟩
  have hge : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℝ) ≤
        ‖erratumLinfTwoBallAssumptions.F (u α) - erratumLinfTwoBallAssumptions.fDag‖ := by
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

/-- Refutation of literal Remark 9(b) (Algorithm 8 feasibility) without `u† ∈ closure (range G)`:
for `b = 2 > 1 = e_r`, `c = 2 > 1`, `δ = 1 / 8`, and `fδ = f†`, no `αstar` and `ustar` satisfy
`IsDiscrepancyParam` because `‖F u - f†‖ ≥ 1 / 2 > b * δ = 1 / 4` for all `u ∈ DF ∩ range G`. -/
theorem erratumLinfTwoBall_not_exists_discrepancyParam :
    let δ : ℝ := 1 / 8
    let b : ℝ := 2
    let c : ℝ := 2
    let fδ : Linf01 := erratumLinfTwoBallAssumptions.fDag
    0 < δ ∧ erConst erratumLinfTwoBallAssumptions.r < b ∧ 1 < c ∧
      ‖fδ - erratumLinfTwoBallAssumptions.fDag‖ ≤ δ ∧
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
    let fδ : Linf01 := erratumLinfTwoBallAssumptions.fDag
    0 < δ ∧ erConst erratumLinfTwoBallAssumptions.r < b ∧ 1 < θ ∧ 0 < α₀ ∧
      ‖fδ - erratumLinfTwoBallAssumptions.fDag‖ ≤ δ ∧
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
        erratumLinfTwoBallAssumptions.fDag).choose
    else 0
  have hu : ∀ α > 0, IsTikhonovMinimizer erratumLinfTwoBallAssumptions.G
      erratumLinfTwoBallAssumptions.F erratumLinfTwoBallAssumptions.DF
      erratumLinfTwoBallAssumptions.r α erratumLinfTwoBallAssumptions.ubar
      erratumLinfTwoBallAssumptions.fDag (u α) := fun α hα ↦ by
    dsimp only [u]; rw [dite_eq_left hα]
    exact (erratumLinfTwoBallAssumptions.exists_tikhonovMinimizer hα
      erratumLinfTwoBallAssumptions.fDag).choose_spec.2.2
  refine ⟨u, hu, fun hdisc ↦ ?_⟩
  have hmis_ge := erratumLinfTwoBall_misfit_ge
    (hdisc.mem_DF erratumLinfTwoBallAssumptions.ubar_mem_DF)
    (hdisc.mem_range erratumLinfTwoBallAssumptions.injective_G
      erratumLinfTwoBallAssumptions.r_pos erratumLinfTwoBallAssumptions.ubar_mem_DF
      erratumLinfTwoBallAssumptions.ubar_mem_range)
  have hmis_le := hdisc.misfit_le
  linarith

private lemma mu01_univ_eq_one : μ01 Set.univ = 1 := by
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

private lemma norm_lp_const_top (c : ℝ) : ‖Lp.const ∞ μ01 c‖ = |c| := by
  refine le_antisymm ?_ ?_
  · refine Lp.norm_top_le_of_ae_bound (abs_nonneg c) ?_
    filter_upwards [Lp.coeFn_const ∞ μ01 c] with x hx
    rw [hx, Real.norm_eq_abs]
    exact le_rfl
  · have hne : (ae μ01).NeBot := ae_neBot.mpr fun h0 ↦ by
      have h1 := mu01_univ_eq_one
      rw [h0] at h1
      simp at h1
    obtain ⟨x, hx1, hx2⟩ := ((Lp.ae_norm_le_norm_top (Lp.const ∞ μ01 c)).and
      (Lp.coeFn_const ∞ μ01 c)).exists
    rw [hx2, Real.norm_eq_abs] at hx1
    exact hx1

private lemma norm_lp_const_top_sub (a b : ℝ) :
    ‖Lp.const ∞ μ01 a - Lp.const ∞ μ01 b‖ = |a - b| := by
  have hsub : Lp.const ∞ μ01 a - Lp.const ∞ μ01 b = Lp.const ∞ μ01 (a - b) := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (Lp.const ∞ μ01 a) (Lp.const ∞ μ01 b),
      Lp.coeFn_const ∞ μ01 a, Lp.coeFn_const ∞ μ01 b,
      Lp.coeFn_const ∞ μ01 (a - b)] with x h0 ha hb hab
    rw [h0, Pi.sub_apply, ha, hb, hab]
    rfl
  rw [hsub, norm_lp_const_top]

private lemma norm_erratumLinfOne : ‖erratumLinfOne‖ = 1 := by
  rw [erratumLinfOne_def, norm_lp_const_top, abs_one]

private lemma volterraFun_erratumLinfOne {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volterraFun erratumLinfOne x = x := by
  rw [erratumLinfOne_def, volterraFun_def]
  have hcgr : ∫ ξ in (0 : ℝ)..x, ((Lp.const ∞ μ01 (1 : ℝ) : ℝ → ℝ) ξ) =
      ∫ _ξ in (0 : ℝ)..x, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (Lp.coeFn_const ∞ μ01 (1 : ℝ))] with ξ hξ hm
    rw [uIoc_of_le hx.1] at hm
    simpa [Function.const_apply] using hξ ⟨hm.1.le, hm.2.trans hx.2⟩
  rw [hcgr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private lemma norm_volterraLinf_erratumLinfOne : ‖volterraLinf erratumLinfOne‖ = 1 := by
  refine le_antisymm ?_ ?_
  · calc ‖volterraLinf erratumLinfOne‖
        ≤ ‖volterraLinf‖ * ‖erratumLinfOne‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact norm_volterraLinf_le_one
          · exact norm_erratumLinfOne.le
      _ = 1 := one_mul 1
  · have h1 := abs_volterraFun_le_norm_volterraLinf erratumLinfOne ⟨zero_le_one, le_rfl⟩
    rwa [volterraFun_erratumLinfOne ⟨zero_le_one, le_rfl⟩, abs_one] at h1

private lemma dualOneEquiv_volterraLinf_erratumLinfOne :
    Lp.dualOneEquiv ℝ μ01 (volterraLinf erratumLinfOne) (Lp.const 1 μ01 (1 : ℝ)) = 1 / 2 := by
  simp only [Lp.coe_dualOneEquiv, Lp.toDual_apply]
  have hcongr : ∫ x, (volterraLinf erratumLinfOne : ℝ → ℝ) x *
      (Lp.const 1 μ01 (1 : ℝ) : ℝ → ℝ) x ∂μ01 = ∫ x in Icc (0 : ℝ) 1, x := by
    refine integral_congr_ae ?_
    filter_upwards [volterraLinf_coeFn_ae erratumLinfOne, Lp.coeFn_const 1 μ01 (1 : ℝ),
      ae_restrict_mem measurableSet_Icc] with x h1 h2 hx
    rw [h1, h2, Function.const_apply, mul_one, volterraFun_erratumLinfOne hx]
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_id).intervalIntegrable)]
  norm_num

/-- Nonnegative ray `erratumLinfRaySet = { t • volterraLinf 1 | 0 ≤ t }` in `L^∞(0, 1)`. -/
def erratumLinfRaySet : Set Linf01 :=
  {u | ∃ t : ℝ, 0 ≤ t ∧ u = t • volterraLinf erratumLinfOne}

/-- Definitional unfolding of `erratumLinfRaySet`. -/
theorem erratumLinfRaySet_def :
    erratumLinfRaySet = {u | ∃ t : ℝ, 0 ≤ t ∧ u = t • volterraLinf erratumLinfOne} := by
  rw [erratumLinfRaySet]

private lemma isSeqWeakStarClosed_erratumLinfRaySet :
    IsSeqWeakStarClosed (Lp.dualOneEquiv ℝ μ01) erratumLinfRaySet := by
  rw [isSeqWeakStarClosed_iff]
  intro u u₀ hu_mem hu_tend
  choose t ht_nn hu_eq using hu_mem
  let z₁ : L101 := Lp.const 1 μ01 (1 : ℝ)
  let t₀ : ℝ := 2 * Lp.dualOneEquiv ℝ μ01 u₀ z₁
  have ht_eq : ∀ n : ℕ, t n = 2 * Lp.dualOneEquiv ℝ μ01 (u n) z₁ := fun n ↦ by
    rw [hu_eq n, map_smul, smul_apply, smul_eq_mul,
      dualOneEquiv_volterraLinf_erratumLinfOne]
    ring
  have ht_tend : Tendsto t atTop (𝓝 t₀) := by
    have hz := (weakStarTendsto_iff.mp hu_tend z₁).const_mul 2
    refine hz.congr fun n ↦ (ht_eq n).symm
  have ht₀_nn : 0 ≤ t₀ := ge_of_tendsto ht_tend (Eventually.of_forall ht_nn)
  have hu_norm : Tendsto u atTop (𝓝 (t₀ • volterraLinf erratumLinfOne)) := by
    have hsm := ht_tend.smul (tendsto_const_nhds (x := volterraLinf erratumLinfOne))
    exact hsm.congr fun n ↦ (hu_eq n).symm
  have hu_ws : WeakStarTendsto (Lp.dualOneEquiv ℝ μ01) u (t₀ • volterraLinf erratumLinfOne) :=
    weakStarTendsto_of_tendsto hu_norm
  have hu₀_eq : u₀ = t₀ • volterraLinf erratumLinfOne := by
    apply (Lp.dualOneEquiv ℝ μ01).injective
    ext z
    exact tendsto_nhds_unique (weakStarTendsto_iff.mp hu_tend z) (weakStarTendsto_iff.mp hu_ws z)
  exact ⟨t₀, ht₀_nn, hu₀_eq⟩

/-- Unbounded sequentially weak\*-closed domain
`erratumLinfRayDF = closedBall 1 (1 / 4) ∪ { t • volterraLinf 1 | 0 ≤ t }` in `L^∞(0, 1)`. -/
def erratumLinfRayDF : Set Linf01 :=
  Metric.closedBall erratumLinfOne (1 / 4) ∪ erratumLinfRaySet

/-- Definitional unfolding of `erratumLinfRayDF`. -/
theorem erratumLinfRayDF_def :
    erratumLinfRayDF = Metric.closedBall erratumLinfOne (1 / 4) ∪ erratumLinfRaySet := by
  rw [erratumLinfRayDF]

private lemma erratumLinfRay_disjoint :
    Disjoint (Metric.closedBall erratumLinfOne (1 / 4)) erratumLinfRaySet := by
  rw [Set.disjoint_left]
  rintro u hu_ball ⟨t, _, rfl⟩
  have h1 : (1 : ℝ) ≤ ‖erratumLinfOne - volterraLinf (t • erratumLinfOne)‖ := by
    rw [erratumLinfOne_def]
    exact one_le_norm_const_one_sub_volterraLinf _
  rw [map_smul] at h1
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hu_ball
  linarith

private lemma erratumLinfRay_mem_ray_of_mem_DF_range {u : Linf01}
    (hu_DF : u ∈ erratumLinfRayDF)
    (hu_range : u ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    u ∈ erratumLinfRaySet := by
  rw [erratumLinfRayDF_def] at hu_DF
  rcases hu_DF with hu_ball | hu_ray
  · exfalso
    obtain ⟨w, hw⟩ := hu_range
    have h1 : (1 : ℝ) ≤ ‖erratumLinfOne - volterraLinf w‖ := by
      rw [erratumLinfOne_def]
      exact one_le_norm_const_one_sub_volterraLinf w
    have hu_eq : volterraLinf w = u := hw
    rw [← hu_eq, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hu_ball
    linarith
  · exact hu_ray

/-- Forward operator `erratumLinfRayF` for the Theorem 5 counterexample: equals
`volterraLinf (u - 1)` on `closedBall 1 (1 / 4)` and `Lp.const ∞ μ01 (1 / 2 + (1 + t)⁻¹)` along
`t • volterraLinf 1` (`t ≥ 0`). -/
def erratumLinfRayF (u : Linf01) : Linf01 :=
  @ite _ (u ∈ Metric.closedBall erratumLinfOne (1 / 4)) (Classical.propDecidable _)
    (volterraLinf (u - erratumLinfOne))
    (Lp.const ∞ μ01
      ((1 / 2 : ℝ) + (1 + max 0 (2 * Lp.dualOneEquiv ℝ μ01 u (Lp.const 1 μ01 (1 : ℝ))))⁻¹))

/-- Definitional unfolding of `erratumLinfRayF`. -/
theorem erratumLinfRayF_def (u : Linf01) :
    erratumLinfRayF u =
      @ite _ (u ∈ Metric.closedBall erratumLinfOne (1 / 4)) (Classical.propDecidable _)
        (volterraLinf (u - erratumLinfOne))
        (Lp.const ∞ μ01
          ((1 / 2 : ℝ) +
            (1 + max 0 (2 * Lp.dualOneEquiv ℝ μ01 u (Lp.const 1 μ01 (1 : ℝ))))⁻¹)) := by
  rw [erratumLinfRayF]

private lemma erratumLinfRayF_of_mem_ray {t : ℝ} (ht : 0 ≤ t) :
    erratumLinfRayF (t • volterraLinf erratumLinfOne) =
      Lp.const ∞ μ01 ((1 / 2 : ℝ) + (1 + t)⁻¹) := by
  have hnot : t • volterraLinf erratumLinfOne ∉ Metric.closedBall erratumLinfOne (1 / 4) :=
    Set.disjoint_right.mp erratumLinfRay_disjoint ⟨t, ht, rfl⟩
  rw [erratumLinfRayF_def, ite_eq_right hnot, map_smul, smul_apply, smul_eq_mul,
    dualOneEquiv_volterraLinf_erratumLinfOne]
  have hmax : max 0 (2 * (t * (1 / 2))) = t := by
    have h2 : 2 * (t * (1 / 2)) = t := by ring
    rw [h2, max_eq_right ht]
  rw [hmax]

private lemma erratumLinfRay_volterraLinf_sub_ge (t : ℝ) :
    (1 / 5 : ℝ) ≤ ‖volterraLinf (t • volterraLinf erratumLinfOne - erratumLinfOne)‖ := by
  set d : Linf01 := t • volterraLinf erratumLinfOne - erratumLinfOne
  have hval : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → volterraFun d x = t * x ^ 2 / 2 - x := by
    intro x hx
    rw [volterraFun_def]
    have hcgr : ∫ ξ in (0 : ℝ)..x, ((d : ℝ → ℝ) ξ) = ∫ ξ in (0 : ℝ)..x, (t * ξ - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_sub
          (t • volterraLinf erratumLinfOne) erratumLinfOne),
        (ae_restrict_iff' measurableSet_Icc).mp
          (Lp.coeFn_smul t (volterraLinf erratumLinfOne)),
        (ae_restrict_iff' measurableSet_Icc).mp (volterraLinf_coeFn_ae erratumLinfOne),
        (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_const ∞ μ01 (1 : ℝ))]
        with ξ hsub hsm hvol hc1 hm
      rw [uIoc_of_le hx.1] at hm
      have hξ : ξ ∈ Icc (0 : ℝ) 1 := ⟨hm.1.le, hm.2.trans hx.2⟩
      rw [hsub hξ, Pi.sub_apply, hsm hξ, Pi.smul_apply, smul_eq_mul, hvol hξ,
        volterraFun_erratumLinfOne hξ]
      simpa [erratumLinfOne_def, Function.const_apply] using hc1 hξ
    rw [hcgr]
    have hderiv : ∀ ξ ∈ uIcc (0 : ℝ) x, HasDerivAt (fun s : ℝ ↦ t * s ^ 2 / 2 - s) (t * ξ - 1) ξ :=
      fun ξ _ ↦ by
        have h1 := ((hasDerivAt_pow 2 ξ).const_mul t).div_const 2
        have h2 := h1.fun_sub (hasDerivAt_id ξ)
        refine h2.congr_deriv ?_
        norm_num
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun ξ ↦ t * ξ - 1).intervalIntegrable 0 x)]
    ring
  have hhalf := abs_volterraFun_le_norm_volterraLinf d
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hone := abs_volterraFun_le_norm_volterraLinf d ⟨zero_le_one, le_rfl⟩
  rw [hval ⟨by norm_num, by norm_num⟩] at hhalf
  rw [hval ⟨zero_le_one, le_rfl⟩] at hone
  have hid : (1 : ℝ) = |4 * (t * (1 / 2) ^ 2 / 2 - 1 / 2) - (t * 1 ^ 2 / 2 - 1)| := by
    have halg : 4 * (t * (1 / 2) ^ 2 / 2 - 1 / 2) - (t * 1 ^ 2 / 2 - 1) = -1 := by ring
    rw [halg, abs_neg, abs_one]
  have h5 : (1 : ℝ) ≤ 5 * ‖volterraLinf d‖ := by
    calc (1 : ℝ)
        = |4 * (t * (1 / 2) ^ 2 / 2 - 1 / 2) - (t * 1 ^ 2 / 2 - 1)| := hid
      _ ≤ |4 * (t * (1 / 2) ^ 2 / 2 - 1 / 2)| + |t * 1 ^ 2 / 2 - 1| := abs_sub _ _
      _ = 4 * |t * (1 / 2) ^ 2 / 2 - 1 / 2| + |t * 1 ^ 2 / 2 - 1| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 4 * ‖volterraLinf d‖ + ‖volterraLinf d‖ := by linarith
      _ = 5 * ‖volterraLinf d‖ := by ring
  linarith

private lemma eventually_mem_closedSet_of_weakStarTendsto {S₁ S₂ : Set Linf01}
    (_h₁ : IsSeqWeakStarClosed (Lp.dualOneEquiv ℝ μ01) S₁)
    (h₂ : IsSeqWeakStarClosed (Lp.dualOneEquiv ℝ μ01) S₂) (hdisj : Disjoint S₁ S₂)
    {u : ℕ → Linf01} {u₀ : Linf01} (hu : ∀ n, u n ∈ S₁ ∪ S₂)
    (hu₀ : u₀ ∈ S₁) (hu_tend : WeakStarTendsto (Lp.dualOneEquiv ℝ μ01) u u₀) :
    ∀ᶠ n in atTop, u n ∈ S₁ := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ n in atTop, u n ∈ S₂ := hnot.mono fun n hn ↦ (hu n).resolve_left hn
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hu₀_S₂ : u₀ ∈ S₂ :=
    (isSeqWeakStarClosed_iff.mp h₂) (u ∘ φ) u₀ hφ_mem (hu_tend.comp hφ_mono)
  exact Set.disjoint_left.mp hdisj hu₀ hu₀_S₂

private lemma weakStarToWeakSeqContOn_erratumLinfRayF :
    IsWeakStarToWeakSeqContOn (Lp.dualOneEquiv ℝ μ01) erratumLinfRayF erratumLinfRayDF := by
  rw [isWeakStarToWeakSeqContOn_iff]
  intro u u₀ hu hu₀ hu_tend
  have hS₁ :
      IsSeqWeakStarClosed (Lp.dualOneEquiv ℝ μ01) (Metric.closedBall erratumLinfOne (1 / 4)) :=
    isSeqWeakStarClosed_closedBall (Lp.dualOneEquiv ℝ μ01) erratumLinfOne (by norm_num)
  have hS₂ := isSeqWeakStarClosed_erratumLinfRaySet
  rw [erratumLinfRayDF_def] at hu hu₀
  refine weakTendsto_of_tendsto ?_
  rcases hu₀ with hu₀_S₁ | hu₀_S₂
  · have hev := eventually_mem_closedSet_of_weakStarTendsto hS₁ hS₂ erratumLinfRay_disjoint
      hu hu₀_S₁ hu_tend
    have hvol : Tendsto (fun n ↦ volterraLinf (u n - erratumLinfOne)) atTop
        (𝓝 (volterraLinf (u₀ - erratumLinfOne))) := by
      refine tendsto_volterraLinf_of_weakStarTendsto fun v ↦ ?_
      exact weakStarTendsto_iff.mp (weakStarTendsto_sub hu_tend
        (weakStarTendsto_const (Lp.dualOneEquiv ℝ μ01) erratumLinfOne)) v
    have hlim : erratumLinfRayF u₀ = volterraLinf (u₀ - erratumLinfOne) := by
      rw [erratumLinfRayF_def, ite_eq_left hu₀_S₁]
    rw [hlim]
    refine hvol.congr' (hev.mono fun n hn ↦ ?_)
    dsimp only
    rw [erratumLinfRayF_def, ite_eq_left hn]
  · have hev := eventually_mem_closedSet_of_weakStarTendsto hS₂ hS₁ erratumLinfRay_disjoint.symm
      (fun n ↦ (hu n).symm) hu₀_S₂ hu_tend
    let z₁ : L101 := Lp.const 1 μ01 (1 : ℝ)
    let φ : Linf01 → ℝ := fun x ↦
      (1 / 2 : ℝ) + (1 + max 0 (2 * Lp.dualOneEquiv ℝ μ01 x z₁))⁻¹
    have hφ_tend : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ u₀)) := by
      have hz := weakStarTendsto_iff.mp hu_tend z₁
      have hden : ∀ x, 1 + max 0 (2 * Lp.dualOneEquiv ℝ μ01 x z₁) ≠ 0 := fun x ↦ by
        have : 0 ≤ max 0 (2 * Lp.dualOneEquiv ℝ μ01 x z₁) := le_max_left _ _
        linarith
      exact tendsto_const_nhds.add
        (((tendsto_const_nhds.add ((tendsto_const_nhds.max (hz.const_mul 2)))).inv₀
          (hden u₀)))
    have hconst_tend : Tendsto (fun n ↦ Lp.const ∞ μ01 (φ (u n))) atTop
        (𝓝 (Lp.const ∞ μ01 (φ u₀))) := by
      rw [Metric.tendsto_nhds] at hφ_tend ⊢
      intro ε hε
      filter_upwards [hφ_tend ε hε] with n hn
      rwa [dist_eq_norm, norm_lp_const_top_sub]
    have hnot₀ : u₀ ∉ Metric.closedBall erratumLinfOne (1 / 4) :=
      Set.disjoint_right.mp erratumLinfRay_disjoint hu₀_S₂
    have hlim : erratumLinfRayF u₀ = Lp.const ∞ μ01 (φ u₀) := by
      rw [erratumLinfRayF_def, ite_eq_right hnot₀]
    rw [hlim]
    refine hconst_tend.congr' (hev.mono fun n hn ↦ ?_)
    have hnot : u n ∉ Metric.closedBall erratumLinfOne (1 / 4) :=
      Set.disjoint_right.mp erratumLinfRay_disjoint hn
    dsimp only
    rw [erratumLinfRayF_def, ite_eq_right hnot]

/-- Unbounded-ray `MainAssumptions` instance on `L^∞(0, 1)` with `u† = 1 ∉ closure (range G)`,
`f† = 0`, `ubar = 0`, `r = 1`, `a = 1`, and `DF = closedBall 1 (1 / 4) ∪ { t • G(1) | 0 ≤ t }`. -/
def erratumLinfRayAssumptions :
    MainAssumptions (X := Linf01) (Y := Linf01) (Z := L101) (Lp.dualOneEquiv ℝ μ01) :=
  let base := volterraExpMainAssumptions erratumLinfOne 0 one_pos (Submodule.zero_mem _)
  { G := base.G
    κ := base.κ
    isPositiveType_G := base.isPositiveType_G
    injective_G := base.injective_G
    unboundedInv_G := base.unboundedInv_G
    infiniteDim_X := base.infiniteDim_X
    preadjoint_G := base.preadjoint_G
    F := erratumLinfRayF
    DF := erratumLinfRayDF
    weakStarToWeakCont_F := weakStarToWeakSeqContOn_erratumLinfRayF
    seqWeakStarClosed_DF := isSeqWeakStarClosed_union (Lp.dualOneEquiv ℝ μ01)
      (isSeqWeakStarClosed_closedBall (Lp.dualOneEquiv ℝ μ01) erratumLinfOne (by norm_num))
      isSeqWeakStarClosed_erratumLinfRaySet
    r := 1
    r_pos := one_pos
    uDag := erratumLinfOne
    fDag := 0
    eq_u_dag := by
      rw [erratumLinfRayF_def,
        ite_eq_left (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4)),
        sub_self, map_zero]
    u_dag_mem_interior := (interior_mono Set.subset_union_left)
      (Metric.ball_subset_interior_closedBall
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
    ubar := 0
    ubar_mem_DF := Or.inr ⟨0, le_rfl, (zero_smul ℝ _).symm⟩
    ubar_mem_range := Submodule.zero_mem _
    a := 1
    cA := 1
    cB := 1
    c₀ := 1 / 10
    c₁ := 1 / 4
    a_pos := one_pos
    c_a_pos := one_pos
    c_a_le_c_b := le_rfl
    c₀_pos := by norm_num
    c₁_pos := by norm_num
    norm_sub_le_upper := fun u hu_DF hu_range hsmall ↦ by
      dsimp only [base] at hu_range hsmall ⊢
      rw [volterraExpMainAssumptions_G] at hu_range hsmall
      obtain ⟨t, _, rfl⟩ := erratumLinfRay_mem_ray_of_mem_DF_range hu_DF hu_range
      rw [volterraLinf.posTypeScaleNorm_neg zero_le_one, volterraLinf.posTypePow_one] at hsmall
      have hge := erratumLinfRay_volterraLinf_sub_ge t
      linarith
    lower_le_norm_sub := fun u hu_DF hu_range hsmall ↦ by
      dsimp only [base] at hu_range
      rw [volterraExpMainAssumptions_G] at hu_range
      obtain ⟨t, ht, rfl⟩ := erratumLinfRay_mem_ray_of_mem_DF_range hu_DF hu_range
      rw [erratumLinfRayF_of_mem_ray ht, sub_zero, norm_lp_const_top,
        abs_of_pos (by positivity)] at hsmall
      have hpos : (0 : ℝ) < (1 + t)⁻¹ := inv_pos.mpr (by linarith)
      linarith }

/-- Field equation `erratumLinfRayAssumptions.G = volterraLinf`. -/
@[simp]
theorem erratumLinfRayAssumptions_G :
    erratumLinfRayAssumptions.G = volterraLinf := by
  rw [erratumLinfRayAssumptions, volterraExpMainAssumptions_G]

/-- Field equation `erratumLinfRayAssumptions.F = erratumLinfRayF`. -/
@[simp]
theorem erratumLinfRayAssumptions_F :
    erratumLinfRayAssumptions.F = erratumLinfRayF := by
  rw [erratumLinfRayAssumptions]

/-- Field equation `erratumLinfRayAssumptions.DF = erratumLinfRayDF`. -/
@[simp]
theorem erratumLinfRayAssumptions_DF :
    erratumLinfRayAssumptions.DF = erratumLinfRayDF := by
  rw [erratumLinfRayAssumptions]

/-- Field equation `erratumLinfRayAssumptions.r = 1`. -/
@[simp]
theorem erratumLinfRayAssumptions_r :
    erratumLinfRayAssumptions.r = 1 := by
  rw [erratumLinfRayAssumptions]

/-- Field equation `erratumLinfRayAssumptions.uDag = erratumLinfOne`. -/
@[simp]
theorem erratumLinfRayAssumptions_u_dag :
    erratumLinfRayAssumptions.uDag = erratumLinfOne := by
  rw [erratumLinfRayAssumptions]

/-- Field equation `erratumLinfRayAssumptions.fDag = 0`. -/
@[simp]
theorem erratumLinfRayAssumptions_f_dag :
    erratumLinfRayAssumptions.fDag = 0 := by
  rw [erratumLinfRayAssumptions]

/-- Field equation `erratumLinfRayAssumptions.ubar = 0`. -/
@[simp]
theorem erratumLinfRayAssumptions_ubar :
    erratumLinfRayAssumptions.ubar = 0 := by
  rw [erratumLinfRayAssumptions]

/-- Field equation `erratumLinfRayAssumptions.a = 1`. -/
@[simp]
theorem erratumLinfRayAssumptions_a :
    erratumLinfRayAssumptions.a = 1 := by
  rw [erratumLinfRayAssumptions]

/-- Refutation of literal Theorem 5 (`upardel_esti`) without `u† ∈ closure (range G)`: in
`erratumLinfRayAssumptions`, no `K₁, α₀, δ₀ > 0` and bounded `f₁` on `(0, α₀]` satisfy the
error bound `‖u - u†‖ ≤ f₁ α + K₁ * (δ / α ^ (κ a))` across `0 < α ≤ α₀`, `0 < δ ≤ δ₀`, and
`fδ = 0 = f†`. -/
theorem erratumLinfRay_not_upardel_esti :
    ¬ ∃ K₁ α₀ δ₀ : ℝ, ∃ f₁ : ℝ → ℝ, 0 < K₁ ∧ 0 < α₀ ∧ 0 < δ₀ ∧
      (∃ M : ℝ, ∀ ⦃α : ℝ⦄, 0 < α → α ≤ α₀ → |f₁ α| ≤ M) ∧
      (∀ ⦃α δ : ℝ⦄ ⦃fδ u : Linf01⦄, 0 < α → α ≤ α₀ → 0 < δ → δ ≤ δ₀ →
        ‖fδ - erratumLinfRayAssumptions.fDag‖ ≤ δ →
        IsTikhonovMinimizer erratumLinfRayAssumptions.G erratumLinfRayAssumptions.F
          erratumLinfRayAssumptions.DF erratumLinfRayAssumptions.r α
          erratumLinfRayAssumptions.ubar fδ u →
          ‖u - erratumLinfRayAssumptions.uDag‖ ≤
            f₁ α + K₁ * (δ / α ^ (kappaParam erratumLinfRayAssumptions.r
              erratumLinfRayAssumptions.a * erratumLinfRayAssumptions.a))) := by
  classical
  rintro ⟨K₁, α₀, δ₀, f₁, hK₁, hα₀, hδ₀, ⟨M, hM⟩, hesti⟩
  let M₀ : ℝ := max M 0
  let T : ℝ := M₀ + K₁ + 3
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hT_gt : 3 ≤ T := by dsimp [T]; linarith
  have hden_pos : 0 < (1 + T) ^ 2 := by positivity
  let bound : ℝ := min α₀ (min (1 / 2) (min (Real.sqrt δ₀) ((1 + T) ^ 2)⁻¹))
  have hbound_pos : 0 < bound :=
    lt_min hα₀ (lt_min (by norm_num) (lt_min (Real.sqrt_pos.mpr hδ₀) (inv_pos.mpr hden_pos)))
  let α : ℝ := bound / 2
  have hα_pos : 0 < α := half_pos hbound_pos
  have hα_lt_bound : α < bound := half_lt_self hbound_pos
  have hα_le_α₀ : α ≤ α₀ := (hα_lt_bound.trans_le (min_le_left _ _)).le
  have hα_lt_half : α < 1 / 2 :=
    hα_lt_bound.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hα_lt_one : α < 1 := hα_lt_half.trans (by norm_num)
  have hα_lt_sqrt : α < Real.sqrt δ₀ :=
    hα_lt_bound.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_lt_inv : α < ((1 + T) ^ 2)⁻¹ :=
    hα_lt_bound.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let δ : ℝ := α ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hα_pos
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    calc δ = α ^ 2 := rfl
      _ ≤ (Real.sqrt δ₀) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_lt_sqrt.le 2
      _ = δ₀ := Real.sq_sqrt hδ₀.le
  obtain ⟨u, _, _, hu_min⟩ :=
    erratumLinfRayAssumptions.exists_tikhonovMinimizer hα_pos erratumLinfRayAssumptions.fDag
  have hu_DF : u ∈ erratumLinfRayAssumptions.DF := (isTikhonovMinimizer_iff.mp hu_min).1
  have hu_range : u ∈ LinearMap.range (erratumLinfRayAssumptions.G : Linf01 →ₗ[ℝ] Linf01) :=
    hu_min.mem_range erratumLinfRayAssumptions.injective_G erratumLinfRayAssumptions.r_pos hα_pos
      erratumLinfRayAssumptions.ubar_mem_DF erratumLinfRayAssumptions.ubar_mem_range
  rw [erratumLinfRayAssumptions_DF] at hu_DF
  rw [erratumLinfRayAssumptions_G] at hu_range
  obtain ⟨t, ht_nn, rfl⟩ := erratumLinfRay_mem_ray_of_mem_DF_range hu_DF hu_range
  let w : Linf01 := T • volterraLinf erratumLinfOne
  have hw_DF : w ∈ erratumLinfRayAssumptions.DF := by
    rw [erratumLinfRayAssumptions_DF, erratumLinfRayDF_def]
    exact Or.inr ⟨T, by linarith, rfl⟩
  have hopt := (isTikhonovMinimizer_iff.mp hu_min).2 w hw_DF
  have hpen : ∀ s : ℝ, 0 ≤ s →
      erratumLinfRayAssumptions.G.posTypeScaleNorm 1 (s • volterraLinf erratumLinfOne -
        erratumLinfRayAssumptions.ubar) = s := fun s hs ↦ by
    rw [erratumLinfRayAssumptions_G, erratumLinfRayAssumptions_ubar, sub_zero, ← map_smul,
      volterraLinf.posTypeScaleNorm_one_apply volterraLinf_injective, norm_smul,
      Real.norm_of_nonneg hs, norm_erratumLinfOne, mul_one]
  have hmis : ∀ s : ℝ, 0 ≤ s →
      ‖erratumLinfRayAssumptions.F (s • volterraLinf erratumLinfOne) -
        erratumLinfRayAssumptions.fDag‖ = 1 / 2 + (1 + s)⁻¹ := fun s hs ↦ by
    rw [erratumLinfRayAssumptions_F, erratumLinfRayAssumptions_f_dag, sub_zero,
      erratumLinfRayF_of_mem_ray hs, norm_lp_const_top]
    exact abs_of_pos (by positivity)
  have hu_sub_range : t • volterraLinf erratumLinfOne - erratumLinfRayAssumptions.ubar ∈
      LinearMap.range (erratumLinfRayAssumptions.G : Linf01 →ₗ[ℝ] Linf01) := by
    rw [erratumLinfRayAssumptions_G, erratumLinfRayAssumptions_ubar, sub_zero]
    exact ⟨t • erratumLinfOne, map_smul _ _ _⟩
  have hw_sub_range : w - erratumLinfRayAssumptions.ubar ∈
      LinearMap.range (erratumLinfRayAssumptions.G : Linf01 →ₗ[ℝ] Linf01) := by
    rw [erratumLinfRayAssumptions_G, erratumLinfRayAssumptions_ubar, sub_zero]
    exact ⟨T • erratumLinfOne, map_smul _ _ _⟩
  rw [tikhonovFunctional_of_mem hα_pos.le hu_sub_range,
    tikhonovFunctional_of_mem hα_pos.le hw_sub_range, erratumLinfRayAssumptions_r,
    Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
    hmis t ht_nn, hmis T (by linarith), hpen t ht_nn, hpen T (by linarith),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hopt
  have hT_le_t : T ≤ t := by
    by_contra ht_lt
    push Not at ht_lt
    have hdiff_pos : 0 < T - t := sub_pos.mpr ht_lt
    have hprod_lt : (1 + t) * (1 + T) < (1 + T) ^ 2 := by
      have : (1 + t) * (1 + T) < (1 + T) * (1 + T) := by nlinarith
      simpa only [sq] using this
    have h1t_pos : 0 < 1 + t := by linarith
    have h1T_pos : 0 < 1 + T := by linarith
    have hinv_diff : (1 + t)⁻¹ - (1 + T)⁻¹ = (T - t) / ((1 + t) * (1 + T)) := by
      field_simp; ring
    have hgt1 : (T - t) / (1 + T) ^ 2 < (T - t) / ((1 + t) * (1 + T)) :=
      div_lt_div_of_pos_left hdiff_pos (mul_pos h1t_pos h1T_pos) hprod_lt
    have hgt2 : α * (T - t) < (T - t) / (1 + T) ^ 2 := by
      rw [div_eq_mul_inv, mul_comm (T - t)]
      exact mul_lt_mul_of_pos_right hα_lt_inv hdiff_pos
    linarith
  have hnorm_ge :
      M₀ + K₁ + 2 ≤ ‖t • volterraLinf erratumLinfOne - erratumLinfRayAssumptions.uDag‖ := by
    rw [erratumLinfRayAssumptions_u_dag]
    have htv : ‖t • volterraLinf erratumLinfOne‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_nn, norm_volterraLinf_erratumLinfOne, mul_one]
    have htri := norm_sub_norm_le (t • volterraLinf erratumLinfOne) erratumLinfOne
    rw [htv, norm_erratumLinfOne] at htri
    dsimp [T] at hT_le_t
    linarith
  have hκa : kappaParam erratumLinfRayAssumptions.r erratumLinfRayAssumptions.a *
      erratumLinfRayAssumptions.a = 1 / 2 := by
    rw [erratumLinfRayAssumptions_r, erratumLinfRayAssumptions_a, kappaParam_def]
    norm_num
  have hup := hesti hα_pos hα_le_α₀ hδ_pos hδ_le_δ₀ (by simpa using hδ_pos.le) hu_min
  rw [hκa] at hup
  have hf₁_le : f₁ α ≤ M₀ := (le_abs_self _).trans ((hM hα_pos hα_le_α₀).trans (le_max_left _ _))
  have hstab_le : δ / α ^ (1 / 2 : ℝ) ≤ 1 := by
    have hdiv : δ / α ^ (1 / 2 : ℝ) ≤ α := by
      have h12 : α ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) = α := by
        rw [← Real.rpow_add hα_pos]; norm_num
      have hle_one : α ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one hα_pos.le hα_lt_one.le (by norm_num)
      have hle_sqrt : α ≤ α ^ (1 / 2 : ℝ) := by
        calc α = α ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) := h12.symm
          _ ≤ 1 * α ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hle_one (Real.rpow_nonneg hα_pos.le _)
          _ = α ^ (1 / 2 : ℝ) := one_mul _
      have : α ^ 2 ≤ α * α ^ (1 / 2 : ℝ) := by
        calc α ^ 2 = α * α := sq α
          _ ≤ α * α ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hle_sqrt hα_pos.le
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hα_pos (1 / 2 : ℝ))).mpr this
    exact hdiv.trans hα_lt_one.le
  have hK_le : K₁ * (δ / α ^ (1 / 2 : ℝ)) ≤ K₁ := mul_le_of_le_one_right hK₁.le hstab_le
  linarith

end NonDenseRangeErratum

end Papers.arxiv_2305_00232
