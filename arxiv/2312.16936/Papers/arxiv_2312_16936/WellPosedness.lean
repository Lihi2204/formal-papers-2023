module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Davide Evangelista, Stefano
   Aleotti, Marco Donatelli, Elena Loli Piccolomini, Wenbin Li, "A Data-Dependent Regularization
   Method Based on the Graph Laplacian", arXiv:2312.16936v2 (arXiv:2312.16936),
   https://arxiv.org/abs/2312.16936, DOI: https://doi.org/10.1137/23m162750x, SIAM Journal on
   Scientific Computing. Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16936.Basic

import Mathlib.Tactic.Positivity

/-!
# Coercivity, Existence, Well-Posedness, and Uniqueness for `graphLa+Ψ`

This module establishes the relabeling invariance of the measure-weighted graph Laplacian,
structural properties of the `graphLa+Ψ` penalty term, subspace coercivity and
cocompact/sequential coercivity of the `graphLa+Ψ` objective functional, existence of
graph-minimizing solutions and variational minimizers, uniqueness under injectivity of the
forward operator, and sharpness counterexamples without injectivity for Davide Bianchi, Davide
Evangelista, Stefano Aleotti, Marco Donatelli, Elena Loli Piccolomini, and Wenbin Li,
*A Data-Dependent Regularization Method Based on the Graph Laplacian*, `arXiv:2312.16936v2`
(`arXiv:2312.16936`), under standard Lean axioms.

## Main declarations

- **Relabeling invariance and regularizer structure**:
  `graphLaplacianL1_reindex`, `norm_graphLaplacianL1_reindex`, `abs_inducedLaplacianL1_apply`,
  `abs_inducedLaplacianL1_apply_le`, `graphLaRegTerm_eq_zero_iff`,
  `graphLaRegTerm_eq_zero_iff_reachable`.
- **Graph-minimizing solutions and ground-truth comparison**:
  `isGraphMinimizingSol_iff_eq_of_injective`, `exists_gt_not_isGraphMinimizingSol`.
- **Subspace lower bounds and coercivity of the `graphLa+Ψ` objective**:
  `l1VecNorm`, `exists_pos_mul_l1VecNorm_le_inducedLaplacianL1`,
  `exists_pos_le_sInf_inducedLaplacianL1_div_l1VecNorm`,
  `exists_pos_mul_norm_le_on_invariantNullSpace`,
  `exists_pos_le_sInf_norm_apply_div_on_invariantNullSpace`,
  `mul_l1VecNorm_proj_orthogonal_le_graphLaFunctional`,
  `mul_sq_proj_invariantNullSpace_le_graphLaFunctional_add`,
  `lem_coercivity_at`, `lem_coercivity`, `rem_unchanged_coercivity`, `lem_coercivity_lp`.
- **Existence, well-posedness, uniqueness, and non-uniqueness without injectivity**:
  `prop_existence_min`, `prop_well_posedness_at`, `prop_well_posedness`, `prop_well_posedness_lp`,
  `isGraphMinimizingSol_unique`, `cor_uniqueness_graphMinimizingSol`,
  `graphLaFunctional_midpoint_le`, `graphLaFunctional_minimizer_unique`,
  `cor_uniqueness_variational`, `cor_uniqueness_variational_lp`,
  `rem_nonuniqueness_without_injectivity`.

## Source correspondence

From `arXiv:2312.16936` (`revised2_graphLa+.tex`, `arXiv:2312.16936v2`):
- Relabeling invariance (`SECTION_the_model_setting.tex:52`):
  `graphLaplacianL1_reindex`, `norm_graphLaplacianL1_reindex`.
- `\label{eq:Lap_inequality}` and $\ell^r$ regularizer discussion
  (`SECTION_regularization.tex:48-58`): `abs_inducedLaplacianL1_apply`,
  `abs_inducedLaplacianL1_apply_le`, `graphLaRegTerm_eq_zero_iff`,
  `graphLaRegTerm_eq_zero_iff_reachable`, `lem_coercivity_lp`, `prop_well_posedness_lp`.
- Remark 3.6 (`SECTION_regularization.tex:93-95`):
  `isGraphMinimizingSol_iff_eq_of_injective`, `exists_gt_not_isGraphMinimizingSol`.
- `\label{lem:coercivity}` (`SECTION_appendix.tex:27-61`, equations
  `\label{eq:lem:coercivity:1}`–`\label{eq:lem:coercivity:4}`) and `\label{rem:unchanged}`
  (`SECTION_appendix.tex:63-65`): `l1VecNorm`, `exists_pos_mul_l1VecNorm_le_inducedLaplacianL1`,
  `exists_pos_le_sInf_inducedLaplacianL1_div_l1VecNorm`,
  `exists_pos_mul_norm_le_on_invariantNullSpace`,
  `exists_pos_le_sInf_norm_apply_div_on_invariantNullSpace`,
  `mul_l1VecNorm_proj_orthogonal_le_graphLaFunctional`,
  `mul_sq_proj_invariantNullSpace_le_graphLaFunctional_add`,
  `lem_coercivity_at`, `lem_coercivity`, `rem_unchanged_coercivity`.
- `\label{prop:existence_min}` (`SECTION_regularization.tex:134-139`, proof
  `SECTION_appendix.tex:72-102`): `prop_existence_min`.
- `\label{prop:well-posedness}` (`SECTION_regularization.tex:141-146`, proof
  `SECTION_appendix.tex:106-110`): `prop_well_posedness_at`, `prop_well_posedness`,
  `prop_well_posedness_lp`.
- `\label{cor:uniqueness}` (`SECTION_regularization.tex:147-152`, proof
  `SECTION_appendix.tex:113-117`): `isGraphMinimizingSol_unique`,
  `cor_uniqueness_graphMinimizingSol`, `graphLaFunctional_midpoint_le`,
  `graphLaFunctional_minimizer_unique`, `cor_uniqueness_variational`,
  `cor_uniqueness_variational_lp`.
- Remark 3.14 (`SECTION_regularization.tex:153-155`): `rem_nonuniqueness_without_injectivity`.

## Formalization Notes

None in this module (in `mul_sq_proj_invariantNullSpace_le_graphLaFunctional_add` we state the
exact homogeneous factor $\gamma_2^2 / 4$ corresponding to $\|K v\|_2 \ge \gamma_2 \|v\|_2$).
-/

public section

namespace Papers.arxiv_2312_16936

open Filter Set Topology WeightedGraph
open scoped ENNReal NNReal

/-! ### 1. Relabeling Invariance and Regularizer Properties -/

section RelabelingAndRegularizer

variable {P P' : Type*} [Fintype P] [Fintype P']

/-- Equivariance of the measure-weighted graph Laplacian $\Delta : \ell^2(P) \to \ell^1(P)$ under
any bijection $e : P \simeq P'$ of the finite vertex set: relabeling weights, vertex measures, and
signal coordinates commutes with evaluating $\Delta$. -/
theorem graphLaplacianL1_reindex (e : P ≃ P') (w : P → P → ℝ) (μ : P → ℝ)
    (x : EuclideanSpace ℝ P) (p' : P') :
    graphLaplacianL1 (fun p₁ p₂ ↦ w (e.symm p₁) (e.symm p₂)) (fun p₁ ↦ μ (e.symm p₁))
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) p' =
      graphLaplacianL1 w μ x (e.symm p') := by
  rw [graphLaplacianL1_apply_eq_sum, graphLaplacianL1_apply_eq_sum]
  congr 1
  have hsum :
      ∑ q' : P', w (e.symm p') (e.symm q') *
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x p' -
            LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x q') =
        ∑ q' : P', w (e.symm p') (e.symm q') * (x (e.symm p') - x (e.symm q')) :=
    Finset.sum_congr rfl fun q' _ ↦ by simp [LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [hsum]
  exact e.symm.sum_comp fun q ↦ w (e.symm p') q * (x (e.symm p') - x q)

/-- Invariance of the $\ell^1$ graph-Laplacian seminorm $\|\Delta x\|_1$ under arbitrary
relabelings $e : P \simeq P'$ of the finite vertex set. -/
theorem norm_graphLaplacianL1_reindex (e : P ≃ P') (w : P → P → ℝ) (μ : P → ℝ)
    (x : EuclideanSpace ℝ P) :
    ‖graphLaplacianL1 (fun p' q' ↦ w (e.symm p') (e.symm q')) (fun p' ↦ μ (e.symm p'))
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x)‖ = ‖graphLaplacianL1 w μ x‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  have hcongr :
      ∑ p' : P', ‖graphLaplacianL1 (fun p₁ p₂ ↦ w (e.symm p₁) (e.symm p₂))
        (fun p₁ ↦ μ (e.symm p₁)) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) p'‖ =
      ∑ p' : P', ‖graphLaplacianL1 w μ x (e.symm p')‖ :=
    Finset.sum_congr rfl fun p' _ ↦ by rw [graphLaplacianL1_reindex]
  rw [hcongr]
  exact e.symm.sum_comp fun p ↦ ‖graphLaplacianL1 w μ x p‖

/-- Pointwise modulus identity for the signal-induced graph Laplacian under a positive node
measure $\mu_z > 0$:
$|(\Delta_z x)(p)| = \mu_z(p)^{-1} \left|\sum_{q \in P} w_z(p, q)\,(x(p) - x(q))\right|$. -/
theorem abs_inducedLaplacianL1_apply (wd : P → P → ℝ) (hi : ℝ → ℝ)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    (z x : EuclideanSpace ℝ P) (p : P) :
    |inducedLaplacianL1 wd hi μ z x p| =
      (μ z p)⁻¹ * |∑ q : P, inducedWeight wd hi z p q * (x p - x q)| := by
  rw [inducedLaplacianL1_apply_eq_sum, abs_mul,
    abs_of_pos (inv_pos.mpr ((isInducedNodeMeasure_iff μ).mp hμ z p))]

/-- Pointwise triangle-inequality upper bound on $|(\Delta_z x)(p)|$ in terms of weighted
intensity jumps $w_z(p, q)\,|x(p) - x(q)|$. -/
theorem abs_inducedLaplacianL1_apply_le {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ) (z x : EuclideanSpace ℝ P) (p : P) :
    |inducedLaplacianL1 wd hi μ z x p| ≤
      (μ z p)⁻¹ * ∑ q : P, inducedWeight wd hi z p q * |x p - x q| := by
  rw [abs_inducedLaplacianL1_apply wd hi hμ z x p]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
    (inv_nonneg.mpr ((isInducedNodeMeasure_iff μ).mp hμ z p).le)
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [abs_mul, abs_of_nonneg ((isGraphWeight_inducedWeight hwd hhi z).nonneg p q)]

/-- The data-dependent $\ell^1$ graph-Laplacian penalty $\mathcal{R}(x; z) = \|\Delta_z x\|_1$
vanishes if and only if $x$ takes equal values across every positively weighted edge
$w_z(p, q) > 0$. -/
theorem graphLaRegTerm_eq_zero_iff {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ) (z x : EuclideanSpace ℝ P) :
    graphLaRegTerm wd hi μ z x = 0 ↔
      ∀ p q : P, 0 < inducedWeight wd hi z p q → x p = x q := by
  rw [graphLaRegTerm_apply, norm_eq_zero, inducedLaplacianL1_def, ← ContinuousLinearMap.coe_coe,
    ← LinearMap.mem_ker, mem_ker_graphLaplacianL1_iff]
  exact measureLaplacian_eq_zero_iff_eq_of_pos (isGraphWeight_inducedWeight hwd hhi z)
    ((isInducedNodeMeasure_iff μ).mp hμ z) (WithLp.ofLp x)

/-- Connected-component characterization of regularizer vanishing: $\mathcal{R}(x; z) = 0$ if and
only if $x$ is constant on every connected component of the support graph of $w_z$. -/
theorem graphLaRegTerm_eq_zero_iff_reachable {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ) (z x : EuclideanSpace ℝ P) :
    graphLaRegTerm wd hi μ z x = 0 ↔
      ∀ p q : P,
        (supportGraph (inducedWeight wd hi z) (isGraphWeight_inducedWeight hwd hhi z)).Reachable
          p q → x p = x q := by
  rw [graphLaRegTerm_apply, norm_eq_zero, inducedLaplacianL1_def, ← ContinuousLinearMap.coe_coe,
    ← LinearMap.mem_ker, mem_ker_graphLaplacianL1_iff]
  exact measureLaplacian_eq_zero_iff_eq_of_reachable (isGraphWeight_inducedWeight hwd hhi z)
    ((isInducedNodeMeasure_iff μ).mp hμ z) (WithLp.ofLp x)

end RelabelingAndRegularizer

/-! ### 2. Graph-Minimizing Solutions vs. Ground-Truth Signals -/

section GroundTruthComparison

/-- When the forward operator $K$ is injective and $K x_{\mathrm{gt}} = y$, a vector
$x_{\mathrm{sol}}$ is a graph-minimizing solution if and only if $x_{\mathrm{sol}} =
x_{\mathrm{gt}}$. -/
theorem isGraphMinimizingSol_iff_eq_of_injective {P Y : Type*} [Fintype P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : EuclideanSpace ℝ P →L[ℝ] Y}
    (hK : Function.Injective K) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) {y : Y}
    {x_gt : EuclideanSpace ℝ P} (hx_gt : K x_gt = y) (x_sol : EuclideanSpace ℝ P) :
    IsGraphMinimizingSol K wd hi μ x₀ y x_sol ↔ x_sol = x_gt := by
  rw [isGraphMinimizingSol_iff]
  refine ⟨fun h ↦ hK (h.1.trans hx_gt.symm), ?_⟩
  rintro rfl
  exact ⟨hx_gt, fun x hx ↦ by rw [hK (hx.trans hx_gt.symm)]⟩

private noncomputable def twoNodeSumOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun x := x 0 + x 1
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring }

private def twoNodeCompleteWeight (p q : Fin 2) : ℝ := if p = q then 0 else 1

private lemma isGraphWeight_twoNodeCompleteWeight : IsGraphWeight twoNodeCompleteWeight := by
  rw [isGraphWeight_iff]
  refine ⟨fun p q ↦ by simp only [twoNodeCompleteWeight]; split_ifs <;> norm_num,
    fun p q ↦ by simp only [twoNodeCompleteWeight, eq_comm],
    fun p ↦ by simp [twoNodeCompleteWeight], fun _ ↦ Summable.of_finite⟩

/-- When $K$ is not injective, an exact ground-truth solution $x_{\mathrm{gt}}$ satisfying
$K x_{\mathrm{gt}} = y$ need not be a graph-minimizing solution, even when all standing graph and
null-space hypotheses hold. -/
theorem exists_gt_not_isGraphMinimizingSol :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (wd : Fin 2 → Fin 2 → ℝ) (hi : ℝ → ℝ)
      (μ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (x₀ x_gt x_sol : EuclideanSpace ℝ (Fin 2)) (y : ℝ),
      ¬ Function.Injective K ∧ IsGraphWeight wd ∧ (∀ t, 0 ≤ hi t) ∧
      IsInducedNodeMeasure μ ∧ NullIntersection K wd hi μ x₀ ∧ KernelMeasureLipschitz hi μ ∧
      K x_gt = y ∧ IsGraphMinimizingSol K wd hi μ x₀ y x_sol ∧
      ¬ IsGraphMinimizingSol K wd hi μ x₀ y x_gt := by
  let K := twoNodeSumOp
  let wd := twoNodeCompleteWeight
  let hi : ℝ → ℝ := fun _ ↦ 1
  let μ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x_gt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let x_sol : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hK_apply : ∀ x : EuclideanSpace ℝ (Fin 2), K x = x 0 + x 1 := fun _ ↦ rfl
  have hwd : IsGraphWeight wd := isGraphWeight_twoNodeCompleteWeight
  have hhi : ∀ t, 0 ≤ hi t := fun _ ↦ zero_le_one
  have hμ : IsInducedNodeMeasure μ :=
    (isInducedNodeMeasure_iff μ).mpr fun _ _ ↦ zero_lt_one
  have hx_gt_sol : K x_gt = 2 := by simp [hK_apply, x_gt]
  have hx_sol_sol : K x_sol = 2 := by simp [hK_apply, x_sol]; norm_num
  have hΔ_sol : ‖inducedLaplacianL1 wd hi μ x₀ x_sol‖ = 0 := by
    have hzero : graphLaRegTerm wd hi μ x₀ x_sol = 0 := by
      rw [graphLaRegTerm_eq_zero_iff hwd hhi hμ]
      intro p q _; fin_cases p <;> fin_cases q <;> simp [x_sol]
    simpa only [graphLaRegTerm_apply] using hzero
  have hΔ_gt : ‖inducedLaplacianL1 wd hi μ x₀ x_gt‖ = 4 := by
    rw [norm_inducedLaplacianL1_apply, Fin.sum_univ_two, measureLaplacian_eq_inv_mul_sum,
      measureLaplacian_eq_inv_mul_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [wd, twoNodeCompleteWeight, hi, μ, x_gt]; norm_num
  refine ⟨K, wd, hi, μ, x₀, x_gt, x_sol, 2, ?_, hwd, hhi, hμ, ?_, ?_, hx_gt_sol, ?_, ?_⟩
  · intro hinj
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (hinj (hx_gt_sol.trans hx_sol_sol.symm))
    simp [x_gt, x_sol] at h0
  · rw [nullIntersection_iff, Submodule.eq_bot_iff]
    intro u hu
    rcases Submodule.mem_inf.mp hu with ⟨huK, huV⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hK_apply] at huK
    rw [mem_invariantNullSpace_iff, ← norm_eq_zero, ← graphLaRegTerm_apply,
      graphLaRegTerm_eq_zero_iff hwd hhi hμ] at huV
    have h01 : u 0 = u 1 := huV 0 1 (by simp [wd, twoNodeCompleteWeight, hi])
    ext i; fin_cases i <;> simp <;> linarith
  · rw [kernelMeasureLipschitz_iff]
    exact ⟨⟨0, LipschitzWith.const 1⟩, fun _ ↦ ⟨0, LipschitzWith.const 1⟩⟩
  · rw [isGraphMinimizingSol_iff]
    exact ⟨hx_sol_sol, fun x _ ↦ by rw [hΔ_sol]; exact norm_nonneg _⟩
  · rw [isGraphMinimizingSol_iff]
    rintro ⟨-, hmin⟩
    linarith [hmin x_sol hx_sol_sol]

end GroundTruthComparison

/-! ### 3. Subspace Lower Bounds and Coercivity of the `graphLa+Ψ` Objective -/

section Coercivity

variable {Θ_space P Y : Type*} [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Auxiliary $\ell^1$ vector norm $\|x\|_1 = \sum_{p \in P} |x(p)|$ on `EuclideanSpace ℝ P`. -/
noncomputable def l1VecNorm (x : EuclideanSpace ℝ P) : ℝ :=
  ‖WithLp.toLp 1 (WithLp.ofLp x)‖

theorem l1VecNorm_def :
    l1VecNorm = fun x : EuclideanSpace ℝ P ↦ ‖WithLp.toLp 1 (WithLp.ofLp x)‖ := by rfl

@[simp, grind =]
theorem l1VecNorm_apply (x : EuclideanSpace ℝ P) :
    l1VecNorm x = ‖WithLp.toLp 1 (WithLp.ofLp x)‖ := by rfl

theorem l1VecNorm_eq_sum (x : EuclideanSpace ℝ P) : l1VecNorm x = ∑ p : P, |x p| := by
  rw [l1VecNorm_apply, PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun p _ ↦ Real.norm_eq_abs (x p)

theorem l1VecNorm_nonneg (x : EuclideanSpace ℝ P) : 0 ≤ l1VecNorm x := by
  rw [l1VecNorm_apply]; exact norm_nonneg _

theorem l1VecNorm_eq_zero_iff (x : EuclideanSpace ℝ P) : l1VecNorm x = 0 ↔ x = 0 := by
  simp

theorem l1VecNorm_pos_iff (x : EuclideanSpace ℝ P) : 0 < l1VecNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (l1VecNorm_nonneg x), ne_comm, Ne, l1VecNorm_eq_zero_iff]

theorem l1VecNorm_le_card_mul_norm (x : EuclideanSpace ℝ P) :
    l1VecNorm x ≤ (Fintype.card P : ℝ) * ‖x‖ := by
  rw [l1VecNorm_eq_sum]
  calc ∑ p : P, |x p| ≤ ∑ _ : P, ‖x‖ :=
        Finset.sum_le_sum fun p _ ↦ by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x p
    _ = (Fintype.card P : ℝ) * ‖x‖ := by simp

/-- Subspace coercivity of the signal-induced graph Laplacian $\Delta_z$ on $V^\perp$ in the
$\ell^1$ norm: under `NullStability wd hi z x₀`, there exists $\gamma_1 > 0$ such that
$\gamma_1 \|u\|_1 \le \|\Delta_z u\|_1$ for every $u \in V^\perp$. -/
theorem exists_pos_mul_l1VecNorm_le_inducedLaplacianL1 {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ) {z x₀ : EuclideanSpace ℝ P} (hnull : NullStability wd hi z x₀) :
    ∃ γ₁ > 0, ∀ u ∈ (invariantNullSpace wd hi μ x₀)ᗮ,
      γ₁ * l1VecNorm u ≤ ‖inducedLaplacianL1 wd hi μ z u‖ := by
  let D := inducedLaplacianL1 wd hi μ z
  let V := invariantNullSpace wd hi μ x₀
  have hdisj : LinearMap.ker (D : EuclideanSpace ℝ P →ₗ[ℝ] PiLp 1 (fun _ : P ↦ ℝ)) ⊓ Vᗮ = ⊥ := by
    rw [lem_null_stability hwd hhi hμ hnull]; exact Submodule.inf_orthogonal_eq_bot V
  obtain ⟨γ, hγ_pos, hγ⟩ := D.exists_pos_mul_norm_le_of_disjoint_ker hdisj
  have hc_pos : (0 : ℝ) < (Fintype.card P : ℝ) + 1 := by positivity
  refine ⟨γ / ((Fintype.card P : ℝ) + 1), div_pos hγ_pos hc_pos, fun u hu ↦ ?_⟩
  have hl1 : l1VecNorm u ≤ ((Fintype.card P : ℝ) + 1) * ‖u‖ :=
    (l1VecNorm_le_card_mul_norm u).trans (by linarith [norm_nonneg u])
  calc (γ / ((Fintype.card P : ℝ) + 1)) * l1VecNorm u
      ≤ (γ / ((Fintype.card P : ℝ) + 1)) * (((Fintype.card P : ℝ) + 1) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hl1 (div_nonneg hγ_pos.le hc_pos.le)
    _ = γ * ‖u‖ := by field_simp [hc_pos.ne']
    _ ≤ ‖D u‖ := hγ u hu

/-- Infimum-quotient form of subspace coercivity on $V^\perp$: whenever $V^\perp \ne \{0\}$,
$\inf_{u \in V^\perp \setminus \{0\}} (\|\Delta_z u\|_1 / \|u\|_1) \ge \gamma_1 > 0$. -/
theorem exists_pos_le_sInf_inducedLaplacianL1_div_l1VecNorm {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {z x₀ : EuclideanSpace ℝ P} (hnull : NullStability wd hi z x₀)
    (hV : (invariantNullSpace wd hi μ x₀)ᗮ ≠ ⊥) :
    ∃ γ₁ > 0, γ₁ ≤ sInf ((fun u ↦ ‖inducedLaplacianL1 wd hi μ z u‖ / l1VecNorm u) ''
      {u ∈ (invariantNullSpace wd hi μ x₀)ᗮ | u ≠ 0}) := by
  obtain ⟨γ₁, hγ₁_pos, hγ₁⟩ := exists_pos_mul_l1VecNorm_le_inducedLaplacianL1 hwd hhi hμ hnull
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  refine ⟨γ₁, hγ₁_pos, le_csInf ⟨‖inducedLaplacianL1 wd hi μ z u₀‖ / l1VecNorm u₀,
    u₀, ⟨hu₀_mem, hu₀_ne⟩, rfl⟩ ?_⟩
  rintro _ ⟨u, ⟨hu_mem, hu_ne⟩, rfl⟩
  rw [le_div_iff₀ ((l1VecNorm_pos_iff u).mpr hu_ne)]
  exact hγ₁ u hu_mem

/-- Subspace coercivity of the forward operator $K$ on the invariant null space $V$: under
`NullIntersection K wd hi μ x₀`, there exists $\gamma_2 > 0$ such that
$\gamma_2 \|v\|_2 \le \|K v\|_2$ for all $v \in V$. -/
theorem exists_pos_mul_norm_le_on_invariantNullSpace {K : EuclideanSpace ℝ P →L[ℝ] Y}
    {wd : P → P → ℝ} {hi : ℝ → ℝ} {μ : EuclideanSpace ℝ P → P → ℝ} {x₀ : EuclideanSpace ℝ P}
    (hinter : NullIntersection K wd hi μ x₀) :
    ∃ γ₂ > 0, ∀ v ∈ invariantNullSpace wd hi μ x₀, γ₂ * ‖v‖ ≤ ‖K v‖ :=
  K.exists_pos_mul_norm_le_of_disjoint_ker ((nullIntersection_iff K wd hi μ x₀).mp hinter)

/-- Infimum-quotient form of forward-operator coercivity on $V$: whenever $V \ne \{0\}$,
$\inf_{v \in V \setminus \{0\}} (\|K v\|_2 / \|v\|_2) \ge \gamma_2 > 0$. -/
theorem exists_pos_le_sInf_norm_apply_div_on_invariantNullSpace {K : EuclideanSpace ℝ P →L[ℝ] Y}
    {wd : P → P → ℝ} {hi : ℝ → ℝ} {μ : EuclideanSpace ℝ P → P → ℝ} {x₀ : EuclideanSpace ℝ P}
    (hinter : NullIntersection K wd hi μ x₀) (hV : invariantNullSpace wd hi μ x₀ ≠ ⊥) :
    ∃ γ₂ > 0, γ₂ ≤ sInf ((fun v ↦ ‖K v‖ / ‖v‖) ''
      {v ∈ invariantNullSpace wd hi μ x₀ | v ≠ 0}) := by
  obtain ⟨γ₂, hγ₂_pos, hγ₂⟩ := exists_pos_mul_norm_le_on_invariantNullSpace hinter
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  refine ⟨γ₂, hγ₂_pos, le_csInf ⟨‖K v₀‖ / ‖v₀‖, v₀, ⟨hv₀_mem, hv₀_ne⟩, rfl⟩ ?_⟩
  rintro _ ⟨v, ⟨hv_mem, hv_ne⟩, rfl⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hv_ne)]
  exact hγ₂ v hv_mem

/-- Orthogonal-projection penalty lower bound for the `graphLa+Ψ` objective: whenever
$\ker(\Delta_z) = V$ and $\gamma_1 \|u\|_1 \le \|\Delta_z u\|_1$ on $V^\perp$, for $\alpha \ge 0$
we have $\alpha \gamma_1 \|\pi_\perp x\|_1 \le \Gamma(x)$. -/
theorem mul_l1VecNorm_proj_orthogonal_le_graphLaFunctional (K : EuclideanSpace ℝ P →L[ℝ] Y)
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {z x₀ : EuclideanSpace ℝ P} (hnull : NullStability wd hi z x₀) (y_δ : Y)
    {α γ₁ : ℝ} (hα : 0 ≤ α) (hγ₁ : ∀ u ∈ (invariantNullSpace wd hi μ x₀)ᗮ,
      γ₁ * l1VecNorm u ≤ ‖inducedLaplacianL1 wd hi μ z u‖)
    (x : EuclideanSpace ℝ P) :
    α * (γ₁ * l1VecNorm ((invariantNullSpace wd hi μ x₀)ᗮ.starProjection x)) ≤
      graphLaFunctional K wd hi μ z y_δ α x := by
  let V := invariantNullSpace wd hi μ x₀
  have hv_ker : inducedLaplacianL1 wd hi μ z (V.starProjection x) = 0 := by
    refine LinearMap.mem_ker.mp ?_
    rw [lem_null_stability hwd hhi hμ hnull]
    exact V.starProjection_apply_mem x
  have hproj_eq : inducedLaplacianL1 wd hi μ z x =
      inducedLaplacianL1 wd hi μ z (Vᗮ.starProjection x) := by
    conv_lhs => rw [← V.starProjection_add_starProjection_orthogonal x]
    rw [map_add, hv_ker, zero_add]
  rw [graphLaFunctional_apply, hproj_eq]
  have hstep := mul_le_mul_of_nonneg_left
    (hγ₁ (Vᗮ.starProjection x) (Vᗮ.starProjection_apply_mem x)) hα
  have hfid : 0 ≤ (1 / 2 : ℝ) * ‖K x - y_δ‖ ^ 2 := by positivity
  linarith

/-- Null-space projection fidelity lower bound for the `graphLa+Ψ` objective: whenever
$\gamma_2 \|v\|_2 \le \|K v\|_2$ on $V$ with $\gamma_2 \ge 0$ and $\alpha \ge 0$,
$(\gamma_2^2 / 4) \|\pi x\|_2^2 \le \Gamma(x) + \frac{1}{2}\|K \pi_\perp x - y^\delta\|_2^2$. -/
theorem mul_sq_proj_invariantNullSpace_le_graphLaFunctional_add (K : EuclideanSpace ℝ P →L[ℝ] Y)
    (wd : P → P → ℝ) (hi : ℝ → ℝ) (μ : EuclideanSpace ℝ P → P → ℝ)
    (z x₀ : EuclideanSpace ℝ P) (y_δ : Y) {α γ₂ : ℝ} (hα : 0 ≤ α) (hγ₂_nonneg : 0 ≤ γ₂)
    (hγ₂ : ∀ v ∈ invariantNullSpace wd hi μ x₀, γ₂ * ‖v‖ ≤ ‖K v‖) (x : EuclideanSpace ℝ P) :
    (γ₂ ^ 2 / 4) * ‖(invariantNullSpace wd hi μ x₀).starProjection x‖ ^ 2 ≤
      graphLaFunctional K wd hi μ z y_δ α x +
        (1 / 2 : ℝ) * ‖K ((invariantNullSpace wd hi μ x₀)ᗮ.starProjection x) - y_δ‖ ^ 2 := by
  let V := invariantNullSpace wd hi μ x₀
  let u := V.starProjection x
  let w := Vᗮ.starProjection x
  have hKu_norm : ‖K u‖ ≤ ‖K x - y_δ‖ + ‖K w - y_δ‖ := by
    have hsum : K u + K w = K x := by
      rw [← map_add, V.starProjection_add_starProjection_orthogonal x]
    have hdiff : K u = (K x - y_δ) - (K w - y_δ) := by rw [eq_sub_of_add_eq hsum]; abel
    rw [hdiff]; exact norm_sub_le _ _
  have hKu_sq : ‖K u‖ ^ 2 ≤ 2 * ‖K x - y_δ‖ ^ 2 + 2 * ‖K w - y_δ‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hKu_norm 2
    nlinarith [sq_nonneg (‖K x - y_δ‖ - ‖K w - y_δ‖)]
  have hγu_sq : (γ₂ * ‖u‖) ^ 2 ≤ ‖K u‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ₂_nonneg (norm_nonneg u))
      (hγ₂ u (V.starProjection_apply_mem x)) 2
  rw [graphLaFunctional_apply]
  nlinarith [mul_nonneg hα (norm_nonneg (inducedLaplacianL1 wd hi μ z x))]

/-- Coercivity of the `graphLa+Ψ` objective at any reference signal $z$ satisfying
`NullStability wd hi z x₀`, both along `Filter.cocompact` and along norm-divergent sequences. -/
theorem lem_coercivity_at (K : EuclideanSpace ℝ P →L[ℝ] Y) {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {z x₀ : EuclideanSpace ℝ P} (hnull : NullStability wd hi z x₀)
    (hinter : NullIntersection K wd hi μ x₀) (y_δ : Y) {α : ℝ} (hα : 0 < α) :
    Tendsto (graphLaFunctional K wd hi μ z y_δ α) (cocompact (EuclideanSpace ℝ P)) atTop ∧
      ∀ x : ℕ → EuclideanSpace ℝ P, Tendsto (fun j ↦ ‖x j‖) atTop atTop →
        Tendsto (fun j ↦ graphLaFunctional K wd hi μ z y_δ α (x j)) atTop atTop := by
  have hker :
      LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) ⊓
        LinearMap.ker (inducedLaplacianL1 wd hi μ z).toLinearMap = ⊥ := by
    rw [lem_null_stability hwd hhi hμ hnull]; exact (nullIntersection_iff K wd hi μ x₀).mp hinter
  rw [graphLaFunctional_def]
  exact ⟨K.tendsto_variationalTikhonovObj_cocompact y_δ hker hα,
    fun _ hx ↦ K.tendsto_variationalTikhonovObj_of_tendsto_norm y_δ hker hα hx⟩

/-- Coercivity of the data-dependent `graphLa+Ψ` objective functional
$\Gamma(x) = \frac{1}{2}\|K x - y^\delta\|_2^2 + \alpha \|\Delta_{\Psi^\delta_\Theta} x\|_1$ for
every fixed $\delta > 0$, $\alpha > 0$, and $y^\delta \in Y$. -/
theorem lem_coercivity (K : EuclideanSpace ℝ P →L[ℝ] Y) {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P} (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀) {δ : ℝ} (hδ : 0 < δ) (y_δ : Y)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) y_δ α)
        (cocompact (EuclideanSpace ℝ P)) atTop ∧
      ∀ x : ℕ → EuclideanSpace ℝ P, Tendsto (fun j ↦ ‖x j‖) atTop atTop →
        Tendsto
          (fun j ↦ graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) y_δ α (x j))
          atTop atTop :=
  lem_coercivity_at K hwd hhi hμ
    ((uniformNullStability_iff wd hi Ψ Θ_rule x₀).mp hnull δ hδ y_δ) hinter y_δ hα

/-- Coercivity of the limit-graph objective functional
$x \mapsto \frac{1}{2}\|K x - y^\delta\|_2^2 + \alpha \|\Delta_{x_0} x\|_1$
(covering $\delta \ge 0$ with $\Psi^\delta_\Theta$ replaced by $x_0$) for every $\alpha > 0$
and $y^\delta \in Y$. -/
theorem rem_unchanged_coercivity (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ)
    (hi : ℝ → ℝ) (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) (y_δ : Y)
    {α : ℝ} (hinter : NullIntersection K wd hi μ x₀) (hα : 0 < α) :
    Tendsto (graphLaFunctional K wd hi μ x₀ y_δ α) (cocompact (EuclideanSpace ℝ P)) atTop ∧
      ∀ x : ℕ → EuclideanSpace ℝ P, Tendsto (fun j ↦ ‖x j‖) atTop atTop →
        Tendsto (fun j ↦ graphLaFunctional K wd hi μ x₀ y_δ α (x j)) atTop atTop := by
  have hker :
      LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) ⊓
        LinearMap.ker (inducedLaplacianL1 wd hi μ x₀).toLinearMap = ⊥ := by
    rw [← invariantNullSpace_def]; exact (nullIntersection_iff K wd hi μ x₀).mp hinter
  rw [graphLaFunctional_def]
  exact ⟨K.tendsto_variationalTikhonovObj_cocompact y_δ hker hα,
    fun _ hx ↦ K.tendsto_variationalTikhonovObj_of_tendsto_norm y_δ hker hα hx⟩

/-- Coercivity of the generalized $\ell^r$-regularized `graphLa+Ψ` objective
($1 \le r \le \infty$) under `NullStability wd hi z x₀`, `NullIntersection K wd hi μ x₀`, and
$\alpha > 0$. -/
theorem lem_coercivity_lp (r : ℝ≥0∞) [Fact (1 ≤ r)] (K : EuclideanSpace ℝ P →L[ℝ] Y)
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {z x₀ : EuclideanSpace ℝ P} (hnull : NullStability wd hi z x₀)
    (hinter : NullIntersection K wd hi μ x₀) (y_δ : Y) {α : ℝ} (hα : 0 < α) :
    Tendsto (graphLaFunctionalLp r K wd hi μ z y_δ α) (cocompact (EuclideanSpace ℝ P)) atTop ∧
      ∀ x : ℕ → EuclideanSpace ℝ P, Tendsto (fun j ↦ ‖x j‖) atTop atTop →
        Tendsto (fun j ↦ graphLaFunctionalLp r K wd hi μ z y_δ α (x j)) atTop atTop := by
  have hker :
      LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) ⊓
        LinearMap.ker (inducedLaplacianLp r wd hi μ z).toLinearMap = ⊥ := by
    rw [ker_inducedLaplacianLp_eq_invariantNullSpace r hwd hhi hμ hnull]
    exact (nullIntersection_iff K wd hi μ x₀).mp hinter
  rw [graphLaFunctionalLp_def]
  exact ⟨K.tendsto_variationalTikhonovObj_cocompact y_δ hker hα,
    fun _ hx ↦ K.tendsto_variationalTikhonovObj_of_tendsto_norm y_δ hker hα hx⟩

end Coercivity

/-! ### 4. Existence, Well-Posedness, Uniqueness, and Non-Uniqueness Without Injectivity -/

section WellPosedness

variable {Θ_space P Y : Type*} [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Existence of a graph-minimizing solution $x_{\mathrm{sol}}$ to $K x = y$ with respect to $x_0$
under `ExistenceHypothesis K y` and `NullIntersection K wd hi μ x₀`. -/
theorem prop_existence_min (K : EuclideanSpace ℝ P →L[ℝ] Y) {wd : P → P → ℝ} {hi : ℝ → ℝ}
    {μ : EuclideanSpace ℝ P → P → ℝ} {x₀ : EuclideanSpace ℝ P} {y : Y}
    (hex : ExistenceHypothesis K y) (hinter : NullIntersection K wd hi μ x₀) :
    ∃ x_sol : EuclideanSpace ℝ P, IsGraphMinimizingSol K wd hi μ x₀ y x_sol := by
  have hker :
      LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) ⊓
        LinearMap.ker (inducedLaplacianL1 wd hi μ x₀).toLinearMap = ⊥ := by
    rw [← invariantNullSpace_def]; exact (nullIntersection_iff K wd hi μ x₀).mp hinter
  simpa only [isGraphMinimizingSol_def] using
    K.exists_isPenaltyMinSol ((existenceHypothesis_iff K y).mp hex) hker

/-- Existence of a global minimizer of `graphLaFunctional K wd hi μ z y_δ α` at any reference
signal $z$ satisfying `NullStability wd hi z x₀` for $\alpha > 0$. -/
theorem prop_well_posedness_at (K : EuclideanSpace ℝ P →L[ℝ] Y) {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {z x₀ : EuclideanSpace ℝ P} (hnull : NullStability wd hi z x₀)
    (hinter : NullIntersection K wd hi μ x₀) (y_δ : Y) {α : ℝ} (hα : 0 < α) :
    ∃ x_min : EuclideanSpace ℝ P,
      IsMinOn (graphLaFunctional K wd hi μ z y_δ α) Set.univ x_min := by
  have hker :
      LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) ⊓
        LinearMap.ker (inducedLaplacianL1 wd hi μ z).toLinearMap = ⊥ := by
    rw [lem_null_stability hwd hhi hμ hnull]; exact (nullIntersection_iff K wd hi μ x₀).mp hinter
  rw [graphLaFunctional_def]
  exact K.exists_isMinOn_variationalTikhonovObj y_δ hker hα

/-- Well-posedness (existence of a global minimizer) of the `graphLa+Ψ` variational problem for
every fixed $\delta > 0$, $\alpha > 0$, and $y^\delta \in Y$. -/
theorem prop_well_posedness (K : EuclideanSpace ℝ P →L[ℝ] Y) {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P} (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀) {δ : ℝ} (hδ : 0 < δ) (y_δ : Y)
    {α : ℝ} (hα : 0 < α) :
    ∃ x_min : EuclideanSpace ℝ P,
      IsMinOn (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) y_δ α)
        Set.univ x_min :=
  prop_well_posedness_at K hwd hhi hμ
    ((uniformNullStability_iff wd hi Ψ Θ_rule x₀).mp hnull δ hδ y_δ) hinter y_δ hα

/-- Well-posedness of the generalized $\ell^r$-regularized `graphLa+Ψ` variational problem
($1 \le r \le \infty$) for every fixed $\delta > 0$, $\alpha > 0$, and $y^\delta \in Y$. -/
theorem prop_well_posedness_lp (r : ℝ≥0∞) [Fact (1 ≤ r)] (K : EuclideanSpace ℝ P →L[ℝ] Y)
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P} (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀) {δ : ℝ} (hδ : 0 < δ) (y_δ : Y)
    {α : ℝ} (hα : 0 < α) :
    ∃ x_min : EuclideanSpace ℝ P,
      IsMinOn (graphLaFunctionalLp r K wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) y_δ α)
        Set.univ x_min := by
  have hker :
      LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) ⊓
        LinearMap.ker
          (inducedLaplacianLp r wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ)).toLinearMap = ⊥ := by
    rw [ker_inducedLaplacianLp_eq_invariantNullSpace r hwd hhi hμ
      ((uniformNullStability_iff wd hi Ψ Θ_rule x₀).mp hnull δ hδ y_δ)]
    exact (nullIntersection_iff K wd hi μ x₀).mp hinter
  rw [graphLaFunctionalLp_def]
  exact K.exists_isMinOn_variationalTikhonovObj y_δ hker hα

/-- Pairwise uniqueness of graph-minimizing solutions when $K$ is injective. -/
theorem isGraphMinimizingSol_unique {K : EuclideanSpace ℝ P →L[ℝ] Y} (hK : Function.Injective K)
    {wd : P → P → ℝ} {hi : ℝ → ℝ} {μ : EuclideanSpace ℝ P → P → ℝ}
    {x₀ : EuclideanSpace ℝ P} {y : Y} {x₁ x₂ : EuclideanSpace ℝ P}
    (h₁ : IsGraphMinimizingSol K wd hi μ x₀ y x₁)
    (h₂ : IsGraphMinimizingSol K wd hi μ x₀ y x₂) : x₁ = x₂ := by
  rw [isGraphMinimizingSol_def] at h₁ h₂
  exact K.isPenaltyMinSol_unique_of_injective hK h₁ h₂

/-- Existence and uniqueness of the graph-minimizing solution $x_{\mathrm{sol}}$ when $K$ is
injective and `ExistenceHypothesis K y` holds. -/
theorem cor_uniqueness_graphMinimizingSol {K : EuclideanSpace ℝ P →L[ℝ] Y}
    (hK : Function.Injective K) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) {y : Y}
    (hex : ExistenceHypothesis K y) :
    ∃! x_sol : EuclideanSpace ℝ P, IsGraphMinimizingSol K wd hi μ x₀ y x_sol := by
  simpa only [isGraphMinimizingSol_def] using
    K.existsUnique_isPenaltyMinSol_of_injective (inducedLaplacianL1 wd hi μ x₀) hK
      ((existenceHypothesis_iff K y).mp hex)

end WellPosedness

section UniquenessAndCounterexample

variable {P Y : Type*} [Fintype P] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Hilbert-space midpoint strong-convexity inequality along the range of $K$ for
`graphLaFunctional` when $\alpha \ge 0$. -/
theorem graphLaFunctional_midpoint_le (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ)
    (hi : ℝ → ℝ) (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y)
    {α : ℝ} (hα : 0 ≤ α) (x₁ x₂ : EuclideanSpace ℝ P) :
    graphLaFunctional K wd hi μ z y_δ α ((1 / 2 : ℝ) • (x₁ + x₂)) +
        (1 / 8 : ℝ) * ‖K (x₁ - x₂)‖ ^ 2 ≤
      (1 / 2 : ℝ) *
        (graphLaFunctional K wd hi μ z y_δ α x₁ + graphLaFunctional K wd hi μ z y_δ α x₂) := by
  rw [graphLaFunctional_def]
  exact K.variationalTikhonovObj_midpoint_le (inducedLaplacianL1 wd hi μ z) y_δ hα x₁ x₂

/-- Pairwise uniqueness of global minimizers of `graphLaFunctional` when $K$ is injective into an
inner product space $Y$ and $\alpha \ge 0$. -/
theorem graphLaFunctional_minimizer_unique {K : EuclideanSpace ℝ P →L[ℝ] Y}
    (hK : Function.Injective K) {wd : P → P → ℝ} {hi : ℝ → ℝ}
    {μ : EuclideanSpace ℝ P → P → ℝ} {z : EuclideanSpace ℝ P} {y_δ : Y}
    {α : ℝ} (hα : 0 ≤ α) {x₁ x₂ : EuclideanSpace ℝ P}
    (h₁ : IsMinOn (graphLaFunctional K wd hi μ z y_δ α) Set.univ x₁)
    (h₂ : IsMinOn (graphLaFunctional K wd hi μ z y_δ α) Set.univ x₂) : x₁ = x₂ := by
  rw [graphLaFunctional_def] at h₁ h₂
  exact K.isMinOn_variationalTikhonovObj_unique_of_injective hK hα h₁ h₂

/-- Existence and uniqueness of the global minimizer of `graphLaFunctional` when $K$ is injective
into an inner product space $Y$ and $\alpha > 0$. -/
theorem cor_uniqueness_variational {K : EuclideanSpace ℝ P →L[ℝ] Y} (hK : Function.Injective K)
    (wd : P → P → ℝ) (hi : ℝ → ℝ) (μ : EuclideanSpace ℝ P → P → ℝ)
    (z : EuclideanSpace ℝ P) (y_δ : Y) {α : ℝ} (hα : 0 < α) :
    ∃! x_min : EuclideanSpace ℝ P,
      IsMinOn (graphLaFunctional K wd hi μ z y_δ α) Set.univ x_min := by
  rw [graphLaFunctional_def]
  exact K.existsUnique_isMinOn_variationalTikhonovObj_of_injective
    (inducedLaplacianL1 wd hi μ z) y_δ hK hα

/-- Existence and uniqueness of the global minimizer of `graphLaFunctionalLp r` ($1 \le r \le
\infty$) when $K$ is injective into an inner product space $Y$ and $\alpha > 0$. -/
theorem cor_uniqueness_variational_lp (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} (hK : Function.Injective K)
    (wd : P → P → ℝ) (hi : ℝ → ℝ) (μ : EuclideanSpace ℝ P → P → ℝ)
    (z : EuclideanSpace ℝ P) (y_δ : Y) {α : ℝ} (hα : 0 < α) :
    ∃! x_min : EuclideanSpace ℝ P,
      IsMinOn (graphLaFunctionalLp r K wd hi μ z y_δ α) Set.univ x_min := by
  rw [graphLaFunctionalLp_def]
  exact K.existsUnique_isMinOn_variationalTikhonovObj_of_injective
    (inducedLaplacianLp r wd hi μ z) y_δ hK hα

private noncomputable def threeNodeNonUniqueOp :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![x 0 + x 1 + x 2, 2 * x 2 - x 0 - x 1]
      map_add' x y := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c x := by ext i; fin_cases i <;> simp <;> ring }

private def threeNodeCompleteWeight (p q : Fin 3) : ℝ := if p = q then 0 else 1

private lemma isGraphWeight_threeNodeCompleteWeight : IsGraphWeight threeNodeCompleteWeight := by
  rw [isGraphWeight_iff]
  refine ⟨fun p q ↦ by simp only [threeNodeCompleteWeight]; split_ifs <;> norm_num,
    fun p q ↦ by simp only [threeNodeCompleteWeight, eq_comm],
    fun p ↦ by simp [threeNodeCompleteWeight], fun _ ↦ Summable.of_finite⟩

private lemma norm_inducedLaplacianL1_threeNodeComplete_eq
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖inducedLaplacianL1 threeNodeCompleteWeight (fun _ ↦ 1) (fun _ _ ↦ 1) 0 x‖ =
      |2 * x 0 - x 1 - x 2| + |2 * x 1 - x 0 - x 2| + |2 * x 2 - x 0 - x 1| := by
  rw [norm_inducedLaplacianL1_apply, Fin.sum_univ_three, measureLaplacian_eq_inv_mul_sum,
    measureLaplacian_eq_inv_mul_sum, measureLaplacian_eq_inv_mul_sum, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [threeNodeCompleteWeight, inducedWeight_apply, mul_one, inv_one, one_mul,
    Fin.isValue, ↓reduceIte, zero_mul, zero_add, add_zero]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h01, h02, h10, h12, h20, h21, ↓reduceIte, one_mul]
  congr 1
  · congr 1 <;> ring_nf
  · ring_nf

private lemma two_mul_abs_le_norm_inducedLaplacianL1_threeNodeComplete
    (x : EuclideanSpace ℝ (Fin 3)) :
    2 * |2 * x 2 - x 0 - x 1| ≤
      ‖inducedLaplacianL1 threeNodeCompleteWeight (fun _ ↦ 1) (fun _ _ ↦ 1) 0 x‖ := by
  rw [norm_inducedLaplacianL1_threeNodeComplete_eq]
  have htri : |x 0 + x 1 - 2 * x 2| ≤ |2 * x 0 - x 1 - x 2| + |2 * x 1 - x 0 - x 2| := by
    rw [show x 0 + x 1 - 2 * x 2 = (2 * x 0 - x 1 - x 2) + (2 * x 1 - x 0 - x 2) by ring]
    exact abs_add_le _ _
  have hrev : |x 0 + x 1 - 2 * x 2| = |2 * x 2 - x 0 - x 1| := by
    rw [← abs_neg]; congr 1; ring
  linarith

/-- Without injectivity of $K$, uniqueness can fail simultaneously for both the graph-minimizing
solution and the variational `graphLa+Ψ` minimizer under the $\ell^1$ graph-Laplacian regularizer,
even when all standing solvability, graph, null-stability, null-intersection, and Lipschitz
hypotheses hold. -/
theorem rem_nonuniqueness_without_injectivity :
    ∃ (K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (wd : Fin 3 → Fin 3 → ℝ) (hi : ℝ → ℝ)
      (μ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
      (y : EuclideanSpace ℝ (Fin 2))
      (x_sol₁ x_sol₂ x_min₁ x_min₂ : EuclideanSpace ℝ (Fin 3)),
      ¬ Function.Injective K ∧ ExistenceHypothesis K y ∧ IsGraphWeight wd ∧
      (∀ t, 0 ≤ hi t) ∧ IsInducedNodeMeasure μ ∧ (∀ z, NullStability wd hi z 0) ∧
      NullIntersection K wd hi μ 0 ∧ KernelMeasureLipschitz hi μ ∧
      x_sol₁ ≠ x_sol₂ ∧ IsGraphMinimizingSol K wd hi μ 0 y x_sol₁ ∧
      IsGraphMinimizingSol K wd hi μ 0 y x_sol₂ ∧ x_min₁ ≠ x_min₂ ∧
      IsMinOn (graphLaFunctional K wd hi μ 0 y (1 / 2)) Set.univ x_min₁ ∧
      IsMinOn (graphLaFunctional K wd hi μ 0 y (1 / 2)) Set.univ x_min₂ := by
  let K := threeNodeNonUniqueOp
  let wd := threeNodeCompleteWeight
  let hi : ℝ → ℝ := fun _ ↦ 1
  let μ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun _ _ ↦ 1
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3]
  let x_sol₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 1]
  let x_sol₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 1]
  let x_min₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -(2 / 3 : ℝ), 2 / 3]
  let x_min₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(2 / 3 : ℝ), 0, 2 / 3]
  have hK0 : ∀ x : EuclideanSpace ℝ (Fin 3), (K x) 0 = x 0 + x 1 + x 2 := fun _ ↦ rfl
  have hK1 : ∀ x : EuclideanSpace ℝ (Fin 3), (K x) 1 = 2 * x 2 - x 0 - x 1 := fun _ ↦ rfl
  have hwd : IsGraphWeight wd := isGraphWeight_threeNodeCompleteWeight
  have hhi : ∀ t, 0 ≤ hi t := fun _ ↦ zero_le_one
  have hμ : IsInducedNodeMeasure μ :=
    (isInducedNodeMeasure_iff μ).mpr fun _ _ ↦ zero_lt_one
  have hx_sol₁_eq : K x_sol₁ = y := by ext i; fin_cases i <;> simp [hK0, hK1, x_sol₁, y]; norm_num
  have hx_sol₂_eq : K x_sol₂ = y := by ext i; fin_cases i <;> simp [hK0, hK1, x_sol₂, y]; norm_num
  have hsol_lower : ∀ x : EuclideanSpace ℝ (Fin 3), K x = y →
      6 ≤ ‖inducedLaplacianL1 wd hi μ 0 x‖ := fun x hx ↦ by
    have ht : 2 * x 2 - x 0 - x 1 = 3 := by
      simpa [hK1, y] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
    have hlow := two_mul_abs_le_norm_inducedLaplacianL1_threeNodeComplete x
    rw [ht] at hlow
    have h6 : (2 : ℝ) * |(3 : ℝ)| = 6 := by norm_num
    linarith
  have hobj_lower : ∀ x : EuclideanSpace ℝ (Fin 3),
      (5 / 2 : ℝ) ≤ graphLaFunctional K wd hi μ 0 y (1 / 2) x := fun x ↦ by
    rw [graphLaFunctional_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : (K x - y) 0 = x 0 + x 1 + x 2 := by simp [hK0, y]
    have h1 : (K x - y) 1 = (2 * x 2 - x 0 - x 1) - 3 := by simp [hK1, y]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h0, h1]
    have hpen := two_mul_abs_le_norm_inducedLaplacianL1_threeNodeComplete x
    nlinarith [le_abs_self (2 * x 2 - x 0 - x 1), sq_nonneg (x 0 + x 1 + x 2),
      sq_nonneg ((2 * x 2 - x 0 - x 1) - 2)]
  have hobj_min₁ : graphLaFunctional K wd hi μ 0 y (1 / 2) x_min₁ = 5 / 2 := by
    rw [graphLaFunctional_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      norm_inducedLaplacianL1_threeNodeComplete_eq]
    simp [hK0, hK1, x_min₁, y, Real.norm_eq_abs]; norm_num
  have hobj_min₂ : graphLaFunctional K wd hi μ 0 y (1 / 2) x_min₂ = 5 / 2 := by
    rw [graphLaFunctional_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      norm_inducedLaplacianL1_threeNodeComplete_eq]
    simp [hK0, hK1, x_min₂, y, Real.norm_eq_abs]; norm_num
  refine ⟨K, wd, hi, μ, y, x_sol₁, x_sol₂, x_min₁, x_min₂, ?_,
    (existenceHypothesis_iff K y).mpr ⟨x_sol₁, hx_sol₁_eq⟩, hwd, hhi, hμ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hinj
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
      (hinj (hx_sol₁_eq.trans hx_sol₂_eq.symm))
    simp [x_sol₁, x_sol₂] at h0
  · exact fun z ↦ (nullStability_iff wd hi z 0).mpr fun p q ↦ by simp [hi]
  · rw [nullIntersection_iff, Submodule.eq_bot_iff]
    intro u hu
    rcases Submodule.mem_inf.mp hu with ⟨huK, huV⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at huK
    have huK0 : u 0 + u 1 + u 2 = 0 := by simpa [hK0] using congrArg (fun v ↦ v 0) huK
    rw [mem_invariantNullSpace_iff, ← norm_eq_zero,
      norm_inducedLaplacianL1_threeNodeComplete_eq] at huV
    have hz0 : 2 * u 0 - u 1 - u 2 = 0 := abs_eq_zero.mp
      (by linarith [abs_nonneg (2 * u 0 - u 1 - u 2), abs_nonneg (2 * u 1 - u 0 - u 2),
        abs_nonneg (2 * u 2 - u 0 - u 1)])
    have hz1 : 2 * u 1 - u 0 - u 2 = 0 := abs_eq_zero.mp
      (by linarith [abs_nonneg (2 * u 0 - u 1 - u 2), abs_nonneg (2 * u 1 - u 0 - u 2),
        abs_nonneg (2 * u 2 - u 0 - u 1)])
    have hz2 : 2 * u 2 - u 0 - u 1 = 0 := abs_eq_zero.mp
      (by linarith [abs_nonneg (2 * u 0 - u 1 - u 2), abs_nonneg (2 * u 1 - u 0 - u 2),
        abs_nonneg (2 * u 2 - u 0 - u 1)])
    ext i; fin_cases i <;> simp <;> linarith
  · rw [kernelMeasureLipschitz_iff]
    exact ⟨⟨0, LipschitzWith.const 1⟩, fun _ ↦ ⟨0, LipschitzWith.const 1⟩⟩
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp [x_sol₁, x_sol₂] at h0
  · rw [isGraphMinimizingSol_iff]
    refine ⟨hx_sol₁_eq, fun x hx ↦ ?_⟩
    have hval : ‖inducedLaplacianL1 wd hi μ 0 x_sol₁‖ = 6 := by
      rw [norm_inducedLaplacianL1_threeNodeComplete_eq]; simp [x_sol₁]; norm_num
    rw [hval]; exact hsol_lower x hx
  · rw [isGraphMinimizingSol_iff]
    refine ⟨hx_sol₂_eq, fun x hx ↦ ?_⟩
    have hval : ‖inducedLaplacianL1 wd hi μ 0 x_sol₂‖ = 6 := by
      rw [norm_inducedLaplacianL1_threeNodeComplete_eq]; simp [x_sol₂]; norm_num
    rw [hval]; exact hsol_lower x hx
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp [x_min₁, x_min₂] at h0
  · intro x _; dsimp only; rw [hobj_min₁]; exact hobj_lower x
  · intro x _; dsimp only; rw [hobj_min₂]; exact hobj_lower x

end UniquenessAndCounterexample

end Papers.arxiv_2312_16936
