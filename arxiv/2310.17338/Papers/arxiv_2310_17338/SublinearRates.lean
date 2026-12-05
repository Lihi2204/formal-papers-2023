/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Ion Necoara, Dirk A. Lorenz,
   "Acceleration and restart for the randomized Bregman-Kaczmarz method", arXiv:2310.17338,
   https://arxiv.org/abs/2310.17338, DOI: https://doi.org/10.1016/j.laa.2024.07.009. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17338.DualFormulation

/-!
# Sublinear Convergence Rates for BK and ARBK

Section 4 and Section 4.1 of Tondji, Necoara, and Lorenz, *Acceleration and restart for the
randomized Bregman-Kaczmarz method* (`arXiv:2310.17338`):

- Properties of Tseng's momentum sequence `Optimization.tsengTheta`
  (`Papers.arxiv_2310_17338.tsengTheta_properties`).
- Fercoq–Richtárik Lyapunov recurrence for the dual iterates of `ARBK` (`k ≥ 1`,
  `Papers.arxiv_2310_17338.arbk_lyapunov_recurrence`).
- Block-weighted dual norm `Papers.arxiv_2310_17338.weightedDualNorm`, finiteness and
  attainment of the dual level-set radius `Papers.arxiv_2310_17338.dualLevelSetRadius`
  (`R_α(y^0)`), and the weighted-norm equivalence on `ker(Aᵀ)ᗮ`.
- `O(1/k)` expected sublinear convergence of Block Bregman–Kaczmarz (`BK`) under `α`-importance
  block sampling (`Papers.arxiv_2310_17338.bk_sublinear_convergence`) and its uniform
  (`α = 0`) and Lipschitz-proportional (`α = 1`) specializations.
- `O(1/k^2)` expected sublinear convergence of Accelerated Randomized Bregman–Kaczmarz (`ARBK`)
  for all `k : ℕ` (`Papers.arxiv_2310_17338.arbk_sublinear_convergence`).

## Main declarations

- `Papers.arxiv_2310_17338.tsengTheta_properties`
- `Papers.arxiv_2310_17338.arbk_lyapunov_recurrence`
- `Papers.arxiv_2310_17338.weightedDualNormSq`,
  `Papers.arxiv_2310_17338.weightedDualNorm`,
  `Papers.arxiv_2310_17338.dualLevelSetRadius`,
  `Papers.arxiv_2310_17338.exists_eq_dualLevelSetRadius`,
  `Papers.arxiv_2310_17338.exists_mem_dualOptSet_weightedDualNorm_le`
- `Papers.arxiv_2310_17338.bk_sublinear_convergence`,
  `Papers.arxiv_2310_17338.bk_sublinear_convergence_uniform`,
  `Papers.arxiv_2310_17338.bk_sublinear_convergence_lip`
- `Papers.arxiv_2310_17338.arbk_sublinear_convergence`

## Source correspondence

Corresponds to `arbk_new.tex` (Section 4 & 4.1, lines 560–658):
- `\label{lm:sequence}`, `\label{lm:fercoq}`
- Equations (4.3)–(4.5) (`R_α(y^0)`, `\bar{L}_α`)
- `\label{thm:1}`, Remark 4.4 (lines 621–633)
- `\label{thm:2}`

## Formalization Notes

None in Section 4.1 (`\label{lm:fercoq}` corresponds to Eq. (52) of Fercoq–Richtárik for
`k ≥ 1`, as `θ_{k-1}` requires `k ≥ 1` and `\label{thm:2}` extends smoothly to `k = 0`).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_17338

section MomentumAndLyapunov

/-- Properties of Tseng's momentum sequence `θ_k`: two-sided rational bounds, exact inverse
quadratic recurrence `(1 - θ_{k+1}) / θ_{k+1}^2 = 1 / θ_k^2`, and monotonicity
`θ_{k+1} ≤ θ_k` for `0 < θ₀ ≤ 1`. -/
theorem tsengTheta_properties {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hle : θ₀ ≤ 1) (k : ℕ) :
    (2 - θ₀) / ((k : ℝ) + (2 - θ₀) / θ₀) ≤ Optimization.tsengTheta θ₀ k ∧
      Optimization.tsengTheta θ₀ k ≤ 2 / ((k : ℝ) + 2 / θ₀) ∧
      (1 - Optimization.tsengTheta θ₀ (k + 1)) / Optimization.tsengTheta θ₀ (k + 1) ^ 2 =
        1 / Optimization.tsengTheta θ₀ k ^ 2 ∧
      Optimization.tsengTheta θ₀ (k + 1) ≤ Optimization.tsengTheta θ₀ k :=
  ⟨Optimization.div_le_tsengTheta hθ₀ hle k,
    Optimization.tsengTheta_le_div hθ₀ hle k,
    Optimization.tsengTheta_inv_sq_eq hθ₀ k,
    Optimization.tsengTheta_succ_le hθ₀.le k⟩

/-- Fercoq–Richtárik Lyapunov recurrence for `ARBK` (`k ≥ 1`):
`(1 / θ_{k-1}^2) 𝔼[Ψ(y^k) - Ψ̂] + (1 / (2 θ₀^2)) 𝔼[‖z^k - yHat‖_B^2]
  ≤ ((1 - θ₀) / θ₀^2) (Ψ(y₀) - Ψ̂) + (1 / (2 θ₀^2)) ‖y₀ - yHat‖_B^2`. -/
theorem arbk_lyapunov_recurrence {m n M : ℕ} [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    (y₀ : EuclideanSpace ℝ (Fin m)) {yHat : EuclideanSpace ℝ (Fin m)}
    (hyHat : yHat ∈ dualOptSet A b f) {k : ℕ} (hk : 1 ≤ k) :
    let θ₀ : ℝ := (M : ℝ)⁻¹
    let θ := Optimization.tsengTheta θ₀
    let μ := Optimization.uniformIidMeasure M
    1 / θ (k - 1) ^ 2 *
        ∫ ω, (dualObj A b f (arbkDualY A b f blockOf y₀ y₀ ω k) - dualOptVal A b f) ∂μ +
      1 / (2 * θ₀ ^ 2) *
        ∫ ω, Optimization.blockWeightedNormSq (Optimization.partitionBlockU blockOf)
            (blockLip A blockOf) (arbkDualZ A b f blockOf y₀ y₀ ω k - yHat) ∂μ ≤
      (1 - θ₀) / θ₀ ^ 2 * (dualObj A b f y₀ - dualOptVal A b f) +
        1 / (2 * θ₀ ^ 2) * Optimization.blockWeightedNormSq (Optimization.partitionBlockU blockOf)
          (blockLip A blockOf) (y₀ - yHat) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b hcons hf
  have hyHat_val : dualObj A b f yHat = dualOptVal A b f := by
    rw [hopt.2.1]
    exact (hopt.2.2.1 yHat).mp hyHat
  have hlyap := Optimization.approx_lyapunov_recurrence
    (Optimization.isOrthogonalBlockFamily_partition blockOf)
    (convexOn_dualObj zero_lt_one A b hf)
    (hasBlockLipschitzGrad_dualObj_one A b blockOf hf)
    (blockLip_pos A hrow blockOf hsurj) y₀ y₀ yHat q
  simpa only [Nat.add_sub_cancel, hyHat_val, arbkDualY_def, arbkDualZ_def] using hlyap

end MomentumAndLyapunov

section LevelSetRadius

variable {m n M : ℕ}

/-- Squared `α`-weighted dual norm `‖y‖_α^2 = ∑_i L_i^α ‖U_i† y‖_2^2`. -/
noncomputable def weightedDualNormSq (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Optimization.blockWeightedNormSq (Optimization.partitionBlockU blockOf)
    (fun i ↦ (blockLip A blockOf i) ^ α) y

/-- Defining formula for `Papers.arxiv_2310_17338.weightedDualNormSq`. -/
theorem weightedDualNormSq_def (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    weightedDualNormSq A blockOf α y =
      Optimization.blockWeightedNormSq (Optimization.partitionBlockU blockOf)
        (fun i ↦ (blockLip A blockOf i) ^ α) y :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2310_17338.weightedDualNormSq`. -/
@[simp, grind =]
theorem weightedDualNormSq_apply (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    weightedDualNormSq A blockOf α y =
      ∑ i : Fin M, (blockLip A blockOf i) ^ α *
        ‖(Optimization.partitionBlockU blockOf i).adjoint y‖ ^ 2 :=
  rfl

/-- Nonnegativity of `weightedDualNormSq`. -/
theorem weightedDualNormSq_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ weightedDualNormSq A blockOf α y :=
  Optimization.blockWeightedNormSq_nonneg
    (fun i ↦ Real.rpow_nonneg (blockLip_nonneg A blockOf i) α) y

/-- `α`-weighted dual norm `‖y‖_α = √(∑_i L_i^α ‖U_i† y‖_2^2)`. -/
noncomputable def weightedDualNorm (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (weightedDualNormSq A blockOf α y)

/-- Defining formula for `Papers.arxiv_2310_17338.weightedDualNorm`. -/
theorem weightedDualNorm_def (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    weightedDualNorm A blockOf α y = Real.sqrt (weightedDualNormSq A blockOf α y) :=
  rfl

/-- Nonnegativity of `weightedDualNorm`. -/
theorem weightedDualNorm_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ weightedDualNorm A blockOf α y :=
  Real.sqrt_nonneg _

/-- Squaring `weightedDualNorm` recovers `weightedDualNormSq`. -/
theorem weightedDualNorm_sq (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    weightedDualNorm A blockOf α y ^ 2 = weightedDualNormSq A blockOf α y :=
  Real.sq_sqrt (weightedDualNormSq_nonneg A blockOf α y)

/-- Symmetry of `weightedDualNorm` under negation. -/
theorem weightedDualNorm_neg (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    weightedDualNorm A blockOf α (-y) = weightedDualNorm A blockOf α y := by
  simp [weightedDualNorm_def, weightedDualNormSq_apply]

/-- Linear embedding realizing `weightedDualNorm A blockOf α y` as the `L²` Hilbert norm
`‖weightedDualPhi A blockOf α y‖`. -/
private noncomputable def weightedDualPhi (A : Matrix (Fin m) (Fin n) ℝ)
    (blockOf : Fin m → Fin M) (α : ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ]
      PiLp 2 (fun i : Fin M ↦ EuclideanSpace ℝ (Optimization.partitionBlockIndex blockOf i)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin M ↦
        Real.sqrt ((blockLip A blockOf i) ^ α) • (Optimization.partitionBlockU blockOf i).adjoint y
      map_add' := fun u v ↦ by
        ext i r
        simp only [PiLp.add_apply, map_add, smul_add]
      map_smul' := fun c u ↦ by
        ext i r
        change (Real.sqrt ((blockLip A blockOf i) ^ α) •
            (Optimization.partitionBlockU blockOf i).adjoint (c • u)) r =
          c * (Real.sqrt ((blockLip A blockOf i) ^ α) •
            (Optimization.partitionBlockU blockOf i).adjoint u) r
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        ring }

private lemma norm_weightedDualPhi_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (blockOf : Fin m → Fin M) (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖weightedDualPhi A blockOf α y‖ = weightedDualNorm A blockOf α y := by
  rw [PiLp.norm_eq_of_L2, weightedDualNorm_def, weightedDualNormSq_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖Real.sqrt ((blockLip A blockOf i) ^ α) •
      (Optimization.partitionBlockU blockOf i).adjoint y‖ ^ 2 =
    (blockLip A blockOf i) ^ α * ‖(Optimization.partitionBlockU blockOf i).adjoint y‖ ^ 2
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Real.rpow_nonneg (blockLip_nonneg A blockOf i) α)]

/-- Triangle inequality for `weightedDualNorm`. -/
theorem weightedDualNorm_add_le (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    weightedDualNorm A blockOf α (y₁ + y₂) ≤
      weightedDualNorm A blockOf α y₁ + weightedDualNorm A blockOf α y₂ := by
  rw [← norm_weightedDualPhi_eq, ← norm_weightedDualPhi_eq, ← norm_weightedDualPhi_eq, map_add]
  exact norm_add_le _ _

/-- Continuity of `weightedDualNorm`. -/
theorem continuous_weightedDualNorm (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (α : ℝ) : Continuous (weightedDualNorm A blockOf α) := by
  have hfun : weightedDualNorm A blockOf α = fun y ↦ ‖weightedDualPhi A blockOf α y‖ :=
    funext fun y ↦ (norm_weightedDualPhi_eq A blockOf α y).symm
  rw [hfun]
  exact continuous_norm.comp (weightedDualPhi A blockOf α).continuous

/-- Dual level-set radius `R_α(y₀) = sup { inf_{yHat ∈ Y*} ‖y - yHat‖_α : Ψ(y) ≤ Ψ(y₀) }`. -/
noncomputable def dualLevelSetRadius (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (blockOf : Fin m → Fin M) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun y ↦
      sInf ((fun yHat ↦ weightedDualNorm A blockOf α (y - yHat)) '' dualOptSet A b f)) ''
    {y : EuclideanSpace ℝ (Fin m) | dualObj A b f y ≤ dualObj A b f y₀})

/-- Defining formula for `Papers.arxiv_2310_17338.dualLevelSetRadius`. -/
theorem dualLevelSetRadius_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (blockOf : Fin m → Fin M) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) :
    dualLevelSetRadius A b f blockOf α y₀ =
      sSup ((fun y ↦
          sInf ((fun yHat ↦ weightedDualNorm A blockOf α (y - yHat)) '' dualOptSet A b f)) ''
        {y : EuclideanSpace ℝ (Fin m) | dualObj A b f y ≤ dualObj A b f y₀}) :=
  rfl

private lemma isCompact_dualSublevel_inter_orth {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hcons : ∃ x₀, matrixCLM A x₀ = b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (c₀ : ℝ) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
      (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ
    IsCompact {y : EuclideanSpace ℝ (Fin m) | y ∈ V ∧ dualObj A b f y ≤ c₀} := by
  intro V
  have hcont_dual : Continuous (dualObj A b f) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasFDerivAt_dualObj hσ A b hf y).continuousAt
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin m) | y ∈ V ∧ dualObj A b f y ≤ c₀} :=
    V.isClosed_of_finiteDimensional.inter (isClosed_le hcont_dual continuous_const)
  by_cases hV : V = ⊥
  · have hsub : {y : EuclideanSpace ℝ (Fin m) | y ∈ V ∧ dualObj A b f y ≤ c₀} ⊆
        ({0} : Set (EuclideanSpace ℝ (Fin m))) := fun y hy ↦ by
      have hyV : y ∈ V := hy.1
      rw [hV] at hyV
      exact (Submodule.mem_bot ℝ).mp hyV
    exact isCompact_singleton.of_isClosed_subset hclosed hsub
  · obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    let S : Set (EuclideanSpace ℝ (Fin m)) := (V : Set _) ∩ sphere 0 1
    have hS_ne : S.Nonempty := ⟨‖v₀‖⁻¹ • v₀, V.smul_mem _ hv₀_mem,
      by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]⟩
    have hS_comp : IsCompact S :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).inter_left V.isClosed_of_finiteDimensional
    have hcont_adj :
        ContinuousOn (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖(matrixCLM A).adjoint y‖) S :=
      (continuous_norm.comp (matrixCLM A).adjoint.continuous).continuousOn
    obtain ⟨yS, hyS_mem, hyS_min⟩ := hS_comp.exists_isMinOn hS_ne hcont_adj
    let c : ℝ := ‖(matrixCLM A).adjoint yS‖
    have hc_pos : 0 < c := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hy_ker : yS ∈ LinearMap.ker (matrixCLM A).adjoint.toLinearMap := h0
      have hy_orth : yS ∈ (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ := hyS_mem.1
      have hy0 : yS = 0 := inner_self_eq_zero.mp (hy_orth yS hy_ker)
      have h1 : ‖yS‖ = 1 := mem_sphere_zero_iff_norm.mp hyS_mem.2
      rw [hy0, norm_zero] at h1
      norm_num at h1
    have hlb : ∀ y ∈ V, c * ‖y‖ ≤ ‖(matrixCLM A).adjoint y‖ := fun y hy ↦ by
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hu_mem : (‖y‖⁻¹ • y) ∈ S := ⟨V.smul_mem _ hy,
          by simp [norm_smul, inv_mul_cancel₀ hy_pos.ne']⟩
        have hmin : c ≤ ‖(matrixCLM A).adjoint (‖y‖⁻¹ • y)‖ := hyS_min hu_mem
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)] at hmin
        rw [mul_comm]
        exact (le_inv_mul_iff₀ hy_pos).mp hmin
    let xHat := primalSol A b f
    have hxHat_feas : matrixCLM A xHat = b := (primalSol_spec hσ A b hcons hf).1
    obtain ⟨B, hB⟩ := tendsto_sub_inner_fenchelConjugate_atTop hσ hf xHat (c₀ + 1)
    let R : ℝ := max 1 (c⁻¹ * B)
    have hsub : {y : EuclideanSpace ℝ (Fin m) | y ∈ V ∧ dualObj A b f y ≤ c₀} ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin m)) R := fun y hy ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hgt
      have hy_ge : c⁻¹ * B ≤ ‖y‖ := (le_max_right 1 (c⁻¹ * B)).trans (le_of_not_ge hgt)
      have hmul : B ≤ c * ‖y‖ := by
        have := mul_le_mul_of_nonneg_left hy_ge hc_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this
      have hBy : B ≤ ‖(matrixCLM A).adjoint y‖ := hmul.trans (hlb y hy.1)
      have hval := hB ((matrixCLM A).adjoint y) hBy
      have hinner : ⟪xHat, (matrixCLM A).adjoint y⟫_ℝ = ⟪b, y⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_right, hxHat_feas]
      rw [hinner, ← conjReal_apply, ← dualObj_apply] at hval
      linarith [hy.2]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset hclosed hsub

private lemma mem_ker_adjoint_sub_starProjection (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    (matrixCLM A).adjoint
      (y - (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ.starProjection y) = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    LinearMap.ker (matrixCLM A).adjoint.toLinearMap
  have hmem : y - Wᗮ.starProjection y ∈ Wᗮᗮ := Submodule.sub_starProjection_mem_orthogonal y
  rw [Submodule.orthogonal_orthogonal] at hmem
  exact hmem

private lemma exists_nearest_dualOpt_clm {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hcons : ∃ x₀, matrixCLM A x₀ = b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (Phi : EuclideanSpace ℝ (Fin m) →L[ℝ] F) (y : EuclideanSpace ℝ (Fin m)) :
    ∃ yHat ∈ dualOptSet A b f,
      (∀ zHat ∈ dualOptSet A b f, ‖Phi (y - yHat)‖ ≤ ‖Phi (y - zHat)‖) ∧
      ‖Phi (y - yHat)‖ = sInf ((fun zHat ↦ ‖Phi (y - zHat)‖) '' dualOptSet A b f) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    LinearMap.ker (matrixCLM A).adjoint.toLinearMap
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Wᗮ
  let WPhi : Submodule ℝ F := W.map Phi.toLinearMap
  let Kopt : Set (EuclideanSpace ℝ (Fin m)) :=
    {z : EuclideanSpace ℝ (Fin m) | z ∈ V ∧ dualObj A b f z ≤ dualOptVal A b f}
  have hopt := exists_dualOpt_and_primalDual_eq hσ A b hcons hf
  obtain ⟨yOpt0, hyOpt0⟩ := hopt.1
  have hyOpt0V : V.starProjection yOpt0 ∈ Kopt := by
    have hproj_val : dualObj A b f (V.starProjection yOpt0) = dualObj A b f yOpt0 := by
      have hdiff : yOpt0 = V.starProjection yOpt0 + (yOpt0 - V.starProjection yOpt0) := by abel
      conv_rhs => rw [hdiff]
      exact (dualObj_add_eq_of_mem_ker_adjoint hcons f _
        (mem_ker_adjoint_sub_starProjection A yOpt0)).symm
    refine ⟨Submodule.starProjection_apply_mem V yOpt0, ?_⟩
    rw [hproj_val, hopt.2.1]
    exact ((hopt.2.2.1 yOpt0).mp hyOpt0).le
  have hKopt_comp : IsCompact Kopt :=
    isCompact_dualSublevel_inter_orth hσ A b hcons hf (dualOptVal A b f)
  let psi : EuclideanSpace ℝ (Fin m) → ℝ := fun k ↦
    ‖(Phi y - Phi k) - WPhi.starProjection (Phi y - Phi k)‖
  have hpsi_cont : Continuous psi :=
    continuous_norm.comp
      ((continuous_const.sub Phi.continuous).sub
        (WPhi.starProjection.continuous.comp (continuous_const.sub Phi.continuous)))
  obtain ⟨kStar, hkStar_K, hkStar_min⟩ :=
    hKopt_comp.exists_isMinOn ⟨V.starProjection yOpt0, hyOpt0V⟩ hpsi_cont.continuousOn
  have hkStar_opt : kStar ∈ dualOptSet A b f := by
    rw [mem_dualOptSet_iff]
    intro z
    have hlow : dualOptVal A b f ≤ dualObj A b f z := by
      rw [hopt.2.1]
      exact weakDuality_primalDual hσ hf (primalSol_spec hσ A b hcons hf).1 z
    exact hkStar_K.2.trans hlow
  have hw_mem : (WPhi.starProjection (Phi y - Phi kStar) : F) ∈ WPhi :=
    Submodule.starProjection_apply_mem WPhi _
  obtain ⟨wStar, hwStar_W, hwStar_eq⟩ := Submodule.mem_map.mp hw_mem
  let yHat := kStar + wStar
  have hyHat_opt : yHat ∈ dualOptSet A b f := by
    rw [hopt.2.2.1]
    have hinv := dualObj_add_eq_of_mem_ker_adjoint hcons f kStar hwStar_W
    rw [hinv, ← hopt.2.2.1]
    exact hkStar_opt
  have hmin_all : ∀ zHat ∈ dualOptSet A b f, ‖Phi (y - yHat)‖ ≤ ‖Phi (y - zHat)‖ := by
    intro zHat hzHat
    let zV := V.starProjection zHat
    let zW := zHat - zV
    have hzW : zW ∈ W := mem_ker_adjoint_sub_starProjection A zHat
    have hzV_K : zV ∈ Kopt := by
      have hproj_val : dualObj A b f zV = dualObj A b f zHat := by
        have hdiff : zHat = zV + zW := by simp [zV, zW]
        conv_rhs => rw [hdiff]
        exact (dualObj_add_eq_of_mem_ker_adjoint hcons f zV hzW).symm
      refine ⟨Submodule.starProjection_apply_mem V zHat, ?_⟩
      rw [hproj_val, hopt.2.1]
      exact ((hopt.2.2.1 zHat).mp hzHat).le
    have hyHat_psi : ‖Phi (y - yHat)‖ = psi kStar := by
      dsimp only [psi, yHat]
      rw [map_sub, map_add, show Phi y - (Phi kStar + Phi wStar) = (Phi y - Phi kStar) - Phi wStar
        by abel]
      have hw_coe : Phi wStar = (WPhi.starProjection (Phi y - Phi kStar) : F) := hwStar_eq
      rw [hw_coe]
    have hz_ge_psi : psi zV ≤ ‖Phi (y - zHat)‖ := by
      have hz_diff : Phi (y - zHat) = (Phi y - Phi zV) - Phi zW := by
        simp only [zW, map_sub]; abel
      rw [hz_diff]
      have hmin := WPhi.starProjection_minimal (Phi y - Phi zV)
      dsimp only [psi]
      rw [hmin]
      have hzPhi : Phi zW ∈ WPhi := Submodule.mem_map.mpr ⟨zW, hzW, rfl⟩
      have hbd : BddBelow (Set.range fun x : WPhi ↦ ‖(Phi y - Phi zV) - (x : F)‖) :=
        ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
      exact ciInf_le hbd ⟨Phi zW, hzPhi⟩
    exact hyHat_psi.trans_le ((hkStar_min hzV_K).trans hz_ge_psi)
  refine ⟨yHat, hyHat_opt, hmin_all, ?_⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖Phi (y - yHat)‖, yHat, hyHat_opt, rfl⟩ ?_
    rintro _ ⟨zHat, hzHat, rfl⟩
    exact hmin_all zHat hzHat
  · have hbd : BddBelow ((fun zHat ↦ ‖Phi (y - zHat)‖) '' dualOptSet A b f) :=
      ⟨0, by rintro _ ⟨zHat, _, rfl⟩; exact norm_nonneg _⟩
    exact csInf_le hbd ⟨yHat, hyHat_opt, rfl⟩

private lemma exists_nearest_dualOpt_weightedDualNorm {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hcons : ∃ x₀, matrixCLM A x₀ = b) (blockOf : Fin m → Fin M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ σ f)
    (α : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ∃ yHat ∈ dualOptSet A b f,
      (∀ zHat ∈ dualOptSet A b f,
        weightedDualNorm A blockOf α (y - yHat) ≤ weightedDualNorm A blockOf α (y - zHat)) ∧
      weightedDualNorm A blockOf α (y - yHat) =
        sInf ((fun zHat ↦ weightedDualNorm A blockOf α (y - zHat)) '' dualOptSet A b f) := by
  have h := exists_nearest_dualOpt_clm hσ A b hcons hf (weightedDualPhi A blockOf α) y
  simpa only [norm_weightedDualPhi_eq] using h

/-- **Finiteness and attainment of `dualLevelSetRadius` (`R_α(y₀)`)**: there exist `y*` in the
sublevel set `{y | Ψ(y) ≤ Ψ(y₀)}` and `yHat* ∈ dualOptSet A b f` attaining `R_α(y₀)`, and for
every `y` with `Ψ(y) ≤ Ψ(y₀)` there exists `yHat ∈ dualOptSet A b f` within `R_α(y₀)` in
`weightedDualNorm`. -/
theorem exists_eq_dualLevelSetRadius {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hcons : ∃ x₀, matrixCLM A x₀ = b) (blockOf : Fin m → Fin M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ σ f)
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ dualLevelSetRadius A b f blockOf α y₀ ∧
      (∃ yStar : EuclideanSpace ℝ (Fin m), ∃ yHatStar ∈ dualOptSet A b f,
        dualObj A b f yStar ≤ dualObj A b f y₀ ∧
        weightedDualNorm A blockOf α (yStar - yHatStar) =
          dualLevelSetRadius A b f blockOf α y₀) ∧
      (∀ y : EuclideanSpace ℝ (Fin m), dualObj A b f y ≤ dualObj A b f y₀ →
        ∃ yHat ∈ dualOptSet A b f,
          weightedDualNorm A blockOf α (y - yHat) ≤ dualLevelSetRadius A b f blockOf α y₀) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    LinearMap.ker (matrixCLM A).adjoint.toLinearMap
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Wᗮ
  let distToOpt : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
    sInf ((fun yHat ↦ weightedDualNorm A blockOf α (y - yHat)) '' dualOptSet A b f)
  have hdist_nn : ∀ y, 0 ≤ distToOpt y := fun y ↦ by
    obtain ⟨yHat, -, -, heq⟩ :=
      exists_nearest_dualOpt_weightedDualNorm hσ A b hcons blockOf hf α y
    dsimp only [distToOpt]
    rw [← heq]
    exact weightedDualNorm_nonneg _ _ _ _
  have hdist_cont : Continuous distToOpt := by
    let Phi := weightedDualPhi A blockOf α
    refine Metric.continuous_iff.mpr fun y ε hε ↦ ?_
    refine ⟨ε / (‖Phi‖ + 1), div_pos hε (by positivity), fun z hz ↦ ?_⟩
    obtain ⟨yHat_z, hyHat_z, hz_min, hz_eq⟩ :=
      exists_nearest_dualOpt_weightedDualNorm hσ A b hcons blockOf hf α z
    obtain ⟨yHat_y, hyHat_y, hy_min, hy_eq⟩ :=
      exists_nearest_dualOpt_weightedDualNorm hσ A b hcons blockOf hf α y
    have h1 : distToOpt y - distToOpt z ≤ ‖Phi‖ * dist y z := by
      have hle : distToOpt y ≤ weightedDualNorm A blockOf α (y - yHat_z) := by
        dsimp only [distToOpt]; rw [← hy_eq]; exact hy_min yHat_z hyHat_z
      have htri : weightedDualNorm A blockOf α (y - yHat_z) ≤
          weightedDualNorm A blockOf α (y - z) + weightedDualNorm A blockOf α (z - yHat_z) := by
        simpa [sub_add_sub_cancel] using weightedDualNorm_add_le A blockOf α (y - z) (z - yHat_z)
      have hnorm : weightedDualNorm A blockOf α (y - z) ≤ ‖Phi‖ * dist y z := by
        rw [← norm_weightedDualPhi_eq, dist_eq_norm]
        exact Phi.le_opNorm (y - z)
      have hdz : distToOpt z = weightedDualNorm A blockOf α (z - yHat_z) := hz_eq.symm
      linarith
    have h2 : distToOpt z - distToOpt y ≤ ‖Phi‖ * dist y z := by
      have hle : distToOpt z ≤ weightedDualNorm A blockOf α (z - yHat_y) := by
        dsimp only [distToOpt]; rw [← hz_eq]; exact hz_min yHat_y hyHat_y
      have htri : weightedDualNorm A blockOf α (z - yHat_y) ≤
          weightedDualNorm A blockOf α (z - y) + weightedDualNorm A blockOf α (y - yHat_y) := by
        simpa [sub_add_sub_cancel] using weightedDualNorm_add_le A blockOf α (z - y) (y - yHat_y)
      have hnorm : weightedDualNorm A blockOf α (z - y) ≤ ‖Phi‖ * dist y z := by
        rw [← norm_weightedDualPhi_eq, dist_comm, dist_eq_norm]
        exact Phi.le_opNorm (z - y)
      have hdy : distToOpt y = weightedDualNorm A blockOf α (y - yHat_y) := hy_eq.symm
      linarith
    rw [Real.dist_eq, abs_lt]
    have hprod : ‖Phi‖ * dist z y < ε := by
      have hlt : ‖Phi‖ * dist z y < (‖Phi‖ + 1) * (ε / (‖Phi‖ + 1)) := by
        have hnn : 0 ≤ ‖Phi‖ := norm_nonneg _
        nlinarith [dist_nonneg (x := z) (y := y)]
      rwa [mul_div_cancel₀ _ (by positivity)] at hlt
    rw [dist_comm] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hproj_dist : ∀ y : EuclideanSpace ℝ (Fin m), distToOpt y = distToOpt (V.starProjection y) :=
    fun y ↦ by
      let yV := V.starProjection y
      let yW := y - yV
      have hyW : (matrixCLM A).adjoint yW = 0 := mem_ker_adjoint_sub_starProjection A y
      have hyW_neg : (matrixCLM A).adjoint (-yW) = 0 := by rw [map_neg, hyW, neg_zero]
      have him_eq : (fun yHat ↦ weightedDualNorm A blockOf α (y - yHat)) '' dualOptSet A b f =
          (fun yHat ↦ weightedDualNorm A blockOf α (yV - yHat)) '' dualOptSet A b f := by
        ext r
        constructor
        · rintro ⟨yHat, hyHat, rfl⟩
          refine ⟨yHat - yW, ?_, ?_⟩
          · rw [mem_dualOptSet_iff]
            intro z
            have hinv : dualObj A b f (yHat - yW) = dualObj A b f yHat := by
              rw [sub_eq_add_neg]
              exact dualObj_add_eq_of_mem_ker_adjoint hcons f yHat hyW_neg
            rw [hinv]
            exact (mem_dualOptSet_iff.mp hyHat) z
          · dsimp only
            rw [show yV - (yHat - yW) = y - yHat by dsimp only [yV, yW]; abel]
        · rintro ⟨yHat, hyHat, rfl⟩
          refine ⟨yHat + yW, ?_, ?_⟩
          · rw [mem_dualOptSet_iff]
            intro z
            have hinv := dualObj_add_eq_of_mem_ker_adjoint hcons f yHat hyW
            rw [hinv]
            exact (mem_dualOptSet_iff.mp hyHat) z
          · dsimp only
            rw [show y - (yHat + yW) = yV - yHat by dsimp only [yV, yW]; abel]
      dsimp only [distToOpt]
      rw [him_eq]
  have hproj_obj : ∀ y : EuclideanSpace ℝ (Fin m),
      dualObj A b f y = dualObj A b f (V.starProjection y) :=
    fun y ↦ by
      have hdiff : y = V.starProjection y + (y - V.starProjection y) := by abel
      conv_lhs => rw [hdiff]
      exact dualObj_add_eq_of_mem_ker_adjoint hcons f _ (mem_ker_adjoint_sub_starProjection A y)
  let S : Set (EuclideanSpace ℝ (Fin m)) :=
    {y : EuclideanSpace ℝ (Fin m) | dualObj A b f y ≤ dualObj A b f y₀}
  let SV : Set (EuclideanSpace ℝ (Fin m)) :=
    {y : EuclideanSpace ℝ (Fin m) | y ∈ V ∧ dualObj A b f y ≤ dualObj A b f y₀}
  have hSV_comp : IsCompact SV :=
    isCompact_dualSublevel_inter_orth hσ A b hcons hf (dualObj A b f y₀)
  have hSV_ne : SV.Nonempty := ⟨V.starProjection y₀,
    Submodule.starProjection_apply_mem V y₀, (hproj_obj y₀).symm.le⟩
  obtain ⟨yStar, hyStar_SV, hyStar_max⟩ := hSV_comp.exists_isMaxOn hSV_ne hdist_cont.continuousOn
  have himg_eq : distToOpt '' S = distToOpt '' SV := by
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨V.starProjection y, ⟨Submodule.starProjection_apply_mem V y,
        (hproj_obj y) ▸ hy⟩, (hproj_dist y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy.2, rfl⟩
  have hrad_eq : dualLevelSetRadius A b f blockOf α y₀ = distToOpt yStar := by
    rw [dualLevelSetRadius_def]
    change sSup (distToOpt '' S) = distToOpt yStar
    rw [himg_eq]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨distToOpt yStar, yStar, hyStar_SV, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hyStar_max hy
    · refine le_csSup ⟨distToOpt yStar, ?_⟩ ⟨yStar, hyStar_SV, rfl⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hyStar_max hy
  obtain ⟨yHatStar, hyHatStar_opt, -, hyHatStar_eq⟩ :=
    exists_nearest_dualOpt_weightedDualNorm hσ A b hcons blockOf hf α yStar
  refine ⟨hrad_eq ▸ hdist_nn yStar,
    ⟨yStar, yHatStar, hyHatStar_opt, hyStar_SV.2, hyHatStar_eq.trans hrad_eq.symm⟩,
    fun y hy ↦ ?_⟩
  obtain ⟨yHat, hyHat_opt, -, hyHat_eq⟩ :=
    exists_nearest_dualOpt_weightedDualNorm hσ A b hcons blockOf hf α y
  refine ⟨yHat, hyHat_opt, ?_⟩
  have hy_dist : distToOpt y ≤ distToOpt yStar := by
    rw [hproj_dist y]
    exact hyStar_max ⟨Submodule.starProjection_apply_mem V y, (hproj_obj y) ▸ hy⟩
  have hy_eq' : weightedDualNorm A blockOf α (y - yHat) = distToOpt y := hyHat_eq
  rw [hy_eq', hrad_eq]
  exact hy_dist

/-- Nonnegativity of `dualLevelSetRadius`. -/
theorem dualLevelSetRadius_nonneg {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hcons : ∃ x₀, matrixCLM A x₀ = b) (blockOf : Fin m → Fin M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ σ f)
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ dualLevelSetRadius A b f blockOf α y₀ :=
  (exists_eq_dualLevelSetRadius hσ A b hcons blockOf hf α y₀).1

end LevelSetRadius

section SublinearConvergence

/-- **`O(1/k)` expected sublinear convergence of `BK` under `α`-importance sampling**:
for a consistent system `A x = b` with nonzero rows, surjective partition `blockOf`, and
`1`-strongly convex `f`, starting from `d₀ = Aᵀ y₀`,
`(1/2) 𝔼[‖x^k - x̂‖₂²] ≤ 𝔼[D_f^{d^k}(x^k, x̂)] ≤ (2 M L̄_α / (k + 4)) R_{1 - α}(y₀)²`. -/
theorem bk_sublinear_convergence {m n M : ℕ} [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let hL := blockLip_pos A hrow blockOf hsurj
    let μ := Optimization.iidSampleMeasure (Optimization.alphaBlockPMF (blockLip A blockOf) hL α)
    let d₀ := (matrixCLM A).adjoint y₀
    let xHat := primalSol A b f
    (1 / 2 : ℝ) * ∫ ω, ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2 ∂μ ≤
        ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
          (bkPrimalX A b f blockOf d₀ ω k) ∂μ ∧
      ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
          (bkPrimalX A b f blockOf d₀ ω k) ∂μ ≤
        (2 * (M : ℝ) * Optimization.meanBlockLip (blockLip A blockOf) α / ((k : ℝ) + 4)) *
          (dualLevelSetRadius A b f blockOf (1 - α) y₀) ^ 2 := by
  intro hL μ d₀ xHat
  let p := Optimization.alphaBlockPMF (blockLip A blockOf) hL α
  let U := Optimization.partitionBlockU blockOf
  let L := blockLip A blockOf
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b hcons hf
  have hpoint_eq : ∀ ω : ℕ → Fin M,
      Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
          (bkPrimalX A b f blockOf d₀ ω k) =
        dualObj A b f (bkDualIter A b f blockOf y₀ ω k) - dualOptVal A b f := fun ω ↦ by
    obtain ⟨hd, hx⟩ := bkPrimal_eq_dual A b f blockOf y₀ ω k
    rw [hd, hx]
    exact (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf
      (bkDualIter A b f blockOf y₀ ω k)).2
  have hpoint_lb : ∀ ω : ℕ → Fin M,
      (1 / 2 : ℝ) * ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2 ≤
        Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
          (bkPrimalX A b f blockOf d₀ ω k) := fun ω ↦ by
    have hsub : bkPrimalD A b f blockOf d₀ ω k ∈
        Optimization.hilbertSubdiff f (bkPrimalX A b f blockOf d₀ ω k) := by
      rw [bkPrimalX_apply]
      exact conjGrad_mem_hilbertSubdiff zero_lt_one hf _
    have hge := strongConvexOn_subgradBregmanDiv_ge hf hsub (y := xHat)
    simpa [norm_sub_rev] using hge
  have hi_norm : Integrable (fun ω ↦ ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2) μ := by
    let F : (Fin k → Fin M) → ℝ := fun u ↦
      ‖conjGrad f ((matrixCLM A).adjoint (Optimization.rbcdIterFin U L (dualGrad A b f) y₀ k u)) -
        xHat‖ ^ 2
    have hrew : (fun ω ↦ ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2) =
        fun ω ↦ F (Optimization.prefixView k ω) := by
      ext ω
      rw [(bkPrimal_eq_dual A b f blockOf y₀ ω k).2, bkDualIter_def,
        Optimization.rbcdIter_eq_rbcdIterFin]
    rw [hrew, show μ = Optimization.coordSampleMeasure (fun _ ↦ p) from rfl]
    exact Optimization.integrable_comp_prefixView (fun _ ↦ p) k F
  have hi_breg : Integrable (fun ω ↦
      Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
        (bkPrimalX A b f blockOf d₀ ω k)) μ := by
    let F : (Fin k → Fin M) → ℝ := fun u ↦
      dualObj A b f (Optimization.rbcdIterFin U L (dualGrad A b f) y₀ k u) - dualOptVal A b f
    have hrew : (fun ω ↦ Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
        (bkPrimalX A b f blockOf d₀ ω k)) = fun ω ↦ F (Optimization.prefixView k ω) := by
      ext ω
      rw [hpoint_eq ω, bkDualIter_def, Optimization.rbcdIter_eq_rbcdIterFin]
    rw [hrew, show μ = Optimization.coordSampleMeasure (fun _ ↦ p) from rfl]
    exact Optimization.integrable_comp_prefixView (fun _ ↦ p) k F
  have h1 : (1 / 2 : ℝ) * ∫ ω, ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2 ∂μ ≤
      ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
        (bkPrimalX A b f blockOf d₀ ω k) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hi_norm.const_mul (1 / 2 : ℝ)) hi_breg hpoint_lb
  have hlow : ∀ y : EuclideanSpace ℝ (Fin m), dualOptVal A b f ≤ dualObj A b f y := fun y ↦ by
    rw [hopt.2.1]
    exact weakDuality_primalDual zero_lt_one hf (primalSol_spec zero_lt_one A b hcons hf).1 y
  obtain ⟨hR_nn, -, hR_level⟩ :=
    exists_eq_dualLevelSetRadius zero_lt_one A b hcons blockOf hf (1 - α) y₀
  have hlevel : ∀ y : EuclideanSpace ℝ (Fin m), dualObj A b f y ≤ dualObj A b f y₀ →
      ∃ yStar : EuclideanSpace ℝ (Fin m), dualObj A b f yStar = dualOptVal A b f ∧
        Optimization.blockWeightedNormSq U (fun i ↦ (L i) ^ (1 - α)) (y - yStar) ≤
          (dualLevelSetRadius A b f blockOf (1 - α) y₀) ^ 2 := fun y hy ↦ by
    obtain ⟨yHat, hyHat, hdist_le⟩ := hR_level y hy
    refine ⟨yHat, ?_, ?_⟩
    · rw [hopt.2.1]
      exact (hopt.2.2.1 yHat).mp hyHat
    · rw [← weightedDualNormSq_def, ← weightedDualNorm_sq]
      exact pow_le_pow_left₀ (weightedDualNorm_nonneg _ _ _ _) hdist_le 2
  have hrbcd := Optimization.rbcd_sub_expectation_le
    (Optimization.isOrthogonalBlockFamily_partition blockOf)
    (convexOn_dualObj zero_lt_one A b hf)
    (hasBlockLipschitzGrad_dualObj_one A b blockOf hf) hL α hlow hR_nn y₀ hlevel k
  have hint_eq : ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf d₀ ω k) xHat
      (bkPrimalX A b f blockOf d₀ ω k) ∂μ =
      ∫ ω, (dualObj A b f (bkDualIter A b f blockOf y₀ ω k) - dualOptVal A b f) ∂μ :=
    integral_congr_ae (Eventually.of_forall hpoint_eq)
  exact ⟨h1, hint_eq ▸ hrbcd⟩

/-- Uniform-sampling (`α = 0`) specialization of `bk_sublinear_convergence`:
`𝔼[‖x^k - x̂‖₂²] ≤ (4 M / (k + 4)) R₁(y₀)²`. -/
theorem bk_sublinear_convergence_uniform {m n M : ℕ} [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let μ := Optimization.uniformIidMeasure M
    let d₀ := (matrixCLM A).adjoint y₀
    let xHat := primalSol A b f
    ∫ ω, ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2 ∂μ ≤
      (4 * (M : ℝ) / ((k : ℝ) + 4)) * (dualLevelSetRadius A b f blockOf 1 y₀) ^ 2 := by
  have h := bk_sublinear_convergence hrow hcons blockOf hsurj hf 0 y₀ k
  have hpmf : Optimization.alphaBlockPMF (blockLip A blockOf) (blockLip_pos A hrow blockOf hsurj)
      0 = Optimization.uniformFinPMF M := Optimization.alphaBlockPMF_zero _ _
  have hmean : Optimization.meanBlockLip (blockLip A blockOf) 0 = 1 :=
    Optimization.meanBlockLip_zero _
  dsimp only at h ⊢
  rw [hpmf, ← Optimization.uniformIidMeasure_def, hmean, mul_one, sub_zero] at h
  calc ∫ ω, ‖bkPrimalX A b f blockOf ((matrixCLM A).adjoint y₀) ω k - primalSol A b f‖ ^ 2
        ∂Optimization.uniformIidMeasure M
      ≤ 2 * (2 * (M : ℝ) / ((k : ℝ) + 4) * (dualLevelSetRadius A b f blockOf 1 y₀) ^ 2) := by
          linarith [h.1, h.2]
    _ = (4 * (M : ℝ) / ((k : ℝ) + 4)) * (dualLevelSetRadius A b f blockOf 1 y₀) ^ 2 := by ring

/-- Lipschitz-proportional (`α = 1`) specialization of `bk_sublinear_convergence`:
`𝔼[‖x^k - x̂‖₂²] ≤ (4 M L̄ / (k + 4)) R₀(y₀)²`. -/
theorem bk_sublinear_convergence_lip {m n M : ℕ} [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let hL := blockLip_pos A hrow blockOf hsurj
    let μ := Optimization.iidSampleMeasure (Optimization.alphaBlockPMF (blockLip A blockOf) hL 1)
    let d₀ := (matrixCLM A).adjoint y₀
    let xHat := primalSol A b f
    ∫ ω, ‖bkPrimalX A b f blockOf d₀ ω k - xHat‖ ^ 2 ∂μ ≤
      (4 * (M : ℝ) * Optimization.meanBlockLip (blockLip A blockOf) 1 / ((k : ℝ) + 4)) *
        (dualLevelSetRadius A b f blockOf 0 y₀) ^ 2 := by
  have h := bk_sublinear_convergence hrow hcons blockOf hsurj hf 1 y₀ k
  dsimp only at h ⊢
  rw [sub_self] at h
  calc ∫ ω, ‖bkPrimalX A b f blockOf ((matrixCLM A).adjoint y₀) ω k - primalSol A b f‖ ^ 2
        ∂Optimization.iidSampleMeasure
          (Optimization.alphaBlockPMF (blockLip A blockOf) (blockLip_pos A hrow blockOf hsurj) 1)
      ≤ 2 * (2 * (M : ℝ) * Optimization.meanBlockLip (blockLip A blockOf) 1 / ((k : ℝ) + 4) *
          (dualLevelSetRadius A b f blockOf 0 y₀) ^ 2) := by linarith [h.1, h.2]
    _ = (4 * (M : ℝ) * Optimization.meanBlockLip (blockLip A blockOf) 1 / ((k : ℝ) + 4)) *
          (dualLevelSetRadius A b f blockOf 0 y₀) ^ 2 := by ring

/-- **`O(1/k^2)` expected sublinear convergence of `ARBK`**: for a consistent system `A x = b`
with nonzero rows, surjective partition `blockOf`, `1`-strongly convex `f`, uniform block
sampling, and any dual solution `yHat ∈ dualOptSet A b f`, for all `k : ℕ`,
`(1/2) 𝔼[‖x^k - x̂‖₂²] ≤ 𝔼[D_f^{d^k}(x^k, x̂)] ≤ (4 M^2 / (k - 1 + 2 M)^2) C₀`. -/
theorem arbk_sublinear_convergence {m n M : ℕ} [NeZero M] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ (1 : ℝ) f)
    (y₀ : EuclideanSpace ℝ (Fin m)) {yHat : EuclideanSpace ℝ (Fin m)}
    (hyHat : yHat ∈ dualOptSet A b f) (k : ℕ) :
    let μ := Optimization.uniformIidMeasure M
    let xHat := primalSol A b f
    let d₀ := (matrixCLM A).adjoint y₀
    let x₀ := conjGrad f d₀
    let C₀ := (1 - (M : ℝ)⁻¹) * Optimization.subgradBregmanDiv f d₀ xHat x₀ +
      (1 / 2 : ℝ) * Optimization.blockWeightedNormSq (Optimization.partitionBlockU blockOf)
        (blockLip A blockOf) (y₀ - yHat)
    (1 / 2 : ℝ) * ∫ ω, ‖arbkPrimalX A b f blockOf y₀ y₀ ω k - xHat‖ ^ 2 ∂μ ≤
        ∫ ω, Optimization.subgradBregmanDiv f (arbkPrimalD A b f blockOf y₀ y₀ ω k) xHat
          (arbkPrimalX A b f blockOf y₀ y₀ ω k) ∂μ ∧
      ∫ ω, Optimization.subgradBregmanDiv f (arbkPrimalD A b f blockOf y₀ y₀ ω k) xHat
          (arbkPrimalX A b f blockOf y₀ y₀ ω k) ∂μ ≤
        (4 * (M : ℝ) ^ 2 / ((k : ℝ) - 1 + 2 * (M : ℝ)) ^ 2) * C₀ := by
  intro μ xHat d₀ x₀ C₀
  let U := Optimization.partitionBlockU blockOf
  let L := blockLip A blockOf
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b hcons hf
  have hyHat_val : dualObj A b f yHat = dualOptVal A b f := by
    rw [hopt.2.1]
    exact (hopt.2.2.1 yHat).mp hyHat
  have hpoint_eq : ∀ ω : ℕ → Fin M,
      Optimization.subgradBregmanDiv f (arbkPrimalD A b f blockOf y₀ y₀ ω k) xHat
          (arbkPrimalX A b f blockOf y₀ y₀ ω k) =
        dualObj A b f (arbkDualY A b f blockOf y₀ y₀ ω k) - dualOptVal A b f := fun ω ↦ by
    obtain ⟨hd, hx⟩ := arbkPrimal_eq_dual A b f blockOf y₀ y₀ ω k
    rw [hd, hx]
    exact (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf
      (arbkDualY A b f blockOf y₀ y₀ ω k)).2
  have hpoint_lb : ∀ ω : ℕ → Fin M,
      (1 / 2 : ℝ) * ‖arbkPrimalX A b f blockOf y₀ y₀ ω k - xHat‖ ^ 2 ≤
        Optimization.subgradBregmanDiv f (arbkPrimalD A b f blockOf y₀ y₀ ω k) xHat
          (arbkPrimalX A b f blockOf y₀ y₀ ω k) := fun ω ↦ by
    have hsub : arbkPrimalD A b f blockOf y₀ y₀ ω k ∈
        Optimization.hilbertSubdiff f (arbkPrimalX A b f blockOf y₀ y₀ ω k) := by
      rw [arbkPrimalX_def]
      exact conjGrad_mem_hilbertSubdiff zero_lt_one hf _
    have hge := strongConvexOn_subgradBregmanDiv_ge hf hsub (y := xHat)
    simpa [norm_sub_rev] using hge
  have hi_norm : Integrable (fun ω ↦ ‖arbkPrimalX A b f blockOf y₀ y₀ ω k - xHat‖ ^ 2) μ := by
    let F : (Fin k → Fin M) → ℝ := fun u ↦
      ‖conjGrad f ((matrixCLM A).adjoint (Optimization.approxIterFin U L (dualGrad A b f)
        y₀ y₀ k u).1) - xHat‖ ^ 2
    have hrew : (fun ω ↦ ‖arbkPrimalX A b f blockOf y₀ y₀ ω k - xHat‖ ^ 2) =
        fun ω ↦ F (Optimization.prefixView k ω) := by
      ext ω
      rw [arbkPrimalX_def, arbkPrimalD_def, arbkDualY_def, Optimization.approxY_eq_approxIterFin]
    rw [hrew, show μ = Optimization.coordSampleMeasure (fun _ ↦ Optimization.uniformFinPMF M) from
      rfl]
    exact Optimization.integrable_comp_prefixView (fun _ ↦ Optimization.uniformFinPMF M) k F
  have hi_breg : Integrable (fun ω ↦
      Optimization.subgradBregmanDiv f (arbkPrimalD A b f blockOf y₀ y₀ ω k) xHat
        (arbkPrimalX A b f blockOf y₀ y₀ ω k)) μ := by
    let F : (Fin k → Fin M) → ℝ := fun u ↦
      dualObj A b f (Optimization.approxIterFin U L (dualGrad A b f) y₀ y₀ k u).1 -
        dualOptVal A b f
    have hrew : (fun ω ↦ Optimization.subgradBregmanDiv f (arbkPrimalD A b f blockOf y₀ y₀ ω k)
        xHat (arbkPrimalX A b f blockOf y₀ y₀ ω k)) =
        fun ω ↦ F (Optimization.prefixView k ω) := by
      ext ω
      rw [hpoint_eq ω, arbkDualY_def, Optimization.approxY_eq_approxIterFin]
    rw [hrew, show μ = Optimization.coordSampleMeasure (fun _ ↦ Optimization.uniformFinPMF M) from
      rfl]
    exact Optimization.integrable_comp_prefixView (fun _ ↦ Optimization.uniformFinPMF M) k F
  have h1 : (1 / 2 : ℝ) * ∫ ω, ‖arbkPrimalX A b f blockOf y₀ y₀ ω k - xHat‖ ^ 2 ∂μ ≤
      ∫ ω, Optimization.subgradBregmanDiv f (arbkPrimalD A b f blockOf y₀ y₀ ω k) xHat
        (arbkPrimalX A b f blockOf y₀ y₀ ω k) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hi_norm.const_mul (1 / 2 : ℝ)) hi_breg hpoint_lb
  have hC₀_eq : dualObj A b f y₀ - dualObj A b f yHat =
      Optimization.subgradBregmanDiv f d₀ xHat x₀ := by
    rw [hyHat_val]
    exact (subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf y₀).2.symm
  have hmin : IsMinOn (dualObj A b f) Set.univ yHat := by
    simpa only [dualOptSet_def, Set.mem_ofPred_eq] using hyHat
  have happrox : ∫ ω, (dualObj A b f (arbkDualY A b f blockOf y₀ y₀ ω k) - dualOptVal A b f) ∂μ ≤
      (4 * (M : ℝ) ^ 2 / ((k : ℝ) - 1 + 2 * (M : ℝ)) ^ 2) * C₀ := by
    rw [← hyHat_val]
    have hbd : ∫ ω, (dualObj A b f (arbkDualY A b f blockOf y₀ y₀ ω k) - dualObj A b f yHat) ∂μ ≤
        (4 * (M : ℝ) ^ 2 / ((k : ℝ) - 1 + 2 * (M : ℝ)) ^ 2) *
          ((1 - (M : ℝ)⁻¹) * (dualObj A b f y₀ - dualObj A b f yHat) +
            (1 / 2 : ℝ) * Optimization.blockWeightedNormSq U L (y₀ - yHat)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa only [Nat.cast_zero, arbkDualY_def] using
          Optimization.approx_sub_expectation_le_zero
            (Optimization.isOrthogonalBlockFamily_partition blockOf)
            (convexOn_dualObj zero_lt_one A b hf)
            (hasBlockLipschitzGrad_dualObj_one A b blockOf hf)
            (blockLip_pos A hrow blockOf hsurj) hmin
      · exact Optimization.approx_sub_expectation_le
          (Optimization.isOrthogonalBlockFamily_partition blockOf)
          (convexOn_dualObj zero_lt_one A b hf)
          (hasBlockLipschitzGrad_dualObj_one A b blockOf hf)
          (blockLip_pos A hrow blockOf hsurj) hmin hk
    simpa only [C₀, hC₀_eq] using hbd
  have hint_eq : ∫ ω, Optimization.subgradBregmanDiv f (arbkPrimalD A b f blockOf y₀ y₀ ω k) xHat
      (arbkPrimalX A b f blockOf y₀ y₀ ω k) ∂μ =
      ∫ ω, (dualObj A b f (arbkDualY A b f blockOf y₀ y₀ ω k) - dualOptVal A b f) ∂μ :=
    integral_congr_ae (Eventually.of_forall hpoint_eq)
  exact ⟨h1, hint_eq ▸ happrox⟩

end SublinearConvergence

end Papers.arxiv_2310_17338
