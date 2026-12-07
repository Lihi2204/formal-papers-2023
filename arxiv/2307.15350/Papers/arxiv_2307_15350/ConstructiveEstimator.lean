module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v3), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2307_15350.LagrangeKKT
public import Papers.arxiv_2307_15350.WorstRisk

import Mathlib.Data.List.GetD
import Mathlib.Topology.Instances.Matrix

/-!
# Constructive Candidate Reduction and Strong Consistency (Theorem 1)

Formalization of the constructive candidate sets $\hat{B}_{\mathrm{inf}}$, $\hat{B}_{\mathrm{int}}$,
the finite-search-space characterization Eq. (4.14), pointwise candidate convergence along
Lagrange intersections (Appendix A Step 5), and strong consistency of the constructive estimator
for $k = 1$ (all $\tau \ge -1/2$) and $k = 2, \tau = 0$ (both abstract moment parameters and SEM
environments) in Kennerberg and Wit (2023), *Optimal worst-risk minimization in structural equation
models with random coefficients* (`arXiv:2307.15350v3`).

## Main declarations

- **Inflexion points & intersection candidates**: `inflexionPoint`,
  `inflexionPoint_eq_gramPlus_add_smul_gramDelta`, `inflexionSet`, `lagrangePoint`,
  `pairLagrangeCandidates`, `pairIntersectionSet`, `intersectionSet`,
  `constructiveCandidateSet`, `constructiveArgmin`.
- **Exact finite-set reduction (`Theorem 1`, Eq. (4.14))**:
  `constructiveArgmin_eq_worstRiskMinimizersOfParam_of_one`,
  `constructiveArgmin_eq_worstRiskMinimizersOfParam_of_two_zero`.
- **Convergence & strong consistency**: `tendsto_lagrangePoint`,
  `tendsto_lagrangeCandidates_of_isRegularPairParam`,
  `tendsto_constructiveArgmin_of_tendsto_envParam_of_one`,
  `tendsto_constructiveArgmin_of_tendsto_envParam_of_two_zero`,
  `ae_tendsto_constructiveEstimator_of_one`, `ae_tendsto_constructiveEstimator_of_two_zero`,
  `ae_tendsto_semConstructiveEstimator_of_one`, `ae_tendsto_semConstructiveEstimator_of_two_zero`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v3`):
- Section 4.1 (Eq. (4.13), Theorem 1, Eq. (4.14),
  lines 503–526): `inflexionSet`, `pairIntersectionSet`, `intersectionSet`,
  `constructiveCandidateSet`, `constructiveArgmin`, and the constructive Theorem 1 statements.
- Appendix A, Part 2, Steps 1–5 (lines 907–1061):
  `constructiveArgmin_eq_worstRiskMinimizersOfParam_of_two_zero`,
  `tendsto_lagrangeCandidates_of_isRegularPairParam`,
  `ae_tendsto_constructiveEstimator_of_two_zero`.

## Formalization Notes

- For $k = 2$ with $\tau \neq 0$ and for $k \ge 3$ even at $\tau = 0$, the literal
  $\tau$-independent `constructiveCandidateSet` can miss the unique global worst-risk minimizer
  (counterexamples in `Papers.arxiv_2307_15350.Counterexamples`). Here we prove the literal
  constructive reduction and consistency for $k = 1$ (all $\tau \ge -1/2$) and $k = 2$ ($\tau = 0$);
  the $\tau$-shifted pairwise repair for $k = 2$ and all $\tau \ge -1/2$ is proved in
  `ShiftedEstimator.lean`, complementing global consistency for arbitrary $k \ge 1, \tau \ge -1/2$
  in `Estimation.lean`.
-/

public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped Topology Function

section ConstructiveCandidates

variable {p k : ℕ}

/-- Unconstrained inflexion point `((1 + τ) G₁ - τ G₀)⁻¹ ((1 + τ) b₁ - τ b₀)` minimizing the
shifted quadratic risk `h₁(β) = (1 + τ) R₁(β) - τ R₀(β)`. -/
noncomputable def inflexionPoint (τ : ℝ) (θ₀ θ₁ : EnvParam p) : Fin p → ℝ :=
  let θ_sh := shiftedEnvParam τ θ₀ θ₁
  (symMatrixOf θ_sh)⁻¹ *ᵥ crossVecOf θ_sh

lemma inflexionPoint_def (τ : ℝ) (θ₀ θ₁ : EnvParam p) :
    inflexionPoint τ θ₀ θ₁ =
      (symMatrixOf (shiftedEnvParam τ θ₀ θ₁))⁻¹ *ᵥ
        crossVecOf (shiftedEnvParam τ θ₀ θ₁) := (rfl)

/-- Exact correspondence between `inflexionPoint` and the paper's Gram formula
`(G_+ + γ G_Δ)⁻¹ (Z_+ + γ Z_Δ)` with the corrected weight `γ = 1 + 2 * τ`. -/
theorem inflexionPoint_eq_gramPlus_add_smul_gramDelta (τ : ℝ) (θ₀ θ₁ : EnvParam p)
    (hpd : (symMatrixOf (shiftedEnvParam τ θ₀ θ₁)).PosDef) :
    inflexionPoint τ θ₀ θ₁ =
      ((symMatrixOf θ₀ + symMatrixOf θ₁) +
          (1 + 2 * τ) • (symMatrixOf θ₁ - symMatrixOf θ₀))⁻¹ *ᵥ
        ((crossVecOf θ₀ + crossVecOf θ₁) +
          (1 + 2 * τ) • (crossVecOf θ₁ - crossVecOf θ₀)) := by
  let θ_sh := shiftedEnvParam τ θ₀ θ₁
  have hmat_eq : (symMatrixOf θ₀ + symMatrixOf θ₁) +
      (1 + 2 * τ) • (symMatrixOf θ₁ - symMatrixOf θ₀) =
      (2 : ℝ) • symMatrixOf θ_sh := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, θ_sh,
      symMatrixOf_shiftedEnvParam]
    ring
  have hvec_eq : (crossVecOf θ₀ + crossVecOf θ₁) +
      (1 + 2 * τ) • (crossVecOf θ₁ - crossVecOf θ₀) =
      (2 : ℝ) • crossVecOf θ_sh := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, θ_sh,
      crossVecOf_shiftedEnvParam, crossVecOf_apply]
    ring
  have hunit : IsUnit (symMatrixOf θ_sh) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hpd.det_pos.ne'.isUnit
  have hinv_eq : ((2 : ℝ) • symMatrixOf θ_sh)⁻¹ = (2⁻¹ : ℝ) • (symMatrixOf θ_sh)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
  rw [hmat_eq, hvec_eq, hinv_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul, inflexionPoint_def]

/-- When `(1 + τ) G₁ - τ G₀` is positive definite, `inflexionPoint τ θ₀ θ₁` is the unique
global minimizer of `quadFormOfEnvParam (shiftedEnvParam τ θ₀ θ₁)`. -/
theorem isMinOn_inflexionPoint {τ : ℝ} {θ₀ θ₁ : EnvParam p}
    (hpd : (symMatrixOf (shiftedEnvParam τ θ₀ θ₁)).PosDef) :
    IsMinOn (quadFormOfEnvParam (shiftedEnvParam τ θ₀ θ₁)) Set.univ
        (inflexionPoint τ θ₀ θ₁) ∧
      ∀ β : Fin p → ℝ, IsMinOn (quadFormOfEnvParam (shiftedEnvParam τ θ₀ θ₁)) Set.univ β →
        β = inflexionPoint τ θ₀ θ₁ := by
  let θ_sh := shiftedEnvParam τ θ₀ θ₁
  let H := symMatrixOf θ_sh
  let b := crossVecOf θ_sh
  let β₀ := inflexionPoint τ θ₀ θ₁
  have hunit : IsUnit H := (Matrix.isUnit_iff_isUnit_det _).mpr hpd.det_pos.ne'.isUnit
  have hHβ₀ : H *ᵥ β₀ = b := by
    dsimp [β₀, H, b]; rw [inflexionPoint_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hsym : H.IsSymm := symMatrixOf_isSymm θ_sh
  have hdiff (β : Fin p → ℝ) :
      quadFormOfEnvParam θ_sh β - quadFormOfEnvParam θ_sh β₀ =
        (β - β₀) ⬝ᵥ (H *ᵥ (β - β₀)) := by
    have hcross : β₀ ⬝ᵥ (H *ᵥ β) = β ⬝ᵥ (H *ᵥ β₀) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
    rw [quadFormOfEnvParam_def, quadFormOfEnvParam_def]
    change β ⬝ᵥ (H *ᵥ β) - 2 * (b ⬝ᵥ β) + targetSqOf θ_sh -
        (β₀ ⬝ᵥ (H *ᵥ β₀) - 2 * (b ⬝ᵥ β₀) + targetSqOf θ_sh) =
      (β - β₀) ⬝ᵥ (H *ᵥ (β - β₀))
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hcross, hHβ₀]
    rw [dotProduct_comm b β, dotProduct_comm b β₀]
    ring
  refine ⟨fun β _ ↦ ?_, fun β hβ ↦ ?_⟩
  · have hnn : 0 ≤ (β - β₀) ⬝ᵥ (H *ᵥ (β - β₀)) := by
      simpa only [star_trivial] using hpd.posSemidef.dotProduct_mulVec_nonneg (β - β₀)
    have hsub : 0 ≤ quadFormOfEnvParam θ_sh β - quadFormOfEnvParam θ_sh β₀ :=
      (hdiff β).symm ▸ hnn
    exact sub_nonneg.mp hsub
  · by_contra hne
    have hpos : 0 < (β - β₀) ⬝ᵥ (H *ᵥ (β - β₀)) := by
      simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    have hle : quadFormOfEnvParam θ_sh β ≤ quadFormOfEnvParam θ_sh β₀ := hβ (Set.mem_univ β₀)
    have hsub : 0 < quadFormOfEnvParam θ_sh β - quadFormOfEnvParam θ_sh β₀ :=
      (hdiff β).symm ▸ hpos
    linarith

/-- Continuity of `inflexionPoint` around any point with positive-definite shifted Hessian. -/
theorem tendsto_inflexionPoint {ι : Type*} {l : Filter ι} {τ : ℝ} {θ₀ θ₁ : EnvParam p}
    (hpd : (symMatrixOf (shiftedEnvParam τ θ₀ θ₁)).PosDef)
    {θ₀_n θ₁_n : ι → EnvParam p} (ht₀ : Tendsto θ₀_n l (𝓝 θ₀)) (ht₁ : Tendsto θ₁_n l (𝓝 θ₁)) :
    Tendsto (fun n ↦ inflexionPoint τ (θ₀_n n) (θ₁_n n)) l (𝓝 (inflexionPoint τ θ₀ θ₁)) := by
  have hsh : Tendsto (fun n ↦ shiftedEnvParam τ (θ₀_n n) (θ₁_n n)) l
      (𝓝 (shiftedEnvParam τ θ₀ θ₁)) := by
    rw [tendsto_pi_nhds]; intro idx
    simp only [shiftedEnvParam_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ht₁) idx)).sub
      (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ht₀) idx))
  have hH_ten : Tendsto (fun n ↦ symMatrixOf (shiftedEnvParam τ (θ₀_n n) (θ₁_n n))) l
      (𝓝 (symMatrixOf (shiftedEnvParam τ θ₀ θ₁))) :=
    (continuous_matrix fun i j ↦ by
      simp only [symMatrixOf_apply]; exact continuous_apply _).continuousAt.tendsto.comp hsh
  have hb_ten : Tendsto (fun n ↦ crossVecOf (shiftedEnvParam τ (θ₀_n n) (θ₁_n n))) l
      (𝓝 (crossVecOf (shiftedEnvParam τ θ₀ θ₁))) :=
    (continuous_pi fun i ↦ by
      simp only [crossVecOf_apply]; exact continuous_apply _).continuousAt.tendsto.comp hsh
  have hH_inv_ten :
      Tendsto (fun n ↦ (symMatrixOf (shiftedEnvParam τ (θ₀_n n) (θ₁_n n)))⁻¹) l
        (𝓝 (symMatrixOf (shiftedEnvParam τ θ₀ θ₁))⁻¹) :=
    (continuousAt_matrix_inv (symMatrixOf (shiftedEnvParam τ θ₀ θ₁))
      (by simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hpd.det_pos.ne')).tendsto.comp
      hH_ten
  have hpair := hH_inv_ten.prodMk_nhds hb_ten
  have hcont : Continuous fun q : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦ q.1 *ᵥ q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  simp_rw [inflexionPoint_def]
  exact hcont.continuousAt.tendsto.comp hpair

/-- Set of environment inflexion points `B_inf`. -/
@[expose]
noncomputable def inflexionSet (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) :
    Set (Fin p → ℝ) :=
  Set.range fun i : Fin k ↦ inflexionPoint τ θ₀ (θ i)

lemma inflexionSet_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) :
    inflexionSet τ θ₀ θ = Set.range fun i : Fin k ↦ inflexionPoint τ θ₀ (θ i) := (rfl)

lemma inflexionSet_finite (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) :
    (inflexionSet τ θ₀ θ).Finite :=
  Set.finite_range _

/-- Lagrange predictor point `M(λ)⁻¹ C(λ)` associated to pair parameters `φ` and multiplier `λ`. -/
@[expose]
noncomputable def lagrangePoint (φ : PairParam p) (lam : ℝ) : Fin p → ℝ :=
  (affineCovMatrixAt φ lam)⁻¹ *ᵥ affineTargetVecAt φ lam

lemma lagrangePoint_def (φ : PairParam p) (lam : ℝ) :
    lagrangePoint φ lam = (affineCovMatrixAt φ lam)⁻¹ *ᵥ affineTargetVecAt φ lam := (rfl)

/-- Joint continuity of `lagrangePoint` at any `(φ, λ)` with `det(M(λ)) ≠ 0`. -/
theorem tendsto_lagrangePoint {ι : Type*} {l : Filter ι} {φ : PairParam p} {lam : ℝ}
    (hdet : (affineCovMatrixAt φ lam).det ≠ 0) {φ_n : ι → PairParam p} {lam_n : ι → ℝ}
    (hφ : Tendsto φ_n l (𝓝 φ)) (hlam : Tendsto lam_n l (𝓝 lam)) :
    Tendsto (fun n ↦ lagrangePoint (φ_n n) (lam_n n)) l (𝓝 (lagrangePoint φ lam)) := by
  have hM_cont : Continuous fun q : PairParam p × ℝ ↦ affineCovMatrixAt q.1 q.2 := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [affineCovMatrixAt_def, affineCovMatrix_apply, symMatrixOf_apply, pairLeft_def,
      pairRight_def, Function.comp_apply]
    exact ((continuous_apply _).comp continuous_fst).sub
      (continuous_snd.mul (((continuous_apply _).comp continuous_fst).sub
        ((continuous_apply _).comp continuous_fst)))
  have hC_cont : Continuous fun q : PairParam p × ℝ ↦ affineTargetVecAt q.1 q.2 := by
    refine continuous_pi fun i ↦ ?_
    simp only [affineTargetVecAt_def, affineTargetVec_apply, crossVecOf_apply, pairLeft_def,
      pairRight_def, Function.comp_apply]
    exact ((continuous_apply _).comp continuous_fst).sub
      (continuous_snd.mul (((continuous_apply _).comp continuous_fst).sub
        ((continuous_apply _).comp continuous_fst)))
  have hpair := hφ.prodMk_nhds hlam
  have hM_ten := hM_cont.continuousAt.tendsto.comp hpair
  have hC_ten := hC_cont.continuousAt.tendsto.comp hpair
  have hMinv_ten : Tendsto (fun n ↦ (affineCovMatrixAt (φ_n n) (lam_n n))⁻¹) l
      (𝓝 (affineCovMatrixAt φ lam)⁻¹) :=
    (continuousAt_matrix_inv (affineCovMatrixAt φ lam)
      (by simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).tendsto.comp hM_ten
  simp_rw [lagrangePoint_def]
  exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp
    (hMinv_ten.prodMk_nhds hC_ten)

/-- All nonsingular Lagrange points `M(λ)⁻¹ C(λ)` generated by real roots `λ` of
`lagrangePolyAt φ`. -/
@[expose]
noncomputable def pairLagrangeCandidates (φ : PairParam p) : Set (Fin p → ℝ) :=
  {β | ∃ lam ∈ sortedRealRoots (lagrangePolyAt φ),
    (affineCovMatrixAt φ lam).det ≠ 0 ∧ β = lagrangePoint φ lam}

lemma pairLagrangeCandidates_def (φ : PairParam p) :
    pairLagrangeCandidates φ =
      {β | ∃ lam ∈ sortedRealRoots (lagrangePolyAt φ),
        (affineCovMatrixAt φ lam).det ≠ 0 ∧ β = lagrangePoint φ lam} := (rfl)

lemma pairLagrangeCandidates_finite (φ : PairParam p) : (pairLagrangeCandidates φ).Finite := by
  refine ((sortedRealRoots (lagrangePolyAt φ)).toFinset.finite_toSet.image
    (lagrangePoint φ)).subset fun β hβ ↦ ?_
  rcases hβ with ⟨lam, hlam, _, rfl⟩
  exact ⟨lam, List.mem_toFinset.mpr hlam, rfl⟩

lemma quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates {φ : PairParam p} {β : Fin p → ℝ}
    (hβ : β ∈ pairLagrangeCandidates φ) : quadRiskDiffAt φ β = 0 := by
  rcases hβ with ⟨lam, hlam, hdet, rfl⟩
  have hpoly_ne : lagrangePolyAt φ ≠ 0 := by
    intro h0
    rw [h0, sortedRealRoots_zero] at hlam
    simp at hlam
  have hroot : (lagrangePolyAt φ).eval lam = 0 :=
    ((mem_sortedRealRoots hpoly_ne).mp hlam).eq_zero
  rw [eval_lagrangePolyAt_eq_det_sq_mul_quadRiskDiff φ hdet] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero 2 hdet)

/-- Pairwise intersection candidate set `B^{i,j}` (Eq. (4.13)): minimizers of the left risk
over `pairLagrangeCandidates φ`. -/
@[expose]
noncomputable def pairIntersectionSet (φ : PairParam p) : Set (Fin p → ℝ) :=
  {β ∈ pairLagrangeCandidates φ | ∀ β' ∈ pairLagrangeCandidates φ,
    quadFormOfEnvParam (pairLeft φ) β ≤ quadFormOfEnvParam (pairLeft φ) β'}

lemma pairIntersectionSet_def (φ : PairParam p) :
    pairIntersectionSet φ =
      {β ∈ pairLagrangeCandidates φ | ∀ β' ∈ pairLagrangeCandidates φ,
        quadFormOfEnvParam (pairLeft φ) β ≤ quadFormOfEnvParam (pairLeft φ) β'} := (rfl)

lemma pairIntersectionSet_finite (φ : PairParam p) : (pairIntersectionSet φ).Finite :=
  (pairLagrangeCandidates_finite φ).subset fun _ h ↦ h.1

lemma pairIntersectionSet_eq_empty_of_disjoint {φ : PairParam p}
    (hdisj : ¬ ∃ β : Fin p → ℝ, quadRiskDiffAt φ β = 0) :
    pairIntersectionSet φ = ∅ := by
  ext β; simp only [Set.mem_empty_iff_false, iff_false]
  intro hβ
  exact hdisj ⟨β, quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates hβ.1⟩

private lemma quadForm_ge_of_outside_box {θ : EnvParam p} {lam M Bnd : ℝ}
    (hlam : 0 < lam) (hcoerc : ∀ β : Fin p → ℝ, lam * (∑ r : Fin p, β r ^ 2) - M ≤
      quadFormOfEnvParam θ β)
    {β : Fin p → ℝ} (hout : ∃ r : Fin p, √(max 1 ((Bnd + M + 1) / lam)) < |β r|) :
    Bnd + 1 ≤ quadFormOfEnvParam θ β := by
  let Rsq : ℝ := max 1 ((Bnd + M + 1) / lam)
  obtain ⟨r₀, hr₀⟩ := hout
  have hRsq_pos : 0 < Rsq := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : Rsq < β r₀ ^ 2 := by
    nlinarith [Real.sq_sqrt hRsq_pos.le, Real.sqrt_nonneg Rsq, sq_abs (β r₀)]
  have hsum_gt : Rsq ≤ ∑ r : Fin p, β r ^ 2 :=
    h1.le.trans (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))
  have hle1 : Bnd + 1 ≤ lam * Rsq - M := by
    have := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) ((Bnd + M + 1) / lam)) hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at this
    linarith
  have hle2 : lam * Rsq - M ≤ lam * (∑ r : Fin p, β r ^ 2) - M := by
    linarith [mul_le_mul_of_nonneg_left hsum_gt hlam.le]
  linarith [hcoerc β]

private lemma exists_isMinOn_quadForm_of_isClosed {θ : EnvParam p} (hθ : (symMatrixOf θ).PosDef)
    {S : Set (Fin p → ℝ)} (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    ∃ β ∈ S, IsMinOn (quadFormOfEnvParam θ) S β := by
  obtain ⟨lam, hlam, M, δ, hδ, hcoerc⟩ := quadFormOfEnvParam_posDef_coercive_nbhd hθ
  have hcoerc0 (β : Fin p → ℝ) : lam * (∑ r : Fin p, β r ^ 2) - M ≤ quadFormOfEnvParam θ β :=
    hcoerc θ (fun idx ↦ by simpa only [sub_self, abs_zero] using hδ) β
  obtain ⟨β_init, hβ_init⟩ := hS_ne
  let Bnd : ℝ := quadFormOfEnvParam θ β_init
  let Rsq : ℝ := max 1 ((Bnd + M + 1) / lam)
  let B_K : Set (Fin p → ℝ) := {β | ∀ r : Fin p, |β r| ≤ √Rsq}
  have hBK_eq : B_K = Set.pi Set.univ fun _ : Fin p ↦ Set.Icc (-√Rsq) √Rsq := by
    ext β; simp only [B_K, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, abs_le]
  have hBK_comp : IsCompact B_K := hBK_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hinit_in : β_init ∈ B_K := by
    by_contra hnot
    have hout : ∃ r : Fin p, √Rsq < |β_init r| := by
      simpa only [B_K, Set.mem_ofPred_eq, not_forall, not_le] using hnot
    linarith [quadForm_ge_of_outside_box hlam hcoerc0 hout]
  let K : Set (Fin p → ℝ) := S ∩ B_K
  have hK_comp : IsCompact K := hBK_comp.inter_left hS_closed
  have hcont : Continuous (quadFormOfEnvParam θ) := by
    change Continuous fun β ↦ quadFormOfEnvParam θ β
    simp only [quadFormOfEnvParam_def, dotProduct, Matrix.mulVec]; fun_prop
  obtain ⟨β₀, hβ₀_mem, hβ₀_min⟩ := hK_comp.exists_isMinOn ⟨β_init, hβ_init, hinit_in⟩
    hcont.continuousOn
  refine ⟨β₀, hβ₀_mem.1, fun β hβ ↦ ?_⟩
  by_cases hβK : β ∈ K
  · exact hβ₀_min hβK
  · have hout : ∃ r : Fin p, √Rsq < |β r| := by
      have hnot : β ∉ B_K := fun hB ↦ hβK ⟨hβ, hB⟩
      simpa only [B_K, Set.mem_ofPred_eq, not_forall, not_le] using hnot
    have hge_init : Bnd + 1 ≤ quadFormOfEnvParam θ β := quadForm_ge_of_outside_box hlam hcoerc0 hout
    have hle_b0 : quadFormOfEnvParam θ β₀ ≤ Bnd := hβ₀_min ⟨hβ_init, hinit_in⟩
    change quadFormOfEnvParam θ β₀ ≤ quadFormOfEnvParam θ β
    linarith

/-- For a regular pair `φ` with `(symMatrixOf (pairLeft φ)).PosDef`, `pairIntersectionSet φ`
equals the exact set of constrained minimizers of `quadFormOfEnvParam (pairLeft φ)` along
`{β | quadRiskDiffAt φ β = 0}`. -/
theorem pairIntersectionSet_eq_argmin_of_regular (hp : 0 < p) {φ : PairParam p}
    (hφ : IsRegularPairParam hp φ) (hpd : (symMatrixOf (pairLeft φ)).PosDef) :
    pairIntersectionSet φ =
      {β | quadRiskDiffAt φ β = 0 ∧
        IsMinOn (quadFormOfEnvParam (pairLeft φ)) {β' | quadRiskDiffAt φ β' = 0} β} := by
  ext β
  constructor
  · rintro ⟨hmem, hmin_cand⟩
    have hfeas : quadRiskDiffAt φ β = 0 := quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates hmem
    refine ⟨hfeas, fun β' hβ' ↦ ?_⟩
    have hclosed : IsClosed {x : Fin p → ℝ | quadRiskDiffAt φ x = 0} := by
      have hcont : Continuous (quadRiskDiffAt φ) := by
        change Continuous fun x ↦ quadRiskDiffAt φ x
        simp only [quadRiskDiffAt_def, quadRiskDiff_def, dotProduct, Matrix.mulVec]; fun_prop
      exact isClosed_eq hcont continuous_const
    obtain ⟨β_m, hβ_m_feas, hβ_m_min⟩ :=
      exists_isMinOn_quadForm_of_isClosed hpd hclosed ⟨β', hβ'⟩
    obtain ⟨lam, hlam_mem, hdet_lam, hβ_m_eq⟩ :=
      lagrange_pair_candidate_mem_sortedRealRoots hp hφ hβ_m_feas hβ_m_min
    have hcand : β_m ∈ pairLagrangeCandidates φ := ⟨lam, hlam_mem, hdet_lam, hβ_m_eq⟩
    exact (hmin_cand β_m hcand).trans (hβ_m_min hβ')
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨lam, hlam_mem, hdet_lam, hβ_eq⟩ :=
      lagrange_pair_candidate_mem_sortedRealRoots hp hφ hfeas hmin
    refine ⟨⟨lam, hlam_mem, hdet_lam, hβ_eq⟩, fun β' hβ' ↦ ?_⟩
    exact hmin (quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates hβ')

/-- Union of all pairwise intersection sets `B_int = ⋃_{i < j} B^{i,j}`. -/
noncomputable def intersectionSet (θ : Fin k → EnvParam p) : Set (Fin p → ℝ) :=
  ⋃ (i : Fin k) (j : Fin k) (_ : i < j), pairIntersectionSet (pairParamOf (θ i) (θ j))

lemma intersectionSet_def (θ : Fin k → EnvParam p) :
    intersectionSet θ =
      ⋃ (i : Fin k) (j : Fin k) (_ : i < j), pairIntersectionSet (pairParamOf (θ i) (θ j)) := (rfl)

lemma intersectionSet_finite (θ : Fin k → EnvParam p) : (intersectionSet θ).Finite :=
  Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
    pairIntersectionSet_finite _

/-- Constructive search space `(B_inf ∪ B_int) ∩ {β | ∃ i, f(β) = f_i(β)}` from Eq. (4.14).
-/
noncomputable def constructiveCandidateSet (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) : Set (Fin p → ℝ) :=
  (inflexionSet τ θ₀ θ ∪ intersectionSet θ) ∩
    {β | ∃ i : Fin k, worstRiskSupOfParam τ θ₀ θ hk β =
      quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β}

lemma constructiveCandidateSet_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) :
    constructiveCandidateSet τ θ₀ θ hk =
      (inflexionSet τ θ₀ θ ∪ intersectionSet θ) ∩
        {β | ∃ i : Fin k, worstRiskSupOfParam τ θ₀ θ hk β =
          quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β} := (rfl)

lemma constructiveCandidateSet_finite (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) : (constructiveCandidateSet τ θ₀ θ hk).Finite :=
  ((inflexionSet_finite τ θ₀ θ).union (intersectionSet_finite θ)).inter_of_left _

lemma constructiveCandidateSet_eq_union {τ : ℝ} (hτ : 0 ≤ 1 + τ) (θ₀ : EnvParam p)
    (θ : Fin k → EnvParam p) (hk : 0 < k) :
    constructiveCandidateSet τ θ₀ θ hk = inflexionSet τ θ₀ θ ∪ intersectionSet θ := by
  rw [constructiveCandidateSet_def]
  refine Set.inter_eq_left.mpr fun β _ ↦ ?_
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne
    fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β
  exact ⟨i₀, (worstRiskSupOfParam_eq_sup hτ θ₀ θ hk β).trans hi₀⟩

/-- Constructive estimator argmin set (Eq. (4.14)). -/
@[expose]
noncomputable def constructiveArgmin (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) : Set (Fin p → ℝ) :=
  {β ∈ constructiveCandidateSet τ θ₀ θ hk | ∀ β' ∈ constructiveCandidateSet τ θ₀ θ hk,
    worstRiskSupOfParam τ θ₀ θ hk β ≤ worstRiskSupOfParam τ θ₀ θ hk β'}

lemma constructiveArgmin_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k) :
    constructiveArgmin τ θ₀ θ hk =
      {β ∈ constructiveCandidateSet τ θ₀ θ hk | ∀ β' ∈ constructiveCandidateSet τ θ₀ θ hk,
        worstRiskSupOfParam τ θ₀ θ hk β ≤ worstRiskSupOfParam τ θ₀ θ hk β'} := (rfl)

end ConstructiveCandidates

/-! ### Candidate Reduction and Repaired Theorem 1 (`k ≤ 2`) -/

section ConstructiveTheorem1

variable {Ω : Type*} {p : ℕ}

private lemma constructiveArgmin_eq_of_subset {τ : ℝ} {θ₀ : EnvParam p} {k : ℕ}
    {θ : Fin k → EnvParam p} {hk : 0 < k} (hτ : 0 ≤ 1 + τ)
    (hpd : ∀ i : Fin k, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef)
    (hsub : worstRiskMinimizersOfParam τ θ₀ θ hk ⊆ constructiveCandidateSet τ θ₀ θ hk) :
    constructiveArgmin τ θ₀ θ hk = worstRiskMinimizersOfParam τ θ₀ θ hk := by
  obtain ⟨β₀, hβ₀_min, hβ₀_uniq⟩ := existsUnique_argmin_worstRiskSupOfParam hτ θ₀ θ hk hpd
  have hβ₀_cand : β₀ ∈ constructiveCandidateSet τ θ₀ θ hk := hsub hβ₀_min
  ext β
  rw [constructiveArgmin_def, mem_worstRiskMinimizersOfParam_iff]
  constructor
  · rintro ⟨_, hmin_cand⟩ β'
    exact (hmin_cand β₀ hβ₀_cand).trans (hβ₀_min (Set.mem_univ β'))
  · intro hmin
    have hβ_eq : β = β₀ := hβ₀_uniq β fun _ _ ↦ hmin _
    exact ⟨hβ_eq ▸ hβ₀_cand, fun β' _ ↦ hmin β'⟩

/-- **Constructive candidate inclusion (`k = 1`, any `τ ≥ -1/2`)**. -/
theorem worstRiskMinimizersOfParam_subset_constructiveCandidateSet_of_one {τ : ℝ} (hτ : 0 ≤ 1 + τ)
    (θ₀ : EnvParam p) (θ : Fin 1 → EnvParam p)
    (hpd : (symMatrixOf (shiftedEnvParam τ θ₀ (θ 0))).PosDef) :
    worstRiskMinimizersOfParam τ θ₀ θ (by omega) ⊆ constructiveCandidateSet τ θ₀ θ (by omega) := by
  intro β hβ
  rw [constructiveCandidateSet_eq_union hτ]
  refine Or.inl ⟨0, ?_⟩
  have hmin0 : IsMinOn (quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ 0))) Set.univ β := by
    intro β' _
    have hle := (mem_worstRiskMinimizersOfParam_iff τ θ₀ θ (by omega) β).mp hβ β'
    have h_eq (x : Fin p → ℝ) : worstRiskSupOfParam τ θ₀ θ (by omega) x =
        quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ 0)) x := by
      rw [worstRiskSupOfParam_eq_sup hτ]
      simp [Finset.univ_unique]
    rwa [h_eq β, h_eq β'] at hle
  exact ((isMinOn_inflexionPoint hpd).2 β hmin0).symm

/-- **Exact constructive Theorem 1 equality (`k = 1`, any `τ ≥ -1/2`)**. -/
theorem constructiveArgmin_eq_worstRiskMinimizersOfParam_of_one {τ : ℝ} (hτ : 0 ≤ 1 + τ)
    (θ₀ : EnvParam p) (θ : Fin 1 → EnvParam p)
    (hpd : (symMatrixOf (shiftedEnvParam τ θ₀ (θ 0))).PosDef) :
    constructiveArgmin τ θ₀ θ (by omega) = worstRiskMinimizersOfParam τ θ₀ θ (by omega) :=
  constructiveArgmin_eq_of_subset hτ (fun i ↦ by fin_cases i; exact hpd)
    (worstRiskMinimizersOfParam_subset_constructiveCandidateSet_of_one hτ θ₀ θ hpd)

/-- **Constructive candidate inclusion (`k = 2`, `τ = 0`)**: under positive definiteness of
`G₀, G₁` and regularity of `(θ 0, θ 1)`, every worst-risk minimizer of `R₀ ∨ R₁` lies in
`constructiveCandidateSet 0 θ₀ θ`. -/
theorem worstRiskMinimizersOfParam_subset_constructiveCandidateSet_of_two_zero (hp : 0 < p)
    (θ₀ : EnvParam p) (θ : Fin 2 → EnvParam p)
    (hpd : ∀ i : Fin 2, (symMatrixOf (θ i)).PosDef)
    (hreg : IsRegularPairParam hp (pairParamOf (θ 0) (θ 1))) :
    worstRiskMinimizersOfParam 0 θ₀ θ (by omega) ⊆ constructiveCandidateSet 0 θ₀ θ (by omega) := by
  intro β hβ
  rw [constructiveCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 0)]
  have hmin_sup : IsMinOn (fun x ↦ Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ _⟩
      fun i ↦ quadFormOfEnvParam (θ i) x) Set.univ β := by
    rw [isMinOn_iff]; intro x _
    have hle : worstRiskSupOfParam 0 θ₀ θ (by omega) β ≤
        worstRiskSupOfParam 0 θ₀ θ (by omega) x :=
      (mem_worstRiskMinimizersOfParam_iff 0 θ₀ θ (by omega) β).mp hβ x
    simpa only [worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 0),
      shiftedEnvParam_zero] using hle
  obtain ⟨S, hS_ne, -, hS_act, h0_conv⟩ := kkt_caratheodory_of_isMinOn (by omega : 0 < 2) θ hmin_sup
  have hS_le : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 2)
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  rcases Nat.lt_or_eq_of_le hS_le with hcard1 | hcard2
  · have h1 : S.card = 1 := by omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
      Set.mem_singleton_iff] at h0_conv
    have hgrad0 : symMatrixOf (θ i) *ᵥ β - crossVecOf (θ i) = 0 := by
      have h2 : (2 : ℝ) • (symMatrixOf (θ i) *ᵥ β - crossVecOf (θ i)) = 0 := h0_conv.symm
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hunit : IsUnit (symMatrixOf (θ i)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (hpd i).det_pos.ne'.isUnit
    refine Or.inl ⟨i, ?_⟩
    dsimp only
    rw [inflexionPoint_def, shiftedEnvParam_zero]
    calc (symMatrixOf (θ i))⁻¹ *ᵥ crossVecOf (θ i)
        = (symMatrixOf (θ i))⁻¹ *ᵥ (symMatrixOf (θ i) *ᵥ β) := by rw [sub_eq_zero.mp hgrad0]
      _ = ((symMatrixOf (θ i))⁻¹ * symMatrixOf (θ i)) *ᵥ β := by rw [Matrix.mulVec_mulVec]
      _ = β := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
            Matrix.one_mulVec]
  · have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard2)
    have h0_mem : (0 : Fin 2) ∈ S := hS_univ ▸ Finset.mem_univ _
    have h1_mem : (1 : Fin 2) ∈ S := hS_univ ▸ Finset.mem_univ _
    have hR_eq : quadFormOfEnvParam (θ 0) β = quadFormOfEnvParam (θ 1) β :=
      (hS_act 0 h0_mem).trans (hS_act 1 h1_mem).symm
    have hfeas : quadRiskDiffAt (pairParamOf (θ 0) (θ 1)) β = 0 := by
      rw [quadRiskDiffAt_def, quadRiskDiff_def, pairLeft_pairParamOf, pairRight_pairParamOf]
      simp only [quadFormOfEnvParam_def] at hR_eq
      simp only [sub_mulVec, dotProduct_sub, sub_dotProduct]
      linarith
    have hmin_eq : IsMinOn (quadFormOfEnvParam (pairLeft (pairParamOf (θ 0) (θ 1))))
        {x | quadRiskDiffAt (pairParamOf (θ 0) (θ 1)) x = 0} β := by
      intro x hx
      rw [pairLeft_pairParamOf]
      rw [Set.mem_ofPred_eq, quadRiskDiffAt_def, quadRiskDiff_def, pairLeft_pairParamOf,
        pairRight_pairParamOf] at hx
      have hx_eq : quadFormOfEnvParam (θ 0) x = quadFormOfEnvParam (θ 1) x := by
        simp only [quadFormOfEnvParam_def]
        simp only [sub_mulVec, dotProduct_sub, sub_dotProduct] at hx
        linarith
      have hx_sup : (Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ _⟩
          fun i ↦ quadFormOfEnvParam (θ i) x) = quadFormOfEnvParam (θ 0) x := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun j _ ↦ ?_
          fin_cases j
          · exact le_rfl
          · exact hx_eq.ge
        · exact Finset.le_sup' (fun i ↦ quadFormOfEnvParam (θ i) x) (Finset.mem_univ 0)
      have hβ_sup : (Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ _⟩
          fun i ↦ quadFormOfEnvParam (θ i) β) ≤
          Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ _⟩
            fun i ↦ quadFormOfEnvParam (θ i) x :=
        hmin_sup (Set.mem_univ x)
      rw [← hS_act 0 h0_mem, hx_sup] at hβ_sup
      exact hβ_sup
    have hmem_pair : β ∈ pairIntersectionSet (pairParamOf (θ 0) (θ 1)) := by
      rw [pairIntersectionSet_eq_argmin_of_regular hp hreg (by simpa using hpd 0)]
      exact ⟨hfeas, hmin_eq⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨1,
      Set.mem_iUnion.mpr ⟨Fin.zero_lt_one, hmem_pair⟩⟩⟩)

/-- **Exact constructive Theorem 1 equality (`k = 2`, `τ = 0`)**: under positive definiteness of
`G₀, G₁` and regularity of `(θ 0, θ 1)`, `constructiveArgmin 0 θ₀ θ` equals
`worstRiskMinimizersOfParam 0 θ₀ θ`. -/
theorem constructiveArgmin_eq_worstRiskMinimizersOfParam_of_two_zero (hp : 0 < p)
    (θ₀ : EnvParam p) (θ : Fin 2 → EnvParam p)
    (hpd : ∀ i : Fin 2, (symMatrixOf (θ i)).PosDef)
    (hreg : IsRegularPairParam hp (pairParamOf (θ 0) (θ 1))) :
    constructiveArgmin 0 θ₀ θ (by omega) = worstRiskMinimizersOfParam 0 θ₀ θ (by omega) :=
  constructiveArgmin_eq_of_subset (by norm_num : (0 : ℝ) ≤ 1 + 0)
    (fun i ↦ by simpa only [shiftedEnvParam_zero] using hpd i)
    (worstRiskMinimizersOfParam_subset_constructiveCandidateSet_of_two_zero hp θ₀ θ hpd hreg)

private lemma pairParamOf_inl (a b : EnvParam p) (idx : EnvParamIdx p) :
    pairParamOf a b (Sum.inl idx) = a idx := by
  change (pairParamOf a b ∘ Sum.inl) idx = a idx
  rw [← pairLeft_def, pairLeft_pairParamOf]

private lemma pairParamOf_inr (a b : EnvParam p) (idx : EnvParamIdx p) :
    pairParamOf a b (Sum.inr idx) = b idx := by
  change (pairParamOf a b ∘ Sum.inr) idx = b idx
  rw [← pairRight_def, pairRight_pairParamOf]

private lemma eventually_forall_quadFormOfEnvParam_pos_of_pos {ι : Type*} {l : Filter ι}
    {θ : EnvParam p} (hdet : (symMatrixOf θ).det ≠ 0) (hpos : ∀ β, 0 < quadFormOfEnvParam θ β)
    {θ_n : ι → EnvParam p} (htend : Tendsto θ_n l (𝓝 θ)) :
    ∀ᶠ n in l, ∀ β : Fin p → ℝ, 0 < quadFormOfEnvParam (θ_n n) β := by
  have hpsd : (symMatrixOf θ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (symMatrixOf_isSymm θ)) fun v ↦ ?_
    simp only [star_trivial]
    by_contra hneg
    have ha : v ⬝ᵥ (symMatrixOf θ *ᵥ v) < 0 := lt_of_not_ge hneg
    let b := crossVecOf θ ⬝ᵥ v
    let c := targetSqOf θ
    let t : ℝ := max 1 ((|2 * b| + |c| + 1) / (-(v ⬝ᵥ (symMatrixOf θ *ᵥ v))))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hta : |2 * b| + |c| + 1 ≤ t * (-(v ⬝ᵥ (symMatrixOf θ *ᵥ v))) :=
      (div_le_iff₀ (neg_pos.mpr ha)).mp (le_max_right _ _)
    have hval : quadFormOfEnvParam θ (t • v) =
        t ^ 2 * (v ⬝ᵥ (symMatrixOf θ *ᵥ v)) - 2 * t * b + c := by
      simp only [quadFormOfEnvParam_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, b, c]
      ring
    have h1 : t ^ 2 * (v ⬝ᵥ (symMatrixOf θ *ᵥ v)) ≤ -(t * (|2 * b| + |c| + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hta ht_pos.le
      nlinarith
    have h2 : -(2 * t * b) ≤ t * |2 * b| := by
      calc -(2 * t * b) = t * (-(2 * b)) := by ring
        _ ≤ t * |2 * b| := mul_le_mul_of_nonneg_left (neg_le_abs _) ht_pos.le
    have h3 : c ≤ t * |c| := (le_abs_self c).trans (le_mul_of_one_le_left (abs_nonneg c) ht1)
    linarith [hpos (t • v)]
  have hpd : (symMatrixOf θ).PosDef := posDef_of_posSemidef_det_ne_zero hpsd hdet
  obtain ⟨β_min, _, hβ_min⟩ := exists_isMinOn_quadForm_of_isClosed hpd isClosed_univ ⟨0, trivial⟩
  let m₀ : ℝ := quadFormOfEnvParam θ β_min
  have hm₀ : 0 < m₀ := hpos β_min
  obtain ⟨lam, hlam, M, δ, hδ, hcoerc⟩ := quadFormOfEnvParam_posDef_coercive_nbhd hpd
  let R : ℝ := √(max 1 ((0 + M + 1) / lam)) + 1
  have hR_pos : 0 < R := by positivity
  let α : ℝ := min (m₀ / 2) 1
  have hα_pos : 0 < α := lt_min (half_pos hm₀) zero_lt_one
  have hcoerc_ev : ∀ᶠ n in l, ∀ idx : EnvParamIdx p, |θ_n n idx - θ idx| < δ :=
    ((eventually_all_finset (Finset.univ : Finset (EnvParamIdx p))).mpr fun idx _ ↦
      Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp htend) idx) δ hδ).mono
      fun _ hn idx ↦ hn idx (Finset.mem_univ idx)
  have hunif_ev := eventually_unif_abs_sub_quadFormOfEnvParam_lt htend hR_pos hα_pos
  filter_upwards [hcoerc_ev, hunif_ev] with n hco_n hunif_n β
  by_cases hbox : ∀ r : Fin p, |β r| ≤ R
  · have hmin_le : m₀ ≤ quadFormOfEnvParam θ β := hβ_min trivial
    have hα_le : α ≤ m₀ / 2 := min_le_left _ _
    linarith [(abs_lt.mp (hunif_n β hbox)).1]
  · simp only [not_forall, not_le] at hbox
    obtain ⟨r₀, hr₀⟩ := hbox
    have hout : ∃ r : Fin p, √(max 1 ((0 + M + 1) / lam)) < |β r| :=
      ⟨r₀, by dsimp [R] at hr₀; linarith⟩
    have h1 := quadForm_ge_of_outside_box hlam (fun x ↦ hcoerc (θ_n n) hco_n x) hout
    linarith

private lemma quadForm_pairLeft_sub_pairRight {φ : PairParam p} (β : Fin p → ℝ) :
    quadFormOfEnvParam (pairLeft φ - pairRight φ) β = quadRiskDiffAt φ β := by
  have hsym : symMatrixOf (pairLeft φ - pairRight φ) =
      symMatrixOf (pairLeft φ) - symMatrixOf (pairRight φ) := by
    ext i j; simp [symMatrixOf_apply]
  have hcr : crossVecOf (pairLeft φ - pairRight φ) =
      crossVecOf (pairLeft φ) - crossVecOf (pairRight φ) := by
    ext i; simp [crossVecOf_apply]
  have hts : targetSqOf (pairLeft φ - pairRight φ) =
      targetSqOf (pairLeft φ) - targetSqOf (pairRight φ) := by
    simp [targetSqOf_def]
  rw [quadFormOfEnvParam_def, quadRiskDiffAt_def, quadRiskDiff_def, hsym, hcr, hts]

private lemma quadForm_pairRight_sub_pairLeft {φ : PairParam p} (β : Fin p → ℝ) :
    quadFormOfEnvParam (pairRight φ - pairLeft φ) β = -quadRiskDiffAt φ β := by
  have hsym : symMatrixOf (pairRight φ - pairLeft φ) =
      -(symMatrixOf (pairLeft φ) - symMatrixOf (pairRight φ)) := by
    ext i j; simp [symMatrixOf_apply]
  have hcr : crossVecOf (pairRight φ - pairLeft φ) =
      -(crossVecOf (pairLeft φ) - crossVecOf (pairRight φ)) := by
    ext i; simp [crossVecOf_apply]
  have hts : targetSqOf (pairRight φ - pairLeft φ) =
      -(targetSqOf (pairLeft φ) - targetSqOf (pairRight φ)) := by
    simp [targetSqOf_def]
  rw [quadFormOfEnvParam_def, quadRiskDiffAt_def, quadRiskDiff_def, hsym, hcr, hts,
    Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct]
  ring

theorem eventually_forall_quadRiskDiffAt_ne_zero_of_disjoint {ι : Type*} {l : Filter ι}
    (hp : 0 < p) {φ : PairParam p} (hφ : IsRegularPairParam hp φ) {φ_n : ι → PairParam p}
    (htend : Tendsto φ_n l (𝓝 φ)) (hdisj : ¬ ∃ β : Fin p → ℝ, quadRiskDiffAt φ β = 0) :
    ∀ᶠ n in l, ∀ β : Fin p → ℝ, quadRiskDiffAt (φ_n n) β ≠ 0 := by
  have hcont_g : Continuous (quadRiskDiffAt φ) := by
    change Continuous fun x ↦ quadRiskDiffAt φ x
    simp only [quadRiskDiffAt_def, quadRiskDiff_def, dotProduct, Matrix.mulVec]; fun_prop
  have hdet_diff : (symMatrixOf (pairLeft φ) - symMatrixOf (pairRight φ)).det ≠ 0 := by
    rw [← eval_detDiffPoly]; exact hφ.2.2.2.2.2.2.1
  have hno0 : quadRiskDiffAt φ 0 ≠ 0 := fun h0 ↦ hdisj ⟨0, h0⟩
  rcases lt_or_gt_of_ne hno0 with hneg0 | hpos0
  · have hall_neg : ∀ β : Fin p → ℝ, 0 < quadFormOfEnvParam (pairRight φ - pairLeft φ) β := by
      intro β; rw [quadForm_pairRight_sub_pairLeft, neg_pos]
      by_contra hge
      have hge' : 0 ≤ quadRiskDiffAt φ β := not_lt.mp hge
      have hc : Continuous fun t : ℝ ↦ quadRiskDiffAt φ (t • β) :=
        hcont_g.comp (continuous_id.smul continuous_const)
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
        hc.continuousOn ⟨by simpa using hneg0.le, by simpa using hge'⟩
      exact hdisj ⟨t • β, ht⟩
    have hdet_neg : (symMatrixOf (pairRight φ - pairLeft φ)).det ≠ 0 := by
      have hsym_eq : symMatrixOf (pairRight φ - pairLeft φ) =
          -(symMatrixOf (pairLeft φ) - symMatrixOf (pairRight φ)) := by
        ext i j; simp [symMatrixOf_apply]
      rw [hsym_eq, Matrix.det_neg]
      simp [hdet_diff]
    have htend_d : Tendsto (fun n ↦ pairRight (φ_n n) - pairLeft (φ_n n)) l
        (𝓝 (pairRight φ - pairLeft φ)) := by
      rw [tendsto_pi_nhds]; intro idx
      simp only [Pi.sub_apply, pairRight_def, pairLeft_def, Function.comp_apply]
      exact ((tendsto_pi_nhds.mp htend) (Sum.inr idx)).sub
        ((tendsto_pi_nhds.mp htend) (Sum.inl idx))
    refine (eventually_forall_quadFormOfEnvParam_pos_of_pos hdet_neg hall_neg
      htend_d).mono fun n hn β hβ0 ↦ ?_
    have hpos := hn β
    rw [quadForm_pairRight_sub_pairLeft, hβ0, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hall_pos : ∀ β : Fin p → ℝ, 0 < quadFormOfEnvParam (pairLeft φ - pairRight φ) β := by
      intro β; rw [quadForm_pairLeft_sub_pairRight]
      by_contra hle
      have hle' : quadRiskDiffAt φ β ≤ 0 := not_lt.mp hle
      have hc : Continuous fun t : ℝ ↦ quadRiskDiffAt φ (t • β) :=
        hcont_g.comp (continuous_id.smul continuous_const)
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
        hc.continuousOn ⟨by simpa using hle', by simpa using hpos0.le⟩
      exact hdisj ⟨t • β, ht⟩
    have hdet_pos : (symMatrixOf (pairLeft φ - pairRight φ)).det ≠ 0 := by
      have hsym_eq : symMatrixOf (pairLeft φ - pairRight φ) =
          symMatrixOf (pairLeft φ) - symMatrixOf (pairRight φ) := by
        ext i j; simp [symMatrixOf_apply]
      rwa [hsym_eq]
    have htend_d : Tendsto (fun n ↦ pairLeft (φ_n n) - pairRight (φ_n n)) l
        (𝓝 (pairLeft φ - pairRight φ)) := by
      rw [tendsto_pi_nhds]; intro idx
      simp only [Pi.sub_apply, pairLeft_def, pairRight_def, Function.comp_apply]
      exact ((tendsto_pi_nhds.mp htend) (Sum.inl idx)).sub
        ((tendsto_pi_nhds.mp htend) (Sum.inr idx))
    refine (eventually_forall_quadFormOfEnvParam_pos_of_pos hdet_pos hall_pos
      htend_d).mono fun n hn β hβ0 ↦ ?_
    have hpos := hn β
    rw [quadForm_pairLeft_sub_pairRight, hβ0] at hpos
    exact lt_irrefl 0 hpos

private lemma tendsto_quadForm_pairLeft {ι : Type*} {l : Filter ι}
    {φ : PairParam p} {φ_n : ι → PairParam p} {x : Fin p → ℝ} {x_n : ι → Fin p → ℝ}
    (hφ : Tendsto φ_n l (𝓝 φ)) (hx : Tendsto x_n l (𝓝 x)) :
    Tendsto (fun n ↦ quadFormOfEnvParam (pairLeft (φ_n n)) (x_n n)) l
      (𝓝 (quadFormOfEnvParam (pairLeft φ) x)) := by
  have hq : Continuous fun q : PairParam p × (Fin p → ℝ) ↦
      quadFormOfEnvParam (pairLeft q.1) q.2 := by
    simp only [quadFormOfEnvParam_def, dotProduct, Matrix.mulVec, symMatrixOf_apply,
      crossVecOf_apply, targetSqOf_def, pairLeft_def, Function.comp_apply]
    fun_prop
  exact hq.continuousAt.tendsto.comp (hφ.prodMk_nhds hx)

private lemma tendsto_pairIntersectionSet_of_intersecting {ι : Type*} {l : Filter ι}
    (hp : 0 < p) {φ : PairParam p} (hφ : IsRegularPairParam hp φ)
    (hpd : (symMatrixOf (pairLeft φ)).PosDef) {φ_n : ι → PairParam p}
    (htend : Tendsto φ_n l (𝓝 φ))
    (hlen_ev : ∀ᶠ n in l,
      (sortedRealRoots (lagrangePolyAt (φ_n n))).length =
        (sortedRealRoots (lagrangePolyAt φ)).length)
    (hpt_conv : ∀ u : Fin (sortedRealRoots (lagrangePolyAt φ)).length,
      Tendsto (fun n ↦ lagrangePoint (φ_n n)
          ((sortedRealRoots (lagrangePolyAt (φ_n n))).getD u.val 0)) l
        (𝓝 (lagrangePoint φ ((sortedRealRoots (lagrangePolyAt φ))[u.val]'u.isLt))))
    (hex_eq : ∃ β : Fin p → ℝ, quadRiskDiffAt φ β = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ β ∈ pairIntersectionSet (φ_n n), ∃ β₀ ∈ pairIntersectionSet φ,
      euclidDist β β₀ < ε := by
  have hclosed : IsClosed {x : Fin p → ℝ | quadRiskDiffAt φ x = 0} := by
    have hcont : Continuous (quadRiskDiffAt φ) := by
      change Continuous fun x ↦ quadRiskDiffAt φ x
      simp only [quadRiskDiffAt_def, quadRiskDiff_def, dotProduct, Matrix.mulVec]; fun_prop
    exact isClosed_eq hcont continuous_const
  obtain ⟨β_opt, hβ_opt_feas, hβ_opt_min⟩ :=
    exists_isMinOn_quadForm_of_isClosed hpd hclosed hex_eq
  obtain ⟨u_opt, hu_opt_mem, _, hu_opt_eq⟩ :=
    lagrange_pair_candidate_mem_sortedRealRoots hp hφ hβ_opt_feas hβ_opt_min
  obtain ⟨u₀_nat, hu₀_lt, hu₀_val⟩ := List.mem_iff_getElem.mp hu_opt_mem
  let m := (sortedRealRoots (lagrangePolyAt φ)).length
  let u₀ : Fin m := ⟨u₀_nat, hu₀_lt⟩
  let r : Fin m → ℝ := fun u ↦ (sortedRealRoots (lagrangePolyAt φ))[u.val]'u.isLt
  let pt : Fin m → Fin p → ℝ := fun u ↦ lagrangePoint φ (r u)
  let pt_n : ι → Fin m → Fin p → ℝ := fun n u ↦
    lagrangePoint (φ_n n) ((sortedRealRoots (lagrangePolyAt (φ_n n))).getD u.val 0)
  have hpt₀_eq : pt u₀ = β_opt := by dsimp [pt, r, u₀]; rw [hu₀_val]; exact hu_opt_eq.symm
  let minVal : ℝ := quadFormOfEnvParam (pairLeft φ) β_opt
  let bad : Finset (Fin m) := Finset.univ.filter fun u ↦
    minVal < quadFormOfEnvParam (pairLeft φ) (pt u)
  let η : ℝ := if h : bad.Nonempty then
    bad.inf' h (fun u ↦ quadFormOfEnvParam (pairLeft φ) (pt u) - minVal) else 1
  have hη_pos : 0 < η := by
    dsimp [η]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun u hu ↦ sub_pos.mpr (Finset.mem_filter.mp hu).2
    · exact zero_lt_one
  have hη_le : ∀ u ∈ bad, η ≤ quadFormOfEnvParam (pairLeft φ) (pt u) - minVal := fun u hu ↦ by
    have hne : bad.Nonempty := ⟨u, hu⟩
    dsimp [η]; rw [dite_eq_left hne]
    exact Finset.inf'_le (fun w ↦ quadFormOfEnvParam (pairLeft φ) (pt w) - minVal) hu
  have hval_ev (u : Fin m) : ∀ᶠ n in l,
      |quadFormOfEnvParam (pairLeft (φ_n n)) (pt_n n u) -
        quadFormOfEnvParam (pairLeft φ) (pt u)| < η / 3 := by
    have hcont_at := tendsto_quadForm_pairLeft htend (hpt_conv u)
    exact (Metric.tendsto_nhds.mp hcont_at (η / 3) (by positivity)).mono fun _ h ↦ by
      dsimp only [pt_n, pt, r]
      simpa [Real.dist_eq] using h
  have hdist_ev (u : Fin m) : ∀ᶠ n in l, euclidDist (pt_n n u) (pt u) < ε :=
    (tendsto_iff_euclidDist_tendsto_zero.mp (hpt_conv u)).eventually (Iio_mem_nhds hε)
  have hall_val := ((eventually_all_finset (Finset.univ : Finset (Fin m))).mpr
    fun u _ ↦ hval_ev u).mono fun _ hn u ↦ hn u (Finset.mem_univ u)
  have hall_dist := ((eventually_all_finset (Finset.univ : Finset (Fin m))).mpr
    fun u _ ↦ hdist_ev u).mono fun _ hn u ↦ hn u (Finset.mem_univ u)
  have hreg_ev := eventually_isRegularPairParam hp hφ htend
  have hlag_ne : lagrangePolyAt φ ≠ 0 := hφ.2.2.2.2.1.ne_zero
  filter_upwards [hlen_ev, hreg_ev, hall_val, hall_dist] with
    n hlen_n hreg_n hn_val hn_dist β hβ_int
  rcases hβ_int with ⟨⟨lam, hlam_mem, hdet_lam, rfl⟩, hmin_n⟩
  obtain ⟨u_nat, hu_lt, hu_val⟩ := List.mem_iff_getElem.mp hlam_mem
  have hu_m : u_nat < m := by dsimp [m]; omega
  let u : Fin m := ⟨u_nat, hu_m⟩
  have hgetD_u : (sortedRealRoots (lagrangePolyAt (φ_n n))).getD u.val 0 = lam := by
    rw [List.getD_eq_getElem _ _ hu_lt, hu_val]
  have hnot_bad : u ∉ bad := by
    intro hubad
    have hu₀_lt : u₀.val < (sortedRealRoots (lagrangePolyAt (φ_n n))).length := by
      have := u₀.isLt; dsimp [m] at this; omega
    have hdet_u₀ : (affineCovMatrixAt (φ_n n)
        ((sortedRealRoots (lagrangePolyAt (φ_n n))).getD u₀.val 0)).det ≠ 0 := by
      rw [List.getD_eq_getElem _ _ hu₀_lt, ← eval_detPencilAt]
      exact hreg_n.2.2.2.2.2.1 _ ((mem_sortedRealRoots hreg_n.2.2.2.2.1.ne_zero).mp
        (List.getElem_mem hu₀_lt)).eq_zero
    have hu₀_cand : pt_n n u₀ ∈ pairLagrangeCandidates (φ_n n) := by
      refine ⟨_, ?_, hdet_u₀, rfl⟩
      rw [List.getD_eq_getElem _ _ hu₀_lt]
      exact List.getElem_mem hu₀_lt
    have hle_n : quadFormOfEnvParam (pairLeft (φ_n n)) (pt_n n u) ≤
        quadFormOfEnvParam (pairLeft (φ_n n)) (pt_n n u₀) := by
      have h := hmin_n (pt_n n u₀) hu₀_cand
      dsimp [pt_n]; rwa [hgetD_u]
    have hv1 := abs_lt.mp (hn_val u)
    have hv2 := abs_lt.mp (hn_val u₀)
    have hgap := hη_le u hubad
    have hpt₀_val : quadFormOfEnvParam (pairLeft φ) (pt u₀) = minVal := by rw [hpt₀_eq]
    linarith
  have hmin_u : pt u ∈ pairIntersectionSet φ := by
    rw [pairIntersectionSet_eq_argmin_of_regular hp hφ hpd]
    have hdet_u : (affineCovMatrixAt φ (r u)).det ≠ 0 := by
      rw [← eval_detPencilAt]
      exact hφ.2.2.2.2.2.1 _ ((mem_sortedRealRoots hlag_ne).mp
        (List.getElem_mem u.isLt)).eq_zero
    have hfeas_u : quadRiskDiffAt φ (pt u) = 0 :=
      quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates
        ⟨r u, List.getElem_mem u.isLt, hdet_u, rfl⟩
    have hval_le : quadFormOfEnvParam (pairLeft φ) (pt u) ≤ minVal := by
      have h := (Finset.mem_filter.not.mp hnot_bad)
      exact not_lt.mp (fun hgt ↦ h ⟨Finset.mem_univ u, hgt⟩)
    exact ⟨hfeas_u, fun β' hβ' ↦ hval_le.trans (hβ_opt_min hβ')⟩
  refine ⟨pt u, hmin_u, ?_⟩
  have hd := hn_dist u
  dsimp [pt_n] at hd; rwa [hgetD_u] at hd

/-- **Step 5 root and candidate convergence**: for a regular pair `φ`, if `φ_n → φ` along `l`,
then eventually the real root count of `lagrangePolyAt (φ_n n)` stabilizes, each ordered real root
and its `lagrangePoint` converge to the population limit, and (if
`(symMatrixOf (pairLeft φ)).PosDef`) every empirical `pairIntersectionSet` candidate lies within
`ε` of a population `pairIntersectionSet` candidate. -/
theorem tendsto_lagrangeCandidates_of_isRegularPairParam {ι : Type*} {l : Filter ι} (hp : 0 < p)
    {φ : PairParam p} (hφ : IsRegularPairParam hp φ) {φ_n : ι → PairParam p}
    (htend : Tendsto φ_n l (𝓝 φ)) :
    (∀ᶠ n in l, (sortedRealRoots (lagrangePolyAt (φ_n n))).length =
        (sortedRealRoots (lagrangePolyAt φ)).length) ∧
      (∀ (u : ℕ) (hu : u < (sortedRealRoots (lagrangePolyAt φ)).length),
        Tendsto (fun n ↦ (sortedRealRoots (lagrangePolyAt (φ_n n))).getD u 0) l
          (𝓝 ((sortedRealRoots (lagrangePolyAt φ))[u]'hu)) ∧
        Tendsto (fun n ↦ lagrangePoint (φ_n n)
          ((sortedRealRoots (lagrangePolyAt (φ_n n))).getD u 0)) l
          (𝓝 (lagrangePoint φ ((sortedRealRoots (lagrangePolyAt φ))[u]'hu)))) ∧
      ((symMatrixOf (pairLeft φ)).PosDef → ∀ ε > 0, ∀ᶠ n in l,
        ∀ β ∈ pairIntersectionSet (φ_n n), ∃ β₀ ∈ pairIntersectionSet φ,
          euclidDist β β₀ < ε) := by
  have hlag_deg : (lagrangePolyAt φ).natDegree = 2 * p := hφ.2.2.2.1
  have hlag_sep : (lagrangePolyAt φ).Separable := hφ.2.2.2.2.1
  have hlag_ne : lagrangePolyAt φ ≠ 0 := hlag_sep.ne_zero
  have hsimple : ∀ r : ℝ, (lagrangePolyAt φ).IsRoot r →
      (lagrangePolyAt φ).derivative.eval r ≠ 0 := fun r hr ↦ by
    simpa using hlag_sep.eval₂_derivative_ne_zero (RingHom.id ℝ) (by simpa [IsRoot.def] using hr)
  have hcoeff : ∀ u ≤ 2 * p, Tendsto (fun n ↦ (lagrangePolyAt (φ_n n)).coeff u) l
      (𝓝 ((lagrangePolyAt φ).coeff u)) := fun u _ ↦ by
    simp only [lagrangePolyAt_def, Polynomial.coeff_map]
    have hcont : Continuous (fun θ : PairParam p ↦
        MvPolynomial.eval θ ((lagrangePoly p).coeff u)) := by
      induction (lagrangePoly p).coeff u using MvPolynomial.induction_on with
      | C a => simpa using continuous_const
      | add a b ha hb => simp only [map_add]; exact ha.add hb
      | mul_X a i ha => simp only [map_mul, MvPolynomial.eval_X]; exact ha.mul (continuous_apply i)
    exact hcont.continuousAt.tendsto.comp htend
  have hlen_ev := eventually_length_sortedRealRoots_eq hlag_deg hlag_ne hsimple
    (fun n ↦ natDegree_lagrangePolyAt_le (φ_n n)) hcoeff
  have hpt_conv (u : ℕ) (hu : u < (sortedRealRoots (lagrangePolyAt φ)).length) :
      Tendsto (fun n ↦ (sortedRealRoots (lagrangePolyAt (φ_n n))).getD u 0) l
          (𝓝 ((sortedRealRoots (lagrangePolyAt φ))[u]'hu)) ∧
        Tendsto (fun n ↦ lagrangePoint (φ_n n)
          ((sortedRealRoots (lagrangePolyAt (φ_n n))).getD u 0)) l
          (𝓝 (lagrangePoint φ ((sortedRealRoots (lagrangePolyAt φ))[u]'hu))) := by
    have hroot_ten := tendsto_sortedRealRoots_getElem hlag_deg hlag_ne hsimple
      (fun n ↦ natDegree_lagrangePolyAt_le (φ_n n)) hcoeff hu
    have hdet :
        (affineCovMatrixAt φ ((sortedRealRoots (lagrangePolyAt φ))[u]'hu)).det ≠ 0 := by
      rw [← eval_detPencilAt]
      exact hφ.2.2.2.2.2.1 _ ((mem_sortedRealRoots hlag_ne).mp
        (List.getElem_mem hu)).eq_zero
    exact ⟨hroot_ten, tendsto_lagrangePoint hdet htend hroot_ten⟩
  refine ⟨hlen_ev.mono fun _ h ↦ h.1, hpt_conv, fun hpd ε hε ↦ ?_⟩
  by_cases hex_eq : ∃ β : Fin p → ℝ, quadRiskDiffAt φ β = 0
  · exact tendsto_pairIntersectionSet_of_intersecting hp hφ hpd htend (hlen_ev.mono fun _ h ↦ h.1)
      (fun u ↦ (hpt_conv u.val u.isLt).2) hex_eq hε
  · exact (eventually_forall_quadRiskDiffAt_ne_zero_of_disjoint hp hφ htend hex_eq).mono
      fun _ hn β hβ ↦ (hn β (quadRiskDiffAt_eq_zero_of_mem_pairLagrangeCandidates hβ.1)).elim

/-- **Deterministic constructive consistency (`k = 1`, any `τ ≥ -1/2`)**. -/
theorem tendsto_constructiveArgmin_of_tendsto_envParam_of_one {ι : Type*} {l : Filter ι} {τ : ℝ}
    (hτ : 0 ≤ 1 + τ) {θ₀ : EnvParam p} {θ : Fin 1 → EnvParam p}
    (hpd : (symMatrixOf (shiftedEnvParam τ θ₀ (θ 0))).PosDef)
    {β_star : Fin p → ℝ}
    (huniq : IsMinOn (worstRiskSupOfParam τ θ₀ θ (by omega)) Set.univ β_star)
    {θ₀_n : ι → EnvParam p} {θ_n : ι → Fin 1 → EnvParam p}
    (htend₀ : Tendsto θ₀_n l (𝓝 θ₀)) (htend : Tendsto (fun n ↦ θ_n n 0) l (𝓝 (θ 0))) :
    (∀ᶠ n in l, constructiveArgmin τ (θ₀_n n) (θ_n n) (by omega) =
        worstRiskMinimizersOfParam τ (θ₀_n n) (θ_n n) (by omega)) ∧
      (∀ᶠ n in l, (constructiveArgmin τ (θ₀_n n) (θ_n n) (by omega)).Nonempty) ∧
      ∀ ε > 0, ∀ᶠ n in l, ∀ β ∈ constructiveArgmin τ (θ₀_n n) (θ_n n) (by omega),
        euclidDist β β_star < ε := by
  have htend_all : ∀ i : Fin 1, Tendsto (fun n ↦ θ_n n i) l (𝓝 (θ i)) := fun i ↦ by
    fin_cases i; exact htend
  have hpd_all : ∀ i : Fin 1, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef := fun i ↦ by
    fin_cases i; exact hpd
  have heq_ev : ∀ᶠ n in l, constructiveArgmin τ (θ₀_n n) (θ_n n) (by omega) =
      worstRiskMinimizersOfParam τ (θ₀_n n) (θ_n n) (by omega) := by
    have hsh : Tendsto (fun n ↦ shiftedEnvParam τ (θ₀_n n) (θ_n n 0)) l
        (𝓝 (shiftedEnvParam τ θ₀ (θ 0))) := by
      rw [tendsto_pi_nhds]; intro idx
      simp only [shiftedEnvParam_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp htend) idx)).sub
        (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp htend₀) idx))
    exact (eventually_posDef_symMatrixOf_of_tendsto hpd hsh).mono fun n hn ↦
      constructiveArgmin_eq_worstRiskMinimizersOfParam_of_one hτ (θ₀_n n) (θ_n n) hn
  obtain ⟨hne_ev, hconv⟩ :=
    tendsto_argmin_of_tendsto_envParam hτ (by omega : 0 < 1) hpd_all huniq htend₀ htend_all
  refine ⟨heq_ev, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [heq_ev, hne_ev] with n heq hne; rwa [heq]
  · filter_upwards [heq_ev, hconv ε hε] with n heq hc β hβ
    rw [heq] at hβ; exact hc β hβ

/-- **Deterministic constructive consistency (`k = 2`, `τ = 0`)**. -/
theorem tendsto_constructiveArgmin_of_tendsto_envParam_of_two_zero {ι : Type*} {l : Filter ι}
    (hp : 0 < p) {θ₀ : EnvParam p} {θ : Fin 2 → EnvParam p}
    (hpd : ∀ i : Fin 2, (symMatrixOf (θ i)).PosDef)
    (hreg : IsRegularPairParam hp (pairParamOf (θ 0) (θ 1)))
    {β_star : Fin p → ℝ}
    (huniq : IsMinOn (worstRiskSupOfParam 0 θ₀ θ (by omega)) Set.univ β_star)
    {θ₀_n : ι → EnvParam p} {θ_n : ι → Fin 2 → EnvParam p}
    (htend₀ : Tendsto θ₀_n l (𝓝 θ₀))
    (htend : ∀ i : Fin 2, Tendsto (fun n ↦ θ_n n i) l (𝓝 (θ i))) :
    (∀ᶠ n in l, constructiveArgmin 0 (θ₀_n n) (θ_n n) (by omega) =
        worstRiskMinimizersOfParam 0 (θ₀_n n) (θ_n n) (by omega)) ∧
      (∀ᶠ n in l, (constructiveArgmin 0 (θ₀_n n) (θ_n n) (by omega)).Nonempty) ∧
      ∀ ε > 0, ∀ᶠ n in l, ∀ β ∈ constructiveArgmin 0 (θ₀_n n) (θ_n n) (by omega),
        euclidDist β β_star < ε := by
  have hpd_sh : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam 0 θ₀ (θ i))).PosDef := fun i ↦ by
    simpa only [shiftedEnvParam_zero] using hpd i
  have htend_pair : Tendsto (fun n ↦ pairParamOf (θ_n n 0) (θ_n n 1)) l
      (𝓝 (pairParamOf (θ 0) (θ 1))) := by
    rw [tendsto_pi_nhds]; rintro (idx | idx)
    · simpa only [pairParamOf_inl] using (tendsto_pi_nhds.mp (htend 0)) idx
    · simpa only [pairParamOf_inr] using (tendsto_pi_nhds.mp (htend 1)) idx
  have hreg_ev := eventually_isRegularPairParam hp hreg htend_pair
  have hpd_ev_i (i : Fin 2) : ∀ᶠ n in l, (symMatrixOf (θ_n n i)).PosDef :=
    eventually_posDef_symMatrixOf_of_tendsto (hpd i) (htend i)
  have hpd_ev : ∀ᶠ n in l, ∀ i : Fin 2, (symMatrixOf (θ_n n i)).PosDef :=
    ((eventually_all_finset (Finset.univ : Finset (Fin 2))).mpr
      fun i _ ↦ hpd_ev_i i).mono fun _ hn i ↦ hn i (Finset.mem_univ i)
  have heq_ev : ∀ᶠ n in l, constructiveArgmin 0 (θ₀_n n) (θ_n n) (by omega) =
      worstRiskMinimizersOfParam 0 (θ₀_n n) (θ_n n) (by omega) := by
    filter_upwards [hpd_ev, hreg_ev] with n hpd_n hreg_n
    exact constructiveArgmin_eq_worstRiskMinimizersOfParam_of_two_zero hp (θ₀_n n) (θ_n n)
      hpd_n hreg_n
  obtain ⟨hne_ev, hconv⟩ := tendsto_argmin_of_tendsto_envParam (by norm_num : (0 : ℝ) ≤ 1 + 0)
    (by omega : 0 < 2) hpd_sh huniq htend₀ htend
  refine ⟨heq_ev, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [heq_ev, hne_ev] with n heq hne; rwa [heq]
  · filter_upwards [heq_ev, hconv ε hε] with n heq hc β hβ
    rw [heq] at hβ; exact hc β hβ

/-- **SLLN strong consistency of the constructive estimator (`k = 1`, any `τ ≥ -1/2`)**. -/
theorem ae_tendsto_constructiveEstimator_of_one [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℝ} (hτ : 0 ≤ 1 + τ) {Y_samp : Fin 2 → ℕ → Ω → ℝ} {X_samp : Fin 2 → ℕ → Ω → Fin p → ℝ}
    (hY : ∀ e, MemLp (Y_samp e 0) 2 μ) (hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ)
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hpd : (symMatrixOf (shiftedEnvParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
      (popEnvParam μ (X_samp 1 0) (Y_samp 1 0)))).PosDef) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 1 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin 2 → ℕ in atTop,
          constructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) =
          worstRiskMinimizersOfParam τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)) ∧
        (∀ᶠ n : Fin 2 → ℕ in atTop,
          (constructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 2 → ℕ in atTop,
          ∀ β ∈ constructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega),
            euclidDist β β_star < ε := by
  let θ₀ := popEnvParam μ (X_samp 0 0) (Y_samp 0 0)
  let θ : Fin 1 → EnvParam p := fun i ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)
  have hpd_all : ∀ i : Fin 1, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef := fun i ↦ by
    fin_cases i; exact hpd
  obtain ⟨β_star, hβ_min, hβ_uniq⟩ :=
    existsUnique_argmin_worstRiskSupOfParam hτ θ₀ θ (by omega) hpd_all
  refine ⟨β_star, ⟨hβ_min, ?_⟩, fun β' ⟨hβ', _⟩ ↦ hβ_uniq β' hβ'⟩
  filter_upwards [ae_tendsto_multiEnvParam hY hX hindep hident] with ω hω
  have ht₀ : Tendsto (fun n : Fin 2 → ℕ ↦ empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
      atTop (𝓝 θ₀) := (tendsto_pi_nhds.mp hω) 0
  have ht : Tendsto (fun n : Fin 2 → ℕ ↦ empEnvParam (X_samp 1) (Y_samp 1) (n 1) ω)
      atTop (𝓝 (θ 0)) := (tendsto_pi_nhds.mp hω) 1
  exact tendsto_constructiveArgmin_of_tendsto_envParam_of_one hτ hpd hβ_min ht₀ ht

private lemma sem_samp_memLp_Y [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {Y₀ : Ω → ℝ} {Y_env : Fin k → Ω → ℝ} {Y_samp : Fin (k + 1) → ℕ → Ω → ℝ}
    (hY₀ : MemLp Y₀ 2 μ) (hY_env : ∀ i, MemLp (Y_env i) 2 μ)
    (h0 : Y_samp 0 0 = Y₀) (hi : ∀ i : Fin k, Y_samp i.succ 0 = Y_env i) (e : Fin (k + 1)) :
    MemLp (Y_samp e 0) 2 μ := by
  rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
  · rw [h0]; exact hY₀
  · rw [hi i]; exact hY_env i

private lemma sem_samp_memLp_X [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {X₀ : Ω → Fin p → ℝ} {X_env : Fin k → Ω → Fin p → ℝ}
    {X_samp : Fin (k + 1) → ℕ → Ω → Fin p → ℝ}
    (hX₀ : ∀ j, MemLp (fun ω ↦ X₀ ω j) 2 μ) (hX_env : ∀ i j, MemLp (fun ω ↦ X_env i ω j) 2 μ)
    (h0 : X_samp 0 0 = X₀) (hi : ∀ i : Fin k, X_samp i.succ 0 = X_env i)
    (e : Fin (k + 1)) (j : Fin p) : MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ := by
  rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
  · rw [h0]; exact hX₀ j
  · rw [hi i]; exact hX_env i j

private lemma sem_worstRiskSupOfParam_eq [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ} (hk : 0 < k)
    (τ : ℝ) {Y₀ : Ω → ℝ} {X₀ : Ω → Fin p → ℝ} {Y_env : Fin k → Ω → ℝ}
    {X_env : Fin k → Ω → Fin p → ℝ} {Y_samp : Fin (k + 1) → ℕ → Ω → ℝ}
    {X_samp : Fin (k + 1) → ℕ → Ω → Fin p → ℝ}
    (hY₀ : MemLp Y₀ 2 μ) (hX₀ : ∀ j, MemLp (fun ω ↦ X₀ ω j) 2 μ)
    (hY_env : ∀ i, MemLp (Y_env i) 2 μ) (hX_env : ∀ i j, MemLp (fun ω ↦ X_env i ω j) 2 μ)
    (h0 : Y_samp 0 0 = Y₀ ∧ X_samp 0 0 = X₀)
    (hi : ∀ i : Fin k, Y_samp i.succ 0 = Y_env i ∧ X_samp i.succ 0 = X_env i) (β : Fin p → ℝ) :
    worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin k ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) hk β =
      worstRiskSup τ (predRisk μ Y₀ X₀) (fun i : Fin k ↦ predRisk μ (Y_env i) (X_env i)) hk β := by
  have hq0 : quadFormOfEnvParam (popEnvParam μ (X_samp 0 0) (Y_samp 0 0)) β =
      predRisk μ Y₀ X₀ β := by
    rw [h0.1, h0.2, predRisk_eq_quadFormOfEnvParam hY₀ hX₀]
  have hqi (i : Fin k) : quadFormOfEnvParam (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) β =
      predRisk μ (Y_env i) (X_env i) β := by
    rw [(hi i).1, (hi i).2, predRisk_eq_quadFormOfEnvParam (hY_env i) (hX_env i)]
  simp only [worstRiskSupOfParam_def, worstRiskSup_def, hq0, hqi]

/-- **SEM specialization of constructive Theorem 1 (`k = 1`, any `τ ≥ -1/2`)**. -/
theorem ae_tendsto_semConstructiveEstimator_of_one [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ : ℝ} (hτ : -1 / 2 ≤ τ)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin 1 → Ω → Fin (p + 1) → ℝ}
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hce : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hY_env : ∀ i, MemLp (semTarget (semSolution B (ε_env i) (A_env i))) 2 μ)
    (hX_env : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hdet :
      (covSecondMoment μ (semCovariate (semSolution B (ε_env 0) (A_env 0))) -
        covSecondMoment μ (semCovariate (semSolution B ε₀ 0))).det ≠ 0)
    {Y_samp : Fin 2 → ℕ → Ω → ℝ} {X_samp : Fin 2 → ℕ → Ω → Fin p → ℝ}
    (hdist₀ : Y_samp 0 0 = semTarget (semSolution B ε₀ 0) ∧
      X_samp 0 0 = semCovariate (semSolution B ε₀ 0))
    (hdist_i : ∀ i : Fin 1, Y_samp i.succ 0 = semTarget (semSolution B (ε_env i) (A_env i)) ∧
      X_samp i.succ 0 = semCovariate (semSolution B (ε_env i) (A_env i)))
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSup τ
          (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
          (fun i : Fin 1 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin 2 → ℕ in atTop,
          constructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) =
          worstRiskMinimizersOfParam τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)) ∧
        (∀ᶠ n : Fin 2 → ℕ in atTop,
          (constructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 2 → ℕ in atTop,
          ∀ β ∈ constructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 1 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega),
            euclidDist β β_star < ε := by
  have hY := sem_samp_memLp_Y hY₀ hY_env hdist₀.1 fun i ↦ (hdist_i i).1
  have hX := sem_samp_memLp_X hX₀ hX_env hdist₀.2 fun i ↦ (hdist_i i).2
  have hX1 : X_samp 1 0 = semCovariate (semSolution B (ε_env 0) (A_env 0)) := (hdist_i 0).2
  have hpd : (symMatrixOf (shiftedEnvParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
      (popEnvParam μ (X_samp 1 0) (Y_samp 1 0)))).PosDef := by
    simp only [symMatrixOf_shiftedEnvParam, symMatrixOf_popEnvParam, hdist₀.2, hX1]
    have hpsd := sem_gramDelta_posSemidef hB (hε_comp 0) (hA_comp 0) hX₀ (hX_env 0) (hlaw 0)
      (hce 0)
    exact sem_one_add_smul_sub_posDef μ _ _ hX₀
      (posDef_of_posSemidef_det_ne_zero hpsd hdet) hτ
  obtain ⟨β_star, ⟨hmin, hae⟩, huniq⟩ :=
    ae_tendsto_constructiveEstimator_of_one (by linarith) hY hX hindep hident hpd
  have hobj_eq := sem_worstRiskSupOfParam_eq (by omega : 0 < 1) τ hY₀ hX₀ hY_env hX_env hdist₀
    hdist_i
  refine ⟨β_star, ⟨fun β hβ ↦ ?_, hae⟩, fun β' ⟨hβ', hae'⟩ ↦ huniq β' ⟨fun β hβ ↦ ?_, hae'⟩⟩
  · change worstRiskSup _ _ _ _ β_star ≤ worstRiskSup _ _ _ _ β
    rw [← hobj_eq β_star, ← hobj_eq β]; exact hmin hβ
  · change worstRiskSupOfParam _ _ _ _ β' ≤ worstRiskSupOfParam _ _ _ _ β
    rw [hobj_eq β', hobj_eq β]; exact hβ' hβ

/-- **SLLN strong consistency of the constructive estimator (`k = 2`, `τ = 0`)**:
outside `pairFullNullSet p hp` and under positive definiteness of `G_1, G_2`, eventually a.s.
`constructiveArgmin` coincides with `worstRiskMinimizersOfParam`, is finite and nonempty, and
every selection converges almost surely to the unique population minimizer `β*`. -/
theorem ae_tendsto_constructiveEstimator_of_two_zero [MeasurableSpace Ω] {μ : Measure Ω}
    (hp : 0 < p) {Y_samp : Fin 3 → ℕ → Ω → ℝ} {X_samp : Fin 3 → ℕ → Ω → Fin p → ℝ}
    (hY : ∀ e, MemLp (Y_samp e 0) 2 μ) (hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ)
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hpd : ∀ i : Fin 2, (symMatrixOf (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0))).PosDef)
    (hreg : pairParamOf (popEnvParam μ (X_samp 1 0) (Y_samp 1 0))
      (popEnvParam μ (X_samp 2 0) (Y_samp 2 0)) ∉ pairFullNullSet p hp) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSupOfParam 0 (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 2 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          constructiveArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) =
          worstRiskMinimizersOfParam 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)) ∧
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          (constructiveArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 3 → ℕ in atTop,
          ∀ β ∈ constructiveArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega),
            euclidDist β β_star < ε := by
  let θ₀ := popEnvParam μ (X_samp 0 0) (Y_samp 0 0)
  let θ : Fin 2 → EnvParam p := fun i ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)
  have hpd_sh : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam 0 θ₀ (θ i))).PosDef := fun i ↦ by
    simpa only [shiftedEnvParam_zero] using hpd i
  obtain ⟨β_star, hβ_min, hβ_uniq⟩ := existsUnique_argmin_worstRiskSupOfParam
    (by norm_num : (0 : ℝ) ≤ 1 + 0) θ₀ θ (by omega) hpd_sh
  refine ⟨β_star, ⟨hβ_min, ?_⟩, fun β' ⟨hβ', _⟩ ↦ hβ_uniq β' hβ'⟩
  have hreg' : IsRegularPairParam hp (pairParamOf (θ 0) (θ 1)) :=
    isRegularPairParam_of_notMem_pairFullNullSet hp hreg
  filter_upwards [ae_tendsto_multiEnvParam hY hX hindep hident] with ω hω
  have ht₀ : Tendsto (fun n : Fin 3 → ℕ ↦ empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
      atTop (𝓝 θ₀) := (tendsto_pi_nhds.mp hω) 0
  have ht (i : Fin 2) : Tendsto
      (fun n : Fin 3 → ℕ ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
      atTop (𝓝 (θ i)) := (tendsto_pi_nhds.mp hω) i.succ
  exact tendsto_constructiveArgmin_of_tendsto_envParam_of_two_zero hp hpd hreg' hβ_min ht₀ ht

/-- **SEM specialization of constructive Theorem 1 (`k = 2`, `τ = 0`)**:
when population environments arise from the SEM `(B, ε, A_i)` with `det(G^i - G^O) ≠ 0` and
`pairParamOf θ₁ θ₂ ∉ pairFullNullSet p hp`, `worstRiskMinimizers` is a singleton `{β*}` and the
finite constructive estimator `constructiveArgmin` coincides eventually a.s. with the empirical
global minimizer and converges almost surely to `β*`. -/
theorem ae_tendsto_semConstructiveEstimator_of_two_zero [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hp : 0 < p)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin 2 → Ω → Fin (p + 1) → ℝ}
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hce : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hY_env : ∀ i, MemLp (semTarget (semSolution B (ε_env i) (A_env i))) 2 μ)
    (hX_env : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hdet : ∀ i : Fin 2,
      (covSecondMoment μ (semCovariate (semSolution B (ε_env i) (A_env i))) -
        covSecondMoment μ (semCovariate (semSolution B ε₀ 0))).det ≠ 0)
    {Y_samp : Fin 3 → ℕ → Ω → ℝ} {X_samp : Fin 3 → ℕ → Ω → Fin p → ℝ}
    (hdist₀ : Y_samp 0 0 = semTarget (semSolution B ε₀ 0) ∧
      X_samp 0 0 = semCovariate (semSolution B ε₀ 0))
    (hdist_i : ∀ i : Fin 2, Y_samp i.succ 0 = semTarget (semSolution B (ε_env i) (A_env i)) ∧
      X_samp i.succ 0 = semCovariate (semSolution B (ε_env i) (A_env i)))
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hreg : pairParamOf (popEnvParam μ (X_samp 1 0) (Y_samp 1 0))
      (popEnvParam μ (X_samp 2 0) (Y_samp 2 0)) ∉ pairFullNullSet p hp) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSup 0
          (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
          (fun i : Fin 2 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          constructiveArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) =
          worstRiskMinimizersOfParam 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)) ∧
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          (constructiveArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 3 → ℕ in atTop,
          ∀ β ∈ constructiveArgmin 0 (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega),
            euclidDist β β_star < ε := by
  have hY := sem_samp_memLp_Y hY₀ hY_env hdist₀.1 fun i ↦ (hdist_i i).1
  have hX := sem_samp_memLp_X hX₀ hX_env hdist₀.2 fun i ↦ (hdist_i i).2
  have hpd : ∀ i : Fin 2,
      (symMatrixOf (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0))).PosDef := fun i ↦ by
    simp only [symMatrixOf_popEnvParam, (hdist_i i).2]
    have hpsd := sem_gramDelta_posSemidef hB (hε_comp i) (hA_comp i) hX₀ (hX_env i) (hlaw i)
      (hce i)
    have hpd0 := sem_one_add_smul_sub_posDef μ _ _ hX₀
      (posDef_of_posSemidef_det_ne_zero hpsd (hdet i)) (τ := 0) (by norm_num)
    simpa only [add_zero, one_smul, zero_smul, sub_zero] using hpd0
  obtain ⟨β_star, ⟨hmin, hae⟩, huniq⟩ :=
    ae_tendsto_constructiveEstimator_of_two_zero hp hY hX hindep hident hpd hreg
  have hobj_eq := sem_worstRiskSupOfParam_eq (by omega : 0 < 2) 0 hY₀ hX₀ hY_env hX_env hdist₀
    hdist_i
  refine ⟨β_star, ⟨fun β hβ ↦ ?_, hae⟩, fun β' ⟨hβ', hae'⟩ ↦ huniq β' ⟨fun β hβ ↦ ?_, hae'⟩⟩
  · change worstRiskSup _ _ _ _ β_star ≤ worstRiskSup _ _ _ _ β
    rw [← hobj_eq β_star, ← hobj_eq β]; exact hmin hβ
  · change worstRiskSupOfParam _ _ _ _ β' ≤ worstRiskSupOfParam _ _ _ _ β
    rw [hobj_eq β', hobj_eq β]; exact hβ' hβ

end ConstructiveTheorem1

end Papers.arxiv_2307_15350

