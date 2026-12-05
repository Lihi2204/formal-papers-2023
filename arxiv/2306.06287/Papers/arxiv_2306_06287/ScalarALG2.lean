module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.ScalarScheme
public import Papers.arxiv_2306_06287.FEMPositivity

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# ALG2 and Modified Gauss–Seidel Splitting Solver for Scalar MFC (§3.1.1)

Standard and modified augmented Lagrangian (ALG2) iterations for the quadrature-discretized scalar
mean field control saddle-point problem, sequential Gauss–Seidel finite-element splitting for
`φ_h` and `σ_h`, `(k + 1)`-point elliptic positive-definiteness and unique solvability, exact
Moreau–proximal reduction of nodal updates to 1D strongly convex density minimization,
positivity preservation, fixed-point saddle-point equivalence, and concrete non-vacuity
verification from `arXiv:2306.06287v1` (§3.1.1), verified under standard Lean axioms.

## Main declarations

* **ALG2 on `(SD-scalarh3)`**: `ScalarAlg2State`, `scalarAlg2Step`, `scalarModifiedAlg2Step`,
  `scalarAlg2StepC_fst_toFun`, `scalarAlg2StepC_snd_toFun`, `scalarModifiedAlg2_eq_alg2`,
  `scalarModifiedAlg2Step_eq_scalarAlg2Step`, `alg2_fixed_iff_isScalarAugSaddle`,
  `modifiedAlg2_fixed_iff_isScalarAugSaddle`.
* **Sequential Gauss–Seidel Steps A1–A3 & coercivity**: `scalarOpFstCLM`, `scalarOpSndCLM`,
  `scalarDiscreteOpCLM_eq_coprod`, `IsScalarAlg1StepA1`, `IsScalarAlg1StepA2`,
  `isScalarAlg1StepA1_iff_isAlg2GaussSeidelFst`, `isScalarAlg1StepA2_iff_isAlg2GaussSeidelSnd`,
  `coercive_scalarOpFstCLM`, `coercive_scalarOpSndCLM`, `coercive_scalarDiscreteOpCLM`,
  `existsUnique_isScalarAlg1StepA1`, `existsUnique_isScalarAlg1StepA2`,
  `exists_ne_isScalarAlg1StepA1_of_k_pts`, `scalarAlg1BarU`, `scalarAlg1BarRhoT`.
* **Nodal Moreau–proximal reduction (Steps B1, B2, C)**: `scalarStepB1Profile`,
  `scalarTermStepB1Profile`, `scalarStepB2Pt`, `isMin_scalarH_proximal_iff`,
  `eq_modifiedAlg2StepB_scalarH_iff`, `isMin_scalarTermG_proximal_iff`,
  `eq_modifiedAlg2StepB_scalarTermG_iff`, `modifiedAlg2StepB_scalarDiscretePhi`,
  `scalarModifiedAlg2StepC_stepB2_eq`, `scalarModifiedAlg2StepC_fst_toFun`,
  `scalarModifiedAlg2StepC_snd_toFun`.
* **Strong convexity, unique Step B1 solvability & full sweep**:
  `strongConvexOn_scalarStepB1Profile`, `existsUnique_isMinOn_scalarStepB1Profile`,
  `strongConvexOn_scalarTermStepB1Profile`, `existsUnique_isMinOn_scalarTermStepB1Profile`,
  `scalarStepB1Min`, `scalarTermStepB1Min`, `scalarAlg1Step`, `scalarAlg1Step_ρ_nonneg`,
  `scalarAlg1Step_ρT_nonneg`, `scalarAlg1Step_eq_self_iff_isScalarAugSaddle`,
  `scalarAlg1Step_eq_self_iff_isPrimalSaddle`, `scalarAlg1_nonvacuity_witness`.

## Source correspondence

* `arXiv:2306.06287v1`, Section 3.1.1: `sd-lag`, `sd-lag1`, `sd-lag2` (`ams.tex:1448-1478`),
  Algorithm 1 `alg:1` Steps A1–A3, B1–B2, C (`ams.tex:1479-1569`), Remark 3.2
  (`ams.tex:1571-1582`), and Remark 3.3 (`ams.tex:1584-1589`).
* Errata: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature Set TauCeti AugmentedLagrangian
open scoped NNReal InnerProductSpace

/-! ### 1. Standard and Modified ALG2 on `(SD-scalarh3)` (`sd-lag1`, `sd-lag2`) -/

/-- Primal-multiplier-dual iterate triple `(z, Φ_h, z^*)` for scalar discrete ALG2 schemes. -/
abbrev ScalarAlg2State (T : ℝ) (d N_T N_s q k : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) :=
  ScalarDiscreteDual T d N_T N_s q hT hNT hNs × ScalarDiscreteH1 T d N_T N_s k hT hNT hNs ×
    ScalarDiscreteDual T d N_T N_s q hT hNT hNs

/-- One full iteration of standard ALG2 instantiated on the scalar discrete scheme. -/
def scalarAlg2Step (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) :
    ScalarAlg2State T d N_T N_s q k hT hNT hNs :=
  alg2Step (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) r s

/-- Unapplied definitional unfolding of `scalarAlg2Step`. -/
theorem scalarAlg2Step_def (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarAlg2Step (q := q) (k := k) β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 =
      alg2Step (scalarDiscretePhi T hT hNT hNs (q := q) V₁ V₂ V₃ F G)
        (scalarDiscreteOpCLM β T hT hNT hNs (q := q) (k := k))
        (scalarInitCLM (q := q) (k := k) ρ0 T hT hNT hNs) r := by rfl

@[simp, grind =] theorem scalarAlg2Step_apply (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ)
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) :
    scalarAlg2Step β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 s =
      alg2Step (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G) (scalarDiscreteOpCLM β T hT hNT hNs)
        (scalarInitCLM (q := q) ρ0 T hT hNT hNs) r s := by rfl

/-- One full iteration of modified ALG2 instantiated on the scalar discrete scheme. -/
def scalarModifiedAlg2Step (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) :
    ScalarAlg2State T d N_T N_s q k hT hNT hNs :=
  modifiedAlg2Step (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) r s

/-- Unapplied definitional unfolding of `scalarModifiedAlg2Step`. -/
theorem scalarModifiedAlg2Step_def (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarModifiedAlg2Step (q := q) (k := k) β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 =
      modifiedAlg2Step (scalarDiscretePhi T hT hNT hNs (q := q) V₁ V₂ V₃ F G)
        (scalarDiscreteOpCLM β T hT hNT hNs (q := q) (k := k))
        (scalarInitCLM (q := q) (k := k) ρ0 T hT hNT hNs) r := by rfl

@[simp, grind =] theorem scalarModifiedAlg2Step_apply (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ)
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) :
    scalarModifiedAlg2Step β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 s =
      modifiedAlg2Step (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
        (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) r s := by
  rfl

/-- Space-time nodal Lagrange multiplier update `u_h^ℓ = u_h^{ℓ-1} + r (𝒟(Φ_h^ℓ) - u_h^{*,ℓ})`. -/
theorem scalarAlg2StepC_fst_toFun (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    (WithLp.fst (alg2StepC (scalarDiscreteOpCLM β T hT hNT hNs) r z Φ zStar)).toFun idx =
      (WithLp.fst z).toFun idx + r • (scalarDiffOp β (Φ.1.val, Φ.2.val)
        (spaceTimeGLNode T N_T N_s q idx) - (WithLp.fst zStar).toFun idx) := by
  rw [alg2StepC_def]; rfl

/-- Spatial terminal Lagrange multiplier update
`ρ_{T,h}^ℓ = ρ_{T,h}^{ℓ-1} - r (φ_h^ℓ(T, ·) + ρ_{T,h}^{*,ℓ})`. -/
theorem scalarAlg2StepC_snd_toFun (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) (ix : SNodeIdx d N_s q) :
    (WithLp.snd (alg2StepC (scalarDiscreteOpCLM β T hT hNT hNs) r z Φ zStar)).toFun ix =
      (WithLp.snd z).toFun ix - r * (Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix)) +
        (WithLp.snd zStar).toFun ix) := by
  rw [alg2StepC_def]
  change (WithLp.snd z).toFun ix + r * (- Φ.1.val _ - (WithLp.snd zStar).toFun ix) = _; ring

private lemma scalarDiscretePhi_facts {T : ℝ} (hT : 0 < T) {d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ F G : ℝ → ℝ}
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
    (hV₁_0 : 0 ≤ V₁ 0) (hV₂_0 : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0) (hG : ConvexOn ℝ (Ici (0 : ℝ)) G)
    (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ)))
    (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ))) (hF_c : ContinuousOn F (Ici (0 : ℝ)))
    (hG_c : ContinuousOn G (Ici (0 : ℝ))) :
    let Φh := scalarDiscretePhi (d := d) (q := q) T hT hNT hNs V₁ V₂ V₃ F G
    IsProper Φh ∧ Convex ℝ {p : _ × ℝ | Φh p.1 ≤ p.2} ∧ LowerSemicontinuous Φh :=
  ⟨isProper_scalarDiscretePhi hT hNT hNs F G hV₁_0 hV₂_0 hV₃_0,
   convex_epigraph_scalarDiscretePhi hT hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG,
   lowerSemicontinuous_scalarDiscretePhi hT hNT hNs hV₁_0 hV₂_0 hV₃_0 hV₁_c hV₂_c hV₃_c hF_c hG_c⟩

section ScalarAlg2Equiv
variable (β : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T) {d N_T N_s q k : ℕ}
  (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ F G : ℝ → ℝ}
  (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
  (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
  (hV₁_0 : 0 ≤ V₁ 0) (hV₂_0 : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0) (hG : ConvexOn ℝ (Ici (0 : ℝ)) G)
  (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ)))
  (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ))) (hF_c : ContinuousOn F (Ici (0 : ℝ)))
  (hG_c : ContinuousOn G (Ici (0 : ℝ)))
include hr hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG hV₁_c hV₂_c hV₃_c hF_c hG_c

/-- Moreau identity between modified and standard ALG2 Steps B–C on `(SD-scalarh3)`. -/
theorem scalarModifiedAlg2_eq_alg2 (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    let Φh := scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G
    let Λ := scalarDiscreteOpCLM β T hT hNT hNs
    modifiedAlg2StepB Φh r (alg2Bar Λ r z Φ) =
      alg2StepC Λ r z Φ (alg2StepB Φh r (alg2Bar Λ r z Φ)) ∧
    modifiedAlg2StepC r (alg2Bar Λ r z Φ) (modifiedAlg2StepB Φh r (alg2Bar Λ r z Φ)) =
      alg2StepB Φh r (alg2Bar Λ r z Φ) :=
  let f := scalarDiscretePhi_facts hT hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG hV₁_c hV₂_c
    hV₃_c hF_c hG_c
  AugmentedLagrangian.modifiedAlg2_eq_alg2 f.1 f.2.1 f.2.2 (scalarDiscreteOpCLM β T hT hNT hNs)
    hr z Φ

/-- Exact iterate-level identity between `scalarModifiedAlg2Step` and `scalarAlg2Step`. -/
theorem scalarModifiedAlg2Step_eq_scalarAlg2Step (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) :
    scalarModifiedAlg2Step β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 s =
      scalarAlg2Step β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 s :=
  let f := scalarDiscretePhi_facts hT hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG hV₁_c hV₂_c
    hV₃_c hF_c hG_c
  AugmentedLagrangian.modifiedAlg2Step_eq_alg2Step f.1 f.2.1 f.2.2
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) hr s

/-- Standard ALG2 Steps A–C fixed-point characterization as augmented saddle points. -/
theorem alg2_fixed_iff_isScalarAugSaddle (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) :
    let Φh := scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G
    let Λ := scalarDiscreteOpCLM β T hT hNT hNs
    let ℓ := scalarInitCLM (q := q) ρ0 T hT hNT hNs
    (IsAlg2StepA Λ ℓ r z zStar Φ ∧
      zStar = alg2StepB Φh r (alg2Bar Λ r z Φ) ∧ z = alg2StepC Λ r z Φ zStar) ↔
      IsAugSplitSaddle Φh Λ ℓ r z Φ zStar :=
  let f := scalarDiscretePhi_facts hT hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG hV₁_c hV₂_c
    hV₃_c hF_c hG_c
  AugmentedLagrangian.alg2_fixed_iff_isAugSplitSaddle f.1 f.2.1 f.2.2
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) hr z Φ zStar

/-- Modified ALG2 Steps A–C fixed-point characterization as augmented saddle points. -/
theorem modifiedAlg2_fixed_iff_isScalarAugSaddle (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) :
    let Φh := scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G
    let Λ := scalarDiscreteOpCLM β T hT hNT hNs
    let ℓ := scalarInitCLM (q := q) ρ0 T hT hNT hNs
    (IsAlg2StepA Λ ℓ r z zStar Φ ∧ z = modifiedAlg2StepB Φh r (alg2Bar Λ r z Φ) ∧
      zStar = modifiedAlg2StepC r (alg2Bar Λ r z Φ) z) ↔
      IsAugSplitSaddle Φh Λ ℓ r z Φ zStar :=
  let f := scalarDiscretePhi_facts hT hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG hV₁_c hV₂_c
    hV₃_c hF_c hG_c
  AugmentedLagrangian.modifiedAlg2_fixed_iff_isAugSplitSaddle f.1 f.2.1 f.2.2
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) hr z Φ zStar

end ScalarAlg2Equiv

/-! ### 2. Sequential Gauss–Seidel Steps A1, A2, A3 and `(k + 1)`-Point Coercivity -/

private lemma coercive_of_injective_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hinj : Function.Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖L x‖ := by
  obtain ⟨K, hKpos, hKanti⟩ := (LinearMap.injective_iff_antilipschitz L.toLinearMap).mp hinj
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr hKpos), fun x ↦ ?_⟩
  have hd := hKanti.le_mul_dist x 0; rw [dist_zero_right, map_zero, dist_zero_right] at hd
  exact (inv_mul_le_iff₀ (NNReal.coe_pos.mpr hKpos)).mpr hd

/-- First block nodal linear map `φ_h ↦ ((∂_t φ_h, ∇φ_h, φ_h, 0), -φ_h(T, ·))`. -/
def scalarOpFstLinear (T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) :
    ScalarFEMHilbert T d N_T N_s k hT hNT hNs →ₗ[ℝ]
      ScalarDiscreteDual T d N_T N_s q hT hNT hNs where
  toFun φ := WithLp.toLp 2
    (⟨fun idx ↦ mkScalarPt (φ.val.dt (spaceTimeGLNode T N_T N_s q idx))
        (φ.val.gradX (spaceTimeGLNode T N_T N_s q idx))
        (φ.val (spaceTimeGLNode T N_T N_s q idx)) 0⟩,
     ⟨fun ix ↦ - φ.val (spaceTimePair T (spatialGLNode N_s q ix))⟩)
  map_add' φ ψ := WithLp.ofLp_injective (p := 2) (Prod.ext
    (WeightedPiL2.ext fun idx ↦ by
      have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
      apply ScalarPointSpace.ext <;>
        simp [SpaceTimeFEMFun.dt_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp,
          SpaceTimeFEMFun.gradX_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp])
    (WeightedPiL2.ext fun ix ↦ by
      change -((φ.val + ψ.val) _) = -(φ.val _) + -(ψ.val _); simp [add_comm]))
  map_smul' c φ := WithLp.ofLp_injective (p := 2) (Prod.ext
    (WeightedPiL2.ext fun idx ↦ by
      have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
      apply ScalarPointSpace.ext <;>
        simp [SpaceTimeFEMFun.dt_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp,
          SpaceTimeFEMFun.gradX_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp])
    (WeightedPiL2.ext fun ix ↦ by change -((c • φ.val) _) = c • -(φ.val _); simp))

/-- Continuous linear map form of `scalarOpFstLinear`. -/
def scalarOpFstCLM (T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ScalarFEMHilbert T d N_T N_s k hT hNT hNs →L[ℝ] ScalarDiscreteDual T d N_T N_s q hT hNT hNs :=
  (scalarOpFstLinear T hT hNT hNs).toContinuousLinearMap

/-- Definitional unfolding of `scalarOpFstCLM`. -/
theorem scalarOpFstCLM_def (T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) :
    scalarOpFstCLM (d := d) (q := q) (k := k) T hT hNT hNs =
      (scalarOpFstLinear T hT hNT hNs).toContinuousLinearMap := by rfl

@[simp, grind =] theorem scalarOpFstCLM_fst_toFun (T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (φ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs)
    (idx : STNodeIdx d N_T N_s q) :
    (WithLp.fst (scalarOpFstCLM T hT hNT hNs φ)).toFun idx =
      mkScalarPt (φ.val.dt (spaceTimeGLNode T N_T N_s q idx))
        (φ.val.gradX (spaceTimeGLNode T N_T N_s q idx))
        (φ.val (spaceTimeGLNode T N_T N_s q idx)) 0 := by rfl

@[simp, grind =] theorem scalarOpFstCLM_snd_toFun (T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (φ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs)
    (ix : SNodeIdx d N_s q) :
    (WithLp.snd (scalarOpFstCLM T hT hNT hNs φ)).toFun ix =
      - φ.val (spaceTimePair T (spatialGLNode N_s q ix)) := by rfl

/-- Second block nodal linear map `σ_h ↦ ((β ∇·σ_h, 0, 0, σ_h), 0)`. -/
def scalarOpSndLinear (β T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) :
    ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs →ₗ[ℝ]
      ScalarDiscreteDual T d N_T N_s q hT hNT hNs where
  toFun σ := WithLp.toLp 2
    (⟨fun idx ↦ mkScalarPt (β * σ.val.divX (spaceTimeGLNode T N_T N_s q idx)) 0 0
        (σ.val (spaceTimeGLNode T N_T N_s q idx))⟩, 0)
  map_add' σ τ := WithLp.ofLp_injective (p := 2) (Prod.ext
    (WeightedPiL2.ext fun idx ↦ by
      have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
      apply ScalarPointSpace.ext <;>
        simp [SpaceTimeNormalZeroFEMFun.divX_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp, mul_add])
    (WeightedPiL2.ext fun _ ↦ by simp))
  map_smul' c σ := WithLp.ofLp_injective (p := 2) (Prod.ext
    (WeightedPiL2.ext fun idx ↦ by
      have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
      apply ScalarPointSpace.ext <;>
        simp [SpaceTimeNormalZeroFEMFun.divX_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp]; ring)
    (WeightedPiL2.ext fun _ ↦ by simp))

/-- Continuous linear map form of `scalarOpSndLinear`. -/
def scalarOpSndCLM (β T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs →L[ℝ]
      ScalarDiscreteDual T d N_T N_s q hT hNT hNs :=
  (scalarOpSndLinear β T hT hNT hNs).toContinuousLinearMap

/-- Definitional unfolding of `scalarOpSndCLM`. -/
theorem scalarOpSndCLM_def (β T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) :
    scalarOpSndCLM (d := d) (q := q) (k := k) β T hT hNT hNs =
      (scalarOpSndLinear β T hT hNT hNs).toContinuousLinearMap := by rfl

@[simp, grind =] theorem scalarOpSndCLM_fst_toFun (β T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (σ : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs)
    (idx : STNodeIdx d N_T N_s q) :
    (WithLp.fst (scalarOpSndCLM β T hT hNT hNs σ)).toFun idx =
      mkScalarPt (β * σ.val.divX (spaceTimeGLNode T N_T N_s q idx)) 0 0
        (σ.val (spaceTimeGLNode T N_T N_s q idx)) := by rfl

@[simp, grind =] theorem scalarOpSndCLM_snd_toFun (β T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (σ : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs)
    (ix : SNodeIdx d N_s q) :
    (WithLp.snd (scalarOpSndCLM β T hT hNT hNs σ)).toFun ix = 0 := by rfl

/-- Exact coproduct decomposition `scalarDiscreteOpCLM = scalarOpFstCLM.coprod scalarOpSndCLM`. -/
theorem scalarDiscreteOpCLM_eq_coprod (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    scalarDiscreteOpCLM (d := d) (q := q) (k := k) β T hT hNT hNs =
      (scalarOpFstCLM T hT hNT hNs).coprod (scalarOpSndCLM β T hT hNT hNs) := by
  refine ContinuousLinearMap.ext fun Φ ↦ WithLp.ofLp_injective (p := 2)
    (Prod.ext (WeightedPiL2.ext fun idx ↦ ?_) (WeightedPiL2.ext fun ix ↦ ?_))
  · apply ScalarPointSpace.ext <;> simp
  · simp

private lemma inner_dual_scalarOpFstCLM {T : ℝ} (hT : 0 < T) {d N_T N_s q k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (w : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (ψ : SpaceTimeFEMFun d T N_T N_s k) :
    ⟪w, scalarOpFstCLM T hT hNT hNs (q := q) ⟨ψ⟩⟫_ℝ =
      (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (((WithLp.fst w).toFun idx).ρ * ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst w).toFun idx).m, ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
          ((WithLp.fst w).toFun idx).s * ψ (spaceTimeGLNode T N_T N_s q idx))) -
      ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ((WithLp.snd w).toFun ix * ψ (spaceTimePair T (spatialGLNode N_s q ix))) := by
  rw [WithLp.prod_inner_apply, WeightedPiL2.inner_eq, WeightedPiL2.inner_eq, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, scalarOpFstCLM_fst_toFun, scalarOpFstCLM_snd_toFun]
  congr 1
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [ScalarPointSpace.inner_eq, ScalarPointSpace.ρ_mk, ScalarPointSpace.m_mk,
      ScalarPointSpace.s_mk, ScalarPointSpace.n_mk, inner_zero_right, add_zero]
  · refine Finset.sum_congr rfl fun ix _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_dual_scalarOpSndCLM (β : ℝ) {T : ℝ} (hT : 0 < T) {d N_T N_s q k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (w : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    ⟪w, scalarOpSndCLM β T hT hNT hNs (q := q) ⟨τ⟩⟫_ℝ =
      ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (β * ((WithLp.fst w).toFun idx).ρ * τ.divX (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst w).toFun idx).n, τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ) := by
  rw [WithLp.prod_inner_apply, WeightedPiL2.inner_eq, WeightedPiL2.inner_eq]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, scalarOpSndCLM_fst_toFun, scalarOpSndCLM_snd_toFun,
    inner_zero_right, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [ScalarPointSpace.inner_eq, ScalarPointSpace.ρ_mk, ScalarPointSpace.m_mk,
    ScalarPointSpace.s_mk, ScalarPointSpace.n_mk, inner_zero_right, mul_zero, add_zero]; ring

/-- Gram identity `⟪Λ₁ φ, Λ₁ ψ⟫ = stepA1Bilin φ ψ` on `ScalarFEMHilbert`. -/
theorem inner_scalarOpFstCLM (T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (φ ψ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs) :
    ⟪scalarOpFstCLM T hT hNT hNs (q := q) φ, scalarOpFstCLM T hT hNT hNs (q := q) ψ⟫_ℝ =
      stepA1Bilin T N_T N_s q k φ.val ψ.val := by
  have hψ : (⟨ψ.val⟩ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs) = ψ := rfl
  rw [← hψ, inner_dual_scalarOpFstCLM hT hNT hNs _ ψ.val, stepA1Bilin_def,
    spaceTimeGLQuad_apply, spatialGLQuad_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [scalarOpFstCLM_fst_toFun, scalarOpFstCLM_snd_toFun, ScalarPointSpace.ρ_mk,
    ScalarPointSpace.m_mk, ScalarPointSpace.s_mk]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Gram identity `⟪Λ₂ σ, Λ₂ τ⟫ = stepA2Bilin σ τ` on `ScalarNormalZeroFEMHilbert`. -/
theorem inner_scalarOpSndCLM (β T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (σ τ : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs) :
    ⟪scalarOpSndCLM β T hT hNT hNs (q := q) σ, scalarOpSndCLM β T hT hNT hNs (q := q) τ⟫_ℝ =
      stepA2Bilin β T N_T N_s q k σ.val τ.val := by
  have hτ : (⟨τ.val⟩ : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs) = τ := rfl
  rw [← hτ, inner_dual_scalarOpSndCLM β hT hNT hNs _ τ.val, stepA2Bilin_def,
    spaceTimeGLQuad_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [scalarOpSndCLM_fst_toFun, ScalarPointSpace.ρ_mk, ScalarPointSpace.n_mk]; ring

/-- Explicit Step A1 constant-coefficient reaction-diffusion variational equation on `V_h^k`. -/
def IsScalarAlg1StepA1 (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (σPrev : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φNext : SpaceTimeFEMFun d T N_T N_s k) : Prop :=
  ∀ ψ : SpaceTimeFEMFun d T N_T N_s k, stepA1Bilin T N_T N_s q k φNext ψ =
    (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      ((((WithLp.fst zStar).toFun idx).ρ - ((WithLp.fst z).toFun idx).ρ / r -
          β * σPrev.divX (spaceTimeGLNode T N_T N_s q idx)) *
          ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
        ⟪((WithLp.fst zStar).toFun idx).m - r⁻¹ • ((WithLp.fst z).toFun idx).m,
          ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
        (((WithLp.fst zStar).toFun idx).s - ((WithLp.fst z).toFun idx).s / r) *
          ψ (spaceTimeGLNode T N_T N_s q idx))) -
    (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
      (((WithLp.snd zStar).toFun ix - (WithLp.snd z).toFun ix / r) *
        ψ (spaceTimePair T (spatialGLNode N_s q ix)))) -
    spatialGLQuad N_s q (fun x ↦ (ρ0 x / r) * ψ (spaceTimePair 0 x))

/-- Definitional unfolding of `IsScalarAlg1StepA1`. -/
theorem isScalarAlg1StepA1_def (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (σPrev : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φNext : SpaceTimeFEMFun d T N_T N_s k) :
    IsScalarAlg1StepA1 β r T hT hNT hNs ρ0 z zStar σPrev φNext ↔
      ∀ ψ : SpaceTimeFEMFun d T N_T N_s k, stepA1Bilin T N_T N_s q k φNext ψ =
        (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ((((WithLp.fst zStar).toFun idx).ρ - ((WithLp.fst z).toFun idx).ρ / r -
              β * σPrev.divX (spaceTimeGLNode T N_T N_s q idx)) *
              ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
            ⟪((WithLp.fst zStar).toFun idx).m - r⁻¹ • ((WithLp.fst z).toFun idx).m,
              ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
            (((WithLp.fst zStar).toFun idx).s - ((WithLp.fst z).toFun idx).s / r) *
              ψ (spaceTimeGLNode T N_T N_s q idx))) -
        (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
          (((WithLp.snd zStar).toFun ix - (WithLp.snd z).toFun ix / r) *
            ψ (spaceTimePair T (spatialGLNode N_s q ix)))) -
        spatialGLQuad N_s q (fun x ↦ (ρ0 x / r) * ψ (spaceTimePair 0 x)) := by rfl

/-- Explicit Step A2 `H(div)`-elliptic variational equation on `[V_h^k]_0^d`. -/
def IsScalarAlg1StepA2 (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (φNext : SpaceTimeFEMFun d T N_T N_s k)
    (σNext : SpaceTimeNormalZeroFEMFun d T N_T N_s k) : Prop :=
  ∀ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k, stepA2Bilin β T N_T N_s q k σNext τ =
    ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (β * (((WithLp.fst zStar).toFun idx).ρ - ((WithLp.fst z).toFun idx).ρ / r -
          φNext.dt (spaceTimeGLNode T N_T N_s q idx)) *
          τ.divX (spaceTimeGLNode T N_T N_s q idx) +
        ⟪((WithLp.fst zStar).toFun idx).n - r⁻¹ • ((WithLp.fst z).toFun idx).n,
          τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)

/-- Definitional unfolding of `IsScalarAlg1StepA2`. -/
theorem isScalarAlg1StepA2_def (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (φNext : SpaceTimeFEMFun d T N_T N_s k)
    (σNext : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    IsScalarAlg1StepA2 β r T hT hNT hNs z zStar φNext σNext ↔
      ∀ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k, stepA2Bilin β T N_T N_s q k σNext τ =
        ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          (β * (((WithLp.fst zStar).toFun idx).ρ - ((WithLp.fst z).toFun idx).ρ / r -
              φNext.dt (spaceTimeGLNode T N_T N_s q idx)) *
              τ.divX (spaceTimeGLNode T N_T N_s q idx) +
            ⟪((WithLp.fst zStar).toFun idx).n - r⁻¹ • ((WithLp.fst z).toFun idx).n,
              τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ) := by rfl

/-- Exact equivalence between `IsScalarAlg1StepA1` and `IsAlg2GaussSeidelFst` for `0 < r`. -/
theorem isScalarAlg1StepA1_iff_isAlg2GaussSeidelFst (β : ℝ) {r T : ℝ} (hr : 0 < r)
    (hT : 0 < T) {d N_T N_s q k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (z zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (σPrev : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs)
    (φNext : ScalarFEMHilbert T d N_T N_s k hT hNT hNs) :
    IsScalarAlg1StepA1 β r T hT hNT hNs ρ0 z zStar σPrev.val φNext.val ↔
      IsAlg2GaussSeidelFst (scalarOpFstCLM T hT hNT hNs) (scalarOpSndCLM β T hT hNT hNs)
        (scalarInitCLM (q := q) ρ0 T hT hNT hNs) r z zStar σPrev φNext := by
  rw [isScalarAlg1StepA1_def, isAlg2GaussSeidelFst_def]
  have hid (ψ : SpaceTimeFEMFun d T N_T N_s k) :
      r * ⟪zStar - r⁻¹ • z, scalarOpFstCLM T hT hNT hNs (q := q) ⟨ψ⟩⟫_ℝ +
        scalarInitCLM (q := q) ρ0 T hT hNT hNs (⟨ψ⟩, 0) -
        r * ⟪scalarOpSndCLM β T hT hNT hNs (q := q) σPrev,
          scalarOpFstCLM T hT hNT hNs (q := q) ⟨ψ⟩⟫_ℝ =
      r * ((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ((((WithLp.fst zStar).toFun idx).ρ - ((WithLp.fst z).toFun idx).ρ / r -
              β * σPrev.val.divX (spaceTimeGLNode T N_T N_s q idx)) *
              ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
            ⟪((WithLp.fst zStar).toFun idx).m - r⁻¹ • ((WithLp.fst z).toFun idx).m,
              ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
            (((WithLp.fst zStar).toFun idx).s - ((WithLp.fst z).toFun idx).s / r) *
              ψ (spaceTimeGLNode T N_T N_s q idx))) -
        (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
          (((WithLp.snd zStar).toFun ix - (WithLp.snd z).toFun ix / r) *
            ψ (spaceTimePair T (spatialGLNode N_s q ix)))) -
        spatialGLQuad N_s q (fun x ↦ (ρ0 x / r) * ψ (spaceTimePair 0 x))) := by
    rw [inner_dual_scalarOpFstCLM hT hNT hNs (scalarOpSndCLM β T hT hNT hNs σPrev) ψ,
      inner_dual_scalarOpFstCLM hT hNT hNs (zStar - r⁻¹ • z) ψ, scalarInitCLM_apply]
    simp only [scalarOpSndCLM_fst_toFun, scalarOpSndCLM_snd_toFun, ScalarPointSpace.ρ_mk,
      ScalarPointSpace.m_mk, ScalarPointSpace.s_mk, inner_zero_left, zero_mul, add_zero, mul_zero,
      Finset.sum_const_zero, sub_zero]
    have hq : r * spatialGLQuad N_s q (fun x ↦ (ρ0 x / r) * ψ (spaceTimePair 0 x)) =
        spatialGLQuad N_s q (fun x ↦ ρ0 x * ψ (spaceTimePair 0 x)) := by
      rw [← spatialGLQuad_smul]; exact spatialGLQuad_congr N_s q fun ix ↦ by field_simp [hr.ne']
    have h1 : r * ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (((WithLp.fst (zStar - r⁻¹ • z)).toFun idx).ρ * ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst (zStar - r⁻¹ • z)).toFun idx).m,
            ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
          ((WithLp.fst (zStar - r⁻¹ • z)).toFun idx).s * ψ (spaceTimeGLNode T N_T N_s q idx)) -
        r * ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          (β * σPrev.val.divX (spaceTimeGLNode T N_T N_s q idx) *
            ψ.dt (spaceTimeGLNode T N_T N_s q idx)) =
        r * ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ((((WithLp.fst zStar).toFun idx).ρ - ((WithLp.fst z).toFun idx).ρ / r -
              β * σPrev.val.divX (spaceTimeGLNode T N_T N_s q idx)) *
              ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
            ⟪((WithLp.fst zStar).toFun idx).m - r⁻¹ • ((WithLp.fst z).toFun idx).m,
              ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
            (((WithLp.fst zStar).toFun idx).s - ((WithLp.fst z).toFun idx).s / r) *
              ψ (spaceTimeGLNode T N_T N_s q idx)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [WithLp.sub_fst, WithLp.smul_fst, WeightedPiL2.sub_toFun, WeightedPiL2.smul_toFun,
        ScalarPointSpace.ρ_sub, ScalarPointSpace.ρ_smul, ScalarPointSpace.m_sub,
        ScalarPointSpace.m_smul, ScalarPointSpace.s_sub, ScalarPointSpace.s_smul,
        ← div_eq_inv_mul]; ring
    have h2 : ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ((WithLp.snd (zStar - r⁻¹ • z)).toFun ix * ψ (spaceTimePair T (spatialGLNode N_s q ix))) =
        ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
          (((WithLp.snd zStar).toFun ix - (WithLp.snd z).toFun ix / r) *
            ψ (spaceTimePair T (spatialGLNode N_s q ix))) := Finset.sum_congr rfl fun ix _ ↦ by
      simp [WithLp.sub_snd, WithLp.smul_snd, WeightedPiL2.sub_toFun, WeightedPiL2.smul_toFun,
        div_eq_inv_mul]
    rw [← hq, mul_sub, mul_sub, h2]; linarith
  have hlin (ψ : SpaceTimeFEMFun d T N_T N_s k) :
      r * ⟪scalarOpFstCLM T hT hNT hNs (q := q) φNext + scalarOpSndCLM β T hT hNT hNs (q := q)
          σPrev, scalarOpFstCLM T hT hNT hNs (q := q) ⟨ψ⟩⟫_ℝ -
        r * ⟪scalarOpSndCLM β T hT hNT hNs (q := q) σPrev,
          scalarOpFstCLM T hT hNT hNs (q := q) ⟨ψ⟩⟫_ℝ =
      r * stepA1Bilin T N_T N_s q k φNext.val ψ := by
    rw [inner_add_left, mul_add, add_sub_cancel_right, inner_scalarOpFstCLM]
  exact ⟨fun h ⟨ψ⟩ ↦ by have h1 := congrArg (r * ·) (h ψ); rw [← hid ψ, ← hlin ψ] at h1; linarith,
    fun h ψ ↦ by have h1 := h ⟨ψ⟩; rw [← mul_right_inj' hr.ne', ← hid ψ, ← hlin ψ]; linarith⟩

/-- Exact equivalence between `IsScalarAlg1StepA2` and `IsAlg2GaussSeidelSnd` for `0 < r`. -/
theorem isScalarAlg1StepA2_iff_isAlg2GaussSeidelSnd (β : ℝ) {r T : ℝ} (hr : 0 < r)
    (hT : 0 < T) {d N_T N_s q k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (z zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (φNext : ScalarFEMHilbert T d N_T N_s k hT hNT hNs)
    (σNext : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs) :
    IsScalarAlg1StepA2 β r T hT hNT hNs z zStar φNext.val σNext.val ↔
      IsAlg2GaussSeidelSnd (scalarOpFstCLM T hT hNT hNs) (scalarOpSndCLM β T hT hNT hNs)
        (scalarInitCLM (q := q) ρ0 T hT hNT hNs) r z zStar φNext σNext := by
  rw [isScalarAlg1StepA2_def, isAlg2GaussSeidelSnd_def]
  have hid (τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
      r * ⟪zStar - r⁻¹ • z, scalarOpSndCLM β T hT hNT hNs (q := q) ⟨τ⟩⟫_ℝ +
        scalarInitCLM (q := q) ρ0 T hT hNT hNs (0, ⟨τ⟩) -
        r * ⟪scalarOpFstCLM T hT hNT hNs (q := q) φNext,
          scalarOpSndCLM β T hT hNT hNs (q := q) ⟨τ⟩⟫_ℝ =
      r * (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (β * (((WithLp.fst zStar).toFun idx).ρ - ((WithLp.fst z).toFun idx).ρ / r -
            φNext.val.dt (spaceTimeGLNode T N_T N_s q idx)) *
            τ.divX (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst zStar).toFun idx).n - r⁻¹ • ((WithLp.fst z).toFun idx).n,
            τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) := by
    rw [inner_dual_scalarOpSndCLM β hT hNT hNs (scalarOpFstCLM T hT hNT hNs φNext) τ,
      inner_dual_scalarOpSndCLM β hT hNT hNs (zStar - r⁻¹ • z) τ, scalarInitCLM_apply]
    have h0 : spatialGLQuad N_s q (fun x ↦ ρ0 x *
        (0 : ScalarFEMHilbert T d N_T N_s k hT hNT hNs).val (spaceTimePair 0 x)) = 0 := by
      simp [spatialGLQuad_apply]
    simp only [scalarOpFstCLM_fst_toFun, ScalarPointSpace.ρ_mk, ScalarPointSpace.n_mk,
      inner_zero_left]
    have hsplit : (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (β * ((WithLp.fst (zStar - r⁻¹ • z)).toFun idx).ρ *
            τ.divX (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst (zStar - r⁻¹ • z)).toFun idx).n,
            τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) =
        (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          (β * (((WithLp.fst zStar).toFun idx).ρ - ((WithLp.fst z).toFun idx).ρ / r -
              φNext.val.dt (spaceTimeGLNode T N_T N_s q idx)) *
              τ.divX (spaceTimeGLNode T N_T N_s q idx) +
            ⟪((WithLp.fst zStar).toFun idx).n - r⁻¹ • ((WithLp.fst z).toFun idx).n,
              τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) +
        ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          (β * φNext.val.dt (spaceTimeGLNode T N_T N_s q idx) *
            τ.divX (spaceTimeGLNode T N_T N_s q idx) + 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [WithLp.sub_fst, WithLp.smul_fst, WeightedPiL2.sub_toFun, WeightedPiL2.smul_toFun,
        ScalarPointSpace.ρ_sub, ScalarPointSpace.ρ_smul, ScalarPointSpace.n_sub,
        ScalarPointSpace.n_smul, ← div_eq_inv_mul]; ring
    rw [h0, neg_zero, add_zero, hsplit]; ring
  have hlin (τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
      r * ⟪scalarOpFstCLM T hT hNT hNs (q := q) φNext + scalarOpSndCLM β T hT hNT hNs (q := q)
          σNext, scalarOpSndCLM β T hT hNT hNs (q := q) ⟨τ⟩⟫_ℝ -
        r * ⟪scalarOpFstCLM T hT hNT hNs (q := q) φNext,
          scalarOpSndCLM β T hT hNT hNs (q := q) ⟨τ⟩⟫_ℝ =
      r * stepA2Bilin β T N_T N_s q k σNext.val τ := by
    rw [inner_add_left, mul_add, add_sub_cancel_left, inner_scalarOpSndCLM]
  exact ⟨fun h ⟨τ⟩ ↦ by have h1 := congrArg (r * ·) (h τ); rw [← hid τ, ← hlin τ] at h1; linarith,
    fun h τ ↦ by have h1 := h ⟨τ⟩; rw [← mul_right_inj' hr.ne', ← hid τ, ← hlin τ]; linarith⟩

/-- Coercivity of `scalarOpFstCLM` under `(k + 1)`-point Gauss–Legendre quadrature. -/
theorem coercive_scalarOpFstCLM {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs,
      c * ‖φ‖ ≤ ‖scalarOpFstCLM T hT hNT hNs (q := k + 1) φ‖ := by
  refine coercive_of_injective_clm _ ((injective_iff_map_eq_zero _).mpr fun φ h0 ↦ ?_)
  by_contra hne
  have hinner0 : ⟪scalarOpFstCLM T hT hNT hNs (q := k + 1) φ,
      scalarOpFstCLM T hT hNT hNs (q := k + 1) φ⟫_ℝ = 0 := by rw [h0, inner_zero_left]
  rw [inner_scalarOpFstCLM] at hinner0
  exact (stepA1Bilin_posDef_of_k_add_one_pts hT hNT hNs fun hv ↦ hne (FEMEvalHilbert.ext hv)).ne'
    hinner0

/-- Coercivity of `scalarOpSndCLM` under `(k + 1)`-point Gauss–Legendre quadrature. -/
theorem coercive_scalarOpSndCLM (β : ℝ) {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs,
      c * ‖σ‖ ≤ ‖scalarOpSndCLM β T hT hNT hNs (q := k + 1) σ‖ := by
  refine coercive_of_injective_clm _ ((injective_iff_map_eq_zero _).mpr fun σ h0 ↦ ?_)
  by_contra hne
  have hinner0 : ⟪scalarOpSndCLM β T hT hNT hNs (q := k + 1) σ,
      scalarOpSndCLM β T hT hNT hNs (q := k + 1) σ⟫_ℝ = 0 := by rw [h0, inner_zero_left]
  rw [inner_scalarOpSndCLM] at hinner0
  exact (stepA2Bilin_posDef_of_k_add_one_pts β hT hNT hNs
    fun hv ↦ hne (FEMEvalHilbert.ext hv)).ne' hinner0

/-- Coercivity of `scalarDiscreteOpCLM` under `(k + 1)`-point Gauss–Legendre quadrature. -/
theorem coercive_scalarDiscreteOpCLM (β : ℝ) {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ∃ c : ℝ, 0 < c ∧ ∀ Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs,
      c * ‖Φ‖ ≤ ‖scalarDiscreteOpCLM β T hT hNT hNs (q := k + 1) Φ‖ := by
  refine coercive_of_injective_clm _ ((injective_iff_map_eq_zero _).mpr fun Φ h0 ↦ ?_)
  have hpt : ∀ idx, (WithLp.fst (scalarDiscreteOpCLM β T hT hNT hNs (q := k + 1) Φ)).toFun idx =
      0 := fun idx ↦ by rw [h0]; rfl
  have hs0 : evalSpaceTimeFEMGL Φ.1.val = 0 :=
    WithLp.ofLp_injective (p := 2) (funext fun idx ↦ congrArg ScalarPointSpace.s (hpt idx))
  have hn0 : evalNormalZeroFEMGL Φ.2.val = 0 := WithLp.ofLp_injective (p := 2)
    (funext fun r ↦ WithLp.ofLp_injective (p := 2)
      (funext fun idx ↦ congrArg (fun u : ScalarPointSpace d ↦ u.n r) (hpt idx)))
  exact Prod.ext
    (FEMEvalHilbert.ext (injective_evalSpaceTimeFEMGL hT hNT hNs (hs0.trans (map_zero _).symm)))
    (FEMEvalHilbert.ext (injective_evalNormalZeroFEMGL hT hNT hNs (hn0.trans (map_zero _).symm)))

/-- Unique solvability of Step A1 on `V_h^k` under `(k + 1)`-point Gauss–Legendre quadrature. -/
theorem existsUnique_isScalarAlg1StepA1 (β : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    {d N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : ScalarDiscreteDual T d N_T N_s (k + 1) hT hNT hNs)
    (σPrev : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    ∃! φNext : SpaceTimeFEMFun d T N_T N_s k,
      IsScalarAlg1StepA1 β r T hT hNT hNs (q := k + 1) ρ0 z zStar σPrev φNext := by
  obtain ⟨φH, hφH, huniq⟩ := existsUnique_isAlg2GaussSeidelFst
    (scalarOpSndCLM β T hT hNT hNs (q := k + 1)) (scalarInitCLM (q := k + 1) ρ0 T hT hNT hNs)
    hr (coercive_scalarOpFstCLM hT hNT hNs) z zStar ⟨σPrev⟩
  exact ⟨φH.val, (isScalarAlg1StepA1_iff_isAlg2GaussSeidelFst β hr hT hNT hNs ρ0 z zStar
    ⟨σPrev⟩ φH).mpr hφH, fun ψ hψ ↦ congrArg FEMEvalHilbert.val (huniq ⟨ψ⟩
      ((isScalarAlg1StepA1_iff_isAlg2GaussSeidelFst β hr hT hNT hNs ρ0 z zStar ⟨σPrev⟩ ⟨ψ⟩).mp
        hψ))⟩

/-- Unique solvability of Step A2 on `[V_h^k]_0^d` under `(k + 1)`-point quadrature. -/
theorem existsUnique_isScalarAlg1StepA2 (β : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    {d N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z zStar : ScalarDiscreteDual T d N_T N_s (k + 1) hT hNT hNs)
    (φNext : SpaceTimeFEMFun d T N_T N_s k) :
    ∃! σNext : SpaceTimeNormalZeroFEMFun d T N_T N_s k,
      IsScalarAlg1StepA2 β r T hT hNT hNs (q := k + 1) z zStar φNext σNext := by
  obtain ⟨σH, hσH, huniq⟩ := existsUnique_isAlg2GaussSeidelSnd
    (scalarOpFstCLM T hT hNT hNs (q := k + 1)) (scalarInitCLM (q := k + 1) 0 T hT hNT hNs)
    hr (coercive_scalarOpSndCLM β hT hNT hNs) z zStar ⟨φNext⟩
  exact ⟨σH.val, (isScalarAlg1StepA2_iff_isAlg2GaussSeidelSnd β hr hT hNT hNs 0 z zStar
    ⟨φNext⟩ σH).mpr hσH, fun τ hτ ↦ congrArg FEMEvalHilbert.val (huniq ⟨τ⟩
      ((isScalarAlg1StepA2_iff_isAlg2GaussSeidelSnd β hr hT hNT hNs 0 z zStar ⟨φNext⟩ ⟨τ⟩).mp
        hτ))⟩

/-- Non-uniqueness of Step A1 under `k`-point quadrature (`q = k`): there exists a nonzero mode
`φ_ker ∈ V_h^k` in the kernel of `scalarOpFstCLM` that perturbs every Step A1 solution. -/
theorem exists_ne_isScalarAlg1StepA1_of_k_pts (β r : ℝ) {T : ℝ} (hT : 0 < T)
    {k d N_T N_s : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (z zStar : ScalarDiscreteDual T d N_T N_s k hT hNT hNs)
    (σPrev : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    ∃ φ_ker : SpaceTimeFEMFun d T N_T N_s k, φ_ker ≠ 0 ∧
      scalarOpFstCLM T hT hNT hNs (q := k) ⟨φ_ker⟩ = 0 ∧
      ∀ φ₀ : SpaceTimeFEMFun d T N_T N_s k,
        IsScalarAlg1StepA1 β r T hT hNT hNs (q := k) ρ0 z zStar σPrev φ₀ →
        φ₀ + φ_ker ≠ φ₀ ∧
        IsScalarAlg1StepA1 β r T hT hNT hNs (q := k) ρ0 z zStar σPrev (φ₀ + φ_ker) := by
  obtain ⟨φ_ker, hne, _, hbil0⟩ := exists_nonzero_stepA1Bilin_eq_zero_of_k_pts hk hd hNT hNs hT
  have hmap0 : scalarOpFstCLM T hT hNT hNs (q := k) ⟨φ_ker⟩ = 0 := inner_self_eq_zero.mp
    (by rw [inner_scalarOpFstCLM]; exact hbil0)
  refine ⟨φ_ker, hne, hmap0, fun φ₀ hφ₀ ↦ ⟨fun heq ↦ hne (add_eq_left.mp heq), fun ψ ↦ ?_⟩⟩
  rw [stepA1Bilin_add_left hT hNT hNs k k φ₀ φ_ker ψ,
    ← inner_scalarOpFstCLM T hT hNT hNs ⟨φ_ker⟩ ⟨ψ⟩, hmap0, inner_zero_left, add_zero]
  exact hφ₀ ψ

/-- Step A3 space-time nodal auxiliary vector `ū_{ij}^ℓ = 𝒟Φ_{ij}^ℓ + u_{ij}^{ℓ-1} / r`. -/
def scalarAlg1BarU (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    ScalarPointSpace d :=
  scalarDiffOp β (Φ.1.val, Φ.2.val) (spaceTimeGLNode T N_T N_s q idx) +
    r⁻¹ • (WithLp.fst z).toFun idx

/-- Unapplied definitional unfolding of `scalarAlg1BarU`. -/
theorem scalarAlg1BarU_def (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    scalarAlg1BarU β r T hT hNT hNs z Φ = fun idx ↦
      scalarDiffOp β (Φ.1.val, Φ.2.val) (spaceTimeGLNode T N_T N_s q idx) +
        r⁻¹ • (WithLp.fst z).toFun idx := by rfl

@[simp, grind =] theorem scalarAlg1BarU_apply (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    scalarAlg1BarU β r T hT hNT hNs z Φ idx =
      scalarDiffOp β (Φ.1.val, Φ.2.val) (spaceTimeGLNode T N_T N_s q idx) +
        r⁻¹ • (WithLp.fst z).toFun idx := by rfl

/-- Step A3 spatial terminal scalar `ρ̄_{T,i}^ℓ = ρ_{T,i}^{ℓ-1} / r - φ_h^ℓ(T, ξ_i)`. -/
def scalarAlg1BarRhoT (r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) (ix : SNodeIdx d N_s q) : ℝ :=
  (WithLp.snd z).toFun ix / r - Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix))

/-- Unapplied definitional unfolding of `scalarAlg1BarRhoT`. -/
theorem scalarAlg1BarRhoT_def (r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    scalarAlg1BarRhoT r T hT hNT hNs z Φ = fun ix ↦
      (WithLp.snd z).toFun ix / r - Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix)) := by rfl

@[simp, grind =] theorem scalarAlg1BarRhoT_apply (r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) (ix : SNodeIdx d N_s q) :
    scalarAlg1BarRhoT r T hT hNT hNs z Φ ix =
      (WithLp.snd z).toFun ix / r - Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix)) := by rfl

/-- Identification of `scalarAlg1BarU` with the first coordinate of `alg2Bar`. -/
theorem scalarAlg1BarU_eq_alg2Bar_fst (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    (⟨scalarAlg1BarU β r T hT hNT hNs z Φ⟩ :
      WeightedPiL2 (spaceTimeGLWeight T N_T N_s q) (spaceTimeGLWeight_pos hT hNT hNs q)
        (ScalarPointSpace d)) =
      (alg2Bar (scalarDiscreteOpCLM β T hT hNT hNs) r z Φ).ofLp.1 := by
  refine WeightedPiL2.ext fun idx ↦ ?_; rw [alg2Bar_def]; apply ScalarPointSpace.ext <;> rfl

/-- Identification of `scalarAlg1BarRhoT` with the second coordinate of `alg2Bar`. -/
theorem scalarAlg1BarRhoT_eq_alg2Bar_snd (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    (⟨scalarAlg1BarRhoT r T hT hNT hNs z Φ⟩ :
      WeightedPiL2 (spatialGLWeight N_s q) (spatialGLWeight_pos hNs q) ℝ) =
      (alg2Bar (scalarDiscreteOpCLM β T hT hNT hNs) r z Φ).ofLp.2 := by
  ext ix; rw [alg2Bar_def]
  change (WithLp.snd z).toFun ix / r - Φ.1.val _ = - Φ.1.val _ + r⁻¹ * (WithLp.snd z).toFun ix
  ring

/-! ### 3. Nodal Moreau–Proximal Reduction (Steps B1, B2, C) -/

private lemma coe_add_lt_add_of_lt_of_le {c d : ℝ} {x y : EReal}
    (hxb : x ≠ ⊥) (hyb : y ≠ ⊥) (hlt : (c : EReal) < x) (hle : (d : EReal) ≤ y) :
    ((c + d : ℝ) : EReal) < x + y := by
  induction x using EReal.rec <;> induction y using EReal.rec <;>
    simp_all [EReal.top_add_of_ne_bot, EReal.add_top_of_ne_bot, ← EReal.coe_add, EReal.coe_lt_top]
  linarith

private lemma ereal_rearr_four {a b c : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (x₁ x₂ x₃ x₄ y : ℝ) :
    (a + b + c + (y : EReal)) + ((x₁ + x₂ + x₃ + x₄ : ℝ) : EReal) =
      (a + (x₁ : EReal)) + (b + (x₂ : EReal)) + (c + (x₃ : EReal)) + ((y + x₄ : ℝ) : EReal) := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> induction c using EReal.rec <;>
    simp_all [EReal.top_add_of_ne_bot, EReal.add_top_of_ne_bot, ← EReal.coe_add]; ring

/-- One-dimensional Step B1 nodal density objective `L_{ij}(ρ)`. -/
def scalarStepB1Profile (V₁ V₂ V₃ F : ℝ → ℝ) (r : ℝ) {d : ℕ}
    (uBar : ScalarPointSpace d) (ρ : ℝ) : ℝ :=
  r ^ 2 * ‖uBar.m‖ ^ 2 / (r + V₁ ρ) + r ^ 2 * |uBar.s| ^ 2 / (r + V₂ ρ) +
    r ^ 2 * ‖uBar.n‖ ^ 2 / (r + V₃ ρ) + (ρ - r * uBar.ρ) ^ 2 / r - 2 * F ρ

/-- Unapplied definitional unfolding of `scalarStepB1Profile`. -/
theorem scalarStepB1Profile_def (V₁ V₂ V₃ F : ℝ → ℝ) (r : ℝ) {d : ℕ} (uBar : ScalarPointSpace d) :
    scalarStepB1Profile V₁ V₂ V₃ F r uBar = fun ρ ↦ r ^ 2 * ‖uBar.m‖ ^ 2 / (r + V₁ ρ) +
      r ^ 2 * |uBar.s| ^ 2 / (r + V₂ ρ) + r ^ 2 * ‖uBar.n‖ ^ 2 / (r + V₃ ρ) +
      (ρ - r * uBar.ρ) ^ 2 / r - 2 * F ρ := by rfl

@[simp, grind =] theorem scalarStepB1Profile_apply (V₁ V₂ V₃ F : ℝ → ℝ) (r : ℝ) {d : ℕ}
    (uBar : ScalarPointSpace d) (ρ : ℝ) :
    scalarStepB1Profile V₁ V₂ V₃ F r uBar ρ = r ^ 2 * ‖uBar.m‖ ^ 2 / (r + V₁ ρ) +
      r ^ 2 * |uBar.s| ^ 2 / (r + V₂ ρ) + r ^ 2 * ‖uBar.n‖ ^ 2 / (r + V₃ ρ) +
      (ρ - r * uBar.ρ) ^ 2 / r - 2 * F ρ := by rfl

/-- One-dimensional Step B1 spatial terminal density objective `L_{T,i}(ρ)`. -/
def scalarTermStepB1Profile (G : ℝ → ℝ) (r ρTBar ρ : ℝ) : ℝ := 2 * G ρ + (ρ - r * ρTBar) ^ 2 / r

/-- Unapplied definitional unfolding of `scalarTermStepB1Profile`. -/
theorem scalarTermStepB1Profile_def (G : ℝ → ℝ) (r ρTBar : ℝ) :
    scalarTermStepB1Profile G r ρTBar = fun ρ ↦ 2 * G ρ + (ρ - r * ρTBar) ^ 2 / r := by rfl

@[simp, grind =] theorem scalarTermStepB1Profile_apply (G : ℝ → ℝ) (r ρTBar ρ : ℝ) :
    scalarTermStepB1Profile G r ρTBar ρ = 2 * G ρ + (ρ - r * ρTBar) ^ 2 / r := by rfl

/-- Closed-form Step B2 primal state update reconstructing `(ρ, m, s, n)` from `ρ` and `uBar`. -/
def scalarStepB2Pt (V₁ V₂ V₃ : ℝ → ℝ) (r : ℝ) {d : ℕ}
    (uBar : ScalarPointSpace d) (ρ : ℝ) : ScalarPointSpace d :=
  mkScalarPt ρ ((r * V₁ ρ / (r + V₁ ρ)) • uBar.m)
    ((r * V₂ ρ / (r + V₂ ρ)) * uBar.s) ((r * V₃ ρ / (r + V₃ ρ)) • uBar.n)

/-- Definitional unfolding of `scalarStepB2Pt`. -/
theorem scalarStepB2Pt_def (V₁ V₂ V₃ : ℝ → ℝ) (r : ℝ) {d : ℕ} (uBar : ScalarPointSpace d)
    (ρ : ℝ) :
    scalarStepB2Pt V₁ V₂ V₃ r uBar ρ = mkScalarPt ρ ((r * V₁ ρ / (r + V₁ ρ)) • uBar.m)
      ((r * V₂ ρ / (r + V₂ ρ)) * uBar.s) ((r * V₃ ρ / (r + V₃ ρ)) • uBar.n) := by rfl

@[simp, grind =] theorem scalarStepB2Pt_ρ (V₁ V₂ V₃ : ℝ → ℝ) (r : ℝ) {d : ℕ}
    (uBar : ScalarPointSpace d) (ρ : ℝ) : (scalarStepB2Pt V₁ V₂ V₃ r uBar ρ).ρ = ρ := by rfl
@[simp, grind =] theorem scalarStepB2Pt_m (V₁ V₂ V₃ : ℝ → ℝ) (r : ℝ) {d : ℕ}
    (uBar : ScalarPointSpace d) (ρ : ℝ) :
    (scalarStepB2Pt V₁ V₂ V₃ r uBar ρ).m = (r * V₁ ρ / (r + V₁ ρ)) • uBar.m := by rfl
@[simp, grind =] theorem scalarStepB2Pt_s (V₁ V₂ V₃ : ℝ → ℝ) (r : ℝ) {d : ℕ}
    (uBar : ScalarPointSpace d) (ρ : ℝ) :
    (scalarStepB2Pt V₁ V₂ V₃ r uBar ρ).s = (r * V₂ ρ / (r + V₂ ρ)) * uBar.s := by rfl
@[simp, grind =] theorem scalarStepB2Pt_n (V₁ V₂ V₃ : ℝ → ℝ) (r : ℝ) {d : ℕ}
    (uBar : ScalarPointSpace d) (ρ : ℝ) :
    (scalarStepB2Pt V₁ V₂ V₃ r uBar ρ).n = (r * V₃ ρ / (r + V₃ ρ)) • uBar.n := by rfl

private lemma half_vp_ne_bot {E : Type} [NormedAddCommGroup E] (v : E) (t : ℝ) :
    ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t ≠ ⊥ := by
  have hnb := Convex.vectorPerspective_ne_bot v t
  induction h : Convex.vectorPerspective v t using EReal.rec with
  | bot => exact absurd h hnb
  | top => simp [EReal.coe_mul_top_of_pos (inv_pos.mpr zero_lt_two)]
  | coe x => simp [← EReal.coe_mul]

private lemma scalarH_proximal_decomp (V₁ V₂ V₃ F : ℝ → ℝ) {r : ℝ} (hr : 0 < r) {d : ℕ}
    (uBar z : ScalarPointSpace d) (hz : 0 ≤ z.ρ) :
    scalarH V₁ V₂ V₃ F z + ((‖z - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) =
      (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective z.m (V₁ z.ρ) +
        (((2 * r)⁻¹ * ‖z.m - r • uBar.m‖ ^ 2 : ℝ) : EReal)) +
      (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective z.s (V₂ z.ρ) +
        (((2 * r)⁻¹ * ‖z.s - r • uBar.s‖ ^ 2 : ℝ) : EReal)) +
      (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective z.n (V₃ z.ρ) +
        (((2 * r)⁻¹ * ‖z.n - r • uBar.n‖ ^ 2 : ℝ) : EReal)) +
      (((-F z.ρ) + (z.ρ - r * uBar.ρ) ^ 2 / (2 * r) : ℝ) : EReal) := by
  have hnorm : ‖z - r • uBar‖ ^ 2 / (2 * r) =
      (2 * r)⁻¹ * ‖z.m - r • uBar.m‖ ^ 2 + (2 * r)⁻¹ * ‖z.s - r • uBar.s‖ ^ 2 +
        (2 * r)⁻¹ * ‖z.n - r • uBar.n‖ ^ 2 + (z.ρ - r * uBar.ρ) ^ 2 / (2 * r) := by
    rw [ScalarPointSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    field_simp [hr.ne']; ring
  rw [scalarH_of_nonneg _ _ _ _ hz, hnorm]
  exact ereal_rearr_four (half_vp_ne_bot z.m _) (half_vp_ne_bot z.s _)
    (half_vp_ne_bot z.n _) _ _ _ _ _

private lemma scalarH_proximal_at_stepB2 (V₁ V₂ V₃ F : ℝ → ℝ) {r : ℝ} (hr : 0 < r) {d : ℕ}
    (uBar : ScalarPointSpace d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hV₁ : 0 ≤ V₁ ρ) (hV₂ : 0 ≤ V₂ ρ) (hV₃ : 0 ≤ V₃ ρ) :
    scalarH V₁ V₂ V₃ F (scalarStepB2Pt V₁ V₂ V₃ r uBar ρ) +
      ((‖scalarStepB2Pt V₁ V₂ V₃ r uBar ρ - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) =
      ((2⁻¹ * scalarStepB1Profile V₁ V₂ V₃ F r uBar ρ : ℝ) : EReal) := by
  rw [scalarH_proximal_decomp V₁ V₂ V₃ F hr uBar _ (by rw [scalarStepB2Pt_ρ]; exact hρ)]
  simp only [scalarStepB2Pt_ρ, scalarStepB2Pt_m, scalarStepB2Pt_s, scalarStepB2Pt_n, smul_eq_mul]
  have h1 := Convex.half_vectorPerspective_add_proximal_eq_at_opt hr hV₁ uBar.m
  have h2 := Convex.half_vectorPerspective_add_proximal_eq_at_opt hr hV₂ uBar.s
  have h3 := Convex.half_vectorPerspective_add_proximal_eq_at_opt hr hV₃ uBar.n
  simp only [smul_eq_mul] at h2; rw [h1, h2, h3]
  simp only [← EReal.coe_add, EReal.coe_eq_coe_iff, scalarStepB1Profile_apply, Real.norm_eq_abs]
  field_simp [hr.ne', (add_pos_of_pos_of_nonneg hr hV₁).ne',
    (add_pos_of_pos_of_nonneg hr hV₂).ne', (add_pos_of_pos_of_nonneg hr hV₃).ne']; ring

private lemma scalarH_proximal_strict_lt_of_ne (V₁ V₂ V₃ F : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    {d : ℕ} (uBar u : ScalarPointSpace d) (hρ : 0 ≤ u.ρ)
    (hV₁ : 0 ≤ V₁ u.ρ) (hV₂ : 0 ≤ V₂ u.ρ) (hV₃ : 0 ≤ V₃ u.ρ)
    (hne : u ≠ scalarStepB2Pt V₁ V₂ V₃ r uBar u.ρ) :
    ((2⁻¹ * scalarStepB1Profile V₁ V₂ V₃ F r uBar u.ρ : ℝ) : EReal) <
      scalarH V₁ V₂ V₃ F u + ((‖u - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) := by
  have h1_le := Convex.half_vectorPerspective_add_proximal_le hr hV₁ uBar.m u.m
  have h2_le := Convex.half_vectorPerspective_add_proximal_le hr hV₂ uBar.s u.s
  have h3_le := Convex.half_vectorPerspective_add_proximal_le hr hV₃ uBar.n u.n
  rw [Convex.half_vectorPerspective_add_proximal_eq_at_opt hr hV₁ uBar.m] at h1_le
  rw [Convex.half_vectorPerspective_add_proximal_eq_at_opt hr hV₂ uBar.s] at h2_le
  rw [Convex.half_vectorPerspective_add_proximal_eq_at_opt hr hV₃ uBar.n] at h3_le
  have hnb {E : Type} [NormedAddCommGroup E] (v : E) (t c : ℝ) :
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t + (c : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨half_vp_ne_bot v t, EReal.coe_ne_bot _⟩
  have h123 : (((r ^ 2 / (2 * (r + V₁ u.ρ))) * ‖uBar.m‖ ^ 2 + (r ^ 2 / (2 * (r + V₂ u.ρ))) *
        ‖uBar.s‖ ^ 2 + (r ^ 2 / (2 * (r + V₃ u.ρ))) * ‖uBar.n‖ ^ 2 : ℝ) : EReal) <
      (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.m (V₁ u.ρ) +
        (((2 * r)⁻¹ * ‖u.m - r • uBar.m‖ ^ 2 : ℝ) : EReal)) +
      (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.s (V₂ u.ρ) +
        (((2 * r)⁻¹ * ‖u.s - r • uBar.s‖ ^ 2 : ℝ) : EReal)) +
      (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.n (V₃ u.ρ) +
        (((2 * r)⁻¹ * ‖u.n - r • uBar.n‖ ^ 2 : ℝ) : EReal)) := by
    by_cases hm : u.m = (r * V₁ u.ρ / (r + V₁ u.ρ)) • uBar.m
    · by_cases hs : u.s = (r * V₂ u.ρ / (r + V₂ u.ρ)) * uBar.s
      · have hn : u.n ≠ (r * V₃ u.ρ / (r + V₃ u.ρ)) • uBar.n := fun hn_eq ↦
          hne (ScalarPointSpace.ext rfl hm hs hn_eq)
        have h3_lt := Convex.half_vectorPerspective_add_proximal_lt hr hV₃ uBar.n hn
        rw [Convex.half_vectorPerspective_add_proximal_eq_at_opt hr hV₃ uBar.n] at h3_lt
        rw [show (r ^ 2 / (2 * (r + V₁ u.ρ))) * ‖uBar.m‖ ^ 2 + (r ^ 2 / (2 * (r + V₂ u.ρ))) *
              ‖uBar.s‖ ^ 2 + (r ^ 2 / (2 * (r + V₃ u.ρ))) * ‖uBar.n‖ ^ 2 =
              (r ^ 2 / (2 * (r + V₃ u.ρ))) * ‖uBar.n‖ ^ 2 + ((r ^ 2 / (2 * (r + V₁ u.ρ))) *
                ‖uBar.m‖ ^ 2 + (r ^ 2 / (2 * (r + V₂ u.ρ))) * ‖uBar.s‖ ^ 2) by ring,
          add_comm (_ + _) (_ + (_ : EReal))]
        exact coe_add_lt_add_of_lt_of_le (hnb u.n (V₃ u.ρ) _) (EReal.add_ne_bot_iff.mpr
          ⟨hnb u.m (V₁ u.ρ) _, hnb u.s (V₂ u.ρ) _⟩) h3_lt (EReal.coe_add _ _ ▸ add_le_add h1_le
            h2_le)
      · have h2_lt := Convex.half_vectorPerspective_add_proximal_lt hr hV₂ uBar.s
          (by simpa [smul_eq_mul] using hs)
        rw [Convex.half_vectorPerspective_add_proximal_eq_at_opt hr hV₂ uBar.s] at h2_lt
        rw [add_comm ((r ^ 2 / (2 * (r + V₁ u.ρ))) * ‖uBar.m‖ ^ 2),
          add_comm (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.m (V₁ u.ρ) + _)]
        exact coe_add_lt_add_of_lt_of_le (EReal.add_ne_bot_iff.mpr
            ⟨hnb u.s (V₂ u.ρ) _, hnb u.m (V₁ u.ρ) _⟩) (hnb u.n (V₃ u.ρ) _)
          (coe_add_lt_add_of_lt_of_le (hnb u.s (V₂ u.ρ) _) (hnb u.m (V₁ u.ρ) _) h2_lt h1_le) h3_le
    · have h1_lt := Convex.half_vectorPerspective_add_proximal_lt hr hV₁ uBar.m hm
      rw [Convex.half_vectorPerspective_add_proximal_eq_at_opt hr hV₁ uBar.m] at h1_lt
      exact coe_add_lt_add_of_lt_of_le (EReal.add_ne_bot_iff.mpr
          ⟨hnb u.m (V₁ u.ρ) _, hnb u.s (V₂ u.ρ) _⟩) (hnb u.n (V₃ u.ρ) _)
        (coe_add_lt_add_of_lt_of_le (hnb u.m (V₁ u.ρ) _) (hnb u.s (V₂ u.ρ) _) h1_lt h2_le) h3_le
  have hfull := coe_add_lt_add_of_lt_of_le (EReal.add_ne_bot_iff.mpr
    ⟨EReal.add_ne_bot_iff.mpr ⟨hnb _ _ _, hnb _ _ _⟩, hnb _ _ _⟩) (EReal.coe_ne_bot _) h123
    (le_rfl : (((-F u.ρ) + (u.ρ - r * uBar.ρ) ^ 2 / (2 * r) : ℝ) : EReal) ≤ _)
  have hfull_eq : (((r ^ 2 / (2 * (r + V₁ u.ρ))) * ‖uBar.m‖ ^ 2 + (r ^ 2 / (2 * (r + V₂ u.ρ))) *
        ‖uBar.s‖ ^ 2 + (r ^ 2 / (2 * (r + V₃ u.ρ))) * ‖uBar.n‖ ^ 2 +
        ((-F u.ρ) + (u.ρ - r * uBar.ρ) ^ 2 / (2 * r)) : ℝ) : EReal) =
      ((2⁻¹ * scalarStepB1Profile V₁ V₂ V₃ F r uBar u.ρ : ℝ) : EReal) := by
    rw [EReal.coe_eq_coe_iff, scalarStepB1Profile_apply, Real.norm_eq_abs]
    field_simp [hr.ne', (add_pos_of_pos_of_nonneg hr hV₁).ne',
      (add_pos_of_pos_of_nonneg hr hV₂).ne', (add_pos_of_pos_of_nonneg hr hV₃).ne']; ring
  rwa [← scalarH_proximal_decomp V₁ V₂ V₃ F hr uBar u hρ, hfull_eq] at hfull

/-- Exact reduction of pointwise Moreau–proximal minimization for `scalarH` to the one-dimensional
Step B1 density problem and closed-form Step B2 reconstruction. -/
theorem isMin_scalarH_proximal_iff {V₁ V₂ V₃ : ℝ → ℝ} (F : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hV : ∀ ρ ≥ 0, 0 ≤ V₁ ρ ∧ 0 ≤ V₂ ρ ∧ 0 ≤ V₃ ρ) {d : ℕ} (uBar u : ScalarPointSpace d) :
    (∀ z : ScalarPointSpace d,
        scalarH V₁ V₂ V₃ F u + ((‖u - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) ≤
          scalarH V₁ V₂ V₃ F z + ((‖z - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal)) ↔
      0 ≤ u.ρ ∧ IsMinOn (scalarStepB1Profile V₁ V₂ V₃ F r uBar) (Ici 0) u.ρ ∧
        u = scalarStepB2Pt V₁ V₂ V₃ r uBar u.ρ := by
  constructor
  · intro hmin
    have h0_val := scalarH_proximal_at_stepB2 V₁ V₂ V₃ F hr uBar le_rfl
      (hV 0 le_rfl).1 (hV 0 le_rfl).2.1 (hV 0 le_rfl).2.2
    have hu_nt : scalarH V₁ V₂ V₃ F u + ((‖u - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [h0_val]; exact EReal.coe_ne_top _)
        (hmin (scalarStepB2Pt V₁ V₂ V₃ r uBar 0))
    have hρ : 0 ≤ u.ρ := by_contra fun hn ↦ hu_nt (by
      rw [scalarH_of_neg _ _ _ _ (not_le.mp hn), EReal.top_add_coe])
    obtain ⟨hV₁, hV₂, hV₃⟩ := hV u.ρ hρ
    have hu_eq : u = scalarStepB2Pt V₁ V₂ V₃ r uBar u.ρ := by_contra fun hne ↦
      not_lt_of_ge (by
        have hle := hmin (scalarStepB2Pt V₁ V₂ V₃ r uBar u.ρ)
        rwa [scalarH_proximal_at_stepB2 V₁ V₂ V₃ F hr uBar hρ hV₁ hV₂ hV₃] at hle)
        (scalarH_proximal_strict_lt_of_ne V₁ V₂ V₃ F hr uBar u hρ hV₁ hV₂ hV₃ hne)
    refine ⟨hρ, fun ρ (hρ' : 0 ≤ ρ) ↦ ?_, hu_eq⟩
    obtain ⟨hV₁', hV₂', hV₃'⟩ := hV ρ hρ'
    have hle := hmin (scalarStepB2Pt V₁ V₂ V₃ r uBar ρ)
    rw [hu_eq, scalarH_proximal_at_stepB2 V₁ V₂ V₃ F hr uBar hρ hV₁ hV₂ hV₃,
      scalarH_proximal_at_stepB2 V₁ V₂ V₃ F hr uBar hρ' hV₁' hV₂' hV₃',
      EReal.coe_le_coe_iff] at hle
    exact le_of_mul_le_mul_left hle (by norm_num)
  · rintro ⟨hρ, hmin_ρ, hu_eq⟩ z
    obtain ⟨hV₁, hV₂, hV₃⟩ := hV u.ρ hρ
    rw [hu_eq, scalarH_proximal_at_stepB2 V₁ V₂ V₃ F hr uBar hρ hV₁ hV₂ hV₃]
    by_cases hz : 0 ≤ z.ρ
    · obtain ⟨hVz₁, hVz₂, hVz₃⟩ := hV z.ρ hz
      refine (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left
        (isMinOn_iff.mp hmin_ρ z.ρ hz) (by norm_num))).trans ?_
      rw [← scalarH_proximal_at_stepB2 V₁ V₂ V₃ F hr uBar hz hVz₁ hVz₂ hVz₃,
        scalarH_proximal_decomp V₁ V₂ V₃ F hr uBar (scalarStepB2Pt V₁ V₂ V₃ r uBar z.ρ)
          (by rw [scalarStepB2Pt_ρ]; exact hz), scalarH_proximal_decomp V₁ V₂ V₃ F hr uBar z hz]
      simp only [scalarStepB2Pt_ρ, scalarStepB2Pt_m, scalarStepB2Pt_s, scalarStepB2Pt_n]
      have h2_le := Convex.half_vectorPerspective_add_proximal_le hr hVz₂ uBar.s z.s
      simp only [smul_eq_mul] at h2_le
      exact add_le_add (add_le_add
        (add_le_add (Convex.half_vectorPerspective_add_proximal_le hr hVz₁ uBar.m z.m) h2_le)
        (Convex.half_vectorPerspective_add_proximal_le hr hVz₃ uBar.n z.n)) le_rfl
    · rw [scalarH_of_neg _ _ _ _ (not_le.mp hz), EReal.top_add_coe]; exact le_top

/-- Equivalence between `u = modifiedAlg2StepB (scalarH V₁ V₂ V₃ F) r uBar` and Step B1–B2. -/
theorem eq_modifiedAlg2StepB_scalarH_iff {V₁ V₂ V₃ F : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hV : ∀ ρ ≥ 0, 0 ≤ V₁ ρ ∧ 0 ≤ V₂ ρ ∧ 0 ≤ V₃ ρ)
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
    (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ)))
    (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ))) (hF_c : ContinuousOn F (Ici (0 : ℝ)))
    {d : ℕ} (uBar u : ScalarPointSpace d) :
    u = modifiedAlg2StepB (scalarH V₁ V₂ V₃ F) r uBar ↔
      0 ≤ u.ρ ∧ IsMinOn (scalarStepB1Profile V₁ V₂ V₃ F r uBar) (Ici 0) u.ρ ∧
        u = scalarStepB2Pt V₁ V₂ V₃ r uBar u.ρ := by
  obtain ⟨hV₁_0, hV₂_0, hV₃_0⟩ := hV 0 le_rfl
  rw [eq_modifiedAlg2StepB_iff_isMin (isProper_scalarH F d hV₁_0 hV₂_0 hV₃_0)
    (convex_epigraph_scalarH hV₁ hV₂ hV₃ hF)
    (lowerSemicontinuous_scalarH hV₁_c hV₂_c hV₃_c hF_c) hr uBar u,
    isMin_scalarH_proximal_iff F hr hV uBar u]

/-- Exact reduction of pointwise terminal Moreau–proximal minimization for `scalarTermG` to the
one-dimensional Step B1 terminal density problem `scalarTermStepB1Profile`. -/
theorem isMin_scalarTermG_proximal_iff (G : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (ρTBar ρT : ℝ) :
    (∀ z : ℝ, scalarTermG G ρT + ((‖ρT - r • ρTBar‖ ^ 2 / (2 * r) : ℝ) : EReal) ≤
        scalarTermG G z + ((‖z - r • ρTBar‖ ^ 2 / (2 * r) : ℝ) : EReal)) ↔
      0 ≤ ρT ∧ IsMinOn (scalarTermStepB1Profile G r ρTBar) (Ici 0) ρT := by
  have hval {z : ℝ} (hz : 0 ≤ z) :
      scalarTermG G z + ((‖z - r • ρTBar‖ ^ 2 / (2 * r) : ℝ) : EReal) =
        ((2⁻¹ * scalarTermStepB1Profile G r ρTBar z : ℝ) : EReal) := by
    rw [scalarTermG_of_nonneg G hz, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      scalarTermStepB1Profile_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]; field_simp [hr.ne']
  constructor
  · intro hmin
    have hnt : scalarTermG G ρT + ((‖ρT - r • ρTBar‖ ^ 2 / (2 * r) : ℝ) : EReal) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hval le_rfl]; exact EReal.coe_ne_top _) (hmin 0)
    have hρ : 0 ≤ ρT := by_contra fun hn ↦ hnt (by
      rw [scalarTermG_of_neg G (not_le.mp hn), EReal.top_add_coe])
    refine ⟨hρ, fun z hz ↦ ?_⟩
    have hle := hmin z; rw [hval hρ, hval hz, EReal.coe_le_coe_iff] at hle
    exact le_of_mul_le_mul_left hle (by norm_num)
  · rintro ⟨hρ, hmin⟩ z; rw [hval hρ]
    by_cases hz : 0 ≤ z
    · rw [hval hz, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin z hz) (by norm_num)
    · rw [scalarTermG_of_neg G (not_le.mp hz), EReal.top_add_coe]; exact le_top

/-- Equivalence between `ρT = modifiedAlg2StepB (scalarTermG G) r ρTBar` and terminal Step B1. -/
theorem eq_modifiedAlg2StepB_scalarTermG_iff {G : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hG_c : ContinuousOn G (Ici (0 : ℝ))) (ρTBar ρT : ℝ) :
    ρT = modifiedAlg2StepB (scalarTermG G) r ρTBar ↔
      0 ≤ ρT ∧ IsMinOn (scalarTermStepB1Profile G r ρTBar) (Ici 0) ρT := by
  rw [eq_modifiedAlg2StepB_iff_isMin (isProper_scalarTermG G) (convex_epigraph_scalarTermG hG)
    (lowerSemicontinuous_scalarTermG hG_c) hr ρTBar ρT,
    isMin_scalarTermG_proximal_iff G hr ρTBar ρT]

/-- Global-to-nodal decoupling of `modifiedAlg2StepB` on `scalarDiscretePhi`. -/
theorem modifiedAlg2StepB_scalarDiscretePhi {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    {d N_T N_s q : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ F G : ℝ → ℝ}
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
    (hV₁_0 : 0 ≤ V₁ 0) (hV₂_0 : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0) (hG : ConvexOn ℝ (Ici (0 : ℝ)) G)
    (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ)))
    (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ))) (hF_c : ContinuousOn F (Ici (0 : ℝ)))
    (hG_c : ContinuousOn G (Ici (0 : ℝ))) (zBar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) :
    modifiedAlg2StepB (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G) r zBar = WithLp.toLp 2
      (⟨fun idx ↦ modifiedAlg2StepB (scalarH V₁ V₂ V₃ F) r ((WithLp.fst zBar).toFun idx)⟩,
       ⟨fun ix ↦ modifiedAlg2StepB (scalarTermG G) r ((WithLp.snd zBar).toFun ix)⟩) := by
  have hH_p := isProper_scalarH F d hV₁_0 hV₂_0 hV₃_0
  have hH_c := convex_epigraph_scalarH (d := d) hV₁ hV₂ hV₃ hF
  have hH_l := lowerSemicontinuous_scalarH (d := d) hV₁_c hV₂_c hV₃_c hF_c
  have hG_p := isProper_scalarTermG G; have hG_c' := convex_epigraph_scalarTermG hG
  have hG_l := lowerSemicontinuous_scalarTermG hG_c
  have hτ : 0 < Real.toNNReal r := Real.toNNReal_pos.mpr hr
  have hcoe : ((Real.toNNReal r : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.le
  rw [modifiedAlg2StepB_def]
  have hL : proximalMap (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G) (Real.toNNReal r)
      (r • zBar) = proximalMap (fun z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs ↦
        weightedSumEReal _ _ (fun _ ↦ scalarH V₁ V₂ V₃ F) z.ofLp.1 +
        weightedSumEReal _ _ (fun _ ↦ scalarTermG G) z.ofLp.2) (Real.toNNReal r)
        (((Real.toNNReal r : ℝ≥0) : ℝ) • zBar) := by rw [hcoe]; rfl
  rw [hL, proximalMap_withLp_prod_add (isProper_weightedSumEReal fun _ ↦ hH_p)
    (isProper_weightedSumEReal fun _ ↦ hG_p)
    (convex_epigraph_weightedSumEReal (fun _ ↦ hH_p) fun _ ↦ hH_c)
    (convex_epigraph_weightedSumEReal (fun _ ↦ hG_p) fun _ ↦ hG_c')
    (lowerSemicontinuous_weightedSumEReal (fun _ ↦ hH_p) fun _ ↦ hH_l)
    (lowerSemicontinuous_weightedSumEReal (fun _ ↦ hG_p) fun _ ↦ hG_l) hτ zBar,
    proximalMap_weightedSumEReal (fun _ ↦ hH_p) (fun _ ↦ hH_c) (fun _ ↦ hH_l) hτ,
    proximalMap_weightedSumEReal (fun _ ↦ hG_p) (fun _ ↦ hG_c') (fun _ ↦ hG_l) hτ]
  simp only [hcoe, modifiedAlg2StepB_def]; rfl

/-- Pointwise nodal identity of `modifiedAlg2StepC` on `ScalarDiscreteDual` together with the
closed-form dual flux, source, and density-gradient formulas `(r / (r + V_i ρ)) • bar`. -/
theorem scalarModifiedAlg2StepC_stepB2_eq {V₁ V₂ V₃ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    {d : ℕ} (uBar : ScalarPointSpace d) {ρ : ℝ} (hV₁ : 0 ≤ V₁ ρ) (hV₂ : 0 ≤ V₂ ρ)
    (hV₃ : 0 ≤ V₃ ρ) :
    modifiedAlg2StepC r uBar (scalarStepB2Pt V₁ V₂ V₃ r uBar ρ) =
      mkScalarPt (uBar.ρ - ρ / r) ((r / (r + V₁ ρ)) • uBar.m)
        ((r / (r + V₂ ρ)) * uBar.s) ((r / (r + V₃ ρ)) • uBar.n) := by
  rw [modifiedAlg2StepC_def]; apply ScalarPointSpace.ext
  · simp [div_eq_inv_mul]
  · simpa using Convex.sub_inv_smul_opt_eq hr hV₁ uBar.m
  · simpa [smul_eq_mul] using Convex.sub_inv_smul_opt_eq hr hV₂ uBar.s
  · simpa using Convex.sub_inv_smul_opt_eq hr hV₃ uBar.n

/-- Space-time nodal dual update `u_h^* = ū_h - u_h / r` in modified ALG2 Step C. -/
theorem scalarModifiedAlg2StepC_fst_toFun (r T : ℝ) {d N_T N_s q : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (zBar z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (idx : STNodeIdx d N_T N_s q) :
    (WithLp.fst (modifiedAlg2StepC r zBar z)).toFun idx =
      (WithLp.fst zBar).toFun idx - r⁻¹ • (WithLp.fst z).toFun idx := by
  rw [modifiedAlg2StepC_def]; rfl

/-- Spatial terminal dual update `ρ_{T,h}^* = ρ̄_{T,h} - ρ_{T,h} / r` in modified ALG2 Step C. -/
theorem scalarModifiedAlg2StepC_snd_toFun (r T : ℝ) {d N_T N_s q : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (zBar z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (ix : SNodeIdx d N_s q) :
    (WithLp.snd (modifiedAlg2StepC r zBar z)).toFun ix =
      (WithLp.snd zBar).toFun ix - (WithLp.snd z).toFun ix / r := by
  rw [modifiedAlg2StepC_def, div_eq_inv_mul]; rfl

/-! ### 4. Strong Convexity, Unique Step B1 Solvability, Full Sweep & Non-Vacuity -/

private lemma convexOn_scalarStepB1Core {V₁ V₂ V₃ F : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hV₁_nn : ∀ ρ ∈ Ici (0 : ℝ), 0 ≤ V₁ ρ)
    (hV₂_nn : ∀ ρ ∈ Ici (0 : ℝ), 0 ≤ V₂ ρ) (hV₃_nn : ∀ ρ ∈ Ici (0 : ℝ), 0 ≤ V₃ ρ)
    (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F) {d : ℕ} (uBar : ScalarPointSpace d) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun ρ ↦
      r ^ 2 * ‖uBar.m‖ ^ 2 / (r + V₁ ρ) + r ^ 2 * |uBar.s| ^ 2 / (r + V₂ ρ) +
        r ^ 2 * ‖uBar.n‖ ^ 2 / (r + V₃ ρ) - 2 * F ρ) := by
  have hc1 := Convex.convexOn_shiftedMobilityEnergy hr hV₁ hV₁_nn uBar.m
  have hc2 : ConvexOn ℝ (Ici (0 : ℝ)) (fun ρ ↦ r ^ 2 * |uBar.s| ^ 2 / (r + V₂ ρ)) := by
    simpa [Real.norm_eq_abs] using Convex.convexOn_shiftedMobilityEnergy hr hV₂ hV₂_nn uBar.s
  have hc3 := Convex.convexOn_shiftedMobilityEnergy hr hV₃ hV₃_nn uBar.n
  exact (((hc1.add hc2).add hc3).add (hF.smul zero_le_two).neg).congr fun ρ _ ↦ by dsimp; ring

/-- `(2 / r)`-strong convexity of `scalarStepB1Profile` on `[0, ∞)` when `0 < r`, `V₁, V₂, V₃` are
nonnegative and concave on `[0, ∞)`, and `F` is concave on `[0, ∞)`. -/
theorem strongConvexOn_scalarStepB1Profile {V₁ V₂ V₃ F : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hV₁_nn : ∀ ρ ∈ Ici (0 : ℝ), 0 ≤ V₁ ρ)
    (hV₂_nn : ∀ ρ ∈ Ici (0 : ℝ), 0 ≤ V₂ ρ) (hV₃_nn : ∀ ρ ∈ Ici (0 : ℝ), 0 ≤ V₃ ρ)
    (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F) {d : ℕ} (uBar : ScalarPointSpace d) :
    StrongConvexOn (Ici (0 : ℝ)) (2 / r) (scalarStepB1Profile V₁ V₂ V₃ F r uBar) := by
  have hsc := Convex.strongConvexOn_add_norm_sub_sq_div
    (convexOn_scalarStepB1Core hr hV₁ hV₂ hV₃ hV₁_nn hV₂_nn hV₃_nn hF uBar) r (r * uBar.ρ)
  rw [strongConvexOn_iff_convex] at hsc ⊢
  exact hsc.congr fun ρ _ ↦ by
    dsimp only [scalarStepB1Profile]; simp_rw [Real.norm_eq_abs, sq_abs]; ring

/-- Existence and uniqueness of the nonnegative Step B1 density minimizer on `[0, ∞)`. -/
theorem existsUnique_isMinOn_scalarStepB1Profile {V₁ V₂ V₃ F : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hV₁_nn : ∀ ρ ∈ Ici (0 : ℝ), 0 ≤ V₁ ρ)
    (hV₂_nn : ∀ ρ ∈ Ici (0 : ℝ), 0 ≤ V₂ ρ) (hV₃_nn : ∀ ρ ∈ Ici (0 : ℝ), 0 ≤ V₃ ρ)
    (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F) (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ)))
    (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ))) (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ)))
    (hF_c : ContinuousOn F (Ici (0 : ℝ))) {d : ℕ} (uBar : ScalarPointSpace d) :
    ∃! ρ : ℝ, ρ ∈ Ici (0 : ℝ) ∧
      IsMinOn (scalarStepB1Profile V₁ V₂ V₃ F r uBar) (Ici (0 : ℝ)) ρ := by
  have hcore_cont : ContinuousOn (fun ρ ↦
      r ^ 2 * ‖uBar.m‖ ^ 2 / (r + V₁ ρ) + r ^ 2 * |uBar.s| ^ 2 / (r + V₂ ρ) +
        r ^ 2 * ‖uBar.n‖ ^ 2 / (r + V₃ ρ) - 2 * F ρ) (Ici (0 : ℝ)) :=
    (((continuousOn_const.div (continuousOn_const.add hV₁_c)
        fun ρ hρ ↦ (add_pos_of_pos_of_nonneg hr (hV₁_nn ρ hρ)).ne').add
      (continuousOn_const.div (continuousOn_const.add hV₂_c)
        fun ρ hρ ↦ (add_pos_of_pos_of_nonneg hr (hV₂_nn ρ hρ)).ne')).add
      (continuousOn_const.div (continuousOn_const.add hV₃_c)
        fun ρ hρ ↦ (add_pos_of_pos_of_nonneg hr (hV₃_nn ρ hρ)).ne')).sub
      (continuousOn_const.mul hF_c)
  have heq : (fun ρ ↦ (r ^ 2 * ‖uBar.m‖ ^ 2 / (r + V₁ ρ) + r ^ 2 * |uBar.s| ^ 2 / (r + V₂ ρ) +
        r ^ 2 * ‖uBar.n‖ ^ 2 / (r + V₃ ρ) - 2 * F ρ) + (ρ - r * uBar.ρ) ^ 2 / r) =
      scalarStepB1Profile V₁ V₂ V₃ F r uBar := by ext ρ; rw [scalarStepB1Profile_apply]; ring
  rw [← heq]
  exact Convex.existsUnique_isMinOn_Ici_add_sq_div
    (convexOn_scalarStepB1Core hr hV₁ hV₂ hV₃ hV₁_nn hV₂_nn hV₃_nn hF uBar)
    hcore_cont hr (r * uBar.ρ)

/-- `(2 / r)`-strong convexity of `scalarTermStepB1Profile` on `[0, ∞)` for convex `G`. -/
theorem strongConvexOn_scalarTermStepB1Profile {G : ℝ → ℝ}
    (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (r ρTBar : ℝ) :
    StrongConvexOn (Ici (0 : ℝ)) (2 / r) (scalarTermStepB1Profile G r ρTBar) := by
  have hsc := Convex.strongConvexOn_add_norm_sub_sq_div (hG.smul zero_le_two) r (r * ρTBar)
  rw [strongConvexOn_iff_convex] at hsc ⊢
  exact hsc.congr fun ρ _ ↦ by
    dsimp only [scalarTermStepB1Profile, smul_eq_mul]; rw [Real.norm_eq_abs, sq_abs]

/-- Existence and uniqueness of the nonnegative terminal Step B1 density minimizer on `[0, ∞)`. -/
theorem existsUnique_isMinOn_scalarTermStepB1Profile {G : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hG_c : ContinuousOn G (Ici (0 : ℝ))) (ρTBar : ℝ) :
    ∃! ρ : ℝ, ρ ∈ Ici (0 : ℝ) ∧
      IsMinOn (scalarTermStepB1Profile G r ρTBar) (Ici (0 : ℝ)) ρ :=
  Convex.existsUnique_isMinOn_Ici_add_sq_div (hG.smul zero_le_two)
    (continuousOn_const.mul hG_c) hr (r * ρTBar)

/-- Unique Step B1 space-time density minimizer (`0` outside unique-solvability locus). -/
def scalarStepB1Min (V₁ V₂ V₃ F : ℝ → ℝ) (r : ℝ) {d : ℕ} (uBar : ScalarPointSpace d) : ℝ :=
  @dite ℝ (∃! ρ : ℝ, ρ ∈ Ici (0 : ℝ) ∧
      IsMinOn (scalarStepB1Profile V₁ V₂ V₃ F r uBar) (Ici (0 : ℝ)) ρ)
    (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `scalarStepB1Min`. -/
theorem scalarStepB1Min_def (V₁ V₂ V₃ F : ℝ → ℝ) (r : ℝ) {d : ℕ} (uBar : ScalarPointSpace d) :
    scalarStepB1Min V₁ V₂ V₃ F r uBar =
      @dite ℝ (∃! ρ : ℝ, ρ ∈ Ici (0 : ℝ) ∧
          IsMinOn (scalarStepB1Profile V₁ V₂ V₃ F r uBar) (Ici (0 : ℝ)) ρ)
        (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by rfl

/-- Nonnegativity of `scalarStepB1Min`. -/
theorem scalarStepB1Min_nonneg (V₁ V₂ V₃ F : ℝ → ℝ) (r : ℝ) {d : ℕ} (uBar : ScalarPointSpace d) :
    0 ≤ scalarStepB1Min V₁ V₂ V₃ F r uBar := by
  rw [scalarStepB1Min_def]; split_ifs with h; exacts [h.exists.choose_spec.1, le_rfl]

private lemma scalarStepB1Min_spec {V₁ V₂ V₃ F : ℝ → ℝ} {r : ℝ} {d : ℕ}
    {uBar : ScalarPointSpace d} (hex : ∃! ρ : ℝ, ρ ∈ Ici (0 : ℝ) ∧
      IsMinOn (scalarStepB1Profile V₁ V₂ V₃ F r uBar) (Ici (0 : ℝ)) ρ) :
    scalarStepB1Min V₁ V₂ V₃ F r uBar ∈ Ici (0 : ℝ) ∧
      IsMinOn (scalarStepB1Profile V₁ V₂ V₃ F r uBar) (Ici (0 : ℝ))
        (scalarStepB1Min V₁ V₂ V₃ F r uBar) := by
  rw [scalarStepB1Min_def]; simp only [hex, ↓reduceDIte]; exact hex.exists.choose_spec

/-- Unique Step B1 terminal density minimizer (`0` outside unique-solvability locus). -/
def scalarTermStepB1Min (G : ℝ → ℝ) (r ρTBar : ℝ) : ℝ :=
  @dite ℝ (∃! ρ : ℝ, ρ ∈ Ici (0 : ℝ) ∧
      IsMinOn (scalarTermStepB1Profile G r ρTBar) (Ici (0 : ℝ)) ρ)
    (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `scalarTermStepB1Min`. -/
theorem scalarTermStepB1Min_def (G : ℝ → ℝ) (r ρTBar : ℝ) :
    scalarTermStepB1Min G r ρTBar =
      @dite ℝ (∃! ρ : ℝ, ρ ∈ Ici (0 : ℝ) ∧
          IsMinOn (scalarTermStepB1Profile G r ρTBar) (Ici (0 : ℝ)) ρ)
        (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by rfl

/-- Nonnegativity of `scalarTermStepB1Min`. -/
theorem scalarTermStepB1Min_nonneg (G : ℝ → ℝ) (r ρTBar : ℝ) :
    0 ≤ scalarTermStepB1Min G r ρTBar := by
  rw [scalarTermStepB1Min_def]; split_ifs with h; exacts [h.exists.choose_spec.1, le_rfl]

private lemma scalarTermStepB1Min_spec {G : ℝ → ℝ} {r ρTBar : ℝ}
    (hex : ∃! ρ : ℝ, ρ ∈ Ici (0 : ℝ) ∧
      IsMinOn (scalarTermStepB1Profile G r ρTBar) (Ici (0 : ℝ)) ρ) :
    scalarTermStepB1Min G r ρTBar ∈ Ici (0 : ℝ) ∧ IsMinOn
      (scalarTermStepB1Profile G r ρTBar) (Ici (0 : ℝ)) (scalarTermStepB1Min G r ρTBar) := by
  rw [scalarTermStepB1Min_def]; simp only [hex, ↓reduceDIte]; exact hex.exists.choose_spec

private def scalarAlg1ZBar (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    ScalarDiscreteDual T d N_T N_s q hT hNT hNs :=
  WithLp.toLp 2 (⟨scalarAlg1BarU β r T hT hNT hNs z Φ⟩, ⟨scalarAlg1BarRhoT r T hT hNT hNs z Φ⟩)

private def scalarAlg1ZNext (V₁ V₂ V₃ F G : ℝ → ℝ) (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    ScalarDiscreteDual T d N_T N_s q hT hNT hNs :=
  let uBar := scalarAlg1BarU β r T hT hNT hNs z Φ
  let ρTBar := scalarAlg1BarRhoT r T hT hNT hNs z Φ
  WithLp.toLp 2
    (⟨fun idx ↦ scalarStepB2Pt V₁ V₂ V₃ r (uBar idx) (scalarStepB1Min V₁ V₂ V₃ F r (uBar idx))⟩,
     ⟨fun ix ↦ scalarTermStepB1Min G r (ρTBar ix)⟩)

/-- Full sequential Gauss–Seidel + 1D Step B1 + closed-form Step B2 + Step C sweep. -/
def scalarAlg1Step (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) :
    ScalarAlg2State T d N_T N_s q k hT hNT hNs :=
  let ΦNext := alg2GaussSeidelStepA (scalarOpFstCLM T hT hNT hNs)
    (scalarOpSndCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) r s.1 s.2.2 s.2.1
  let zBar := scalarAlg1ZBar β r T hT hNT hNs s.1 ΦNext
  let zNext := scalarAlg1ZNext V₁ V₂ V₃ F G β r T hT hNT hNs s.1 ΦNext
  (zNext, ΦNext, modifiedAlg2StepC r zBar zNext)

/-- Definitional unfolding of `scalarAlg1Step`. -/
theorem scalarAlg1Step_def (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) :
    scalarAlg1Step β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 s =
      let ΦNext := alg2GaussSeidelStepA (scalarOpFstCLM T hT hNT hNs)
        (scalarOpSndCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs)
        r s.1 s.2.2 s.2.1
      let uBar := scalarAlg1BarU β r T hT hNT hNs s.1 ΦNext
      let ρTBar := scalarAlg1BarRhoT r T hT hNT hNs s.1 ΦNext
      let zBar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs := WithLp.toLp 2 (⟨uBar⟩, ⟨ρTBar⟩)
      let zNext : ScalarDiscreteDual T d N_T N_s q hT hNT hNs := WithLp.toLp 2
        (⟨fun idx ↦ scalarStepB2Pt V₁ V₂ V₃ r (uBar idx)
            (scalarStepB1Min V₁ V₂ V₃ F r (uBar idx))⟩,
         ⟨fun ix ↦ scalarTermStepB1Min G r (ρTBar ix)⟩)
      (zNext, ΦNext, modifiedAlg2StepC r zBar zNext) := by rfl

/-- Nonnegativity preservation of the space-time density `ρ_h^ℓ` at every quadrature point. -/
theorem scalarAlg1Step_ρ_nonneg (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    0 ≤ ((WithLp.fst (scalarAlg1Step β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 s).1).toFun idx).ρ := by
  rw [scalarAlg1Step_def]; exact scalarStepB1Min_nonneg _ _ _ _ _ _

/-- Nonnegativity preservation of `ρ_{T,h}^ℓ` at every spatial quadrature point. -/
theorem scalarAlg1Step_ρT_nonneg (β r T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) (ix : SNodeIdx d N_s q) :
    0 ≤ (WithLp.snd (scalarAlg1Step β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 s).1).toFun ix := by
  rw [scalarAlg1Step_def]; exact scalarTermStepB1Min_nonneg _ _ _

section ScalarAlg1FixedPoint
variable (β : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T) {d N_T N_s k : ℕ}
  (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ F G : ℝ → ℝ}
  (hV : ∀ ρ ≥ 0, 0 ≤ V₁ ρ ∧ 0 ≤ V₂ ρ ∧ 0 ≤ V₃ ρ)
  (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
  (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
  (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ)))
  (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ))) (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ)))
  (hF_c : ContinuousOn F (Ici (0 : ℝ))) (hG_c : ContinuousOn G (Ici (0 : ℝ)))
include hr hV hV₁ hV₂ hV₃ hF hG hV₁_c hV₂_c hV₃_c hF_c hG_c

/-- Identification of the Step A3–B1–B2–C update in `scalarAlg1Step` with `modifiedAlg2StepB` and
`modifiedAlg2StepC` on `scalarDiscretePhi`. -/
theorem scalarAlg1Step_eq_gaussSeidel_modifiedAlg2 {q : ℕ}
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (s : ScalarAlg2State T d N_T N_s q k hT hNT hNs) :
    let ΦNext := alg2GaussSeidelStepA (scalarOpFstCLM T hT hNT hNs)
      (scalarOpSndCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs)
      r s.1 s.2.2 s.2.1
    let zBar := alg2Bar (scalarDiscreteOpCLM β T hT hNT hNs) r s.1 ΦNext
    let zNext := modifiedAlg2StepB (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G) r zBar
    scalarAlg1Step β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 s =
      (zNext, ΦNext, modifiedAlg2StepC r zBar zNext) := by
  dsimp only
  set ΦNext := alg2GaussSeidelStepA (scalarOpFstCLM T hT hNT hNs)
    (scalarOpSndCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) r s.1 s.2.2 s.2.1
  have hzBar : scalarAlg1ZBar β r T hT hNT hNs s.1 ΦNext =
      alg2Bar (scalarDiscreteOpCLM β T hT hNT hNs) r s.1 ΦNext :=
    WithLp.ofLp_injective (p := 2) (Prod.ext (scalarAlg1BarU_eq_alg2Bar_fst β r T hT hNT hNs s.1
      ΦNext) (scalarAlg1BarRhoT_eq_alg2Bar_snd β r T hT hNT hNs s.1 ΦNext))
  obtain ⟨hV₁_0, hV₂_0, hV₃_0⟩ := hV 0 le_rfl
  have hzNext : scalarAlg1ZNext V₁ V₂ V₃ F G β r T hT hNT hNs s.1 ΦNext =
      modifiedAlg2StepB (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G) r
        (alg2Bar (scalarDiscreteOpCLM β T hT hNT hNs) r s.1 ΦNext) := by
    rw [modifiedAlg2StepB_scalarDiscretePhi hT hr hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG
      hV₁_c hV₂_c hV₃_c hF_c hG_c, ← hzBar]
    refine WithLp.ofLp_injective (p := 2) (Prod.ext (WeightedPiL2.ext fun idx ↦ ?_)
      (WeightedPiL2.ext fun ix ↦ ?_))
    · set b := scalarAlg1BarU β r T hT hNT hNs s.1 ΦNext idx
      have hspec := scalarStepB1Min_spec (existsUnique_isMinOn_scalarStepB1Profile hr hV₁ hV₂ hV₃
        (fun ρ hρ ↦ (hV ρ hρ).1) (fun ρ hρ ↦ (hV ρ hρ).2.1) (fun ρ hρ ↦ (hV ρ hρ).2.2)
        hF hV₁_c hV₂_c hV₃_c hF_c b)
      exact (eq_modifiedAlg2StepB_scalarH_iff hr hV hV₁ hV₂ hV₃ hF hV₁_c hV₂_c hV₃_c hF_c b
        _).mpr ⟨hspec.1, hspec.2, rfl⟩
    · set b := scalarAlg1BarRhoT r T hT hNT hNs s.1 ΦNext ix
      have hspec := scalarTermStepB1Min_spec
        (existsUnique_isMinOn_scalarTermStepB1Profile hr hG hG_c b)
      exact (eq_modifiedAlg2StepB_scalarTermG_iff hr hG hG_c b _).mpr ⟨hspec.1, hspec.2⟩
  have hstep : scalarAlg1Step β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 s =
      (scalarAlg1ZNext V₁ V₂ V₃ F G β r T hT hNT hNs s.1 ΦNext, ΦNext,
       modifiedAlg2StepC r (scalarAlg1ZBar β r T hT hNT hNs s.1 ΦNext)
         (scalarAlg1ZNext V₁ V₂ V₃ F G β r T hT hNT hNs s.1 ΦNext)) := rfl
  rw [hstep, hzBar, hzNext]

/-- Fixed points of `scalarAlg1Step` at `q = k + 1` equal augmented saddle points. -/
theorem scalarAlg1Step_eq_self_iff_isScalarAugSaddle (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ScalarAlg2State T d N_T N_s (k + 1) k hT hNT hNs) :
    scalarAlg1Step β r T hT hNT hNs (q := k + 1) V₁ V₂ V₃ F G ρ0 s = s ↔
      IsAugSplitSaddle (scalarDiscretePhi T hT hNT hNs (q := k + 1) V₁ V₂ V₃ F G)
        (scalarDiscreteOpCLM β T hT hNT hNs (q := k + 1))
        (scalarInitCLM (q := k + 1) ρ0 T hT hNT hNs) r s.1 s.2.1 s.2.2 := by
  obtain ⟨hV₁_0, hV₂_0, hV₃_0⟩ := hV 0 le_rfl
  have hfix := modifiedAlg2_fixed_iff_isScalarAugSaddle β hr hT hNT hNs hV₁ hV₂ hV₃ hF
    hV₁_0 hV₂_0 hV₃_0 hG hV₁_c hV₂_c hV₃_c hF_c hG_c ρ0 s.1 s.2.1 s.2.2
  dsimp only at hfix
  rw [scalarAlg1Step_eq_gaussSeidel_modifiedAlg2 β hr hT hNT hNs hV hV₁ hV₂ hV₃ hF hG
    hV₁_c hV₂_c hV₃_c hF_c hG_c ρ0 s, ← hfix]
  have hGS := (alg2GaussSeidelStepA_eq_self_iff_isAlg2StepA
    (scalarInitCLM (q := k + 1) ρ0 T hT hNT hNs) hr (coercive_scalarOpFstCLM hT hNT hNs)
    (coercive_scalarOpSndCLM β hT hNT hNs) s.1 s.2.2 s.2.1).trans
    (by rw [← scalarDiscreteOpCLM_eq_coprod])
  rw [Prod.ext_iff, Prod.ext_iff]
  exact ⟨fun ⟨hz, hΦ, hzStar⟩ ↦ by
      dsimp only at hz hΦ hzStar; rw [hΦ] at hz hzStar; rw [hz] at hzStar
      exact ⟨hGS.mp hΦ, hz.symm, hzStar.symm⟩,
    fun ⟨hA, hz, hzStar⟩ ↦ by
      have hΦ := hGS.mpr hA; dsimp only; rw [hΦ, ← hz, ← hzStar]; exact ⟨rfl, rfl, rfl⟩⟩

/-- Fixed points of `scalarAlg1Step` at `q = k + 1` equal primal saddle points. -/
theorem scalarAlg1Step_eq_self_iff_isPrimalSaddle (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ScalarAlg2State T d N_T N_s (k + 1) k hT hNT hNs) :
    scalarAlg1Step β r T hT hNT hNs (q := k + 1) V₁ V₂ V₃ F G ρ0 s = s ↔
      IsPrimalSaddle (scalarDiscretePhi T hT hNT hNs (q := k + 1) V₁ V₂ V₃ F G)
        (scalarDiscreteOpCLM β T hT hNT hNs (q := k + 1))
        (scalarInitCLM (q := k + 1) ρ0 T hT hNT hNs) s.1 s.2.1 ∧
        s.2.2 = scalarDiscreteOpCLM β T hT hNT hNs (q := k + 1) s.2.1 := by
  obtain ⟨hV₁_0, hV₂_0, hV₃_0⟩ := hV 0 le_rfl
  rw [scalarAlg1Step_eq_self_iff_isScalarAugSaddle β hr hT hNT hNs hV hV₁ hV₂ hV₃ hF hG
    hV₁_c hV₂_c hV₃_c hF_c hG_c ρ0 s,
    ← isScalarPrimalSaddle_and_eq_iff_isScalarAugSaddle β hr.le hT hNT hNs hV₁ hV₂ hV₃ hF
      hV₁_0 hV₂_0 hV₃_0 hV₁_c hV₂_c hV₃_c hF_c hG hG_c ρ0 s.1 s.2.1 s.2.2]

end ScalarAlg1FixedPoint

private def constOneSpaceTimeFEM (T : ℝ) (d N_T N_s k : ℕ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) : SpaceTimeFEMFun d T N_T N_s k where
  toFun p := @ite ℝ (p ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (Classical.propDecidable _) 1 0
  continuousOn_closure := continuousOn_const.congr fun p hp ↦ by
    classical exact ite_eq_left_iff.mpr fun h ↦ absurd hp h
  cell_mem_coordPoly := fun j α ↦ ⟨monomialFun 0,
    monomialFun_mem_coordPolySubmodule fun _ ↦ Nat.zero_le k, fun p hp ↦ by
      classical
      have hp_cl : p ∈ closure (spaceTimeBox T d : Set _) :=
        subset_closure (spaceTimeCellBox_le_spaceTimeBox hT hNT hNs j α hp)
      dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_cl h, monomialFun_def]; simp⟩
  eq_zero_of_notMem := fun p hp ↦ by classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Concrete non-vacuity verification in arbitrary dimension `d` (`T = 1`, `N_T = 1`,
`N_s = 1`, `k = 1`, `q = 2`, `β = 1`, `r = 1`) with strictly positive concave mobility
`V₁(ρ) = 1 + harmonicHalfMean ρ 1`, logistic reaction potential `F(ρ) = ρ - ρ²`, quadratic
terminal cost `G(ρ) = (ρ - 1)²`, and unit initial density `ρ⁰ ≡ 1`. -/
theorem scalarAlg1_nonvacuity_witness (d : ℕ) :
    let V₁ : ℝ → ℝ := fun ρ ↦ 1 + Convex.harmonicHalfMean ρ 1
    let V : ℝ → ℝ := fun _ ↦ 1
    let F : ℝ → ℝ := fun ρ ↦ ρ - ρ ^ 2
    let G : ℝ → ℝ := fun ρ ↦ (ρ - 1) ^ 2
    let ρ0 : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    (∀ z zStar : ScalarDiscreteDual 1 d 1 1 2 zero_lt_one le_rfl le_rfl,
      ∀ σPrev : SpaceTimeNormalZeroFEMFun d 1 1 1 1,
      ∃! φNext : SpaceTimeFEMFun d 1 1 1 1,
        IsScalarAlg1StepA1 1 1 1 zero_lt_one le_rfl le_rfl (q := 2) ρ0 z zStar σPrev φNext) ∧
    (∀ z zStar : ScalarDiscreteDual 1 d 1 1 2 zero_lt_one le_rfl le_rfl,
      ∀ φNext : SpaceTimeFEMFun d 1 1 1 1,
      ∃! σNext : SpaceTimeNormalZeroFEMFun d 1 1 1 1,
        IsScalarAlg1StepA2 1 1 1 zero_lt_one le_rfl le_rfl (q := 2) z zStar φNext σNext) ∧
    (∀ uBar : ScalarPointSpace d, ∃! ρ : ℝ,
      ρ ∈ Ici (0 : ℝ) ∧ IsMinOn (scalarStepB1Profile V₁ V V F 1 uBar) (Ici (0 : ℝ)) ρ) ∧
    (∀ ρTBar : ℝ, ∃! ρ : ℝ,
      ρ ∈ Ici (0 : ℝ) ∧ IsMinOn (scalarTermStepB1Profile G 1 ρTBar) (Ici (0 : ℝ)) ρ) ∧
    0 < scalarStepB1Min V₁ V V F 1 (0 : ScalarPointSpace d) ∧
    scalarAlg1Step 1 1 1 zero_lt_one le_rfl le_rfl (q := 2) (k := 1) V₁ V V F G ρ0 0 ≠ 0 ∧
    (∀ s : ScalarAlg2State 1 d 1 1 2 1 zero_lt_one le_rfl le_rfl,
      scalarAlg1Step 1 1 1 zero_lt_one le_rfl le_rfl (q := 2) V₁ V V F G ρ0 s = s ↔
        IsAugSplitSaddle (scalarDiscretePhi 1 zero_lt_one le_rfl le_rfl (q := 2) V₁ V V F G)
          (scalarDiscreteOpCLM 1 1 zero_lt_one le_rfl le_rfl (q := 2))
          (scalarInitCLM (q := 2) ρ0 1 zero_lt_one le_rfl le_rfl) 1 s.1 s.2.1 s.2.2) := by
  intro V₁ V F G ρ0
  have hV : ∀ ρ ≥ 0, 0 ≤ V₁ ρ ∧ 0 ≤ V ρ ∧ 0 ≤ V ρ := fun ρ _ ↦
    ⟨add_nonneg zero_le_one (Convex.harmonicHalfMean_nonneg ρ 1), zero_le_one, zero_le_one⟩
  have hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁ := (concaveOn_const 1 (convex_Ici 0)).add
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
      simpa [V₁, hab, smul_eq_mul] using Convex.concaveOn_harmonicHalfMean.2
        (x := (x, 1)) ⟨hx, zero_le_one⟩ (y := (y, 1)) ⟨hy, zero_le_one⟩ ha hb hab⟩
  have hVc : ConcaveOn ℝ (Ici (0 : ℝ)) V := concaveOn_const 1 (convex_Ici 0)
  have hF : ConcaveOn ℝ (Ici (0 : ℝ)) F := (concaveOn_id (convex_Ici 0)).add (convexOn_pow 2).neg
  have hG : ConvexOn ℝ (Ici (0 : ℝ)) G := ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
    have hid : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
        a * b * (x - y) ^ 2 := by rw [show b = 1 - a from eq_sub_of_add_eq' hab]; ring
    dsimp [G]; linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
  have hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ)) :=
    (continuousOn_const.add ((continuousOn_id.mul continuousOn_const).div
      (continuousOn_id.add continuousOn_const) fun ρ (hρ : 0 ≤ ρ) ↦ by
        change ρ + 1 ≠ 0; linarith)).congr fun ρ (hρ : 0 ≤ ρ) ↦ by
      dsimp [V₁]; rw [Convex.harmonicHalfMean_of_nonneg_of_add_pos hρ zero_le_one (by linarith)]
  have hF_c : ContinuousOn F (Ici (0 : ℝ)) := continuousOn_id.sub (continuous_pow 2).continuousOn
  have hG_c : ContinuousOn G (Ici (0 : ℝ)) :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn
  refine ⟨fun z zStar σPrev ↦
      existsUnique_isScalarAlg1StepA1 1 zero_lt_one zero_lt_one le_rfl le_rfl ρ0 z zStar σPrev,
    fun z zStar φNext ↦
      existsUnique_isScalarAlg1StepA2 1 zero_lt_one zero_lt_one le_rfl le_rfl z zStar φNext,
    fun uBar ↦ existsUnique_isMinOn_scalarStepB1Profile zero_lt_one hV₁ hVc hVc
      (fun ρ hρ ↦ (hV ρ hρ).1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) hF
      hV₁_c continuousOn_const continuousOn_const hF_c uBar,
    fun ρTBar ↦ existsUnique_isMinOn_scalarTermStepB1Profile zero_lt_one hG hG_c ρTBar,
    ?_, ?_, fun s ↦ scalarAlg1Step_eq_self_iff_isScalarAugSaddle 1 zero_lt_one zero_lt_one
      le_rfl le_rfl hV hV₁ hVc hVc hF hG hV₁_c continuousOn_const continuousOn_const hF_c hG_c
      ρ0 s⟩
  · have hspec := scalarStepB1Min_spec (existsUnique_isMinOn_scalarStepB1Profile zero_lt_one
      hV₁ hVc hVc (fun ρ hρ ↦ (hV ρ hρ).1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) hF
      hV₁_c continuousOn_const continuousOn_const hF_c (0 : ScalarPointSpace d))
    refine lt_of_le_of_ne hspec.1 (Ne.symm fun h0 ↦ ?_)
    have hle := isMinOn_iff.mp hspec.2 (1 / 3 : ℝ) (by norm_num)
    rw [h0, scalarStepB1Profile_apply, scalarStepB1Profile_apply] at hle
    simp only [ScalarPointSpace.ρ_zero, ScalarPointSpace.m_zero, ScalarPointSpace.s_zero,
      ScalarPointSpace.n_zero, norm_zero, abs_zero, F] at hle; norm_num at hle
  · intro hfix
    have hkkt := (isPrimalSaddle_iff_kkt.mp ((scalarAlg1Step_eq_self_iff_isPrimalSaddle 1
      zero_lt_one zero_lt_one le_rfl le_rfl hV hV₁ hVc hVc hF hG hV₁_c continuousOn_const
      continuousOn_const hF_c hG_c ρ0 0).mp hfix).1).2
      (⟨constOneSpaceTimeFEM 1 d 1 1 1 zero_lt_one le_rfl le_rfl⟩, 0)
    change ⟪(0 : ScalarDiscreteDual 1 d 1 1 2 zero_lt_one le_rfl le_rfl), _⟫_ℝ = _ at hkkt
    rw [inner_zero_left, scalarInitCLM_apply] at hkkt
    have hpos : 0 < spatialGLQuad (d := d) 1 2 (fun x ↦
        ρ0 x * constOneSpaceTimeFEM 1 d 1 1 1 zero_lt_one le_rfl le_rfl (spaceTimePair 0 x)) := by
      rw [spatialGLQuad_apply]
      have ix₀ : SNodeIdx d 1 2 := (fun _ ↦ ⟨0, zero_lt_one⟩, fun _ ↦ ⟨0, zero_lt_two⟩)
      refine Finset.sum_pos (fun ix _ ↦ ?_) ⟨ix₀, Finset.mem_univ ix₀⟩
      have hp_cl := spaceTimePair_mem_closure_spaceTimeBox zero_lt_one ⟨le_rfl, zero_le_one⟩
        (subset_closure (spatialGLNode_mem_openBox (N_c := 1) le_rfl 2 ix))
      rw [show constOneSpaceTimeFEM 1 d 1 1 1 zero_lt_one le_rfl le_rfl
          (spaceTimePair 0 (spatialGLNode 1 2 ix)) = 1 from by
        classical exact ite_eq_left_iff.mpr fun h ↦ absurd hp_cl h]
      simpa only [ρ0, mul_one] using spatialGLWeight_pos (d := d) (N_c := 1) le_rfl 2 ix
    linarith

end Papers.arxiv_2306_06287

end
end
