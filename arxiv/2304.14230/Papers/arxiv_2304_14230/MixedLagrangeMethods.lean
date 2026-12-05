module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14230.StandardLagrangeMultipliers

/-!
# Mixed Lagrange Multiplier Implementation (`Section 5.1.1`)

This module formalizes the mixed Lagrange multiplier implementation of the CutFEM Stokes schemes
(`Section 5.1.1`, `eqs. (260)-(315)`) of `arXiv:2304.14230v1` under standard Lean axioms:

1. **Mixed Lagrange formulations (`eqs. (260)-(262), (288)-(291)`)**: `IsMethodNCLagrange2`,
   `IsMethodC1Lagrange2`, and Case-1 repaired `IsMethodC1Lagrange2_repaired`.
2. **Boundary flux factorization and abstract multiplier lemma**:
   `cutBdryConstNormal_eq_mul_flux` and `exists_lagrange_multiplier_of_ker_normalFlux`.
3. **Forward soundness, divergence-freeness (`NumericalMethods.tex:315`), and full equivalence**:
   `isMethod*Lagrange2_to_isMethod*Solution`, `method*Lagrange2_discreteDiv_eq_zero`, and
   `isMethod*Lagrange2_exists_iff`.

Case-1 erratum (`NumericalMethods.tex:288`): both literal `+` and repaired `-` vorticity boundary
sign variants are formalized (`*_repaired`).
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Mixed Lagrange Multiplier Formulations (`Section 5.1.1`, `eqs. (260)-(291)`) -/

/-- Mixed Lagrange multiplier formulation of **Method NC** (`Section 5.1.1`, `eq. (260)-(262)`). -/
def IsMethodNCLagrange2 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaU lambdaT tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (p : BrokenPolySpace M (pressureDegree fam k)) (alpha : ℝ) : Prop :=
  (∀ v : VelocitySpace M k fam,
    calA M hB h mu lambdaU lambdaT tauA u v - calB M hB h tauB v p +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun _ ↦ alpha)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
      rhsF M hB h mu lambdaU f g v) ∧
  (∀ q : BrokenPolySpace M (pressureDegree fam k), calB0 M h tauB u q = 0) ∧
  (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0)

/-- Characterization lemma for `IsMethodNCLagrange2`. -/
lemma isMethodNCLagrange2_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : BrokenPolySpace M (pressureDegree fam k)} {alpha : ℝ} :
    IsMethodNCLagrange2 M hB h mu lambdaU lambdaT tauA tauB f g u p alpha ↔
      (∀ v : VelocitySpace M k fam,
        calA M hB h mu lambdaU lambdaT tauA u v - calB M hB h tauB v p +
          (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun _ ↦ alpha)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
          rhsF M hB h mu lambdaU f g v) ∧
      (∀ q : BrokenPolySpace M (pressureDegree fam k), calB0 M h tauB u q = 0) ∧
      (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0) := Iff.rfl

/-- Mixed Lagrange multiplier formulation of **Method C1** (`eq. (288)-(291)`, literal `+`). -/
def IsMethodC1Lagrange2 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUn tauM tauC tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : BrokenPolySpace M k) (alpha : ℝ) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun _ ↦ alpha)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
      methodC1MomRhs M hB h lambdaUn f g v) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) ∧
  (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0)

/-- Characterization lemma for `IsMethodC1Lagrange2`. -/
lemma isMethodC1Lagrange2_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : BrokenPolySpace M k} {alpha : ℝ} :
    IsMethodC1Lagrange2 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p +
          (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun _ ↦ alpha)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
          methodC1MomRhs M hB h lambdaUn f g v) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) ∧
      (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0) := Iff.rfl

/-- Case-1 repaired mixed Lagrange multiplier formulation of **Method C1** (`-` sign). -/
def IsMethodC1Lagrange2_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUn tauM tauC tauA tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : BrokenPolySpace M k)
    (alpha : ℝ) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun _ ↦ alpha)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
      methodC1MomRhs M hB h lambdaUn f g v) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) ∧
  (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0)

/-- Characterization lemma for `IsMethodC1Lagrange2_repaired`. -/
lemma isMethodC1Lagrange2_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} {alpha : ℝ} :
    IsMethodC1Lagrange2_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p +
          (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun _ ↦ alpha)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
          methodC1MomRhs M hB h lambdaUn f g v) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) ∧
      (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0) := Iff.rfl

/-! ### 2. Soundness, Divergence-Freeness, and Equivalence (`eqs. (260)-(315)`) -/

/-- Factorization of `(\alpha, \mathbf{v}_h\cdot\mathbf{n})_{\partial\Omega}` through the
boundary normal flux functional `bdryVelocityNormalFlux`. -/
theorem cutBdryConstNormal_eq_mul_flux (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (alpha : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun _ ↦ alpha)
      (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
      alpha * bdryVelocityNormalFlux hB v := by
  rw [bdryVelocityNormalFlux_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [bdryCellInner_symm]
  have heq : (fun _ : Vec2 ↦ alpha) = fun x ↦ alpha * (1 : ℝ) := by ext _; ring
  rw [heq, bdryCellInner_smul_right]

/-- Abstract Lagrange multiplier lemma on any `\mathbb{R}`-vector space `V`: if
`\ker \Phi \subseteq \ker L` and `\Phi \ne 0`, then `L =
  \alpha \Phi` for some `\alpha \in \mathbb{R}`. -/
theorem exists_lagrange_multiplier_of_ker_normalFlux {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Φ L : V →ₗ[ℝ] ℝ) (hker : LinearMap.ker Φ ≤ LinearMap.ker L)
    (hne : ∃ v₀ : V, Φ v₀ ≠ 0) :
    ∃ alpha : ℝ, ∀ v : V, L v = alpha * Φ v := by
  rcases hne with ⟨v₀, hv₀⟩
  refine ⟨L v₀ / Φ v₀, fun v ↦ ?_⟩
  have hmem : v - (Φ v / Φ v₀) • v₀ ∈ LinearMap.ker Φ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀, sub_self]
  have hL := LinearMap.mem_ker.mp (hker hmem)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hL
  calc L v = (Φ v / Φ v₀) * L v₀ := hL
    _ = (L v₀ / Φ v₀) * Φ v := by ring

/-- Forward soundness of mixed-Lagrange **Method NC**: restricting to
`\mathbf{V}_{k,h}^0` yields `IsMethodNCSolution`. -/
theorem isMethodNCLagrange2_to_isMethodNCSolution {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaU lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : BrokenPolySpace M (pressureDegree fam k)} {alpha : ℝ}
    (hsol : IsMethodNCLagrange2 M hB h mu lambdaU lambdaT tauA tauB f g u p alpha) :
    ∃ hp : p ∈ ZeroMeanPressureSpace M (pressureDegree fam k),
      IsMethodNCSolution M hB h mu lambdaU lambdaT tauA tauB f g u ⟨p, hp⟩ := by
  refine ⟨mem_zeroMeanPressureSpace_iff.mpr
    ((zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero p).mp hsol.2.2),
    isMethodNCSolution_iff.mpr ⟨fun v ↦ ?_, hsol.2.1⟩⟩
  have hmom := hsol.1 v.1
  rw [cutBdryConstNormal_eq_mul_flux M hB alpha v.1, mem_zeroFluxVelocitySpace_iff.mp v.2,
    mul_zero, add_zero] at hmom
  exact hmom

/-- Forward soundness of mixed-Lagrange **Method C1**. -/
theorem isMethodC1Lagrange2_to_isMethodC1Solution {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} {alpha : ℝ}
    (hsol : IsMethodC1Lagrange2 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    ∃ hp : p ∈ ZeroMeanPressureSpace M k,
      IsMethodC1Solution M hB h mu lambdaUn tauM tauC tauA tauB f g w u ⟨p, hp⟩ := by
  refine ⟨mem_zeroMeanPressureSpace_iff.mpr
    ((zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero p).mp hsol.2.2.2),
    isMethodC1Solution_iff.mpr ⟨hsol.1, fun v ↦ ?_, hsol.2.2.1⟩⟩
  have hmom := hsol.2.1 v.1
  rw [cutBdryConstNormal_eq_mul_flux M hB alpha v.1, mem_zeroFluxVelocitySpace_iff.mp v.2,
    mul_zero, add_zero, methodC1MomRhs_def] at hmom
  exact hmom

/-- Forward soundness of repaired mixed-Lagrange **Method C1**. -/
theorem isMethodC1Lagrange2_repaired_to_isMethodC1Solution_repaired {M : CutMesh2D}
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} {alpha : ℝ}
    (hsol : IsMethodC1Lagrange2_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    ∃ hp : p ∈ ZeroMeanPressureSpace M k,
      IsMethodC1Solution_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u ⟨p, hp⟩ := by
  refine ⟨mem_zeroMeanPressureSpace_iff.mpr
    ((zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero p).mp hsol.2.2.2),
    isMethodC1Solution_repaired_iff.mpr ⟨hsol.1, fun v ↦ ?_, hsol.2.2.1⟩⟩
  have hmom := hsol.2.1 v.1
  rw [cutBdryConstNormal_eq_mul_flux M hB alpha v.1, mem_zeroFluxVelocitySpace_iff.mp v.2,
    mul_zero, add_zero, methodC1MomRhs_def] at hmom
  exact hmom

/-- Divergence-free corollary (`NumericalMethods.tex:315`) for mixed-Lagrange **Method NC**. -/
theorem methodNCLagrange2_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : BrokenPolySpace M (pressureDegree fam k)} {alpha : ℝ}
    (hsol : IsMethodNCLagrange2 M hB h mu lambdaU lambdaT tauA tauB f g u p alpha) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree part hh htau hsol.2.1

/-- Divergence-free corollary (`NumericalMethods.tex:315`) for mixed-Lagrange **Method C1**. -/
theorem methodC1Lagrange2_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    {alpha : ℝ}
    (hsol : IsMethodC1Lagrange2 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 := by
  have hB0 : ∀ q : BrokenPolySpace M (pressureDegree .RT k), calB0 M h tauB u q = 0 := by
    rw [pressureDegree_rt]; exact hsol.2.2.1
  exact thm_divfree part hh htau hB0

/-- Divergence-free corollary (`NumericalMethods.tex:315`) for repaired mixed-Lagrange
**Method C1**. -/
theorem methodC1Lagrange2Repaired_discreteDiv_eq_zero {M : CutMesh2D}
    (part : MacroElementPartition2D M) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    {alpha : ℝ}
    (hsol : IsMethodC1Lagrange2_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 := by
  have hB0 : ∀ q : BrokenPolySpace M (pressureDegree .RT k), calB0 M h tauB u q = 0 := by
    rw [pressureDegree_rt]; exact hsol.2.2.1
  exact thm_divfree part hh htau hB0

/-- Full equivalence between **Method NC** and its mixed Lagrange multiplier implementation
(`Section 5.1.1`, `eq. (260)-(262)`). -/
theorem isMethodNCLagrange2_exists_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaU lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2}
    (hf_int : IntegrableOn f M.omega) (hg : Continuous g) {k : ℕ} {fam : HDivFamily}
    (hflux : ∃ v₀ : VelocitySpace M k fam, bdryVelocityNormalFlux hB v₀ ≠ 0)
    {u : VelocitySpace M k fam} {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCSolution M hB h mu lambdaU lambdaT tauA tauB f g u p ↔
      ∃ alpha : ℝ, IsMethodNCLagrange2 M hB h mu lambdaU lambdaT tauA tauB f g u p.1 alpha := by
  refine ⟨fun hsol ↦ ?_, fun ⟨_, hsol⟩ ↦ (isMethodNCLagrange2_to_isMethodNCSolution hsol).2⟩
  rw [isMethodNCSolution_iff] at hsol
  let L : VelocitySpace M k fam →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ rhsF M hB h mu lambdaU f g v -
        (calA M hB h mu lambdaU lambdaT tauA u v - calB M hB h tauB v p.1)
      map_add' := fun v₁ v₂ ↦ by
        rw [rhsF_add_test M hB h mu lambdaU hf_int hg v₁ v₂, calA_add_right, calB_add_left]; ring
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [rhsF_smul_test, calA_smul_right, calB_smul_left]; ring }
  have hL_apply : ∀ w : VelocitySpace M k fam, L w = rhsF M hB h mu lambdaU f g w -
      (calA M hB h mu lambdaU lambdaT tauA u w - calB M hB h tauB w p.1) := fun _ ↦ rfl
  have hker : LinearMap.ker (bdryVelocityNormalFlux hB (k := k) (fam := fam)) ≤ LinearMap.ker L :=
    fun v hv ↦ by
      rw [LinearMap.mem_ker, ← mem_zeroFluxVelocitySpace_iff] at hv
      rw [LinearMap.mem_ker, hL_apply, hsol.1 ⟨v, hv⟩, sub_self]
  obtain ⟨alpha, halpha⟩ := exists_lagrange_multiplier_of_ker_normalFlux _ L hker hflux
  refine ⟨alpha, fun v ↦ ?_, hsol.2, (zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero p.1).mpr
    (mem_zeroMeanPressureSpace_iff.mp p.2)⟩
  have hv := halpha v
  rw [hL_apply] at hv
  rw [cutBdryConstNormal_eq_mul_flux M hB alpha v]
  linarith

private lemma exists_alpha_methodC1_momentum {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h lambdaUn tauC tauA tauB : ℝ} {f g : Vec2 → Vec2}
    (hf_int : IntegrableOn f M.omega) (hg : Continuous g) {k : ℕ}
    (hflux : ∃ v₀ : VelocitySpace M k .RT, bdryVelocityNormalFlux hB v₀ ≠ 0)
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k)
    (hmom : ∀ v : ZeroFluxVelocitySpace hB k .RT,
      formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - calB M hB h tauB v.1 p.1 =
        methodC1MomRhs M hB h lambdaUn f g v.1) :
    ∃ alpha : ℝ, ∀ v : VelocitySpace M k .RT,
      formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p.1 +
        (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun _ ↦ alpha)
          (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
        methodC1MomRhs M hB h lambdaUn f g v := by
  let L : VelocitySpace M k .RT →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ methodC1MomRhs M hB h lambdaUn f g v -
        (formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p.1)
      map_add' := fun v₁ v₂ ↦ by
        rw [methodC1MomRhs_add_test M hB h lambdaUn hf_int hg v₁ v₂, formACheck_add_right,
          formC_add_right, calB_add_left]; ring
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [methodC1MomRhs_smul_test, formACheck_smul_right, formC_smul_right, calB_smul_left]
        ring }
  have hL_apply : ∀ v : VelocitySpace M k .RT, L v = methodC1MomRhs M hB h lambdaUn f g v -
      (formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p.1) :=
    fun _ ↦ rfl
  have hker : LinearMap.ker (bdryVelocityNormalFlux hB (k := k) (fam := .RT)) ≤ LinearMap.ker L :=
    fun v hv ↦ by
      rw [LinearMap.mem_ker, ← mem_zeroFluxVelocitySpace_iff] at hv
      rw [LinearMap.mem_ker, hL_apply, hmom ⟨v, hv⟩, sub_self]
  obtain ⟨alpha, halpha⟩ := exists_lagrange_multiplier_of_ker_normalFlux _ L hker hflux
  refine ⟨alpha, fun v ↦ ?_⟩
  have hv := halpha v
  rw [hL_apply] at hv
  rw [cutBdryConstNormal_eq_mul_flux M hB alpha v]
  linarith

/-- Full equivalence between **Method C1** and its mixed Lagrange multiplier implementation
(`Section 5.1.1`, `eq. (288)-(291)`). -/
theorem isMethodC1Lagrange2_exists_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2}
    (hf_int : IntegrableOn f M.omega) (hg : Continuous g) {k : ℕ}
    (hflux : ∃ v₀ : VelocitySpace M k .RT, bdryVelocityNormalFlux hB v₀ ≠ 0)
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Solution M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      ∃ alpha : ℝ,
        IsMethodC1Lagrange2 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p.1 alpha := by
  refine ⟨fun hsol ↦ ?_, fun ⟨_, hsol⟩ ↦ (isMethodC1Lagrange2_to_isMethodC1Solution hsol).2⟩
  rw [isMethodC1Solution_iff] at hsol
  obtain ⟨alpha, hmom⟩ := exists_alpha_methodC1_momentum hf_int hg hflux w u p fun v ↦ by
    rw [methodC1MomRhs_def]; exact hsol.2.1 v
  exact ⟨alpha, hsol.1, hmom, hsol.2.2,
    (zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero p.1).mpr
      (mem_zeroMeanPressureSpace_iff.mp p.2)⟩

/-- Full equivalence between repaired **Method C1** and its repaired mixed Lagrange multiplier
implementation (`eq. (288)-(291)`). -/
theorem isMethodC1Lagrange2_repaired_exists_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2}
    (hf_int : IntegrableOn f M.omega) (hg : Continuous g) {k : ℕ}
    (hflux : ∃ v₀ : VelocitySpace M k .RT, bdryVelocityNormalFlux hB v₀ ≠ 0)
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Solution_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      ∃ alpha : ℝ, IsMethodC1Lagrange2_repaired M hB h mu lambdaUn tauM tauC tauA tauB
        f g w u p.1 alpha := by
  refine ⟨fun hsol ↦ ?_,
    fun ⟨_, hsol⟩ ↦ (isMethodC1Lagrange2_repaired_to_isMethodC1Solution_repaired hsol).2⟩
  rw [isMethodC1Solution_repaired_iff] at hsol
  obtain ⟨alpha, hmom⟩ := exists_alpha_methodC1_momentum hf_int hg hflux w u p fun v ↦ by
    rw [methodC1MomRhs_def]; exact hsol.2.1 v
  exact ⟨alpha, hsol.1, hmom, hsol.2.2,
    (zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero p.1).mpr
      (mem_zeroMeanPressureSpace_iff.mp p.2)⟩

end Papers.arxiv_2304_14230
