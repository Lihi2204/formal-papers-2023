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

public import Papers.arxiv_2304_14230.Methods

/-!
# Macro-Patch CutFEM Formulations and Standard Baseline Schemes (`Section 6.2`, `Appendix A`)

This module formalizes the macroelement patch-stabilized Stokes CutFEM schemes from Section 6.2
(`eqs. (360)-(364)`), the fitted-boundary normal-trace subspaces (`Main.tex:276-282`), and the
standard CutFEM baseline schemes from Appendix A (`eqs. (266), (273), (281)`) of
`arXiv:2304.14230v1`:

1. **Macro-patch proposed schemes (`Section 6.2`)**: `IsMethodNCMacroSolution`,
   `IsMethodNCSplitPenaltyMacroSolution`, `isMethodNCSplitPenaltyMacroSolution_eq_iff`,
   `IsMethodC1MacroSolution`, `IsMethodC2MacroSolution`, and Case-1 repaired `*_repaired`
   variants.
2. **Macro-patch divergence-free corollaries**: `methodNCMacro_discreteDiv_eq_zero`,
   `methodNCSplitPenaltyMacro_discreteDiv_eq_zero`, `methodC1Macro_discreteDiv_eq_zero`,
   `methodC1MacroRepaired_discreteDiv_eq_zero`, `methodC2Macro_bdryFlux_eq`,
   `methodC2MacroRepaired_bdryFlux_eq`, `methodC2Macro_discreteDiv_eq_zero`, and
   `methodC2MacroRepaired_discreteDiv_eq_zero`.
3. **Fitted-boundary normal-trace spaces (`Main.tex:276-282`)**:
   `HasNormalTraceOnFittedPart`, `ZeroFittedNormalVelocitySpace`,
   `mem_zeroFittedNormalVelocitySpace_iff`, `hasNormalTraceOnFittedPart_fullBdry`, and
   `mem_zeroFittedNormalVelocitySpace_fullBdry`.
4. **Standard baseline schemes (`Appendix A`, `Main.tex:263-283`)**: `IsStandardMethodNCSolution`,
   `IsStandardMethodC1Solution`, `IsStandardMethodC2Solution`, repaired `*_repaired` variants,
   and `isStandardMethodC2Solution_eq_fullBdry_iff`.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Macro-Patch Proposed Schemes (`Section 6.2`, `eqs. (360)-(364)`) -/

/-- Macro-patch stabilized **Method NC** (`Section 6.2`, `eqs. (360)-(361)`). -/
def IsMethodNCMacroSolution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (part : MacroElementPartition2D M)
    (h mu lambdaU lambdaT tauA tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam)
    (p : ZeroMeanPressureSpace M (pressureDegree fam k)) : Prop :=
  (∀ v : ZeroFluxVelocitySpace hB k fam,
    macroPatchCalA M hB part h mu lambdaU lambdaT tauA u v.1 -
      macroPatchCalB M hB part tauB v.1 p.1 = rhsF M hB h mu lambdaU f g v.1) ∧
  (∀ q : BrokenPolySpace M (pressureDegree fam k), macroPatchCalB0 M part tauB u q = 0)
lemma isMethodNCMacroSolution_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu lambdaU lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2}
    {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCMacroSolution M hB part h mu lambdaU lambdaT tauA tauB f g u p ↔
      (∀ v : ZeroFluxVelocitySpace hB k fam,
        macroPatchCalA M hB part h mu lambdaU lambdaT tauA u v.1 -
          macroPatchCalB M hB part tauB v.1 p.1 = rhsF M hB h mu lambdaU f g v.1) ∧
      (∀ q : BrokenPolySpace M (pressureDegree fam k),
        macroPatchCalB0 M part tauB u q = 0) := Iff.rfl

/-- Macro-patch stabilized **Method NC with split boundary penalty** (`Section 6.2`,
`NumericalExample.tex:408`). -/
def IsMethodNCSplitPenaltyMacroSolution (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaUt lambdaUn lambdaT tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (p : ZeroMeanPressureSpace M (pressureDegree fam k)) : Prop :=
  (∀ v : ZeroFluxVelocitySpace hB k fam,
    macroPatchCalASplit M hB part h mu lambdaUt lambdaUn lambdaT tauA u v.1 -
      macroPatchCalB M hB part tauB v.1 p.1 = rhsFSplit M hB h mu lambdaUt lambdaUn f g v.1) ∧
  (∀ q : BrokenPolySpace M (pressureDegree fam k), macroPatchCalB0 M part tauB u q = 0)
lemma isMethodNCSplitPenaltyMacroSolution_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu lambdaUt lambdaUn lambdaT tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCSplitPenaltyMacroSolution M hB part h mu lambdaUt lambdaUn lambdaT tauA tauB
        f g u p ↔
      (∀ v : ZeroFluxVelocitySpace hB k fam,
        macroPatchCalASplit M hB part h mu lambdaUt lambdaUn lambdaT tauA u v.1 -
          macroPatchCalB M hB part tauB v.1 p.1 = rhsFSplit M hB h mu lambdaUt lambdaUn f g v.1) ∧
      (∀ q : BrokenPolySpace M (pressureDegree fam k),
        macroPatchCalB0 M part tauB u q = 0) := Iff.rfl

/-- Split-penalty macro-patch Method NC equals macro-patch Method NC when
`\lambda_{u_t} = \lambda_{u_n} = \lambda_u`. -/
theorem isMethodNCSplitPenaltyMacroSolution_eq_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu lambdaU lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2}
    (hg : Continuous g) {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCSplitPenaltyMacroSolution M hB part h mu lambdaU lambdaU lambdaT tauA tauB f g u p ↔
      IsMethodNCMacroSolution M hB part h mu lambdaU lambdaT tauA tauB f g u p := by
  rw [isMethodNCSplitPenaltyMacroSolution_iff, isMethodNCMacroSolution_iff]
  refine and_congr (forall_congr' fun v ↦ ?_) Iff.rfl
  rw [macroPatchCalASplit_eq_macroPatchCalA, rhsFSplit_eq_rhsF M hB h mu lambdaU f hg v.1]

/-- Macro-patch stabilized **Method C1** (`Section 6.2`, `eqs. (360)-(363)`, literal `+`). -/
def IsMethodC1MacroSolution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (part : MacroElementPartition2D M)
    (h mu lambdaUn tauM tauC tauA tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M (pressureDegree .RT k)) : Prop :=
  (∀ phi : VorticitySpace M k,
    macroPatchFormM M part mu tauM w phi - macroPatchFormC M part tauC phi u =
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFluxVelocitySpace hB k .RT,
    macroPatchFormACheck M hB part h lambdaUn tauA u v.1 + macroPatchFormC M part tauC w v.1 -
      macroPatchCalB M hB part tauB v.1 p.1 =
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
        ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M (pressureDegree .RT k), macroPatchCalB0 M part tauB u q = 0)
lemma isMethodC1MacroSolution_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)} :
    IsMethodC1MacroSolution M hB part h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k,
        macroPatchFormM M part mu tauM w phi - macroPatchFormC M part tauC phi u =
          ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFluxVelocitySpace hB k .RT,
        macroPatchFormACheck M hB part h lambdaUn tauA u v.1 + macroPatchFormC M part tauC w v.1 -
          macroPatchCalB M hB part tauB v.1 p.1 =
          (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
          ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M (pressureDegree .RT k),
        macroPatchCalB0 M part tauB u q = 0) := Iff.rfl

/-- Case-1 repaired macro-patch stabilized **Method C1** (`- (g · t, phi_h)`). -/
def IsMethodC1MacroSolution_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaUn tauM tauC tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M (pressureDegree .RT k)) : Prop :=
  (∀ phi : VorticitySpace M k,
    macroPatchFormM M part mu tauM w phi - macroPatchFormC M part tauC phi u =
      -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFluxVelocitySpace hB k .RT,
    macroPatchFormACheck M hB part h lambdaUn tauA u v.1 + macroPatchFormC M part tauC w v.1 -
      macroPatchCalB M hB part tauB v.1 p.1 =
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
        ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M (pressureDegree .RT k), macroPatchCalB0 M part tauB u q = 0)
lemma isMethodC1MacroSolution_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)} :
    IsMethodC1MacroSolution_repaired M hB part h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k,
        macroPatchFormM M part mu tauM w phi - macroPatchFormC M part tauC phi u =
          -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFluxVelocitySpace hB k .RT,
        macroPatchFormACheck M hB part h lambdaUn tauA u v.1 + macroPatchFormC M part tauC w v.1 -
          macroPatchCalB M hB part tauB v.1 p.1 =
          (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
          ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M (pressureDegree .RT k),
        macroPatchCalB0 M part tauB u q = 0) := Iff.rfl

/-- Macro-patch stabilized **Method C2** (`Section 6.2`, `eqs. (361)-(363)`, literal `+`). -/
def IsMethodC2MacroSolution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (part : MacroElementPartition2D M)
    (h mu tauM tauC tauB tauXi : ℝ) (f g : Vec2 → Vec2) {k tildeK : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M (pressureDegree .RT k))
    (xi : BoundaryLagrangeSpace M tildeK) : Prop :=
  (∀ phi : VorticitySpace M k,
    macroPatchFormM M part mu tauM w phi - macroPatchFormC M part tauC phi u =
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    macroPatchFormC M part tauC w v - macroPatchCalB0 M part tauB v p.1 +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
      ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
  (∀ q : ZeroMeanPressureSpace M (pressureDegree .RT k), macroPatchCalB0 M part tauB u q.1 = 0) ∧
  (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
    stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x))
lemma isMethodC2MacroSolution_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu tauM tauC tauB tauXi : ℝ} {f g : Vec2 → Vec2}
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)}
    {xi : BoundaryLagrangeSpace M tildeK} :
    IsMethodC2MacroSolution M hB part h mu tauM tauC tauB tauXi f g w u p xi ↔
      (∀ phi : VorticitySpace M k,
        macroPatchFormM M part mu tauM w phi - macroPatchFormC M part tauC phi u =
          ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        macroPatchFormC M part tauC w v - macroPatchCalB0 M part tauB v p.1 +
          (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
          ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
      (∀ q : ZeroMeanPressureSpace M (pressureDegree .RT k),
        macroPatchCalB0 M part tauB u q.1 = 0) ∧
      (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
        stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := Iff.rfl

/-- Case-1 repaired macro-patch stabilized **Method C2** (`- (g · t, phi_h)`). -/
def IsMethodC2MacroSolution_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu tauM tauC tauB tauXi : ℝ) (f g : Vec2 → Vec2)
    {k tildeK : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M (pressureDegree .RT k))
    (xi : BoundaryLagrangeSpace M tildeK) : Prop :=
  (∀ phi : VorticitySpace M k,
    macroPatchFormM M part mu tauM w phi - macroPatchFormC M part tauC phi u =
      -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    macroPatchFormC M part tauC w v - macroPatchCalB0 M part tauB v p.1 +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
      ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
  (∀ q : ZeroMeanPressureSpace M (pressureDegree .RT k), macroPatchCalB0 M part tauB u q.1 = 0) ∧
  (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
    stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x))
lemma isMethodC2MacroSolution_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu tauM tauC tauB tauXi : ℝ} {f g : Vec2 → Vec2}
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)}
    {xi : BoundaryLagrangeSpace M tildeK} :
    IsMethodC2MacroSolution_repaired M hB part h mu tauM tauC tauB tauXi f g w u p xi ↔
      (∀ phi : VorticitySpace M k,
        macroPatchFormM M part mu tauM w phi - macroPatchFormC M part tauC phi u =
          -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        macroPatchFormC M part tauC w v - macroPatchCalB0 M part tauB v p.1 +
          (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
          ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
      (∀ q : ZeroMeanPressureSpace M (pressureDegree .RT k),
        macroPatchCalB0 M part tauB u q.1 = 0) ∧
      (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
        stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := Iff.rfl

/-! ### 2. Macro-Patch Divergence-Free Corollaries (`Theorem 1`, `Section 6.2`) -/

private lemma bdryFlux_eq_of_lagrange_eq_macro {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h tauXi : ℝ} {g : Vec2 → Vec2} {k tildeK : ℕ} {u : VelocitySpace M k .RT}
    {xi : BoundaryLagrangeSpace M tildeK}
    (h4 : ∀ chi : BoundaryLagrangeSpace M tildeK,
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
      stabLagrange M h tauXi xi chi =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) :
    bdryVelocityNormalFlux hB u =
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1) := by
  have h1 := h4 (bdryConstLagrange M tildeK 1)
  rw [stabLagrange_const_right, sub_zero] at h1
  rw [bdryVelocityNormalFlux_apply]
  have hcongr : ∀ f : Affine.Triangle ℝ Vec2 → Vec2 → ℝ,
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f T)
        (fun x ↦ evalPoly2 ((bdryConstLagrange M tildeK 1).1 T) x)) =
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f T) (fun _ ↦ 1) := fun f ↦
    Finset.sum_congr rfl fun T hT ↦ bdryCellInner_congr_right hB.bdry_measurable T fun x _ ↦ by
      rw [bdryConstLagrange_apply_of_mem 1 hT, evalPoly2_C]
  rw [← hcongr (fun T x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ), h1, hcongr]

private lemma macroPatchCalB0_eq_zero_of_zeroMean_and_bdryFlux {M : CutMesh2D}
    {part : MacroElementPartition2D M} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {tauB : ℝ}
    (hOmega_pos : 0 < volume.real M.omega) {k : ℕ} {u : VelocitySpace M k .RT}
    (hflux : bdryVelocityNormalFlux hB u = 0)
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hB0_zeroMean : ∀ q : ZeroMeanPressureSpace M (pressureDegree .RT k),
      macroPatchCalB0 M part tauB u q.1 = 0)
    (q : BrokenPolySpace M (pressureDegree .RT k)) :
    macroPatchCalB0 M part tauB u q = 0 := by
  have hdiv_int0 : brokenOmegaIntegral (discreteDiv u) = 0 := hIBP.trans hflux
  let c : ℝ := brokenOmegaIntegral q / volume.real M.omega
  let q0 : BrokenPolySpace M (pressureDegree .RT k) :=
    q - brokenConstPoly M (pressureDegree .RT k) c
  have hq0_mem : q0 ∈ ZeroMeanPressureSpace M (pressureDegree .RT k) := by
    rw [mem_zeroMeanPressureSpace_iff]; dsimp only [q0, c]
    rw [map_sub, brokenOmegaIntegral_brokenConstPoly, div_mul_cancel₀ _ hOmega_pos.ne', sub_self]
  have hq_decomp : q = q0 + brokenConstPoly M (pressureDegree .RT k) c := by
    dsimp only [q0]; abel
  rw [hq_decomp, macroPatchCalB0_add_right, hB0_zeroMean ⟨q0, hq0_mem⟩,
    macroPatchCalB0_const_right, hdiv_int0, mul_zero, zero_add]

/-- Corollary of `thm_divfree_macroPatch` for macro-patch **Method NC**. -/
theorem methodNCMacro_discreteDiv_eq_zero {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu lambdaU lambdaT tauA tauB : ℝ} (htau : 0 < tauB)
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hsol : IsMethodNCMacroSolution M hB part h mu lambdaU lambdaT tauA tauB f g u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_macroPatch part htau hsol.2

/-- Corollary of `thm_divfree_macroPatch` for macro-patch **Method NC with split penalty**. -/
theorem methodNCSplitPenaltyMacro_discreteDiv_eq_zero {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu lambdaUt lambdaUn lambdaT tauA tauB : ℝ}
    (htau : 0 < tauB) {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hsol : IsMethodNCSplitPenaltyMacroSolution M hB part h mu lambdaUt lambdaUn lambdaT tauA tauB
      f g u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_macroPatch part htau hsol.2

/-- Corollary of `thm_divfree_macroPatch` for macro-patch **Method C1**. -/
theorem methodC1Macro_discreteDiv_eq_zero {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu lambdaUn tauM tauC tauA tauB : ℝ} (htau : 0 < tauB)
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)}
    (hsol : IsMethodC1MacroSolution M hB part h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_macroPatch part htau hsol.2.2

/-- Corollary of `thm_divfree_macroPatch` for repaired macro-patch **Method C1**. -/
theorem methodC1MacroRepaired_discreteDiv_eq_zero {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu lambdaUn tauM tauC tauA tauB : ℝ} (htau : 0 < tauB)
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)}
    (hsol : IsMethodC1MacroSolution_repaired M hB part h mu lambdaUn tauM tauC tauA tauB
      f g w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_macroPatch part htau hsol.2.2

/-- Boundary normal flux identity for macro-patch **Method C2**. -/
theorem methodC2Macro_bdryFlux_eq {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu tauM tauC tauB tauXi : ℝ} {f g : Vec2 → Vec2}
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)} {xi : BoundaryLagrangeSpace M tildeK}
    (hsol : IsMethodC2MacroSolution M hB part h mu tauM tauC tauB tauXi f g w u p xi) :
    bdryVelocityNormalFlux hB u =
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1) :=
  bdryFlux_eq_of_lagrange_eq_macro hsol.2.2.2

/-- Boundary normal flux identity for repaired macro-patch **Method C2**. -/
theorem methodC2MacroRepaired_bdryFlux_eq {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu tauM tauC tauB tauXi : ℝ} {f g : Vec2 → Vec2}
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)} {xi : BoundaryLagrangeSpace M tildeK}
    (hsol : IsMethodC2MacroSolution_repaired M hB part h mu tauM tauC tauB tauXi f g w u p xi) :
    bdryVelocityNormalFlux hB u =
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1) :=
  bdryFlux_eq_of_lagrange_eq_macro hsol.2.2.2

/-- Corollary of `thm_divfree_macroPatch` for macro-patch **Method C2**. -/
theorem methodC2Macro_discreteDiv_eq_zero {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu tauM tauC tauB tauXi : ℝ} (htau : 0 < tauB)
    (hOmega_pos : 0 < volume.real M.omega) {f g : Vec2 → Vec2}
    (hg_compat : (∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1)) = 0)
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)} {xi : BoundaryLagrangeSpace M tildeK}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodC2MacroSolution M hB part h mu tauM tauC tauB tauXi f g w u p xi) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_macroPatch part htau (macroPatchCalB0_eq_zero_of_zeroMean_and_bdryFlux hOmega_pos
    ((methodC2Macro_bdryFlux_eq hsol).trans hg_compat) hIBP hsol.2.2.1)

/-- Corollary of `thm_divfree_macroPatch` for repaired macro-patch **Method C2**. -/
theorem methodC2MacroRepaired_discreteDiv_eq_zero {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {part : MacroElementPartition2D M} {h mu tauM tauC tauB tauXi : ℝ} (htau : 0 < tauB)
    (hOmega_pos : 0 < volume.real M.omega) {f g : Vec2 → Vec2}
    (hg_compat : (∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1)) = 0)
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M (pressureDegree .RT k)} {xi : BoundaryLagrangeSpace M tildeK}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodC2MacroSolution_repaired M hB part h mu tauM tauC tauB tauXi f g w u p xi) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_macroPatch part htau (macroPatchCalB0_eq_zero_of_zeroMean_and_bdryFlux hOmega_pos
    ((methodC2MacroRepaired_bdryFlux_eq hsol).trans hg_compat) hIBP hsol.2.2.1)

/-! ### 3. Fitted-Boundary Normal-Trace Spaces (`Main.tex:276-282`) -/

/-- Strong normal-trace boundary condition `\mathbf{v}_h \cdot \mathbf{n}|_{\partial\Omega
\setminus \Gamma} = \mathbf{g} \cdot \mathbf{n}` on the fitted boundary part
(`NumericalMethods.tex:125-127`, `Main.tex:276`). -/
def HasNormalTraceOnFittedPart (M : CutMesh2D) (bdryOmega Gamma : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) : Prop :=
  ∀ T ∈ M.activeElems, ∀ x ∈ T.closedInterior ∩ (bdryOmega \ Gamma),
    ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ = ⟪g x, bdryNormal x⟫_ℝ

lemma hasNormalTraceOnFittedPart_iff {M : CutMesh2D} {bdryOmega Gamma : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {v : VelocitySpace M k fam} :
    HasNormalTraceOnFittedPart M bdryOmega Gamma bdryNormal g v ↔
      ∀ T ∈ M.activeElems, ∀ x ∈ T.closedInterior ∩ (bdryOmega \ Gamma),
        ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ = ⟪g x, bdryNormal x⟫_ℝ := Iff.rfl

/-- Homogeneous fitted-boundary normal-trace test subspace
`\mathbf{V}_{k,h,0} = \{\mathbf{v}_h \in \mathbf{V}_{k,h} : \mathbf{v}_h \cdot
\mathbf{n}|_{\partial\Omega \setminus \Gamma} = 0\}` (`Main.tex:279`). -/
noncomputable def ZeroFittedNormalVelocitySpace (M : CutMesh2D) (bdryOmega Gamma : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (k : ℕ) (fam : HDivFamily) :
    Submodule ℝ (VelocitySpace M k fam) where
  carrier := {v | ∀ T ∈ M.activeElems, ∀ x ∈ T.closedInterior ∩ (bdryOmega \ Gamma),
    ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ = 0}
  zero_mem' T _ x _ := by simp [velocitySpace_zero_apply]
  add_mem' {v₁ v₂} hv₁ hv₂ T hT x hx := by
    rw [velocitySpace_add_apply, evalVecPoly2_add, inner_add_left,
      hv₁ T hT x hx, hv₂ T hT x hx, add_zero]
  smul_mem' c {v} hv T hT x hx := by
    rw [velocitySpace_smul_apply, evalVecPoly2_smul, real_inner_smul_left,
      hv T hT x hx, mul_zero]

lemma mem_zeroFittedNormalVelocitySpace_iff {M : CutMesh2D} {bdryOmega Gamma : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {v : VelocitySpace M k fam} :
    v ∈ ZeroFittedNormalVelocitySpace M bdryOmega Gamma bdryNormal k fam ↔
      ∀ T ∈ M.activeElems, ∀ x ∈ T.closedInterior ∩ (bdryOmega \ Gamma),
        ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ = 0 := Iff.rfl

lemma hasNormalTraceOnFittedPart_zero_iff {M : CutMesh2D} {bdryOmega Gamma : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {v : VelocitySpace M k fam} :
    HasNormalTraceOnFittedPart M bdryOmega Gamma bdryNormal 0 v ↔
      v ∈ ZeroFittedNormalVelocitySpace M bdryOmega Gamma bdryNormal k fam := by
  simp [hasNormalTraceOnFittedPart_iff, mem_zeroFittedNormalVelocitySpace_iff]

/-- When `\Gamma = \partial\Omega`, `HasNormalTraceOnFittedPart` holds vacuously. -/
theorem hasNormalTraceOnFittedPart_fullBdry (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    HasNormalTraceOnFittedPart M bdryOmega bdryOmega bdryNormal g v := by
  intro T _ x hx; simp at hx

/-- When `\Gamma = \partial\Omega`, every velocity field belongs to
`ZeroFittedNormalVelocitySpace`. -/
theorem mem_zeroFittedNormalVelocitySpace_fullBdry (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    v ∈ ZeroFittedNormalVelocitySpace M bdryOmega bdryOmega bdryNormal k fam := by
  intro T _ x hx; simp at hx

/-! ### 4. Standard CutFEM Baseline Schemes (`Appendix A`, `Main.tex:263-283`) -/

/-- Standard CutFEM **Method NC** (`Appendix A`, `eq. (266)`): tests on
`\mathbf{V}_{k,h} \times Q_{\hat{k},h}^0` using `b` and `s_p`. -/
def IsStandardMethodNCSolution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaU lambdaT tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (p : ZeroMeanPressureSpace M (pressureDegree fam k)) : Prop :=
  (∀ v : VelocitySpace M k fam,
    calA M hB h mu lambdaU lambdaT tauA u v - formB M hB v p.1 =
      rhsF M hB h mu lambdaU f g v) ∧
  (∀ q : ZeroMeanPressureSpace M (pressureDegree fam k),
    formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0)
lemma isStandardMethodNCSolution_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaU lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsStandardMethodNCSolution M hB h mu lambdaU lambdaT tauA tauB f g u p ↔
      (∀ v : VelocitySpace M k fam,
        calA M hB h mu lambdaU lambdaT tauA u v - formB M hB v p.1 =
          rhsF M hB h mu lambdaU f g v) ∧
      (∀ q : ZeroMeanPressureSpace M (pressureDegree fam k),
        formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) := Iff.rfl

/-- Standard CutFEM **Method C1** (`Appendix A`, `eq. (273)`, literal `+`). -/
def IsStandardMethodC1Solution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUn tauM tauC tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - formB M hB v p.1 =
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
        ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0)
lemma isStandardMethodC1Solution_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsStandardMethodC1Solution M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - formB M hB v p.1 =
          (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
          ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : ZeroMeanPressureSpace M k,
        formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) := Iff.rfl

/-- Case-1 repaired standard CutFEM **Method C1** (`eq. (273)`, `- (g · t, phi_h)`). -/
def IsStandardMethodC1Solution_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUn tauM tauC tauA tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - formB M hB v p.1 =
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
        ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0)
lemma isStandardMethodC1Solution_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsStandardMethodC1Solution_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - formB M hB v p.1 =
          (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
          ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : ZeroMeanPressureSpace M k,
        formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) := Iff.rfl

/-- Standard CutFEM **Method C2** (`Appendix A`, `eq. (281)`, literal `+`) with unfitted
multiplier boundary `\Gamma \subseteq \partial\Omega`. -/
def IsStandardMethodC2Solution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (Gamma : Set Vec2)
    (h mu tauM tauC tauB tauXi : ℝ) (f g : Vec2 → Vec2) {k tildeK : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k)
    (xi : BoundaryLagrangeSpace M tildeK) : Prop :=
  HasNormalTraceOnFittedPart M bdryOmega Gamma bdryNormal g u ∧
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFittedNormalVelocitySpace M bdryOmega Gamma bdryNormal k .RT,
    formC M h tauC w v.1 - formB0 M v.1 p.1 +
      (∑ T ∈ M.cutElems, bdryCellInner Gamma T (fun x ↦ evalPoly2 (xi.1 T) x)
        (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) =
      ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
        ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) ∧
  (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) ∧
  (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner Gamma T
      (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
    stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner Gamma T
      (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x))
lemma isStandardMethodC2Solution_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {Gamma : Set Vec2} {h mu tauM tauC tauB tauXi : ℝ} {f g : Vec2 → Vec2} {k tildeK : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    {xi : BoundaryLagrangeSpace M tildeK} :
    IsStandardMethodC2Solution M hB Gamma h mu tauM tauC tauB tauXi f g w u p xi ↔
      HasNormalTraceOnFittedPart M bdryOmega Gamma bdryNormal g u ∧
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFittedNormalVelocitySpace M bdryOmega Gamma bdryNormal k .RT,
        formC M h tauC w v.1 - formB0 M v.1 p.1 +
          (∑ T ∈ M.cutElems, bdryCellInner Gamma T (fun x ↦ evalPoly2 (xi.1 T) x)
            (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) =
          ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) ∧
      (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) ∧
      (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner Gamma T
          (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
        stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner Gamma T
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := Iff.rfl

/-- Case-1 repaired standard CutFEM **Method C2** (`eq. (281)`, `- (g · t, phi_h)`). -/
def IsStandardMethodC2Solution_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (Gamma : Set Vec2) (h mu tauM tauC tauB tauXi : ℝ) (f g : Vec2 → Vec2) {k tildeK : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k)
    (xi : BoundaryLagrangeSpace M tildeK) : Prop :=
  HasNormalTraceOnFittedPart M bdryOmega Gamma bdryNormal g u ∧
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFittedNormalVelocitySpace M bdryOmega Gamma bdryNormal k .RT,
    formC M h tauC w v.1 - formB0 M v.1 p.1 +
      (∑ T ∈ M.cutElems, bdryCellInner Gamma T (fun x ↦ evalPoly2 (xi.1 T) x)
        (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) =
      ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
        ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) ∧
  (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) ∧
  (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner Gamma T
      (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
    stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner Gamma T
      (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x))
lemma isStandardMethodC2Solution_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {Gamma : Set Vec2} {h mu tauM tauC tauB tauXi : ℝ} {f g : Vec2 → Vec2} {k tildeK : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    {xi : BoundaryLagrangeSpace M tildeK} :
    IsStandardMethodC2Solution_repaired M hB Gamma h mu tauM tauC tauB tauXi f g w u p xi ↔
      HasNormalTraceOnFittedPart M bdryOmega Gamma bdryNormal g u ∧
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFittedNormalVelocitySpace M bdryOmega Gamma bdryNormal k .RT,
        formC M h tauC w v.1 - formB0 M v.1 p.1 +
          (∑ T ∈ M.cutElems, bdryCellInner Gamma T (fun x ↦ evalPoly2 (xi.1 T) x)
            (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) =
          ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) ∧
      (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) ∧
      (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner Gamma T
          (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
        stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner Gamma T
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := Iff.rfl

/-- When `\Gamma = \partial\Omega`, standard **Method C2** reduces to full-boundary Lagrange
enforcement over `\mathbf{V}_{k,h}`. -/
theorem isStandardMethodC2Solution_eq_fullBdry_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {Gamma : Set Vec2} (hGamma : Gamma = bdryOmega) {h mu tauM tauC tauB tauXi : ℝ}
    {f g : Vec2 → Vec2} {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK} :
    IsStandardMethodC2Solution M hB Gamma h mu tauM tauC tauB tauXi f g w u p xi ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT, formC M h tauC w v - formB0 M v p.1 +
          (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
        ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
      (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) ∧
      (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
        stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := by
  rw [hGamma, isStandardMethodC2Solution_iff]
  refine ⟨fun ⟨_, h1, h2, h3, h4⟩ ↦ ⟨h1, fun v ↦ h2 ⟨v,
    mem_zeroFittedNormalVelocitySpace_fullBdry M bdryOmega bdryNormal v⟩, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨hasNormalTraceOnFittedPart_fullBdry M bdryOmega bdryNormal g u,
      h1, fun v ↦ h2 v.1, h3, h4⟩⟩

/-- When `\Gamma = \partial\Omega`, repaired standard **Method C2** reduces to full-boundary
Lagrange enforcement over `\mathbf{V}_{k,h}`. -/
theorem isStandardMethodC2Solution_repaired_eq_fullBdry_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {Gamma : Set Vec2} (hGamma : Gamma = bdryOmega) {h mu tauM tauC tauB tauXi : ℝ}
    {f g : Vec2 → Vec2} {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK} :
    IsStandardMethodC2Solution_repaired M hB Gamma h mu tauM tauC tauB tauXi f g w u p xi ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT, formC M h tauC w v - formB0 M v p.1 +
          (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
        ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
      (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) ∧
      (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
        stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := by
  rw [hGamma, isStandardMethodC2Solution_repaired_iff]
  refine ⟨fun ⟨_, h1, h2, h3, h4⟩ ↦ ⟨h1, fun v ↦ h2 ⟨v,
    mem_zeroFittedNormalVelocitySpace_fullBdry M bdryOmega bdryNormal v⟩, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨hasNormalTraceOnFittedPart_fullBdry M bdryOmega bdryNormal g u,
      h1, fun v ↦ h2 v.1, h3, h4⟩⟩

end Papers.arxiv_2304_14230
