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

public import Papers.arxiv_2304_14230.VorticityAndMacroForms

/-!
# Proposed CutFEM Stokes Formulations and Divergence-Free Theorem (`Sections 3-5`)

Proposed CutFEM schemes and Theorem 1 (`\label{thm:divfree}`) of `arXiv:2304.14230v1`:
* **Method NC (`Sections 3, 7.2`)**: `IsMethodNCSolution`, `IsMethodNCSplitPenaltySolution`,
  `isMethodNCSplitPenaltySolution_eq_iff`.
* **Method C1 (`Section 4.1.1`, `Remark 2`, `Section 7.1.3`)**: `IsMethodC1Solution`,
  `IsMethodC1Stabilized10`, `IsMethodC1Stabilized01`, `IsMethodC1AltBCSolution`,
  `IsMethodC1AltBC0Solution`, repaired `*_repaired` variants, and
  `isMethodC1AltBCSolution_tauM_zero_iff`.
* **Method C2 (`Section 4.1.2`)**: `IsMethodC2Solution`, `IsMethodC2Solution_repaired`.
* **Theorem 1 (`Section 5`, `\label{thm:divfree}`)**: `thm_divfree`, `thm_divfree_pointwise`,
  `thm_divfree_macroPatch`, `thm_divfree_macroPatch_pointwise`, and method corollaries.

Erratum (`NumericalMethods.tex:98, 130, 168`): `BoundaryIBPErratum.lean` establishes the repaired
`-` boundary sign on the vorticity RHS; both literal and `*_repaired` forms are given.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Vorticity Mass Form Specialization -/

/-- When `\tau_m = 0`, `formM` reduces to `(\mu^{-1}\omega_h, \phi_h)_\Omega` (`eq. (168)`). -/
theorem formM_tauM_zero (M : CutMesh2D) (h mu : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    formM M h mu 0 w phi = ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
      mu⁻¹ * evalPoly2 (w.1 T) x * evalPoly2 (phi.1 T) x := by
  rw [formM_def, stabM_def]; simp

/-! ### 2. Proposed Method NC (`Section 3`, `Section 7.2`) -/

/-- Proposed **Method NC** (`Section 3`, `eqs. (5)-(6)`). -/
def IsMethodNCSolution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaU lambdaT tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (p : ZeroMeanPressureSpace M (pressureDegree fam k)) : Prop :=
  (∀ v : ZeroFluxVelocitySpace hB k fam,
    calA M hB h mu lambdaU lambdaT tauA u v.1 - calB M hB h tauB v.1 p.1 =
      rhsF M hB h mu lambdaU f g v.1) ∧
  (∀ q : BrokenPolySpace M (pressureDegree fam k), calB0 M h tauB u q = 0)
lemma isMethodNCSolution_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCSolution M hB h mu lambdaU lambdaT tauA tauB f g u p ↔
      (∀ v : ZeroFluxVelocitySpace hB k fam,
        calA M hB h mu lambdaU lambdaT tauA u v.1 - calB M hB h tauB v.1 p.1 =
          rhsF M hB h mu lambdaU f g v.1) ∧
      (∀ q : BrokenPolySpace M (pressureDegree fam k), calB0 M h tauB u q = 0) := Iff.rfl

/-- Proposed **Method NC with split boundary penalty** (`NumericalExample.tex:408`). -/
def IsMethodNCSplitPenaltySolution (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT tauA tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ}
    {fam : HDivFamily} (u : VelocitySpace M k fam)
    (p : ZeroMeanPressureSpace M (pressureDegree fam k)) : Prop :=
  (∀ v : ZeroFluxVelocitySpace hB k fam,
    calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u v.1 - calB M hB h tauB v.1 p.1 =
      rhsFSplit M hB h mu lambdaUt lambdaUn f g v.1) ∧
  (∀ q : BrokenPolySpace M (pressureDegree fam k), calB0 M h tauB u q = 0)
lemma isMethodNCSplitPenaltySolution_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUt lambdaUn lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCSplitPenaltySolution M hB h mu lambdaUt lambdaUn lambdaT tauA tauB f g u p ↔
      (∀ v : ZeroFluxVelocitySpace hB k fam,
        calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u v.1 - calB M hB h tauB v.1 p.1 =
          rhsFSplit M hB h mu lambdaUt lambdaUn f g v.1) ∧
      (∀ q : BrokenPolySpace M (pressureDegree fam k), calB0 M h tauB u q = 0) := Iff.rfl

/-- Split-penalty Method NC equals Method NC for `\lambda_{u_t} = \lambda_{u_n} = \lambda_u`. -/
theorem isMethodNCSplitPenaltySolution_eq_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaU lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2} (hg : Continuous g) {k : ℕ}
    {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCSplitPenaltySolution M hB h mu lambdaU lambdaU lambdaT tauA tauB f g u p ↔
      IsMethodNCSolution M hB h mu lambdaU lambdaT tauA tauB f g u p := by
  rw [isMethodNCSplitPenaltySolution_iff, isMethodNCSolution_iff]
  refine and_congr (forall_congr' fun v ↦ ?_) Iff.rfl
  rw [calASplit_eq_calA, rhsFSplit_eq_rhsF M hB h mu lambdaU f hg v.1]

/-! ### 3. Proposed Method C1 and Variants (`Section 4.1.1`, `Remark 2`) -/

/-- Proposed **Method C1** (`eqs. (98)-(100)`, literal sign `+ (g · t, phi_h)`). -/
def IsMethodC1Solution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUn tauM tauC tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFluxVelocitySpace hB k .RT,
    formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - calB M hB h tauB v.1 p.1 =
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
        ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0)
lemma isMethodC1Solution_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Solution M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFluxVelocitySpace hB k .RT,
        formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - calB M hB h tauB v.1 p.1 =
          (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
          ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) := Iff.rfl

/-- Case-1 repaired **Method C1** (`eqs. (98)-(100)` with `- (g · t, phi_h)`). -/
def IsMethodC1Solution_repaired (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUn tauM tauC tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFluxVelocitySpace hB k .RT,
    formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - calB M hB h tauB v.1 p.1 =
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
        ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0)
lemma isMethodC1Solution_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Solution_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFluxVelocitySpace hB k .RT,
        formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - calB M hB h tauB v.1 p.1 =
          (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
            ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
          ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
            (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) := Iff.rfl

/-- **Method C1** `(\tau_m, 0, \tau_a)` specialization (`NumericalMethods.tex:116`). -/
def IsMethodC1Stabilized10 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUn tauM tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k)
    (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k) : Prop :=
  IsMethodC1Solution M hB h mu lambdaUn tauM 0 tauA tauB f g w u p
lemma isMethodC1Stabilized10_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k}
    {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Stabilized10 M hB h mu lambdaUn tauM tauA tauB f g w u p ↔
      IsMethodC1Solution M hB h mu lambdaUn tauM 0 tauA tauB f g w u p := Iff.rfl

/-- Case-1 repaired **Method C1** `(\tau_m, 0, \tau_a)` specialization. -/
def IsMethodC1Stabilized10_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUn tauM tauA tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k)
    (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k) : Prop :=
  IsMethodC1Solution_repaired M hB h mu lambdaUn tauM 0 tauA tauB f g w u p
lemma isMethodC1Stabilized10_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k}
    {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Stabilized10_repaired M hB h mu lambdaUn tauM tauA tauB f g w u p ↔
      IsMethodC1Solution_repaired M hB h mu lambdaUn tauM 0 tauA tauB f g w u p := Iff.rfl

/-- **Method C1** `(0, \tau_c, 0)` specialization (`NumericalMethods.tex:116`). -/
def IsMethodC1Stabilized01 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUn tauC tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k)
    (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k) : Prop :=
  IsMethodC1Solution M hB h mu lambdaUn 0 tauC 0 tauB f g w u p
lemma isMethodC1Stabilized01_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauC tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k}
    {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Stabilized01 M hB h mu lambdaUn tauC tauB f g w u p ↔
      IsMethodC1Solution M hB h mu lambdaUn 0 tauC 0 tauB f g w u p := Iff.rfl

/-- Case-1 repaired **Method C1** `(0, \tau_c, 0)` specialization. -/
def IsMethodC1Stabilized01_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUn tauC tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k)
    (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k) : Prop :=
  IsMethodC1Solution_repaired M hB h mu lambdaUn 0 tauC 0 tauB f g w u p
lemma isMethodC1Stabilized01_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauC tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k}
    {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Stabilized01_repaired M hB h mu lambdaUn tauC tauB f g w u p ↔
      IsMethodC1Solution_repaired M hB h mu lambdaUn 0 tauC 0 tauB f g w u p := Iff.rfl

/-- **Method C1 alt BCs** (`Section 7.1.3`, `NumericalExample.tex:272, 307-312`, literal `+`). -/
def IsMethodC1AltBCSolution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu tauM tauC tauB : ℝ)
    (f : Vec2 → Vec2) (u0 p0 : Vec2 → ℝ) {k : ℕ} (w : VorticitySpace M k)
    (u : VelocitySpace M k .RT) (p : BrokenPolySpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T u0 (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p =
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) -
    ∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T p0 (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0)
lemma isMethodC1AltBCSolution_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB : ℝ}
    {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ} {w : VorticitySpace M k}
    {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} :
    IsMethodC1AltBCSolution M hB h mu tauM tauC tauB f u0 p0 w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T u0 (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p =
        (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) - ∑ T ∈ M.cutElems,
          bdryCellInner bdryOmega T p0 (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) := Iff.rfl

/-- Case-1 repaired **Method C1 with alternative BCs** (sign `-(u_0, \phi_h)_{\partial\Omega}`). -/
def IsMethodC1AltBCSolution_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu tauM tauC tauB : ℝ) (f : Vec2 → Vec2) (u0 p0 : Vec2 → ℝ) {k : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : BrokenPolySpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T u0 (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p =
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) -
    ∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T p0 (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0)
lemma isMethodC1AltBCSolution_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu tauM tauC tauB : ℝ} {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} :
    IsMethodC1AltBCSolution_repaired M hB h mu tauM tauC tauB f u0 p0 w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T u0 (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p =
        (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) - ∑ T ∈ M.cutElems,
          bdryCellInner bdryOmega T p0 (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) := Iff.rfl

/-- Unstabilized-vorticity **Method C1 alt BCs** (`Remark 2`, `eqs. (168)-(170)`, literal `+`). -/
def IsMethodC1AltBC0Solution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu tauC tauB : ℝ)
    (f : Vec2 → Vec2) (u0 p0 : Vec2 → ℝ) {k : ℕ} (w : VorticitySpace M k)
    (u : VelocitySpace M k .RT) (p : BrokenPolySpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
      mu⁻¹ * evalPoly2 (w.1 T) x * evalPoly2 (phi.1 T) x) - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T u0 (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p =
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) -
    ∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T p0 (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0)
lemma isMethodC1AltBC0Solution_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu tauC tauB : ℝ} {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} :
    IsMethodC1AltBC0Solution M hB h mu tauC tauB f u0 p0 w u p ↔
      (∀ phi : VorticitySpace M k, (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          mu⁻¹ * evalPoly2 (w.1 T) x * evalPoly2 (phi.1 T) x) - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T u0 (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p =
        (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) - ∑ T ∈ M.cutElems,
          bdryCellInner bdryOmega T p0 (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) := Iff.rfl

/-- Case-1 repaired unstabilized-vorticity **Method C1 alt BCs** (`eqs. (168)-(170)`, `-` sign). -/
def IsMethodC1AltBC0Solution_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu tauC tauB : ℝ) (f : Vec2 → Vec2) (u0 p0 : Vec2 → ℝ) {k : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : BrokenPolySpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
      mu⁻¹ * evalPoly2 (w.1 T) x * evalPoly2 (phi.1 T) x) - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T u0 (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p =
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) -
    ∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T p0 (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0)
lemma isMethodC1AltBC0Solution_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu tauC tauB : ℝ} {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} :
    IsMethodC1AltBC0Solution_repaired M hB h mu tauC tauB f u0 p0 w u p ↔
      (∀ phi : VorticitySpace M k, (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          mu⁻¹ * evalPoly2 (w.1 T) x * evalPoly2 (phi.1 T) x) - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T u0 (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p =
        (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) - ∑ T ∈ M.cutElems,
          bdryCellInner bdryOmega T p0 (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) := Iff.rfl

/-- When `\tau_m = 0`, `IsMethodC1AltBCSolution` coincides with `IsMethodC1AltBC0Solution`. -/
theorem isMethodC1AltBCSolution_tauM_zero_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu tauC tauB : ℝ} {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} :
    IsMethodC1AltBCSolution M hB h mu 0 tauC tauB f u0 p0 w u p ↔
      IsMethodC1AltBC0Solution M hB h mu tauC tauB f u0 p0 w u p := by
  rw [isMethodC1AltBCSolution_iff, isMethodC1AltBC0Solution_iff]; simp_rw [formM_tauM_zero]

/-- When `\tau_m = 0`, `IsMethodC1AltBCSolution_repaired` coincides with
`IsMethodC1AltBC0Solution_repaired`. -/
theorem isMethodC1AltBCSolution_repaired_tauM_zero_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu tauC tauB : ℝ} {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} :
    IsMethodC1AltBCSolution_repaired M hB h mu 0 tauC tauB f u0 p0 w u p ↔
      IsMethodC1AltBC0Solution_repaired M hB h mu tauC tauB f u0 p0 w u p := by
  rw [isMethodC1AltBCSolution_repaired_iff, isMethodC1AltBC0Solution_repaired_iff]
  simp_rw [formM_tauM_zero]

/-! ### 4. Proposed Method C2 (`Section 4.1.2`, `eqs. (130)-(133)`) -/

/-- Proposed **Method C2** (`eqs. (130)-(133)`, literal sign `+(\mathbf{g}\cdot\mathbf{t})`). -/
def IsMethodC2Solution (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu tauM tauC tauB tauXi : ℝ)
    (f g : Vec2 → Vec2) {k tildeK : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) (xi : BoundaryLagrangeSpace M tildeK) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p.1 +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
    ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
  (∀ q : ZeroMeanPressureSpace M k, calB0 M h tauB u q.1 = 0) ∧
  (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
    stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x))
lemma isMethodC2Solution_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB tauXi : ℝ}
    {f g : Vec2 → Vec2} {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK} :
    IsMethodC2Solution M hB h mu tauM tauC tauB tauXi f g w u p xi ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p.1 +
          (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
        ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
      (∀ q : ZeroMeanPressureSpace M k, calB0 M h tauB u q.1 = 0) ∧
      (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
        stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := Iff.rfl

/-- Case-1 repaired **Method C2** (`eqs. (130)-(133)` with `-(\mathbf{g}\cdot\mathbf{t})`). -/
def IsMethodC2Solution_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu tauM tauC tauB tauXi : ℝ) (f g : Vec2 → Vec2) {k tildeK : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k)
    (xi : BoundaryLagrangeSpace M tildeK) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p.1 +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
    ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
  (∀ q : ZeroMeanPressureSpace M k, calB0 M h tauB u q.1 = 0) ∧
  (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
    stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x))
lemma isMethodC2Solution_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu tauM tauC tauB tauXi : ℝ} {f g : Vec2 → Vec2} {k tildeK : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    {xi : BoundaryLagrangeSpace M tildeK} :
    IsMethodC2Solution_repaired M hB h mu tauM tauC tauB tauXi f g w u p xi ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT, formC M h tauC w v - calB0 M h tauB v p.1 +
          (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
        ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
          ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
      (∀ q : ZeroMeanPressureSpace M k, calB0 M h tauB u q.1 = 0) ∧
      (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
        stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := Iff.rfl

/-! ### 5. Theorem 1: Pointwise Divergence-Free Property (`\label{thm:divfree}`) -/

/-- **Theorem 1** (`\label{thm:divfree}`, `NumericalMethods.tex:196-211`):
`\mathcal{B}_0(\mathbf{u}_h, q_h) = 0` for all `q_h \in Q_{\hat{k},h}` with `h > 0`, `\tau_b > 0`
implies `\mathrm{div}\,\mathbf{u}_h = 0` on every `T \in \mathcal{T}_h`. -/
theorem thm_divfree {M : CutMesh2D} (part : MacroElementPartition2D M)
    {h tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam}
    (hB0 : ∀ q : BrokenPolySpace M (pressureDegree fam k), calB0 M h tauB u q = 0) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 := by
  have htest := hB0 (discreteDiv u)
  rw [calB0_def, formB0_discreteDiv_self, stabB_eq_stabP_discreteDiv] at htest
  exact brokenPoly_eq_zero_on_active_of_norm_add_stabP_le_zero part hh htau (discreteDiv u)
    (le_of_eq htest)

/-- Pointwise evaluation corollary of **Theorem 1**. -/
theorem thm_divfree_pointwise {M : CutMesh2D} (part : MacroElementPartition2D M)
    {h tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam}
    (hB0 : ∀ q : BrokenPolySpace M (pressureDegree fam k), calB0 M h tauB u q = 0)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.activeElems) (x : Vec2) :
    div2D (evalVecPoly2 (u.1 T)) x = 0 := by
  have hT0 := thm_divfree part hh htau hB0 T hT
  rw [← evalPoly2_polyDiv_eq_div2D, ← discreteDiv_apply, hT0, evalPoly2_zero]

/-- Macro-patch variant of **Theorem 1** (`Section 6.2`, `eq. (361)`): `\tau_b > 0` and
`\mathcal{B}_0^{\mathrm{macro}}(\mathbf{u}_h, q_h) = 0` imply `\mathrm{div}\,\mathbf{u}_h = 0`. -/
theorem thm_divfree_macroPatch {M : CutMesh2D} (part : MacroElementPartition2D M)
    {tauB : ℝ} (htau : 0 < tauB) {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    (hB0 : ∀ q : BrokenPolySpace M (pressureDegree fam k), macroPatchCalB0 M part tauB u q = 0) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 := by
  have htest := hB0 (discreteDiv u)
  rw [macroPatchCalB0_def, formB0_discreteDiv_self,
    macroPatchStabB_eq_macroPatchStabP_discreteDiv] at htest
  exact brokenPoly_eq_zero_on_active_of_norm_add_macroPatchStabP_le_zero part htau k
    (discreteDiv u) (le_of_eq htest)

/-- Pointwise evaluation corollary of `thm_divfree_macroPatch`. -/
theorem thm_divfree_macroPatch_pointwise {M : CutMesh2D} (part : MacroElementPartition2D M)
    {tauB : ℝ} (htau : 0 < tauB) {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    (hB0 : ∀ q : BrokenPolySpace M (pressureDegree fam k), macroPatchCalB0 M part tauB u q = 0)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.activeElems) (x : Vec2) :
    div2D (evalVecPoly2 (u.1 T)) x = 0 := by
  have hT0 := thm_divfree_macroPatch part htau hB0 T hT
  rw [← evalPoly2_polyDiv_eq_div2D, ← discreteDiv_apply, hT0, evalPoly2_zero]

private lemma mem_zeroFluxVelocitySpace_of_active_discreteDiv_eq_zero {M : CutMesh2D}
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hdiv : ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0) :
    u ∈ ZeroFluxVelocitySpace hB k fam := by
  rw [mem_zeroFluxVelocitySpace_iff, ← hIBP, brokenOmegaIntegral_apply]
  exact Finset.sum_eq_zero fun T hT ↦ by simp [hdiv T hT]

private lemma bdryFlux_eq_of_lagrange_eq {M : CutMesh2D} {bdryOmega : Set Vec2}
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

private lemma calB0_eq_zero_of_zeroMean_and_bdryFlux {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h tauB : ℝ} (hOmega_pos : 0 < volume.real M.omega) {k : ℕ} {u : VelocitySpace M k .RT}
    (hflux : bdryVelocityNormalFlux hB u = 0)
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hB0_zeroMean : ∀ q : ZeroMeanPressureSpace M k, calB0 M h tauB u q.1 = 0)
    (q : BrokenPolySpace M k) : calB0 M h tauB u q = 0 := by
  have hdiv_int0 : brokenOmegaIntegral (discreteDiv u) = 0 := hIBP.trans hflux
  let c : ℝ := brokenOmegaIntegral q / volume.real M.omega
  let q0 : BrokenPolySpace M k := q - brokenConstPoly M k c
  have hq0_mem : q0 ∈ ZeroMeanPressureSpace M k := by
    rw [mem_zeroMeanPressureSpace_iff]; dsimp only [q0, c]
    rw [map_sub, brokenOmegaIntegral_brokenConstPoly, div_mul_cancel₀ _ hOmega_pos.ne', sub_self]
  have hq_decomp : q = q0 + brokenConstPoly M k c := by dsimp only [q0]; abel
  rw [hq_decomp, calB0_add_right, hB0_zeroMean ⟨q0, hq0_mem⟩, calB0_const_right, hdiv_int0,
    mul_zero, zero_add]

private lemma thm_divfree_rt {M : CutMesh2D} (part : MacroElementPartition2D M)
    {h tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {k : ℕ} {u : VelocitySpace M k .RT}
    (hB0 : ∀ q : BrokenPolySpace M k, calB0 M h tauB u q = 0) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 := by
  have hB0' : ∀ q : BrokenPolySpace M (pressureDegree .RT k), calB0 M h tauB u q = 0 := by
    rw [pressureDegree_rt]; exact hB0
  exact thm_divfree part hh htau hB0'

/-- Corollary of Theorem 1 for **Method NC** (`eqs. (5)-(6)`). -/
theorem methodNC_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hsol : IsMethodNCSolution M hB h mu lambdaU lambdaT tauA tauB f g u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree part hh htau hsol.2

/-- Membership in `\mathbf{V}_{k,h}^0` (`NumericalMethods.tex:253`) for **Method NC**. -/
theorem methodNC_mem_zeroFluxVelocitySpace {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodNCSolution M hB h mu lambdaU lambdaT tauA tauB f g u p) :
    u ∈ ZeroFluxVelocitySpace hB k fam :=
  mem_zeroFluxVelocitySpace_of_active_discreteDiv_eq_zero hIBP
    (methodNC_discreteDiv_eq_zero part hh htau hsol)

/-- Corollary of Theorem 1 for **Method NC with split boundary penalty**. -/
theorem methodNCSplitPenalty_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUt lambdaUn lambdaT tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB)
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hsol : IsMethodNCSplitPenaltySolution M hB h mu lambdaUt lambdaUn lambdaT tauA tauB f g u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree part hh htau hsol.2

/-- Membership in `\mathbf{V}_{k,h}^0` for **Method NC with split boundary penalty**. -/
theorem methodNCSplitPenalty_mem_zeroFluxVelocitySpace {M : CutMesh2D}
    (part : MacroElementPartition2D M) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUt lambdaUn lambdaT tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB)
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodNCSplitPenaltySolution M hB h mu lambdaUt lambdaUn lambdaT tauA tauB f g u p) :
    u ∈ ZeroFluxVelocitySpace hB k fam :=
  mem_zeroFluxVelocitySpace_of_active_discreteDiv_eq_zero hIBP
    (methodNCSplitPenalty_discreteDiv_eq_zero part hh htau hsol)

/-- Corollary of Theorem 1 for **Method C1** (`eqs. (98)-(100)`). -/
theorem methodC1_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    (hsol : IsMethodC1Solution M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_rt part hh htau hsol.2.2

/-- Corollary of Theorem 1 for repaired **Method C1** (`eqs. (98)-(100)`). -/
theorem methodC1Repaired_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    (hsol : IsMethodC1Solution_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_rt part hh htau hsol.2.2

/-- Membership in `\mathbf{V}_{k,h}^0` (`NumericalMethods.tex:253`) for **Method C1**. -/
theorem methodC1_mem_zeroFluxVelocitySpace {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodC1Solution M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    u ∈ ZeroFluxVelocitySpace hB k .RT :=
  mem_zeroFluxVelocitySpace_of_active_discreteDiv_eq_zero hIBP
    (methodC1_discreteDiv_eq_zero part hh htau hsol)

/-- Membership in `\mathbf{V}_{k,h}^0` for repaired **Method C1**. -/
theorem methodC1Repaired_mem_zeroFluxVelocitySpace {M : CutMesh2D}
    (part : MacroElementPartition2D M) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodC1Solution_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    u ∈ ZeroFluxVelocitySpace hB k .RT :=
  mem_zeroFluxVelocitySpace_of_active_discreteDiv_eq_zero hIBP
    (methodC1Repaired_discreteDiv_eq_zero part hh htau hsol)

/-- Corollary of Theorem 1 for **Method C1 with alternative BCs**. -/
theorem methodC1AltBC_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    (hsol : IsMethodC1AltBCSolution M hB h mu tauM tauC tauB f u0 p0 w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_rt part hh htau hsol.2.2

/-- Corollary of Theorem 1 for repaired **Method C1 with alternative BCs**. -/
theorem methodC1AltBCRepaired_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    (hsol : IsMethodC1AltBCSolution_repaired M hB h mu tauM tauC tauB f u0 p0 w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_rt part hh htau hsol.2.2

/-- Corollary of Theorem 1 for unstabilized-vorticity **Method C1 with alternative BCs**
(`Remark 2`, `eqs. (168)-(170)`). -/
theorem methodC1AltBC0_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauC tauB : ℝ} (hh : 0 < h)
    (htau : 0 < tauB) {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ} {w : VorticitySpace M k}
    {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    (hsol : IsMethodC1AltBC0Solution M hB h mu tauC tauB f u0 p0 w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_rt part hh htau hsol.2.2

/-- Corollary of Theorem 1 for repaired unstabilized-vorticity **Method C1 with alternative BCs**
(`Remark 2`, `eqs. (168)-(170)`). -/
theorem methodC1AltBC0Repaired_discreteDiv_eq_zero {M : CutMesh2D}
    (part : MacroElementPartition2D M) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauC tauB : ℝ} (hh : 0 < h)
    (htau : 0 < tauB) {f : Vec2 → Vec2} {u0 p0 : Vec2 → ℝ} {k : ℕ} {w : VorticitySpace M k}
    {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    (hsol : IsMethodC1AltBC0Solution_repaired M hB h mu tauC tauB f u0 p0 w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_rt part hh htau hsol.2.2

/-- Boundary flux identity for **Method C2** (`NumericalMethods.tex:243-246`). -/
theorem methodC2_bdryFlux_eq {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB tauXi : ℝ}
    {f g : Vec2 → Vec2} {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK}
    (hsol : IsMethodC2Solution M hB h mu tauM tauC tauB tauXi f g w u p xi) :
    bdryVelocityNormalFlux hB u =
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1) :=
  bdryFlux_eq_of_lagrange_eq hsol.2.2.2

/-- Boundary flux identity for repaired **Method C2** (`NumericalMethods.tex:243-246`). -/
theorem methodC2Repaired_bdryFlux_eq {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu tauM tauC tauB tauXi : ℝ} {f g : Vec2 → Vec2} {k tildeK : ℕ} {w : VorticitySpace M k}
    {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    {xi : BoundaryLagrangeSpace M tildeK}
    (hsol : IsMethodC2Solution_repaired M hB h mu tauM tauC tauB tauXi f g w u p xi) :
    bdryVelocityNormalFlux hB u =
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1) :=
  bdryFlux_eq_of_lagrange_eq hsol.2.2.2

/-- Corollary of Theorem 1 for **Method C2** (`eqs. (130)-(133)`): under `\int_{\partial\Omega}
\mathbf{g}\cdot\mathbf{n} = 0`, `|\Omega| > 0`, and IBP, `\mathrm{div}\,\mathbf{u}_h = 0`. -/
theorem methodC2_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB tauXi : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) (hOmega_pos : 0 < volume.real M.omega) {f g : Vec2 → Vec2}
    (hg_compat : (∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1)) = 0)
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodC2Solution M hB h mu tauM tauC tauB tauXi f g w u p xi) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_rt part hh htau (calB0_eq_zero_of_zeroMean_and_bdryFlux hOmega_pos
    ((methodC2_bdryFlux_eq hsol).trans hg_compat) hIBP hsol.2.2.1)

/-- Corollary of Theorem 1 for repaired **Method C2** (`eqs. (130)-(133)`). -/
theorem methodC2Repaired_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB tauXi : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) (hOmega_pos : 0 < volume.real M.omega) {f g : Vec2 → Vec2}
    (hg_compat : (∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1)) = 0)
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodC2Solution_repaired M hB h mu tauM tauC tauB tauXi f g w u p xi) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree_rt part hh htau (calB0_eq_zero_of_zeroMean_and_bdryFlux hOmega_pos
    ((methodC2Repaired_bdryFlux_eq hsol).trans hg_compat) hIBP hsol.2.2.1)

/-- Membership in `\mathbf{V}_{k,h}^0` for **Method C2**. -/
theorem methodC2_mem_zeroFluxVelocitySpace {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB tauXi : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) (hOmega_pos : 0 < volume.real M.omega) {f g : Vec2 → Vec2}
    (hg_compat : (∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1)) = 0)
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodC2Solution M hB h mu tauM tauC tauB tauXi f g w u p xi) :
    u ∈ ZeroFluxVelocitySpace hB k .RT :=
  mem_zeroFluxVelocitySpace_of_active_discreteDiv_eq_zero hIBP
    (methodC2_discreteDiv_eq_zero part hh htau hOmega_pos hg_compat hIBP hsol)

/-- Membership in `\mathbf{V}_{k,h}^0` for repaired **Method C2**. -/
theorem methodC2Repaired_mem_zeroFluxVelocitySpace {M : CutMesh2D}
    (part : MacroElementPartition2D M) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB tauXi : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) (hOmega_pos : 0 < volume.real M.omega) {f g : Vec2 → Vec2}
    (hg_compat : (∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun _ ↦ 1)) = 0)
    {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsMethodC2Solution_repaired M hB h mu tauM tauC tauB tauXi f g w u p xi) :
    u ∈ ZeroFluxVelocitySpace hB k .RT :=
  mem_zeroFluxVelocitySpace_of_active_discreteDiv_eq_zero hIBP
    (methodC2Repaired_discreteDiv_eq_zero part hh htau hOmega_pos hg_compat hIBP hsol)

end Papers.arxiv_2304_14230
