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
# Modifications 1 and 2 of the CutFEM Stokes Schemes (`Section 7.1.2`)

This module formalizes Modifications 1 and 2 of the CutFEM Stokes schemes (`Section 7.1.2`,
`NumericalExample.tex:181-188, 254, 480, 502`) of `arXiv:2304.14230v1` under standard Lean axioms:

1. **Modification 1 (`NumericalExample.tex:184, 188`)**: `IsMethodNCModification1`,
   `IsMethodC1Modification1`, `IsMethodC1Modification1_repaired`, equivalence with the standard
   pressure-mean Lagrange multiplier formulation (`*_iff_exists_standardLagrange*`), and the
   constant divergence error `method*Modification1*_div_eq_const`.
2. **Modification 2 (`NumericalExample.tex:185, 254, 502`)**: `IsMethodNCModification2`,
   `IsMethodC1Modification2`, `IsMethodC1Modification2_repaired`, `IsMethodC2Modification2`,
   `IsMethodC2Modification2_repaired`, vanishing of `s_p(p_h, p_h)` under pointwise
   divergence-freeness (`method*Modification2*_stabP_eq_zero_of_discreteDiv_eq_zero`), and the
   divergence perturbation identity `method*Modification2*_div_norm_eq_neg_stabP`.

Both literal `+` and sign-repaired `-` vorticity boundary sign variants are formalized
(`*_repaired`).
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Modification 1 and Equivalence with Standard Lagrange (`Section 7.1.2`) -/

/-- **Modification 1** of **Method NC** (`NumericalExample.tex:184`): tests on
`\mathbf{V}_{k,h} \times Q_{\hat{k},h}^0` using `\mathcal{B}` and `\mathcal{B}_0`. -/
def IsMethodNCModification1 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaU lambdaT tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (p : ZeroMeanPressureSpace M (pressureDegree fam k)) : Prop :=
  (∀ v : VelocitySpace M k fam,
    calA M hB h mu lambdaU lambdaT tauA u v - calB M hB h tauB v p.1 =
      rhsF M hB h mu lambdaU f g v) ∧
  (∀ q : ZeroMeanPressureSpace M (pressureDegree fam k), calB0 M h tauB u q.1 = 0)

/-- Characterization lemma for `IsMethodNCModification1`. -/
lemma isMethodNCModification1_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCModification1 M hB h mu lambdaU lambdaT tauA tauB f g u p ↔
      (∀ v : VelocitySpace M k fam,
        calA M hB h mu lambdaU lambdaT tauA u v - calB M hB h tauB v p.1 =
          rhsF M hB h mu lambdaU f g v) ∧
      (∀ q : ZeroMeanPressureSpace M (pressureDegree fam k), calB0 M h tauB u q.1 = 0) := Iff.rfl

/-- **Modification 1** of **Method C1** (`NumericalExample.tex:184`, literal `+` sign). -/
def IsMethodC1Modification1 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUn tauM tauC tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p.1 =
      methodC1MomRhs M hB h lambdaUn f g v) ∧
  (∀ q : ZeroMeanPressureSpace M k, calB0 M h tauB u q.1 = 0)

/-- Characterization lemma for `IsMethodC1Modification1`. -/
lemma isMethodC1Modification1_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Modification1 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p.1 =
          methodC1MomRhs M hB h lambdaUn f g v) ∧
      (∀ q : ZeroMeanPressureSpace M k, calB0 M h tauB u q.1 = 0) := Iff.rfl

/-- Case-1 repaired **Modification 1** of **Method C1** (`-` boundary sign). -/
def IsMethodC1Modification1_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUn tauM tauC tauA tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p.1 =
      methodC1MomRhs M hB h lambdaUn f g v) ∧
  (∀ q : ZeroMeanPressureSpace M k, calB0 M h tauB u q.1 = 0)

/-- Characterization lemma for `IsMethodC1Modification1_repaired`. -/
lemma isMethodC1Modification1_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Modification1_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p.1 =
          methodC1MomRhs M hB h lambdaUn f g v) ∧
      (∀ q : ZeroMeanPressureSpace M k, calB0 M h tauB u q.1 = 0) := Iff.rfl

private lemma calB0_zeroMean_to_alpha {M : CutMesh2D} (hOmega_pos : 0 < volume.real M.omega)
    {h tauB : ℝ} {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (h0 : ∀ q : ZeroMeanPressureSpace M (pressureDegree fam k), calB0 M h tauB u q.1 = 0)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    calB0 M h tauB u q + (∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega,
        (-brokenOmegaIntegral (discreteDiv u) / volume.real M.omega) * evalPoly2 (q.1 T) x) =
          0 := by
  let c : ℝ := brokenOmegaIntegral q / volume.real M.omega
  let q0 : BrokenPolySpace M (pressureDegree fam k) :=
    q - brokenConstPoly M (pressureDegree fam k) c
  have hq0_mem : q0 ∈ ZeroMeanPressureSpace M (pressureDegree fam k) := by
    rw [mem_zeroMeanPressureSpace_iff]; dsimp only [q0, c]
    rw [map_sub, brokenOmegaIntegral_brokenConstPoly, div_mul_cancel₀ _ hOmega_pos.ne', sub_self]
  have hq_decomp : q = q0 + brokenConstPoly M (pressureDegree fam k) c := by
    dsimp only [q0]; abel
  conv_lhs => arg 1; rw [hq_decomp, calB0_add_right, h0 ⟨q0, hq0_mem⟩, calB0_const_right, zero_add]
  simp_rw [integral_const_mul, ← Finset.mul_sum]
  rw [← brokenOmegaIntegral_apply]
  dsimp only [c]
  field_simp [hOmega_pos.ne']
  ring

private lemma calB0_zeroMean_iff_exists_alpha {M : CutMesh2D}
    (hOmega_pos : 0 < volume.real M.omega) {h tauB : ℝ} {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    (∀ q : ZeroMeanPressureSpace M (pressureDegree fam k), calB0 M h tauB u q.1 = 0) ↔
      ∃ alpha : ℝ, ∀ q : BrokenPolySpace M (pressureDegree fam k),
        calB0 M h tauB u q + (∑ T ∈ M.activeElems,
          ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) = 0 := by
  refine ⟨fun h0 ↦ ⟨-brokenOmegaIntegral (discreteDiv u) / volume.real M.omega,
      calB0_zeroMean_to_alpha hOmega_pos u h0⟩, fun ⟨alpha, hB0⟩ q ↦ ?_⟩
  have hq := hB0 q.1
  simp_rw [integral_const_mul, ← Finset.mul_sum] at hq
  rw [← brokenOmegaIntegral_apply, mem_zeroMeanPressureSpace_iff.mp q.2, mul_zero, add_zero] at hq
  exact hq

/-- Equivalence between **Method NC Modification 1** and the standard Lagrange multiplier system
(`Section 5.1`, `NumericalExample.tex:184`). -/
theorem isMethodNCModification1_iff_exists_standardLagrangeNC {M : CutMesh2D}
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    (hOmega_pos : 0 < volume.real M.omega) {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCModification1 M hB h mu lambdaU lambdaT tauA tauB f g u p ↔
      ∃ alpha : ℝ, IsStandardLagrangeNC M hB h mu lambdaU lambdaT tauA tauB f g u p.1 alpha := by
  rw [isMethodNCModification1_iff]
  simp_rw [isStandardLagrangeNC_iff]
  have hp0 : ∀ sigma : ℝ, ∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1.1 T) x = 0 :=
    (zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero p.1).mpr
      (mem_zeroMeanPressureSpace_iff.mp p.2)
  constructor
  · rintro ⟨hmom, hdiv⟩
    obtain ⟨alpha, ha⟩ := (calB0_zeroMean_iff_exists_alpha hOmega_pos u).mp hdiv
    exact ⟨alpha, hmom, ha, hp0⟩
  · rintro ⟨alpha, hmom, hdiv, _⟩
    exact ⟨hmom, (calB0_zeroMean_iff_exists_alpha hOmega_pos u).mpr ⟨alpha, hdiv⟩⟩

/-- Equivalence between **Method C1 Modification 1** and the standard Lagrange system. -/
theorem isMethodC1Modification1_iff_exists_standardLagrangeC1 {M : CutMesh2D}
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    (hOmega_pos : 0 < volume.real M.omega) {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Modification1 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      ∃ alpha : ℝ,
        IsStandardLagrangeC1 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p.1 alpha := by
  rw [isMethodC1Modification1_iff]
  simp_rw [isStandardLagrangeC1_iff]
  have hp0 : ∀ sigma : ℝ, ∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1.1 T) x = 0 :=
    (zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero p.1).mpr
      (mem_zeroMeanPressureSpace_iff.mp p.2)
  have heq := calB0_zeroMean_iff_exists_alpha (M := M) hOmega_pos (h := h) (tauB := tauB) u
  rw [pressureDegree_rt] at heq
  constructor
  · rintro ⟨hvort, hmom, hdiv⟩
    obtain ⟨alpha, ha⟩ := heq.mp hdiv
    exact ⟨alpha, hvort, hmom, ha, hp0⟩
  · rintro ⟨alpha, hvort, hmom, hdiv, _⟩
    exact ⟨hvort, hmom, heq.mpr ⟨alpha, hdiv⟩⟩

/-- Equivalence between repaired **Method C1 Modification 1** and repaired standard Lagrange. -/
theorem isMethodC1Modification1_repaired_iff_exists_standardLagrangeC1_repaired {M : CutMesh2D}
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    (hOmega_pos : 0 < volume.real M.omega) {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Modification1_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      ∃ alpha : ℝ, IsStandardLagrangeC1_repaired M hB h mu lambdaUn tauM tauC tauA tauB
        f g w u p.1 alpha := by
  rw [isMethodC1Modification1_repaired_iff]
  simp_rw [isStandardLagrangeC1_repaired_iff]
  have hp0 : ∀ sigma : ℝ, ∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1.1 T) x = 0 :=
    (zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero p.1).mpr
      (mem_zeroMeanPressureSpace_iff.mp p.2)
  have heq := calB0_zeroMean_iff_exists_alpha (M := M) hOmega_pos (h := h) (tauB := tauB) u
  rw [pressureDegree_rt] at heq
  constructor
  · rintro ⟨hvort, hmom, hdiv⟩
    obtain ⟨alpha, ha⟩ := heq.mp hdiv
    exact ⟨alpha, hvort, hmom, ha, hp0⟩
  · rintro ⟨alpha, hvort, hmom, hdiv, _⟩
    exact ⟨hvort, hmom, heq.mpr ⟨alpha, hdiv⟩⟩

private lemma discreteDiv_eq_const_of_calB0_zeroMean {M : CutMesh2D}
    (part : MacroElementPartition2D M) {h tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB)
    (hOmega_pos : 0 < volume.real M.omega) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam)
    (h0 : ∀ q : ZeroMeanPressureSpace M (pressureDegree fam k), calB0 M h tauB u q.1 = 0) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T =
      MvPolynomial.C (brokenOmegaIntegral (discreteDiv u) / volume.real M.omega) := by
  intro T hT
  have hdiv := active_discreteDiv_eq_neg_const_of_calB0_add_alpha part hh htau u
    (-brokenOmegaIntegral (discreteDiv u) / volume.real M.omega)
    (calB0_zeroMean_to_alpha hOmega_pos u h0) T hT
  have heq : -MvPolynomial.C (σ := Fin 2)
      (-brokenOmegaIntegral (discreteDiv u) / volume.real M.omega) =
      MvPolynomial.C (brokenOmegaIntegral (discreteDiv u) / volume.real M.omega) := by
    rw [← map_neg, neg_div, neg_neg]
  exact hdiv.trans heq

/-- Constant divergence error `\mathrm{div}\,\mathbf{u}_h = |\Omega|^{-1}\int_\Omega
\mathrm{div}\,\mathbf{u}_h` (`NumericalExample.tex:188`) for **Method NC Modification 1**
(under `hIBP`, this equals `bdryVelocityNormalFlux hB u / volume.real M.omega`). -/
theorem methodNCModification1_div_eq_const {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) (hOmega_pos : 0 < volume.real M.omega)
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hsol : IsMethodNCModification1 M hB h mu lambdaU lambdaT tauA tauB f g u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T =
      MvPolynomial.C (brokenOmegaIntegral (discreteDiv u) / volume.real M.omega) :=
  discreteDiv_eq_const_of_calB0_zeroMean part hh htau hOmega_pos u hsol.2

/-- Constant divergence error (`NumericalExample.tex:188`) for **Method C1 Modification 1**. -/
theorem methodC1Modification1_div_eq_const {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) (hOmega_pos : 0 < volume.real M.omega)
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k}
    (hsol : IsMethodC1Modification1 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T =
      MvPolynomial.C (brokenOmegaIntegral (discreteDiv u) / volume.real M.omega) := by
  have h0 : ∀ q : ZeroMeanPressureSpace M (pressureDegree .RT k), calB0 M h tauB u q.1 = 0 := by
    rw [pressureDegree_rt]; exact hsol.2.2
  exact discreteDiv_eq_const_of_calB0_zeroMean part hh htau hOmega_pos u h0

/-- Constant divergence error for repaired **Method C1 Modification 1**. -/
theorem methodC1Modification1Repaired_div_eq_const {M : CutMesh2D}
    (part : MacroElementPartition2D M) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) (hOmega_pos : 0 < volume.real M.omega)
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k}
    (hsol : IsMethodC1Modification1_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T =
      MvPolynomial.C (brokenOmegaIntegral (discreteDiv u) / volume.real M.omega) := by
  have h0 : ∀ q : ZeroMeanPressureSpace M (pressureDegree .RT k), calB0 M h tauB u q.1 = 0 := by
    rw [pressureDegree_rt]; exact hsol.2.2
  exact discreteDiv_eq_const_of_calB0_zeroMean part hh htau hOmega_pos u h0

/-! ### 2. Modification 2 and Pressure Stabilization (`Section 7.1.2`) -/

/-- **Modification 2** of **Method NC** (`NumericalExample.tex:185`): proposed spaces
`\mathbf{V}_{k,h}^0 \times Q_{\hat{k},h}` with standard pressure stabilization `s_p`. -/
def IsMethodNCModification2 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaU lambdaT tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (p : ZeroMeanPressureSpace M (pressureDegree fam k)) : Prop :=
  (∀ v : ZeroFluxVelocitySpace hB k fam,
    calA M hB h mu lambdaU lambdaT tauA u v.1 - formB M hB v.1 p.1 =
      rhsF M hB h mu lambdaU f g v.1) ∧
  (∀ q : BrokenPolySpace M (pressureDegree fam k), formB0 M u q + stabP M h tauB p.1 q = 0)

/-- Characterization lemma for `IsMethodNCModification2`. -/
lemma isMethodNCModification2_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCModification2 M hB h mu lambdaU lambdaT tauA tauB f g u p ↔
      (∀ v : ZeroFluxVelocitySpace hB k fam,
        calA M hB h mu lambdaU lambdaT tauA u v.1 - formB M hB v.1 p.1 =
          rhsF M hB h mu lambdaU f g v.1) ∧
      (∀ q : BrokenPolySpace M (pressureDegree fam k),
        formB0 M u q + stabP M h tauB p.1 q = 0) := Iff.rfl

/-- **Modification 2** of **Method C1** (`NumericalExample.tex:185`, literal `+` sign). -/
def IsMethodC1Modification2 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUn tauM tauC tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFluxVelocitySpace hB k .RT,
    formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - formB M hB v.1 p.1 =
      methodC1MomRhs M hB h lambdaUn f g v.1) ∧
  (∀ q : BrokenPolySpace M k, formB0 M u q + stabP M h tauB p.1 q = 0)

/-- Characterization lemma for `IsMethodC1Modification2`. -/
lemma isMethodC1Modification2_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Modification2 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFluxVelocitySpace hB k .RT,
        formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - formB M hB v.1 p.1 =
          methodC1MomRhs M hB h lambdaUn f g v.1) ∧
      (∀ q : BrokenPolySpace M k, formB0 M u q + stabP M h tauB p.1 q = 0) := Iff.rfl

/-- Case-1 repaired **Modification 2** of **Method C1** (`-` boundary sign). -/
def IsMethodC1Modification2_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUn tauM tauC tauA tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFluxVelocitySpace hB k .RT,
    formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - formB M hB v.1 p.1 =
      methodC1MomRhs M hB h lambdaUn f g v.1) ∧
  (∀ q : BrokenPolySpace M k, formB0 M u q + stabP M h tauB p.1 q = 0)

/-- Characterization lemma for `IsMethodC1Modification2_repaired`. -/
lemma isMethodC1Modification2_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1Modification2_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFluxVelocitySpace hB k .RT,
        formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - formB M hB v.1 p.1 =
          methodC1MomRhs M hB h lambdaUn f g v.1) ∧
      (∀ q : BrokenPolySpace M k, formB0 M u q + stabP M h tauB p.1 q = 0) := Iff.rfl

/-- **Modification 2** of **Method C2** (`NumericalExample.tex:502`): preserves Method C2 spaces
and exchanges only `s_b` with `s_p` (literal `+` sign). -/
def IsMethodC2Modification2 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu tauM tauC tauB tauXi : ℝ)
    (f g : Vec2 → Vec2) {k tildeK : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) (xi : BoundaryLagrangeSpace M tildeK) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT, formC M h tauC w v - formB0 M v p.1 +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
    ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
  (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) ∧
  (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
    stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x))

/-- Characterization lemma for `IsMethodC2Modification2`. -/
lemma isMethodC2Modification2_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB tauXi : ℝ}
    {f g : Vec2 → Vec2} {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK} :
    IsMethodC2Modification2 M hB h mu tauM tauC tauB tauXi f g w u p xi ↔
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
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := Iff.rfl

/-- Case-1 repaired **Modification 2** of **Method C2** (`-` boundary sign). -/
def IsMethodC2Modification2_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu tauM tauC tauB tauXi : ℝ) (f g : Vec2 → Vec2) {k tildeK : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : ZeroMeanPressureSpace M k)
    (xi : BoundaryLagrangeSpace M tildeK) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT, formC M h tauC w v - formB0 M v p.1 +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ evalPoly2 (xi.1 T) x)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) =
    ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) ∧
  (∀ q : ZeroMeanPressureSpace M k, formB0 M u q.1 + stabP M h tauB p.1 q.1 = 0) ∧
  (∀ chi : BoundaryLagrangeSpace M tildeK, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) -
    stabLagrange M h tauXi xi chi = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x))

/-- Characterization lemma for `IsMethodC2Modification2_repaired`. -/
lemma isMethodC2Modification2_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu tauM tauC tauB tauXi : ℝ} {f g : Vec2 → Vec2} {k tildeK : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    {xi : BoundaryLagrangeSpace M tildeK} :
    IsMethodC2Modification2_repaired M hB h mu tauM tauC tauB tauXi f g w u p xi ↔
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
          (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (chi.1 T) x)) := Iff.rfl

private lemma stabP_self_eq_zero_of_formB0_add_stabP {M : CutMesh2D} {h tauB : ℝ}
    {k deg : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam} (p : BrokenPolySpace M deg)
    (heq : formB0 M u p + stabP M h tauB p p = 0)
    (hdiv : ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0) :
    stabP M h tauB p p = 0 := by
  have hb0 : formB0 M u p = 0 := by
    rw [formB0_def]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    simp [hdiv T hT]
  linarith

private lemma brokenPolySpace_cast_val {M : CutMesh2D} {a b : ℕ} (hab : a = b)
    (x : BrokenPolySpace M a) : (hab ▸ x).1 = x.1 := by
  subst hab; rfl

/-- In **Method NC Modification 2**, pointwise divergence-freeness forces `s_p(p_h, p_h) = 0`. -/
theorem methodNCModification2_stabP_eq_zero_of_discreteDiv_eq_zero {M : CutMesh2D}
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hsol : IsMethodNCModification2 M hB h mu lambdaU lambdaT tauA tauB f g u p)
    (hdiv : ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0) :
    stabP M h tauB p.1 p.1 = 0 :=
  stabP_self_eq_zero_of_formB0_add_stabP p.1 (hsol.2 p.1) hdiv

/-- In **Method C1 Modification 2**, pointwise divergence-freeness forces `s_p(p_h, p_h) = 0`. -/
theorem methodC1Modification2_stabP_eq_zero_of_discreteDiv_eq_zero {M : CutMesh2D}
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k}
    (hsol : IsMethodC1Modification2 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p)
    (hdiv : ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0) :
    stabP M h tauB p.1 p.1 = 0 :=
  stabP_self_eq_zero_of_formB0_add_stabP p.1 (hsol.2.2 p.1) hdiv

/-- In **Method C2 Modification 2**, pointwise divergence-freeness forces `s_p(p_h, p_h) = 0`. -/
theorem methodC2Modification2_stabP_eq_zero_of_discreteDiv_eq_zero {M : CutMesh2D}
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB tauXi : ℝ}
    {f g : Vec2 → Vec2} {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK}
    (hsol : IsMethodC2Modification2 M hB h mu tauM tauC tauB tauXi f g w u p xi)
    (hdiv : ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0) :
    stabP M h tauB p.1 p.1 = 0 :=
  stabP_self_eq_zero_of_formB0_add_stabP p.1 (hsol.2.2.1 p) hdiv

/-- In repaired **Method C2 Modification 2**, pointwise divergence-freeness forces
`s_p(p_h, p_h) = 0`. -/
theorem methodC2Modification2Repaired_stabP_eq_zero_of_discreteDiv_eq_zero {M : CutMesh2D}
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu tauM tauC tauB tauXi : ℝ}
    {f g : Vec2 → Vec2} {k tildeK : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} {xi : BoundaryLagrangeSpace M tildeK}
    (hsol : IsMethodC2Modification2_repaired M hB h mu tauM tauC tauB tauXi f g w u p xi)
    (hdiv : ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0) :
    stabP M h tauB p.1 p.1 = 0 :=
  stabP_self_eq_zero_of_formB0_add_stabP p.1 (hsol.2.2.1 p) hdiv

/-- Divergence perturbation identity `\|\mathrm{div}\,\mathbf{u}_h\|_\Omega^2 =
-s_p(p_h, \mathrm{div}\,\mathbf{u}_h)` (`NumericalExample.tex:254`) for
**Method NC Modification 2**. -/
theorem methodNCModification2_div_norm_eq_neg_stabP {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaU lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hsol : IsMethodNCModification2 M hB h mu lambdaU lambdaT tauA tauB f g u p) :
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
      evalPoly2 ((discreteDiv u).1 T) x * evalPoly2 ((discreteDiv u).1 T) x) =
      -stabP M h tauB p.1 (discreteDiv u) := by
  have htest := hsol.2 (discreteDiv u)
  rw [formB0_discreteDiv_self] at htest
  linarith

/-- Divergence perturbation identity for **Method C1 Modification 2**. -/
theorem methodC1Modification2_div_norm_eq_neg_stabP {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    (hsol : IsMethodC1Modification2 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
      evalPoly2 ((discreteDiv u).1 T) x * evalPoly2 ((discreteDiv u).1 T) x) =
      -stabP M h tauB p.1 (pressureDegree_rt k ▸ discreteDiv u) := by
  have htest := hsol.2.2 (pressureDegree_rt k ▸ discreteDiv u)
  rw [formB0_def, brokenPolySpace_cast_val (pressureDegree_rt k)] at htest
  linarith

/-- Divergence perturbation identity for repaired **Method C1 Modification 2**. -/
theorem methodC1Modification2Repaired_div_norm_eq_neg_stabP {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    (hsol : IsMethodC1Modification2_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega,
      evalPoly2 ((discreteDiv u).1 T) x * evalPoly2 ((discreteDiv u).1 T) x) =
      -stabP M h tauB p.1 (pressureDegree_rt k ▸ discreteDiv u) := by
  have htest := hsol.2.2 (pressureDegree_rt k ▸ discreteDiv u)
  rw [formB0_def, brokenPolySpace_cast_val (pressureDegree_rt k)] at htest
  linarith

end Papers.arxiv_2304_14230
