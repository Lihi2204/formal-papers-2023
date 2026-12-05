module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v1), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Papers.arxiv_2307_04177.HarmonicOscillator
public import TauCeti.Geometry.Contact.Hamiltonian
public import TauCeti.Geometry.Contact.Jacobi
public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Lie.Interior

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Symplectic.Liouville.Radial

/-!
# The 2D Harmonic Oscillator: Scaling Reduction, Double Reduction, and Reconstruction

This module continues `Papers.«arxiv-2307.04177».HarmonicOscillator` and formalizes the scaling
reduction, double-reduction equivalence, and Section 7.2 trajectory reconstruction for the 2D
harmonic oscillator in Bravetti, Grillo, Marrero, and Padrón, *"Kirillov structures and reduction
of Hamiltonian systems by scaling and standard symmetries"* (`arXiv:2307.04177v1`), under standard
Lean axioms:

1. **Scaling reduction to the contact manifold `HOC = ℝ⁺ × ℝ × ℝ` (`ex:STQho`)**: scaling-adapted
   coordinates `(r, θ, r', θ') ↦ (ρ, θ, ρ', θ') = (r, θ, r'/r, θ')`, contact 1-form
   `η = ι^*(i_Δ ω_Q)` (`hoContactForm`), Reeb vector field `ℛ` (`reebVectorField_hoContactForm`),
   reduced Jacobi bracket `\label{JC}` (`jacobiBracket_neg_hoContactForm_apply`) together with a
   counterexample to the sign typo in `\label{BJ}` (`ho_jacobiBracket_bj_sign_counterexample`), and
   projected contact Hamiltonian dynamics `\label{p1}` (`hoContactHamiltonian`).
2. **Double reduction (`ex:2dho1`, `ex:2dho2`, Theorem 6.1)**: projected dynamics on `P` and `C`,
   twice-reduced Jacobi bracket `hoTwiceReducedJacobiBracket` (`\label{JC2}`, `\label{JC3}`),
   twice-reduced vector field `\label{12}`, and equivalence `ho_equivalence_reducedDynamics`.
3. **Section 7.2 reconstruction**: global energy-quotient diffeomorphism `hoEnergyQuotientDiffeo`
   and exact integral-curve reconstruction `hoReconstructCurve`
   (`isMIntegralCurveOn_hoReconstructCurve`).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Tangent calculus on `HOC = ℝ⁺ × ℝ × ℝ` -/

/-- Standard tangent basis vector `∂₁` (`∂_{ρ'}`) on `HOC`. -/
def ho3Basis₁ (c : HOC) : TangentSpace IHO3 c := ((1 : ℝ), (0 : ℝ), (0 : ℝ))
/-- Standard tangent basis vector `∂₂` (`∂_θ`) on `HOC`. -/
def ho3Basis₂ (c : HOC) : TangentSpace IHO3 c := ((0 : ℝ), (1 : ℝ), (0 : ℝ))
/-- Standard tangent basis vector `∂₃` (`∂_{θ'}`) on `HOC`. -/
def ho3Basis₃ (c : HOC) : TangentSpace IHO3 c := ((0 : ℝ), (0 : ℝ), (1 : ℝ))

/-- Coordinate equivalence `TangentSpace IHO3 c ≃ₗ[ℝ] ℝ × ℝ × ℝ`. -/
def ho3TangentEquiv (c : HOC) : TangentSpace IHO3 c ≃ₗ[ℝ] ℝ × ℝ × ℝ := LinearEquiv.refl ℝ _
/-- Coordinate tuple of a tangent vector on `HOC` in `ℝ × ℝ × ℝ`. -/
def ho3TangentCoords {c : HOC} (v : TangentSpace IHO3 c) : ℝ × ℝ × ℝ := ho3TangentEquiv c v

/-- Additivity of `ho3TangentCoords`. -/
@[simp] theorem ho3TangentCoords_add {c : HOC} (v w : TangentSpace IHO3 c) :
    ho3TangentCoords (v + w) = ho3TangentCoords v + ho3TangentCoords w :=
  (ho3TangentEquiv c).map_add v w
/-- Subtractivity of `ho3TangentCoords`. -/
@[simp] theorem ho3TangentCoords_sub {c : HOC} (v w : TangentSpace IHO3 c) :
    ho3TangentCoords (v - w) = ho3TangentCoords v - ho3TangentCoords w :=
  (ho3TangentEquiv c).map_sub v w
/-- Scalar homogeneity of `ho3TangentCoords`. -/
@[simp] theorem ho3TangentCoords_smul {c : HOC} (a : ℝ) (v : TangentSpace IHO3 c) :
    ho3TangentCoords (a • v) = a • ho3TangentCoords v := (ho3TangentEquiv c).map_smul a v
/-- Coordinates of the basis vector `ho3Basis₁ c`. -/
@[simp] theorem ho3TangentCoords_basis₁ (c : HOC) :
    ho3TangentCoords (ho3Basis₁ c) = (1, 0, 0) := by rfl
/-- Coordinates of the basis vector `ho3Basis₂ c`. -/
@[simp] theorem ho3TangentCoords_basis₂ (c : HOC) :
    ho3TangentCoords (ho3Basis₂ c) = (0, 1, 0) := by rfl
/-- Coordinates of the basis vector `ho3Basis₃ c`. -/
@[simp] theorem ho3TangentCoords_basis₃ (c : HOC) :
    ho3TangentCoords (ho3Basis₃ c) = (0, 0, 1) := by rfl

private theorem ho3Tangent_decomp {c : HOC} (v : TangentSpace IHO3 c) :
    v = (ho3TangentCoords v).1 • ho3Basis₁ c + (ho3TangentCoords v).2.1 • ho3Basis₂ c +
      (ho3TangentCoords v).2.2 • ho3Basis₃ c := by
  apply (ho3TangentEquiv c).injective; change ho3TangentCoords v = ho3TangentCoords _; ext <;> simp

private theorem mvfderiv_hoc_coord₂ (c : HOC) (w : TangentSpace IHO3 c) :
    mvfderiv IHO3 (fun x : HOC ↦ x.2.1) c w = w.2.1 := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv IHO3 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.snd) c w = w.2.1
  rw [mfderiv_comp c mdifferentiableAt_fst mdifferentiableAt_snd,
    ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]; rfl

private theorem mvfderiv_hoc_coord₃ (c : HOC) (w : TangentSpace IHO3 c) :
    mvfderiv IHO3 (fun x : HOC ↦ x.2.2) c w = w.2.2 := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv IHO3 𝓘(ℝ, ℝ) (Prod.snd ∘ Prod.snd) c w = w.2.2
  rw [mfderiv_comp c mdifferentiableAt_snd mdifferentiableAt_snd,
    ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl

/-! ### 2. Scaling reduction to contact manifold `C = ℝ⁺ × ℝ × ℝ` (`ex:STQho`) -/

/-- Scaling-adapted coordinates `(r, θ, r', θ') ↦ (ρ, θ, ρ', θ') = (r, θ, r'/r, θ')` on `HO4`
(`ex:STQho`). -/
def hoScaleCoordsDiffeo : HO4 ≃ₘ⟮IHO4, IHO4⟯ HO4 where
  toFun p := (p.1, p.2.1, p.2.2.1 * p.1⁻¹, p.2.2.2)
  invFun q := (q.1, q.2.1, q.2.2.1 * q.1, q.2.2.2)
  left_inv p := by ext <;> simp [mul_assoc]
  right_inv q := by ext <;> simp [mul_assoc]
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_ho4_θ.prodMk
    (((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).mul contMDiff_fst.inv).prodMk
      contMDiff_ho4_θ'))
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_ho4_θ.prodMk
    (((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).mul contMDiff_fst).prodMk
      contMDiff_ho4_θ'))

/-- Infinitesimal generator `Δ = (1/2)(r ∂_r + r' ∂_{r'})` of the scaling action (`ex:STQho`). -/
def hoScalingGenerator (p : HO4) : TangentSpace IHO4 p :=
  (2⁻¹ * p.1.val, (0, 2⁻¹ * p.2.2.1.val, 0))

/-- Action of `d(polarMap)` on the scaling generator `Δ`. -/
theorem mvfderiv_polarMap_scalingGenerator (p : HO4) :
    mvfderiv IHO4 polarMap p (hoScalingGenerator p) = (2⁻¹ : ℝ) • polarMap p := by
  have hc : ho4TangentCoords (hoScalingGenerator p) =
      (2⁻¹ * p.1.val, (0, 2⁻¹ * p.2.2.1.val, 0)) := ho4TangentCoords_eq _
  rw [mvfderiv_polarMap, polarMap_def, hc]
  simp only [Prod.smul_mk, smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ring

/-- Section inclusion `ι : HOC → HO4`, `(ρ', θ, θ') ↦ (1, θ, ρ', θ')` (`ex:STQho`). -/
def hoContactInclusion (c : HOC) : HO4 :=
  (1, c.2.1, c.1, c.2.2)

/-- `hoContactInclusion` is a global section of `hoScaleQuotient.proj`. -/
theorem hoScaleQuotient_proj_contactInclusion (c : HOC) :
    hoScaleQuotient.proj (hoContactInclusion c) = c := by
  ext <;> simp [hoContactInclusion]

/-- Smoothness of `hoContactInclusion`. -/
theorem contMDiff_hoContactInclusion : ContMDiff IHO3 IHO4 ∞ hoContactInclusion :=
  contMDiff_const.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))

private theorem mfderiv_hoContactInclusion (c : HOC) (v : TangentSpace IHO3 c) :
    mfderiv IHO3 IHO4 hoContactInclusion c v =
      (0, ((ho3TangentCoords v).2.1, (ho3TangentCoords v).1, (ho3TangentCoords v).2.2)) := by
  have h1 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun _ : HOC ↦ (1 : PosRealGroup)) := contMDiff_const
  have h2 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.2.1) := contMDiff_fst.comp contMDiff_snd
  have h3 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.1) := contMDiff_fst
  have h4 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.2.2) := contMDiff_snd.comp contMDiff_snd
  refine (mfderiv_prod2 (h1.mdifferentiable (by simp) c)
    ((h2.prodMk (h3.prodMk h4)).mdifferentiable (by simp) c) v).trans ?_
  refine Prod.ext (by rw [mfderiv_const]; rfl) ?_
  refine (mfderiv_prod3 (h2.mdifferentiable (by simp) c) (h3.mdifferentiable (by simp) c)
    (h4.mdifferentiable (by simp) c) v).trans (Prod.ext ?_ (Prod.ext (by rw [mfderiv_fst]; rfl) ?_))
  · change mfderiv IHO3 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.snd) c v = (ho3TangentCoords v).2.1
    rw [mfderiv_comp c mdifferentiableAt_fst mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]; rfl
  · change mfderiv IHO3 𝓘(ℝ, ℝ) (Prod.snd ∘ Prod.snd) c v = (ho3TangentCoords v).2.2
    rw [mfderiv_comp c mdifferentiableAt_snd mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl

/-- **Reduced contact 1-form `η = ι^*(i_Δ ω_Q)` on `C = ℝ⁺ × ℝ × ℝ`** (`ex:STQho`). -/
def hoContactForm : SmoothForm IHO3 HOC ℝ 1 :=
  SmoothForm.mpullback (polarMap ∘ hoContactInclusion)
    (contMDiff_polarMap.comp contMDiff_hoContactInclusion) canonicalSymplecticR4.radialPrimitive

/-- Pullback identity `η = ι^*(i_Δ ω_Q)` (`ex:STQho`). -/
theorem hoContactForm_eq_mpullback_interior :
    hoContactForm.1 =
      TauCeti.mpullback IHO3 IHO4 hoContactInclusion
        (RoughForm.interior hoScalingGenerator hoSymplecticForm.1) := by
  ext c v
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  rw [hoContactForm, SmoothForm.mpullback_apply, TauCeti.mpullback_apply, RoughForm.interior_apply]
  have hvec1 : (fun i : Fin 1 ↦ mfderiv IHO3 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
      (polarMap ∘ hoContactInclusion) c (![w] i)) =
      ![mfderiv IHO3 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMap ∘ hoContactInclusion) c w] := by
    ext i; fin_cases i; rfl
  have hvec2 : (fun i : Fin 1 ↦ mfderiv IHO3 IHO4 hoContactInclusion c (![w] i)) =
      ![mfderiv IHO3 IHO4 hoContactInclusion c w] := by ext i; fin_cases i; rfl
  rw [hvec1, hvec2, ← SmoothBundleForm.eval₂_apply, hoSymplecticForm_def,
    SmoothForm.eval₂_mpullback, canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq,
    mvfderiv_polarMap_scalingGenerator, canonicalSymplecticR4.radialPrimitive_apply]
  have hc := mvfderiv_comp_apply c
    (contMDiff_polarMap.mdifferentiable (by simp) _)
    (contMDiff_hoContactInclusion.mdifferentiable (by simp) c) w
  have hm : (mfderiv IHO3 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMap ∘ hoContactInclusion) c w :
      (ℝ × ℝ) × (ℝ × ℝ)) = mvfderiv IHO3 (polarMap ∘ hoContactInclusion) c w := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
  change 2⁻¹ * canonicalSymplecticR4 (polarMap (hoContactInclusion c))
      (mfderiv IHO3 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMap ∘ hoContactInclusion) c w) = _
  rw [hm, hc, canonicalSymplecticR4_apply, canonicalSymplecticR4_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Coordinate formula `η = (1/2)(cos(θ - θ') dρ' + ρ' sin(θ - θ')(dθ + dθ'))` (`ex:STQho`). -/
theorem hoContactForm_apply (c : HOC) (v : TangentSpace IHO3 c) :
    hoContactForm.1 c ![v] =
      2⁻¹ * (Real.cos (c.2.1 - c.2.2) * (ho3TangentCoords v).1 +
        c.1.val * Real.sin (c.2.1 - c.2.2) *
          ((ho3TangentCoords v).2.1 + (ho3TangentCoords v).2.2)) := by
  rw [hoContactForm, SmoothForm.mpullback_apply]
  have hvec : (fun i : Fin 1 ↦ mfderiv IHO3 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
      (polarMap ∘ hoContactInclusion) c (![v] i)) =
      ![mfderiv IHO3 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMap ∘ hoContactInclusion) c v] := by
    ext i; fin_cases i; rfl
  rw [hvec, canonicalSymplecticR4.radialPrimitive_apply]
  have hc := mvfderiv_comp_apply c
    (contMDiff_polarMap.mdifferentiable (by simp) _)
    (contMDiff_hoContactInclusion.mdifferentiable (by simp) c) v
  have hm : (mfderiv IHO3 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMap ∘ hoContactInclusion) c v :
      (ℝ × ℝ) × (ℝ × ℝ)) = mvfderiv IHO3 (polarMap ∘ hoContactInclusion) c v := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
  have hdp := mvfderiv_polarMap (hoContactInclusion c) (mfderiv IHO3 IHO4 hoContactInclusion c v)
  have htc : ho4TangentCoords (mfderiv IHO3 IHO4 hoContactInclusion c v) =
      (0, ((ho3TangentCoords v).2.1, (ho3TangentCoords v).1, (ho3TangentCoords v).2.2)) :=
    (ho4TangentCoords_eq _).trans (mfderiv_hoContactInclusion c v)
  rw [htc] at hdp
  change 2⁻¹ * canonicalSymplecticR4 (polarMap (hoContactInclusion c))
      (mfderiv IHO3 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMap ∘ hoContactInclusion) c v) = _
  rw [hm, hc, hdp, polarMap_def, canonicalSymplecticR4_apply]
  simp only [hoContactInclusion, PosRealGroup.val_one, one_mul, Real.cos_sub, Real.sin_sub]
  ring

/-- Exterior derivative `dη = sin(θ - θ') dρ' ∧ dθ + ρ' cos(θ - θ') dθ ∧ dθ'`. -/
theorem mextDeriv_hoContactForm_apply (c : HOC) (v w : TangentSpace IHO3 c) :
    mextDeriv hoContactForm.1 c ![v, w] =
      Real.sin (c.2.1 - c.2.2) *
          ((ho3TangentCoords v).1 * (ho3TangentCoords w).2.1 -
            (ho3TangentCoords w).1 * (ho3TangentCoords v).2.1) +
        c.1.val * Real.cos (c.2.1 - c.2.2) *
          ((ho3TangentCoords v).2.1 * (ho3TangentCoords w).2.2 -
            (ho3TangentCoords w).2.1 * (ho3TangentCoords v).2.2) := by
  have hd : mextDeriv hoContactForm.1 =
      (SmoothForm.mpullback (polarMap ∘ hoContactInclusion)
        (contMDiff_polarMap.comp contMDiff_hoContactInclusion)
        canonicalSymplecticR4.constSmooth).1 := by
    have h0 := congrArg Subtype.val (SmoothForm.mextDerivₗ_mpullback (polarMap ∘ hoContactInclusion)
      (contMDiff_polarMap.comp contMDiff_hoContactInclusion) 1
      canonicalSymplecticR4.radialPrimitive)
    simpa only [hoContactForm, mextDerivₗ_apply, SmoothForm.coe_mpullback,
      canonicalSymplecticR4.mextDeriv_radialPrimitive] using h0
  rw [hd, ← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback,
    canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq, canonicalSymplecticR4_apply]
  have hcv := mvfderiv_comp_apply c
    (contMDiff_polarMap.mdifferentiable (by simp) _)
    (contMDiff_hoContactInclusion.mdifferentiable (by simp) c) v
  have hcw := mvfderiv_comp_apply c
    (contMDiff_polarMap.mdifferentiable (by simp) _)
    (contMDiff_hoContactInclusion.mdifferentiable (by simp) c) w
  have hdpv := mvfderiv_polarMap (hoContactInclusion c) (mfderiv IHO3 IHO4 hoContactInclusion c v)
  have hdpw := mvfderiv_polarMap (hoContactInclusion c) (mfderiv IHO3 IHO4 hoContactInclusion c w)
  have htcv : ho4TangentCoords (mfderiv IHO3 IHO4 hoContactInclusion c v) =
      (0, ((ho3TangentCoords v).2.1, (ho3TangentCoords v).1, (ho3TangentCoords v).2.2)) :=
    (ho4TangentCoords_eq _).trans (mfderiv_hoContactInclusion c v)
  have htcw : ho4TangentCoords (mfderiv IHO3 IHO4 hoContactInclusion c w) =
      (0, ((ho3TangentCoords w).2.1, (ho3TangentCoords w).1, (ho3TangentCoords w).2.2)) :=
    (ho4TangentCoords_eq _).trans (mfderiv_hoContactInclusion c w)
  rw [htcv] at hdpv; rw [htcw] at hdpw
  rw [hcv, hcw, hdpv, hdpw]
  simp only [hoContactInclusion, PosRealGroup.val_one, one_mul, Real.cos_sub, Real.sin_sub]
  ring

private def hoReebCandidate (c : HOC) : TangentSpace IHO3 c :=
  (2 * Real.cos (c.2.1 - c.2.2), (0, 2 * Real.sin (c.2.1 - c.2.2) / c.1.val))

private theorem hoContactForm_reebCandidate (c : HOC) :
    hoContactForm.1 c ![hoReebCandidate c] = 1 := by
  have hc : ho3TangentCoords (hoReebCandidate c) =
      (2 * Real.cos (c.2.1 - c.2.2), (0, 2 * Real.sin (c.2.1 - c.2.2) / c.1.val)) := rfl
  rw [hoContactForm_apply, hc]
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  have hcs : Real.cos (c.2.1 - c.2.2) ^ 2 + Real.sin (c.2.1 - c.2.2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  field_simp [hr]; linear_combination 2 * hcs

private theorem mextDeriv_hoContactForm_reebCandidate (c : HOC) (w : TangentSpace IHO3 c) :
    mextDeriv hoContactForm.1 c ![hoReebCandidate c, w] = 0 := by
  have hc : ho3TangentCoords (hoReebCandidate c) =
      (2 * Real.cos (c.2.1 - c.2.2), (0, 2 * Real.sin (c.2.1 - c.2.2) / c.1.val)) := rfl
  rw [mextDeriv_hoContactForm_apply, hc]
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  field_simp [hr]; ring

/-- `hoContactForm` is a genuine contact 1-form on `HOC = ℝ⁺ × ℝ × ℝ` (`ex:STQho`). -/
theorem isContactForm_hoContactForm : hoContactForm.IsContactForm := by
  rw [SmoothForm.isContactForm_iff]
  intro c
  refine ⟨⟨hoReebCandidate c, by rw [hoContactForm_reebCandidate]; exact one_ne_zero⟩, ?_⟩
  intro v hv hdeg
  have hall : ∀ u : TangentSpace IHO3 c, mextDeriv hoContactForm.1 c ![v, u] = 0 := by
    intro u
    let w : TangentSpace IHO3 c := u - hoContactForm.1 c ![u] • hoReebCandidate c
    have hw : hoContactForm.1 c ![w] = 0 := by
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec]
      simp only [w, map_sub, map_smul, SmoothForm.degreeOneEquiv_apply_apply_vec,
        hoContactForm_reebCandidate, smul_eq_mul, mul_one, sub_self]
    have hvw := hdeg w hw
    rw [mextDeriv_hoContactForm_apply] at hvw ⊢
    have hvr := mextDeriv_hoContactForm_reebCandidate c v
    rw [mextDeriv_apply_swap, mextDeriv_hoContactForm_apply] at hvr
    simp only [w, ho3TangentCoords_sub, ho3TangentCoords_smul, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hvw
    linear_combination hvw - hoContactForm.1 c ![u] * hvr
  have h1 := hall (ho3Basis₁ c); have h2 := hall (ho3Basis₂ c); have h3 := hall (ho3Basis₃ c)
  rw [mextDeriv_hoContactForm_apply] at h1 h2 h3; rw [hoContactForm_apply] at hv
  simp only [ho3TangentCoords_basis₁, ho3TangentCoords_basis₂, ho3TangentCoords_basis₃,
    mul_one, mul_zero, zero_sub] at h1 h2 h3
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  have hcs : Real.cos (c.2.1 - c.2.2) ^ 2 + Real.sin (c.2.1 - c.2.2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hvθ : (ho3TangentCoords v).2.1 = 0 := by
    have hsq : (Real.cos (c.2.1 - c.2.2) ^ 2 + Real.sin (c.2.1 - c.2.2) ^ 2) *
        (ho3TangentCoords v).2.1 = 0 := by
      have h3' : Real.cos (c.2.1 - c.2.2) * (ho3TangentCoords v).2.1 = 0 :=
        (mul_eq_zero.mp (by linear_combination h3)).resolve_left hr
      linear_combination Real.cos (c.2.1 - c.2.2) * h3' - Real.sin (c.2.1 - c.2.2) * h1
    rwa [hcs, one_mul] at hsq
  have hv1 : (ho3TangentCoords v).1 = 0 := by
    have hsq : (Real.cos (c.2.1 - c.2.2) ^ 2 + Real.sin (c.2.1 - c.2.2) ^ 2) *
        (ho3TangentCoords v).1 = 0 := by
      linear_combination 2 * Real.cos (c.2.1 - c.2.2) * hv + Real.sin (c.2.1 - c.2.2) * h2 -
        c.1.val * Real.sin (c.2.1 - c.2.2) * Real.cos (c.2.1 - c.2.2) * hvθ
    rwa [hcs, one_mul] at hsq
  have hv2 : (ho3TangentCoords v).2.2 = 0 := by
    have hprod : c.1.val * (Real.cos (c.2.1 - c.2.2) ^ 2 + Real.sin (c.2.1 - c.2.2) ^ 2) *
        (ho3TangentCoords v).2.2 = 0 := by
      linear_combination 2 * Real.sin (c.2.1 - c.2.2) * hv - Real.cos (c.2.1 - c.2.2) * h2 -
        c.1.val * Real.sin (c.2.1 - c.2.2) ^ 2 * hvθ
    rw [hcs, mul_one] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hr
  apply (ho3TangentEquiv c).injective
  exact Prod.ext hv1 (Prod.ext hvθ hv2)

/-- **Reeb vector field `ℛ = 2 cos(θ - θ') ∂_{ρ'} + (2 sin(θ - θ') / ρ') ∂_{θ'}`** (`ex:STQho`).
-/
theorem reebVectorField_hoContactForm (c : HOC) :
    hoContactForm.reebVectorField c =
      (2 * Real.cos (c.2.1 - c.2.2), (0, 2 * Real.sin (c.2.1 - c.2.2) / c.1.val)) :=
  (isContactForm_hoContactForm.eq_reebVectorField_iff_kerDistribution.2
    ⟨hoContactForm_reebCandidate c, fun w _ ↦ mextDeriv_hoContactForm_reebCandidate c w⟩).symm

/-- Exact coordinate formula for `hoContactForm.contactHamiltonianVectorField h` (`ex:STQho`). -/
theorem contactHamiltonianVectorField_hoContactForm_apply {h : HOC → ℝ} {c : HOC} :
    hoContactForm.contactHamiltonianVectorField h c =
      (2 * h c * Real.cos (c.2.1 - c.2.2) -
          Real.sin (c.2.1 - c.2.2) * mvfderiv IHO3 h c (ho3Basis₂ c) +
          Real.sin (c.2.1 - c.2.2) * mvfderiv IHO3 h c (ho3Basis₃ c),
       (Real.sin (c.2.1 - c.2.2) * mvfderiv IHO3 h c (ho3Basis₁ c) -
          (Real.cos (c.2.1 - c.2.2) / c.1.val) * mvfderiv IHO3 h c (ho3Basis₃ c),
        (2 * h c * Real.sin (c.2.1 - c.2.2) / c.1.val) -
          Real.sin (c.2.1 - c.2.2) * mvfderiv IHO3 h c (ho3Basis₁ c) +
          (Real.cos (c.2.1 - c.2.2) / c.1.val) * mvfderiv IHO3 h c (ho3Basis₂ c))) := by
  let X₀ : TangentSpace IHO3 c :=
    (2 * h c * Real.cos (c.2.1 - c.2.2) -
        Real.sin (c.2.1 - c.2.2) * mvfderiv IHO3 h c (ho3Basis₂ c) +
        Real.sin (c.2.1 - c.2.2) * mvfderiv IHO3 h c (ho3Basis₃ c),
     (Real.sin (c.2.1 - c.2.2) * mvfderiv IHO3 h c (ho3Basis₁ c) -
        (Real.cos (c.2.1 - c.2.2) / c.1.val) * mvfderiv IHO3 h c (ho3Basis₃ c),
      (2 * h c * Real.sin (c.2.1 - c.2.2) / c.1.val) -
        Real.sin (c.2.1 - c.2.2) * mvfderiv IHO3 h c (ho3Basis₁ c) +
        (Real.cos (c.2.1 - c.2.2) / c.1.val) * mvfderiv IHO3 h c (ho3Basis₂ c)))
  have hX₀ : ho3TangentCoords X₀ = X₀ := rfl
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  have hcs : Real.cos (c.2.1 - c.2.2) ^ 2 + Real.sin (c.2.1 - c.2.2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h1 : hoContactForm.1 c ![X₀] = h c := by
    rw [hoContactForm_apply, hX₀]; dsimp only [X₀]
    field_simp [hr]; linear_combination 2 * h c * hcs
  have h2 : ∀ v : TangentSpace IHO3 c, mextDeriv hoContactForm.1 c ![X₀, v] =
      mvfderiv IHO3 h c (hoContactForm.reebVectorField c) * hoContactForm.1 c ![v] -
        mvfderiv IHO3 h c v := by
    intro v
    have hdv : mvfderiv IHO3 h c v =
        (ho3TangentCoords v).1 * mvfderiv IHO3 h c (ho3Basis₁ c) +
          (ho3TangentCoords v).2.1 * mvfderiv IHO3 h c (ho3Basis₂ c) +
          (ho3TangentCoords v).2.2 * mvfderiv IHO3 h c (ho3Basis₃ c) := by
      conv_lhs => rw [ho3Tangent_decomp v]
      simp only [map_add, map_smul, smul_eq_mul]
    have hdR : mvfderiv IHO3 h c (hoContactForm.reebVectorField c) =
        2 * Real.cos (c.2.1 - c.2.2) * mvfderiv IHO3 h c (ho3Basis₁ c) +
          (2 * Real.sin (c.2.1 - c.2.2) / c.1.val) * mvfderiv IHO3 h c (ho3Basis₃ c) := by
      have hR_dec : hoContactForm.reebVectorField c =
          (2 * Real.cos (c.2.1 - c.2.2)) • ho3Basis₁ c +
            (2 * Real.sin (c.2.1 - c.2.2) / c.1.val) • ho3Basis₃ c := by
        apply (ho3TangentEquiv c).injective
        change ho3TangentCoords (hoContactForm.reebVectorField c) = ho3TangentCoords _
        have hRc : ho3TangentCoords (hoContactForm.reebVectorField c) =
            (2 * Real.cos (c.2.1 - c.2.2), (0, 2 * Real.sin (c.2.1 - c.2.2) / c.1.val)) :=
          congrArg ho3TangentCoords (reebVectorField_hoContactForm c)
        rw [hRc, ho3TangentCoords_add, ho3TangentCoords_smul, ho3TangentCoords_smul,
          ho3TangentCoords_basis₁, ho3TangentCoords_basis₃]
        ext <;> simp
      rw [hR_dec]; simp only [map_add, map_smul, smul_eq_mul]
    rw [mextDeriv_hoContactForm_apply, hoContactForm_apply, hX₀, hdv, hdR]; dsimp only [X₀]
    field_simp [hr]
    linear_combination
      c.1.val * (-(ho3TangentCoords v).1 * mvfderiv IHO3 h c (ho3Basis₁ c) -
        (ho3TangentCoords v).2.1 * mvfderiv IHO3 h c (ho3Basis₂ c) -
        (ho3TangentCoords v).2.2 * mvfderiv IHO3 h c (ho3Basis₃ c)) * hcs
  have hcf : hoContactForm.contactFlat c X₀ =
      (h c + mvfderiv IHO3 h c (hoContactForm.reebVectorField c)) •
        SmoothForm.degreeOneEquiv hoContactForm c - mvfderiv IHO3 h c := by
    ext v
    simp only [SmoothForm.contactFlat_apply, h1, h2 v, SmoothForm.degreeOneEquiv_apply_apply_vec,
      sub_apply, smul_apply, smul_eq_mul]
    ring
  exact (isContactForm_hoContactForm.isInvertible_contactFlat c).injective
    ((isContactForm_hoContactForm.contactFlat_contactHamiltonianVectorField h c).trans hcf.symm)

private theorem contactHamiltonianVectorField_neg_hoContactForm (h : HOC → ℝ) (c : HOC) :
    (-hoContactForm).contactHamiltonianVectorField h c =
      -hoContactForm.contactHamiltonianVectorField h c := by
  have hneg : (-hoContactForm).IsContactForm :=
    SmoothForm.isContactForm_neg_iff.2 isContactForm_hoContactForm
  have hcf : (-hoContactForm).contactFlat c (-hoContactForm.contactHamiltonianVectorField h c) =
      (h c + mvfderiv IHO3 h c ((-hoContactForm).reebVectorField c)) •
        SmoothForm.degreeOneEquiv (-hoContactForm) c - mvfderiv IHO3 h c := by
    ext v
    have h1 := isContactForm_hoContactForm.apply_contactHamiltonianVectorField h c
    have h2 := isContactForm_hoContactForm.mextDeriv_contactHamiltonianVectorField_left h c v
    have hR := isContactForm_hoContactForm.reebVectorField_neg c
    have hα : (-hoContactForm).1 c ![hoContactForm.contactHamiltonianVectorField h c] =
        -hoContactForm.1 c ![hoContactForm.contactHamiltonianVectorField h c] := rfl
    have hαv : (-hoContactForm).1 c ![v] = -hoContactForm.1 c ![v] := rfl
    have hdegv : (SmoothForm.degreeOneEquiv (-hoContactForm) c) v = -hoContactForm.1 c ![v] := by
      rw [SmoothForm.degreeOneEquiv_apply_apply_vec]; exact hαv
    have hαn : (-hoContactForm).1 c ![-hoContactForm.contactHamiltonianVectorField h c] =
        -(-hoContactForm).1 c ![hoContactForm.contactHamiltonianVectorField h c] := by
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_neg,
        SmoothForm.degreeOneEquiv_apply_apply_vec]
    have hd1 : mextDeriv (-hoContactForm).1 c
          ![-hoContactForm.contactHamiltonianVectorField h c, v] =
        mextDeriv hoContactForm.1 c ![hoContactForm.contactHamiltonianVectorField h c, v] := by
      have hm : mextDeriv (-hoContactForm).1 = -mextDeriv hoContactForm.1 := by
        rw [show (-hoContactForm).1 = -hoContactForm.1 from rfl, mextDeriv_neg]
      rw [hm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
        SmoothForm.mextDeriv_eq_bilinFormAt, map_neg, LinearMap.neg_apply, neg_neg,
        ← SmoothForm.mextDeriv_eq_bilinFormAt]
    rw [SmoothForm.contactFlat_apply]
    simp only [sub_apply, smul_apply, smul_eq_mul, hR, hαn, hα, hαv, h1, hd1, h2]
    rw [hdegv, map_neg]; ring
  exact (hneg.isInvertible_contactFlat c).injective
    ((hneg.contactFlat_contactHamiltonianVectorField h c).trans hcf.symm)

/-- **Jacobi bracket of `-η` on `HOC`** (`ex:STQho`, `\label{JC}`; note `\label{BJ}` has a `+`
sign typo on the final `(cos(θ - θ') / ρ') (∂_θ h₁ ∂_{θ'} h₂ - ∂_{θ'} h₁ ∂_θ h₂)` term). -/
theorem jacobiBracket_neg_hoContactForm_apply (h₁ h₂ : HOC → ℝ) (c : HOC) :
    (-hoContactForm).jacobiBracket h₁ h₂ c =
      -2 * Real.cos (c.2.1 - c.2.2) *
          (h₁ c * mvfderiv IHO3 h₂ c (ho3Basis₁ c) - h₂ c * mvfderiv IHO3 h₁ c (ho3Basis₁ c)) -
        (2 * Real.sin (c.2.1 - c.2.2) / c.1.val) *
          (h₁ c * mvfderiv IHO3 h₂ c (ho3Basis₃ c) - h₂ c * mvfderiv IHO3 h₁ c (ho3Basis₃ c)) +
        Real.sin (c.2.1 - c.2.2) *
          (mvfderiv IHO3 h₁ c (ho3Basis₁ c) * mvfderiv IHO3 h₂ c (ho3Basis₃ c) -
            mvfderiv IHO3 h₁ c (ho3Basis₃ c) * mvfderiv IHO3 h₂ c (ho3Basis₁ c)) -
        Real.sin (c.2.1 - c.2.2) *
          (mvfderiv IHO3 h₁ c (ho3Basis₁ c) * mvfderiv IHO3 h₂ c (ho3Basis₂ c) -
            mvfderiv IHO3 h₁ c (ho3Basis₂ c) * mvfderiv IHO3 h₂ c (ho3Basis₁ c)) -
        (Real.cos (c.2.1 - c.2.2) / c.1.val) *
          (mvfderiv IHO3 h₁ c (ho3Basis₂ c) * mvfderiv IHO3 h₂ c (ho3Basis₃ c) -
            mvfderiv IHO3 h₁ c (ho3Basis₃ c) * mvfderiv IHO3 h₂ c (ho3Basis₂ c)) := by
  have hneg : (-hoContactForm).IsContactForm :=
    SmoothForm.isContactForm_neg_iff.2 isContactForm_hoContactForm
  rw [hneg.jacobiBracket_eq_mvfderiv, contactHamiltonianVectorField_neg_hoContactForm,
    isContactForm_hoContactForm.reebVectorField_neg, map_neg, map_neg]
  set X := hoContactForm.contactHamiltonianVectorField h₁ c
  set R := hoContactForm.reebVectorField c
  conv_lhs => rw [ho3Tangent_decomp X, ho3Tangent_decomp R]
  have hmk : ∀ a b d : ℝ,
      ho3TangentCoords (c := c) ((a, b, d) : TangentSpace IHO3 c) = (a, b, d) := fun _ _ _ ↦ rfl
  simp only [map_add, map_smul, smul_eq_mul, X, R,
    contactHamiltonianVectorField_hoContactForm_apply, reebVectorField_hoContactForm, hmk]
  ring

/-- Counterexample at `c₀ = (1, 0, 0)` with `h₁(ρ', θ, θ') = θ` and `h₂(ρ', θ, θ') = θ'`:
`(-hoContactForm).jacobiBracket h₁ h₂ c₀ = -1` (matching `\label{JC}`), whereas the
`+ (cos(θ - θ') / ρ') (∂_θ h₁ ∂_{θ'} h₂ - ∂_{θ'} h₁ ∂_θ h₂)` formula of `\label{BJ}` evaluates
to `+1 ≠ -1`. -/
theorem ho_jacobiBracket_bj_sign_counterexample :
    let c₀ : HOC := (⟨1, one_pos⟩, 0, 0)
    let h₁ : HOC → ℝ := fun c ↦ c.2.1; let h₂ : HOC → ℝ := fun c ↦ c.2.2
    let d := fun (h : HOC → ℝ) (v : TangentSpace IHO3 c₀) ↦ mvfderiv IHO3 h c₀ v
    let bj : ℝ :=
      -2 * Real.cos (c₀.2.1 - c₀.2.2) * (h₁ c₀ * d h₂ (ho3Basis₁ c₀) - h₂ c₀ * d h₁ (ho3Basis₁ c₀))
        - (2 * Real.sin (c₀.2.1 - c₀.2.2) / c₀.1.val) *
          (h₁ c₀ * d h₂ (ho3Basis₃ c₀) - h₂ c₀ * d h₁ (ho3Basis₃ c₀))
        + Real.sin (c₀.2.1 - c₀.2.2) *
          (d h₁ (ho3Basis₁ c₀) * d h₂ (ho3Basis₃ c₀) - d h₁ (ho3Basis₃ c₀) * d h₂ (ho3Basis₁ c₀))
        - Real.sin (c₀.2.1 - c₀.2.2) *
          (d h₁ (ho3Basis₁ c₀) * d h₂ (ho3Basis₂ c₀) - d h₁ (ho3Basis₂ c₀) * d h₂ (ho3Basis₁ c₀))
        + (Real.cos (c₀.2.1 - c₀.2.2) / c₀.1.val) *
          (d h₁ (ho3Basis₂ c₀) * d h₂ (ho3Basis₃ c₀) - d h₁ (ho3Basis₃ c₀) * d h₂ (ho3Basis₂ c₀))
    (-hoContactForm).jacobiBracket h₁ h₂ c₀ = -1 ∧ bj = 1 ∧
      (-hoContactForm).jacobiBracket h₁ h₂ c₀ ≠ bj := by
  extract_lets c₀ h₁ h₂ d bj
  rw [jacobiBracket_neg_hoContactForm_apply]
  have hd₁ : ∀ w, mvfderiv IHO3 h₁ c₀ w = (ho3TangentCoords w).2.1 := mvfderiv_hoc_coord₂ c₀
  have hd₂ : ∀ w, mvfderiv IHO3 h₂ c₀ w = (ho3TangentCoords w).2.2 := mvfderiv_hoc_coord₃ c₀
  simp only [d, hd₁, hd₂, ho3TangentCoords_basis₁, ho3TangentCoords_basis₂, ho3TangentCoords_basis₃,
    c₀, h₁, h₂, bj, sub_self, Real.cos_zero, Real.sin_zero]
  norm_num

/-- Reduced contact Hamiltonian `h_H(ρ', θ, θ') = (1 + ρ'²)/2` on `HOC` (`ex:STQho`). -/
def hoContactHamiltonian : C^∞⟮IHO3, HOC; ℝ⟯ :=
  ⟨fun c ↦ (1 + c.1.val ^ 2) / 2,
   ((contMDiff_const.add ((PosRealGroup.contMDiff_val.comp contMDiff_fst).pow 2)).div_const 2)⟩

/-- Pointwise evaluation of `hoContactHamiltonian`. -/
@[simp] theorem hoContactHamiltonian_apply (c : HOC) :
    hoContactHamiltonian c = (1 + c.1.val ^ 2) / 2 := by rfl

/-- **Contact Hamiltonian vector field `X_{h_H}^η` (`ex:STQho`, `\label{p1}`)**:
`(1 + ρ'²) cos(θ - θ') ∂_{ρ'} + ρ' sin(θ - θ') ∂_θ + (sin(θ - θ') / ρ') ∂_{θ'}`. -/
theorem contactHamiltonianVectorField_hoContactHamiltonian (c : HOC) :
    hoContactForm.contactHamiltonianVectorField hoContactHamiltonian c =
      ((1 + c.1.val ^ 2) * Real.cos (c.2.1 - c.2.2),
       (c.1.val * Real.sin (c.2.1 - c.2.2), Real.sin (c.2.1 - c.2.2) / c.1.val)) := by
  have hd : ∀ w : TangentSpace IHO3 c,
      mvfderiv IHO3 hoContactHamiltonian c w = c.1.val * (ho3TangentCoords w).1 := by
    intro w
    have hv := mvfderiv_real_comp (g := fun x : ℝ ↦ (1 + x ^ 2) / 2)
      (f := fun x : HOC ↦ x.1.val)
      (by simpa using ((hasDerivAt_id c.1.val).pow 2 |>.const_add 1 |>.div_const 2))
      ((PosRealGroup.contMDiff_val.comp contMDiff_fst).mdifferentiable (by simp) c) w
    have hfst : mvfderiv IHO3 (fun x : HOC ↦ x.1.val) c w = (ho3TangentCoords w).1 :=
      (TauCeti.mvfderiv_comp_fst_apply PosRealGroup.val c w).trans (mvfderiv_posRealVal c.1 w.1)
    change mvfderiv IHO3 (fun x : HOC ↦ (1 + x.1.val ^ 2) / 2) c w = _
    rw [hv, hfst]
  rw [contactHamiltonianVectorField_hoContactForm_apply, hd, hd, hd]
  simp only [hoContactHamiltonian_apply, ho3TangentCoords_basis₁, ho3TangentCoords_basis₂,
    ho3TangentCoords_basis₃, mul_one, mul_zero, sub_zero, add_zero]
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
  field_simp [hr]; ring

private theorem mvfderiv_posRealComp {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] {f : M → PosRealGroup} {x : M}
    (hf : MDifferentiableAt IM 𝓘(ℝ, ℝ) f x) (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ (f y).val) x v = (mfderiv IM 𝓘(ℝ, ℝ) f x v : ℝ) :=
  (mvfderiv_comp_apply x (PosRealGroup.contMDiff_val.mdifferentiable (by simp) _) hf v).trans
    (mvfderiv_posRealVal (f x) _)

private theorem mfderiv_hoScaleQuotient_proj (p : HO4) (v : TangentSpace IHO4 p) :
    mfderiv IHO4 IHO3 hoScaleQuotient.proj p v =
      (mvfderiv IHO4 (fun q : HO4 ↦ q.2.2.1.val * (q.1.val)⁻¹) p v,
       ((ho4TangentCoords v).2.1, (ho4TangentCoords v).2.2.2)) := by
  rw [hoScaleQuotient_proj_def]
  have h1 : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun q : HO4 ↦ q.2.2.1 * q.1⁻¹) :=
    (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).mul contMDiff_fst.inv
  have h1e : mfderiv IHO4 𝓘(ℝ, ℝ) (fun q : HO4 ↦ q.2.2.1 * q.1⁻¹) p v =
      mvfderiv IHO4 (fun q : HO4 ↦ q.2.2.1.val * (q.1.val)⁻¹) p v :=
    (mvfderiv_posRealComp (h1.mdifferentiable (by simp) p) v).symm
  have h2e : mfderiv IHO4 𝓘(ℝ, ℝ) (fun q : HO4 ↦ q.2.1) p v = (ho4TangentCoords v).2.1 :=
    (mvfderiv_apply_eq_mfderiv_apply (f := fun q : HO4 ↦ q.2.1) p v).symm.trans
      (mvfderiv_ho4_coord₂ p v)
  have h3e : mfderiv IHO4 𝓘(ℝ, ℝ) (fun q : HO4 ↦ q.2.2.2) p v = (ho4TangentCoords v).2.2.2 :=
    (mvfderiv_apply_eq_mfderiv_apply (f := fun q : HO4 ↦ q.2.2.2) p v).symm.trans
      (mvfderiv_ho4_coord₄ p v)
  exact (mfderiv_prod3 (h1.mdifferentiable (by simp) p)
    (contMDiff_ho4_θ.mdifferentiable (by simp) p)
    (contMDiff_ho4_θ'.mdifferentiable (by simp) p) v).trans (Prod.ext h1e (Prod.ext h2e h3e))

/-- Projection `T p(X_H^{ω_Q}) = -X_{h_H}^η` (`ex:STQho`, `\label{p1}`; sign reflects
`ι_{X_H} ω_Q = +dH` vs paper's `ι_{X_H} ω_Q = -dH`). -/
theorem mfderiv_hoScaleQuotient_hamiltonianVectorField (p : HO4) :
    mfderiv IHO4 IHO3 hoScaleQuotient.proj p
        (hoSymplecticForm.hamiltonianVectorField hoHamiltonian p) =
      -hoContactForm.contactHamiltonianVectorField hoContactHamiltonian
        (hoScaleQuotient.proj p) := by
  set v := hoSymplecticForm.hamiltonianVectorField hoHamiltonian p
  have hv := ho4TangentCoords_hamiltonianVectorField_hoHamiltonian p
  have hr : p.1.val ≠ 0 := p.1.pos.ne'
  have hr' : p.2.2.1.val ≠ 0 := p.2.2.1.pos.ne'
  have hinv_md : MDifferentiableAt IHO4 𝓘(ℝ, ℝ) (fun q : HO4 ↦ (q.1.val)⁻¹) p :=
    (contMDiff_ho4_r.mdifferentiable (by simp) p).inv hr
  have hmul : mvfderiv IHO4 (fun q : HO4 ↦ q.2.2.1.val * (q.1.val)⁻¹) p v =
      p.2.2.1.val * mvfderiv IHO4 (fun q : HO4 ↦ (q.1.val)⁻¹) p v +
        (p.1.val)⁻¹ * mvfderiv IHO4 (fun q : HO4 ↦ q.2.2.1.val) p v := by
    have h0 := congrArg (fun L : TangentSpace IHO4 p →L[ℝ] ℝ ↦ L v)
      (mvfderiv_mul (contMDiff_ho4_r'.mdifferentiable (by simp) p) hinv_md)
    simp only [add_apply, smul_apply, smul_eq_mul] at h0
    exact h0
  have hinv_d : mvfderiv IHO4 (fun q : HO4 ↦ (q.1.val)⁻¹) p v =
      -(p.1.val ^ 2)⁻¹ * (ho4TangentCoords v).1 := by
    rw [mvfderiv_real_comp (g := Inv.inv) (f := fun q : HO4 ↦ q.1.val)
      (hasDerivAt_inv hr) (contMDiff_ho4_r.mdifferentiable (by simp) p) v, mvfderiv_ho4_coord₁]
  apply (ho3TangentEquiv (hoScaleQuotient.proj p)).injective
  have hneg : ho3TangentCoords (-hoContactForm.contactHamiltonianVectorField hoContactHamiltonian
      (hoScaleQuotient.proj p)) =
      -ho3TangentCoords (hoContactForm.contactHamiltonianVectorField hoContactHamiltonian
        (hoScaleQuotient.proj p)) :=
    (ho3TangentEquiv _).map_neg _
  change ho3TangentCoords (mfderiv IHO4 IHO3 hoScaleQuotient.proj p v) =
    ho3TangentCoords (-hoContactForm.contactHamiltonianVectorField hoContactHamiltonian
      (hoScaleQuotient.proj p))
  have hlhs : ho3TangentCoords (mfderiv IHO4 IHO3 hoScaleQuotient.proj p v) =
      (mvfderiv IHO4 (fun q : HO4 ↦ q.2.2.1.val * (q.1.val)⁻¹) p v,
       ((ho4TangentCoords v).2.1, (ho4TangentCoords v).2.2.2)) :=
    congrArg ho3TangentCoords (mfderiv_hoScaleQuotient_proj p v)
  have hrhs : ho3TangentCoords (hoContactForm.contactHamiltonianVectorField hoContactHamiltonian
      (hoScaleQuotient.proj p)) =
      ((1 + (p.2.2.1.val * (p.1.val)⁻¹) ^ 2) * Real.cos (p.2.1 - p.2.2.2),
       (p.2.2.1.val * (p.1.val)⁻¹ * Real.sin (p.2.1 - p.2.2.2),
        Real.sin (p.2.1 - p.2.2.2) / (p.2.2.1.val * (p.1.val)⁻¹))) := by
    have h := congrArg ho3TangentCoords (contactHamiltonianVectorField_hoContactHamiltonian
      (hoScaleQuotient.proj p))
    simp only [hoScaleQuotient_proj, PosRealGroup.val_mul, PosRealGroup.val_inv] at h
    exact h
  rw [hneg, hlhs, hrhs, hmul, mvfderiv_ho4_coord₃, hinv_d,
    congrArg Prod.fst hv, congrArg (fun u ↦ u.2.1) hv,
    congrArg (fun u ↦ u.2.2.1) hv, congrArg (fun u ↦ u.2.2.2) hv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_neg, Prod.snd_neg] <;> field_simp [hr, hr'] ; ring

/-! ### 3. Examples `ex:2dho1` & `ex:2dho2` and Theorem 6.1 equivalence -/

/-- Step 1 of `ex:2dho1`: reduced Hamiltonian `H^{S¹}(r, r', α) = (r² + r'²)/2` (`\label{HS1}`).
-/
theorem reducedHamiltonianP_ho_apply (p : HO4) :
    reducedHamiltonianP hoCompatibleSymmetries (hoStdQuotient.proj p) =
      (p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2 := by
  rw [reducedHamiltonianP_proj, hoHamiltonian_apply]

/-- Step 1 of `ex:2dho1`: projected Hamiltonian vector field on `P = ℝ⁺ × ℝ⁺ × ℝ` (negated
relative to the paper due to `ι_{X_H} ω_Q = +dH`). -/
theorem mfderiv_hoStdQuotient_hamiltonianVectorField (p : HO4) :
    mfderiv IHO4 IHO3 hoStdQuotient.proj p
        (hoSymplecticForm.hamiltonianVectorField hoHamiltonian p) =
      (p.2.2.1.val * Real.cos (p.2.1 - p.2.2.2),
       (-p.1.val * Real.cos (p.2.1 - p.2.2.2),
        (p.1.val / p.2.2.1.val - p.2.2.1.val / p.1.val) * Real.sin (p.2.1 - p.2.2.2))) := by
  rw [hoStdQuotient_proj_def]
  set v := hoSymplecticForm.hamiltonianVectorField hoHamiltonian p
  have hv := ho4TangentCoords_hamiltonianVectorField_hoHamiltonian p
  have hr1 : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun q : HO4 ↦ q.1) := contMDiff_fst
  have hr2 : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun q : HO4 ↦ q.2.2.1) :=
    contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)
  have h1 : mfderiv IHO4 𝓘(ℝ, ℝ) (fun q : HO4 ↦ q.1) p v =
      p.2.2.1.val * Real.cos (p.2.1 - p.2.2.2) :=
    (mvfderiv_posRealComp (hr1.mdifferentiable (by simp) p) v).symm.trans
      (by rw [mvfderiv_ho4_coord₁, congrArg Prod.fst hv])
  have h2 : mfderiv IHO4 𝓘(ℝ, ℝ) (fun q : HO4 ↦ q.2.2.1) p v =
      -p.1.val * Real.cos (p.2.1 - p.2.2.2) :=
    (mvfderiv_posRealComp (hr2.mdifferentiable (by simp) p) v).symm.trans
      (by rw [mvfderiv_ho4_coord₃, congrArg (fun u ↦ u.2.2.1) hv]; dsimp only; ring)
  have h3 : mfderiv IHO4 𝓘(ℝ, ℝ) (fun q : HO4 ↦ q.2.1 - q.2.2.2) p v =
      (p.1.val / p.2.2.1.val - p.2.2.1.val / p.1.val) * Real.sin (p.2.1 - p.2.2.2) := by
    rw [← mvfderiv_apply_eq_mfderiv_apply]
    change mvfderiv IHO4 ((fun q : HO4 ↦ q.2.1) - fun q : HO4 ↦ q.2.2.2) p v = _
    rw [mvfderiv_sub (contMDiff_ho4_θ.mdifferentiable (by simp) p)
        (contMDiff_ho4_θ'.mdifferentiable (by simp) p),
      sub_apply, mvfderiv_ho4_coord₂, mvfderiv_ho4_coord₄,
      congrArg (fun u ↦ u.2.1) hv, congrArg (fun u ↦ u.2.2.2) hv]; ring
  exact (mfderiv_prod3 (hr1.mdifferentiable (by simp) p) (hr2.mdifferentiable (by simp) p)
    ((contMDiff_ho4_θ.sub contMDiff_ho4_θ').mdifferentiable (by simp) p) v).trans
    (Prod.ext h1 (Prod.ext h2 h3))

private theorem mfderiv_hoStdQuotientC_proj (c : HOC) (w : TangentSpace IHO3 c) :
    mfderiv IHO3 IHO2 hoStdQuotientC.proj c w = (w.1, w.2.1 - w.2.2) := by
  rw [hoStdQuotientC_proj_def]
  have h1 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.1) := contMDiff_fst
  have h2a : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.2.1) := contMDiff_fst.comp contMDiff_snd
  have h2b : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.2.2) := contMDiff_snd.comp contMDiff_snd
  have hc2 : mfderiv IHO3 𝓘(ℝ, ℝ) (fun x : HOC ↦ x.2.1 - x.2.2) c w = w.2.1 - w.2.2 := by
    rw [← mvfderiv_apply_eq_mfderiv_apply]
    change mvfderiv IHO3 ((fun x : HOC ↦ x.2.1) - fun x : HOC ↦ x.2.2) c w = _
    rw [mvfderiv_sub (h2a.mdifferentiable (by simp) c) (h2b.mdifferentiable (by simp) c),
      sub_apply, mvfderiv_hoc_coord₂, mvfderiv_hoc_coord₃]
  exact (mfderiv_prod2 (h1.mdifferentiable (by simp) c) ((h2a.sub h2b).mdifferentiable (by simp) c)
    w).trans (Prod.ext (by rw [mfderiv_fst]; rfl) hc2)

private theorem mfderiv_rot_hoc (g : RotGroup) (c : HOC) (w : TangentSpace IHO3 c) :
    mfderiv IHO3 IHO3 (fun x : HOC ↦ g • x) c w = w := by
  have hsmul : (fun x : HOC ↦ g • x) = fun x : HOC ↦ (x.1, x.2.1 + g.val, x.2.2 + g.val) :=
    funext (rot_smul_hoc g)
  rw [hsmul]
  have h1 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.1) := contMDiff_fst
  have h2a : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.2.1) := contMDiff_fst.comp contMDiff_snd
  have h2b : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.2.2) := contMDiff_snd.comp contMDiff_snd
  have hc : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun _ : HOC ↦ g.val) := contMDiff_const
  have ha : mfderiv IHO3 𝓘(ℝ, ℝ) (fun x : HOC ↦ x.2.1 + g.val) c w = w.2.1 := by
    rw [← mvfderiv_apply_eq_mfderiv_apply]
    change mvfderiv IHO3 ((fun x : HOC ↦ x.2.1) + fun _ : HOC ↦ g.val) c w = _
    rw [mvfderiv_add (h2a.mdifferentiable (by simp) c) (hc.mdifferentiable (by simp) c),
      add_apply, mvfderiv_const, zero_apply, add_zero, mvfderiv_hoc_coord₂]
  have hb : mfderiv IHO3 𝓘(ℝ, ℝ) (fun x : HOC ↦ x.2.2 + g.val) c w = w.2.2 := by
    rw [← mvfderiv_apply_eq_mfderiv_apply]
    change mvfderiv IHO3 ((fun x : HOC ↦ x.2.2) + fun _ : HOC ↦ g.val) c w = _
    rw [mvfderiv_add (h2b.mdifferentiable (by simp) c) (hc.mdifferentiable (by simp) c),
      add_apply, mvfderiv_const, zero_apply, add_zero, mvfderiv_hoc_coord₃]
  exact (mfderiv_prod3 (h1.mdifferentiable (by simp) c)
    ((h2a.add hc).mdifferentiable (by simp) c) ((h2b.add hc).mdifferentiable (by simp) c)
    w).trans (Prod.ext (by rw [mfderiv_fst]; rfl) (Prod.ext ha hb))

private theorem contMDiff_jacobiBracket_neg_hoContactForm (f₁ f₂ : C^∞⟮IHO3, HOC; ℝ⟯) :
    ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ ((-hoContactForm).jacobiBracket f₁ f₂) := by
  have hneg : (-hoContactForm).IsContactForm :=
    SmoothForm.isContactForm_neg_iff.2 isContactForm_hoContactForm
  rw [funext (hneg.jacobiBracket_eq_mvfderiv f₁ f₂)]
  exact ((f₂.contMDiff.contMDiff_mvfderiv_apply le_rfl).comp
      (hneg.contMDiff_contactHamiltonianVectorField le_rfl (by simpa using f₁.contMDiff))).sub
    (f₂.contMDiff.mul
      (hneg.contMDiff_mvfderiv_reebVectorField le_rfl (by simpa using f₁.contMDiff)))

/-- Linear Jacobi bracket of `-η` on `C^∞(HOC, ℝ)` (`ex:STQho`, `\label{JC}`). -/
def negHoContactJacobiBracket :
    C^∞⟮IHO3, HOC; ℝ⟯ →ₗ[ℝ] C^∞⟮IHO3, HOC; ℝ⟯ →ₗ[ℝ] C^∞⟮IHO3, HOC; ℝ⟯ where
  toFun f₁ :=
    { toFun := fun f₂ ↦
        ⟨(-hoContactForm).jacobiBracket f₁ f₂, contMDiff_jacobiBracket_neg_hoContactForm f₁ f₂⟩
      map_add' := fun f₂ f₃ ↦ ContMDiffMap.ext fun c ↦
        (-hoContactForm).jacobiBracket_add_right
          (f₂.contMDiff.mdifferentiableAt (by simp)) (f₃.contMDiff.mdifferentiableAt (by simp))
      map_smul' := fun r f₂ ↦ ContMDiffMap.ext fun c ↦
        (-hoContactForm).jacobiBracket_const_smul_right r c }
  map_add' f₁ f₂ := LinearMap.ext fun f₃ ↦ ContMDiffMap.ext fun c ↦
    (-hoContactForm).jacobiBracket_add_left
      (f₁.contMDiff.mdifferentiableAt (by simp)) (f₂.contMDiff.mdifferentiableAt (by simp))
  map_smul' r f₁ := LinearMap.ext fun f₂ ↦ ContMDiffMap.ext fun c ↦
    (-hoContactForm).jacobiBracket_const_smul_left r c

/-- `negHoContactJacobiBracket` satisfies the Jacobi bracket axioms on `C^∞(HOC, ℝ)`. -/
theorem isJacobiBracket_negHoContactJacobiBracket : negHoContactJacobiBracket.IsJacobiBracket := by
  have hneg : (-hoContactForm).IsContactForm :=
    SmoothForm.isContactForm_neg_iff.2 isContactForm_hoContactForm
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  refine ⟨fun f ↦ ContMDiffMap.ext fun c ↦ (-hoContactForm).jacobiBracket_self f c,
    fun f g h ↦ ContMDiffMap.ext fun c ↦ hneg.jacobiBracket_jacobi
      (f.contMDiff.of_le (by simp)) (g.contMDiff.of_le (by simp)) (h.contMDiff.of_le (by simp)) c,
    fun f g h ↦ ContMDiffMap.ext fun c ↦ ?_⟩
  change (-hoContactForm).jacobiBracket f (⇑g * ⇑h) c =
    g c * (-hoContactForm).jacobiBracket f h c + h c * (-hoContactForm).jacobiBracket f g c -
      g c * h c * (-hoContactForm).jacobiBracket f (fun _ ↦ 1) c
  rw [hneg.jacobiBracket_mul_right (g.contMDiff.mdifferentiableAt (by simp))
    (h.contMDiff.mdifferentiableAt (by simp)), hneg.jacobiBracket_const_right]
  ring

private theorem negHoContactJacobiBracket_rot_invariant (f₁ f₂ : C^∞⟮IHO3, HOC; ℝ⟯)
    (hf₁ : ∀ (g : RotGroup) (c : HOC), f₁ (g • c) = f₁ c)
    (hf₂ : ∀ (g : RotGroup) (c : HOC), f₂ (g • c) = f₂ c)
    (g : RotGroup) (c : HOC) :
    negHoContactJacobiBracket f₁ f₂ (g • c) = negHoContactJacobiBracket f₁ f₂ c := by
  have hdiff : ∀ (f : C^∞⟮IHO3, HOC; ℝ⟯) (hf : ∀ (g' : RotGroup) (c' : HOC), f (g' • c') = f c')
      (w : TangentSpace IHO3 c), mvfderiv IHO3 f (g • c) w = mvfderiv IHO3 f c w := by
    intro f hf w
    have hcomp : (f : HOC → ℝ) ∘ (fun x : HOC ↦ g • x) = f := funext fun x ↦ hf g x
    have hact : ContMDiff IHO3 IHO3 ∞ (fun x : HOC ↦ g • x) := contMDiff_const_smul g
    have hc := mvfderiv_comp_apply c (f.contMDiff.mdifferentiableAt (by simp))
      (hact.mdifferentiableAt (by simp)) w
    rw [hcomp, mfderiv_rot_hoc] at hc; exact hc.symm
  change (-hoContactForm).jacobiBracket f₁ f₂ (g • c) = (-hoContactForm).jacobiBracket f₁ f₂ c
  rw [jacobiBracket_neg_hoContactForm_apply, jacobiBracket_neg_hoContactForm_apply,
    hf₁ g c, hf₂ g c,
    show mvfderiv IHO3 f₁ (g • c) (ho3Basis₁ (g • c)) = _ from hdiff f₁ hf₁ (ho3Basis₁ c),
    show mvfderiv IHO3 f₂ (g • c) (ho3Basis₁ (g • c)) = _ from hdiff f₂ hf₂ (ho3Basis₁ c),
    show mvfderiv IHO3 f₁ (g • c) (ho3Basis₂ (g • c)) = _ from hdiff f₁ hf₁ (ho3Basis₂ c),
    show mvfderiv IHO3 f₂ (g • c) (ho3Basis₂ (g • c)) = _ from hdiff f₂ hf₂ (ho3Basis₂ c),
    show mvfderiv IHO3 f₁ (g • c) (ho3Basis₃ (g • c)) = _ from hdiff f₁ hf₁ (ho3Basis₃ c),
    show mvfderiv IHO3 f₂ (g • c) (ho3Basis₃ (g • c)) = _ from hdiff f₂ hf₂ (ho3Basis₃ c)]
  simp only [rot_smul_hoc, add_sub_add_right_eq_sub]

/-- **Twice-reduced Jacobi bracket on `K₁ = K₂ = ℝ⁺ × ℝ`** (`ex:2dho1` `\label{JC2}`, `ex:2dho2`
`\label{JC3}`). -/
def hoTwiceReducedJacobiBracket :
    C^∞⟮IHO2, HOK; ℝ⟯ →ₗ[ℝ] C^∞⟮IHO2, HOK; ℝ⟯ →ₗ[ℝ] C^∞⟮IHO2, HOK; ℝ⟯ :=
  reducedJacobiBracket hoStdQuotientC isJacobiBracket_negHoContactJacobiBracket
    negHoContactJacobiBracket_rot_invariant

/-- Explicit formula for `hoTwiceReducedJacobiBracket` (`ex:2dho1` `\label{JC2}`, `ex:2dho2`
`\label{JC3}`). -/
theorem hoTwiceReducedJacobiBracket_apply (f₁ f₂ : C^∞⟮IHO2, HOK; ℝ⟯) (k : HOK) :
    hoTwiceReducedJacobiBracket f₁ f₂ k =
      -2 * Real.cos k.2 *
          (f₁ k * mvfderiv IHO2 f₂ k (1, 0) - f₂ k * mvfderiv IHO2 f₁ k (1, 0)) +
        (2 * Real.sin k.2 / k.1.val) *
          (f₁ k * mvfderiv IHO2 f₂ k (0, 1) - f₂ k * mvfderiv IHO2 f₁ k (0, 1)) -
        2 * Real.sin k.2 *
          (mvfderiv IHO2 f₁ k (1, 0) * mvfderiv IHO2 f₂ k (0, 1) -
            mvfderiv IHO2 f₁ k (0, 1) * mvfderiv IHO2 f₂ k (1, 0)) := by
  let c : HOC := (k.1, k.2, 0)
  have hc_proj : hoStdQuotientC.proj c = k := by ext <;> simp [c]
  have hfn : ∀ f : C^∞⟮IHO2, HOK; ℝ⟯,
      (⇑(f.comp hoStdQuotientC.projMap) : HOC → ℝ) = fun x ↦ f (hoStdQuotientC.proj x) :=
    fun f ↦ funext fun x ↦ by simp [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply]
  have hdc : ∀ (f : C^∞⟮IHO2, HOK; ℝ⟯) (w : TangentSpace IHO3 c),
      mvfderiv IHO3 (fun x : HOC ↦ f (hoStdQuotientC.proj x)) c w =
        mvfderiv IHO2 f k ((ho3TangentCoords w).1,
          (ho3TangentCoords w).2.1 - (ho3TangentCoords w).2.2) := by
    intro f w
    have hchain := mvfderiv_comp_apply c (f.contMDiff.mdifferentiableAt (by simp))
      ((hoStdQuotientC.contMDiff_proj c).mdifferentiableAt (by simp)) w
    rw [mfderiv_hoStdQuotientC_proj, hc_proj] at hchain; exact hchain
  have hval : hoTwiceReducedJacobiBracket f₁ f₂ (hoStdQuotientC.proj c) =
      (-hoContactForm).jacobiBracket (fun x : HOC ↦ f₁ (hoStdQuotientC.proj x))
        (fun x : HOC ↦ f₂ (hoStdQuotientC.proj x)) c := by
    rw [hoTwiceReducedJacobiBracket, reducedJacobiBracket_proj]
    change (-hoContactForm).jacobiBracket ⇑(f₁.comp hoStdQuotientC.projMap)
      ⇑(f₂.comp hoStdQuotientC.projMap) c = _
    rw [hfn f₁, hfn f₂]
  rw [← hc_proj, hval, jacobiBracket_neg_hoContactForm_apply]
  have hd100 : ∀ f : C^∞⟮IHO2, HOK; ℝ⟯,
      mvfderiv IHO3 (fun x : HOC ↦ f (hoStdQuotientC.proj x)) c (ho3Basis₁ c) =
        mvfderiv IHO2 f k (1, 0) := fun f ↦ by
    simpa [ho3TangentCoords_basis₁] using hdc f (ho3Basis₁ c)
  have hd010 : ∀ f : C^∞⟮IHO2, HOK; ℝ⟯,
      mvfderiv IHO3 (fun x : HOC ↦ f (hoStdQuotientC.proj x)) c (ho3Basis₂ c) =
        mvfderiv IHO2 f k (0, 1) := fun f ↦ by
    simpa [ho3TangentCoords_basis₂] using hdc f (ho3Basis₂ c)
  have hd001 : ∀ f : C^∞⟮IHO2, HOK; ℝ⟯,
      mvfderiv IHO3 (fun x : HOC ↦ f (hoStdQuotientC.proj x)) c (ho3Basis₃ c) =
        -mvfderiv IHO2 f k (0, 1) := fun f ↦ by
    have h0 := hdc f (ho3Basis₃ c)
    rw [ho3TangentCoords_basis₃] at h0
    let e2 : TangentSpace IHO2 k := ((0 : ℝ), (1 : ℝ))
    have hneg : ((0 : ℝ), (0 : ℝ) - (1 : ℝ)) = (-e2 : TangentSpace IHO2 k) := by
      change ((0 : ℝ), (0 : ℝ) - (1 : ℝ)) = (-0, -1); norm_num
    rw [h0]; change mvfderiv IHO2 f k ((0 : ℝ), (0 : ℝ) - (1 : ℝ)) = -mvfderiv IHO2 f k e2
    rw [hneg, map_neg]
  rw [hd100 f₁, hd100 f₂, hd010 f₁, hd010 f₂, hd001 f₁, hd001 f₂, hc_proj]
  simp only [sub_zero, c]; ring

/-- Twice-reduced vector field `(1 + ρ'²) cos σ ∂_{ρ'} + ((ρ'² - 1)/ρ') sin σ ∂_σ` on `HOK`
(`ex:2dho1` `\label{12}`, `ex:2dho2`). -/
def hoTwiceReducedVectorField (k : HOK) : TangentSpace IHO2 k :=
  ((1 + k.1.val ^ 2) * Real.cos k.2, ((k.1.val ^ 2 - 1) / k.1.val) * Real.sin k.2)

/-- Both reduction orders yield `hoTwiceReducedVectorField` (`ex:2dho1` `\label{12}`, `ex:2dho2`).
-/
theorem mfderiv_hoStdQuotientC_contactHamiltonianVectorField (c : HOC) :
    mfderiv IHO3 IHO2 hoStdQuotientC.proj c
        (hoContactForm.contactHamiltonianVectorField hoContactHamiltonian c) =
      hoTwiceReducedVectorField (hoStdQuotientC.proj c) := by
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  rw [mfderiv_hoStdQuotientC_proj, contactHamiltonianVectorField_hoContactHamiltonian,
    hoTwiceReducedVectorField, hoStdQuotientC_proj]
  refine Prod.ext rfl ?_; field_simp [hr]

/-- Canonical base diffeomorphism `ψ : (HO4 / RotGroup) / PosRealGroup →
(HO4 / PosRealGroup) / RotGroup` is the identity on `HOK` (`ex:2dho2`, Theorem 6.1). -/
@[simp] theorem hoDoubleQuotient_baseDiffeomorph_apply (k : HOK) :
    hoDoubleQuotient.baseDiffeomorph k = k := by
  let p : HO4 := (1, k.2, k.1, 0)
  have hk : hoScaleQuotientP.proj (hoStdQuotient.proj p) = k := by ext <;> simp [p]
  rw [← hk, hoDoubleQuotient.baseDiffeomorph_proj]; ext <;> simp [p]

/-- Instantiation of Theorems 4.3, 5.4, and 6.1 on the 2D harmonic oscillator (`ex:2dho1`,
`ex:2dho2`). -/
theorem ho_equivalence_reducedDynamics (k : HOK) :
    mfderiv IHO2 IHO2 hoDoubleQuotient.baseDiffeomorph k
      (IsKirillovBracket.symbolVectorField
        (IsPoissonScalingAction.isKirillovBracket_paperKirillovBracket
          (isPoissonScalingAction_reducedP hoScaleQuotientP
            hoDoubleQuotient.proj_std_smul_scale hoCompatibleSymmetries))
        (isPoissonScalingAction_reducedP hoScaleQuotientP
          hoDoubleQuotient.proj_std_smul_scale hoCompatibleSymmetries).reducedSection k) =
      IsKirillovBracket.symbolVectorField
        ((equivariantContactQuotient hoScaleQuotient hoStdQuotientC
            hoDoubleQuotient.proj_scale_smul_std posRealCharacter
          ).isKirillovBracket_reducedKirillovBracket
          (isCompatibleKirillov_contact hoStdQuotientC
            hoDoubleQuotient.proj_scale_smul_std hoCompatibleSymmetries))
        ((equivariantContactQuotient hoScaleQuotient hoStdQuotientC
            hoDoubleQuotient.proj_scale_smul_std posRealCharacter).descendSection
          hoCompatibleSymmetries.symplecticScaling.isPoissonScalingAction.reducedSection
          (isEquivariantSection_contactReduced hoStdQuotientC
            hoDoubleQuotient.proj_scale_smul_std hoCompatibleSymmetries))
        (hoDoubleQuotient.baseDiffeomorph k) :=
  hoDoubleQuotient.mfderiv_baseDiffeomorph_reducedHamiltonian hoCompatibleSymmetries k

/-! ### 4. Section 7.2 2D harmonic oscillator reconstruction -/

private theorem contMDiff_posRealMk {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] {f : M → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf : ContMDiff IM 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun x ↦ (⟨f x, hf_pos x⟩ : PosRealGroup)) :=
  ContMDiff.of_comp_isOpenEmbedding PosRealGroup.isOpenEmbedding_val hf

private theorem hasMFDerivAt_posRealMk {f : ℝ → ℝ} {f' t : ℝ} (hf_pos : ∀ u, 0 < f u)
    (hf : HasDerivAt f f' t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u ↦ (⟨f u, hf_pos u⟩ : PosRealGroup)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight f') := by
  refine ⟨PosRealGroup.isOpenEmbedding_val.isInducing.continuousAt_iff.2 hf.continuousAt, ?_⟩
  have h1 : HasFDerivAt f ((1 : ℝ →L[ℝ] ℝ).smulRight f') t := by
    refine hf.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  exact h1.hasFDerivWithinAt

/-- Energy-quotient diffeomorphism `(H, p) : HO4 ≃ PosRealGroup × HOC`,
`(r, θ, r', θ') ↦ ((r² + r'²)/2, r'/r, θ, θ')` (Section 7.2). -/
def hoEnergyQuotientDiffeo : HO4 ≃ₘ⟮IHO4, 𝓘(ℝ, ℝ).prod IHO3⟯ (PosRealGroup × HOC) where
  toFun p :=
    (⟨(p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2, by have := p.1.pos; positivity⟩,
     hoScaleQuotient.proj p)
  invFun q :=
    let ρ : PosRealGroup :=
      ⟨Real.sqrt (2 * q.1.val / (1 + q.2.1.val ^ 2)),
        Real.sqrt_pos.mpr (div_pos (mul_pos two_pos q.1.pos) (by positivity))⟩
    (ρ, q.2.2.1, ρ * q.2.1, q.2.2.2)
  left_inv p := by
    dsimp only; rw [hoScaleQuotient_proj]
    have hr := p.1.pos.ne'
    have hden : 1 + (p.2.2.1.val * (p.1.val)⁻¹) ^ 2 ≠ 0 := by positivity
    have hsq : Real.sqrt (2 * ((p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2) /
        (1 + (p.2.2.1.val * (p.1.val)⁻¹) ^ 2)) = p.1.val := by
      have harg : 2 * ((p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2) /
          (1 + (p.2.2.1.val * (p.1.val)⁻¹) ^ 2) = p.1.val ^ 2 := by field_simp [hr, hden]
      rw [harg, Real.sqrt_sq p.1.pos.le]
    ext
    · exact hsq
    · rfl
    · change Real.sqrt (2 * ((p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2) /
          (1 + (p.2.2.1.val * (p.1.val)⁻¹) ^ 2)) * (p.2.2.1.val * (p.1.val)⁻¹) = p.2.2.1.val
      rw [hsq]; field_simp [hr]
    · rfl
  right_inv q := by
    dsimp only; rw [hoScaleQuotient_proj]
    have hq1 := q.1.pos
    have hden : 1 + q.2.1.val ^ 2 ≠ 0 := by positivity
    have hsq : Real.sqrt (2 * q.1.val / (1 + q.2.1.val ^ 2)) ^ 2 =
        2 * q.1.val / (1 + q.2.1.val ^ 2) := Real.sq_sqrt (by positivity)
    have hr : Real.sqrt (2 * q.1.val / (1 + q.2.1.val ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    ext
    · change (Real.sqrt _ ^ 2 + (Real.sqrt _ * q.2.1.val) ^ 2) / 2 = q.1.val
      rw [mul_pow, hsq]; field_simp [hden]
    · change (Real.sqrt _ * q.2.1.val) * (Real.sqrt _)⁻¹ = q.2.1.val
      field_simp [hr]
    · rfl
    · rfl
  contMDiff_toFun :=
    (contMDiff_posRealMk (fun p : HO4 ↦
        div_pos (add_pos (sq_pos_of_pos p.1.pos) (sq_pos_of_pos p.2.2.1.pos)) two_pos)
      (((contMDiff_ho4_r.pow 2).add (contMDiff_ho4_r'.pow 2)).div_const 2)).prodMk
      hoScaleQuotient.contMDiff_proj
  contMDiff_invFun := by
    have hnum : ContMDiff (𝓘(ℝ, ℝ).prod IHO3) 𝓘(ℝ, ℝ) ∞
        (fun q : PosRealGroup × HOC ↦ 2 * q.1.val) :=
      contMDiff_const.mul (PosRealGroup.contMDiff_val.comp contMDiff_fst)
    have hden : ContMDiff (𝓘(ℝ, ℝ).prod IHO3) 𝓘(ℝ, ℝ) ∞
        (fun q : PosRealGroup × HOC ↦ 1 + q.2.1.val ^ 2) :=
      contMDiff_const.add
        ((PosRealGroup.contMDiff_val.comp (contMDiff_fst.comp contMDiff_snd)).pow 2)
    have hρval : ContMDiff (𝓘(ℝ, ℝ).prod IHO3) 𝓘(ℝ, ℝ) ∞
        (fun q : PosRealGroup × HOC ↦ Real.sqrt (2 * q.1.val / (1 + q.2.1.val ^ 2))) := by
      intro q
      have hinv : ContMDiffAt (𝓘(ℝ, ℝ).prod IHO3) 𝓘(ℝ, ℝ) ∞
          (fun x : PosRealGroup × HOC ↦ (1 + x.2.1.val ^ 2)⁻¹) q :=
        (((contDiffAt_inv (𝕜 := ℝ) (x := 1 + q.2.1.val ^ 2) (by positivity)).contMDiffAt).comp q
          (hden q))
      have hdiv : ContMDiffAt (𝓘(ℝ, ℝ).prod IHO3) 𝓘(ℝ, ℝ) ∞
          (fun x : PosRealGroup × HOC ↦ 2 * x.1.val / (1 + x.2.1.val ^ 2)) q :=
        ((hnum q).mul hinv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
      exact (((contDiffAt_id (x := 2 * q.1.val / (1 + q.2.1.val ^ 2))).sqrt
        (div_pos (mul_pos two_pos q.1.pos) (by positivity)).ne').contMDiffAt).comp q hdiv
    have hρP : ContMDiff (𝓘(ℝ, ℝ).prod IHO3) 𝓘(ℝ, ℝ) ∞
        (fun q : PosRealGroup × HOC ↦
          (⟨Real.sqrt (2 * q.1.val / (1 + q.2.1.val ^ 2)),
            Real.sqrt_pos.mpr (div_pos (mul_pos two_pos q.1.pos) (by positivity))⟩ :
            PosRealGroup)) :=
      contMDiff_posRealMk _ hρval
    exact hρP.prodMk ((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).prodMk
      ((hρP.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))))

/-- Reconstructed trajectory `Γ(t) = (H, p)⁻¹(E₀, γ(t))` on `HO4` from a reduced contact curve
`γ(t) = (ρ'(t), θ(t), θ'(t))` (Section 7.2). -/
def hoReconstructCurve (ρ₀ : PosRealGroup) (γ : ℝ → HOC) (t : ℝ) : HO4 :=
  let ρt : PosRealGroup :=
    ⟨ρ₀.val * Real.sqrt ((1 + (γ 0).1.val ^ 2) / (1 + (γ t).1.val ^ 2)),
      mul_pos ρ₀.pos (Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)))⟩
  (ρt, (γ t).2.1, ρt * (γ t).1, (γ t).2.2)

/-- Initial value of `hoReconstructCurve` at `t = 0`. -/
@[simp] theorem hoReconstructCurve_zero (ρ₀ : PosRealGroup) (γ : ℝ → HOC) :
    hoReconstructCurve ρ₀ γ 0 = (ρ₀, (γ 0).2.1, ρ₀ * (γ 0).1, (γ 0).2.2) := by
  have hden : 1 + (γ 0).1.val ^ 2 ≠ 0 := by positivity
  ext <;> simp [hoReconstructCurve, div_self hden]

/-- **Section 7.2 reconstruction theorem**: if `γ(t) = (ρ'(t), θ(t), θ'(t))` is an integral curve
of `X_{h_H}^η` (`\label{p1}`) on an open set `s`, then `Γ(t) = hoReconstructCurve ρ₀ γ t` is an
integral curve of the paper's symplectic Hamiltonian vector field
`X_H^{ω_Q} = -hoSymplecticForm.hamiltonianVectorField hoHamiltonian` starting at
`(ρ₀, θ(0), ρ₀ ρ'(0), θ'(0))`. -/
theorem isMIntegralCurveOn_hoReconstructCurve (ρ₀ : PosRealGroup) {γ : ℝ → HOC} {s : Set ℝ}
    (hs : IsOpen s)
    (hγ : IsMIntegralCurveOn γ
      (hoContactForm.contactHamiltonianVectorField hoContactHamiltonian) s) :
    IsMIntegralCurveOn (hoReconstructCurve ρ₀ γ)
      (fun p ↦ -hoSymplecticForm.hamiltonianVectorField hoHamiltonian p) s := by
  intro t ht
  have hγt := (hγ t ht).hasMFDerivAt (hs.mem_nhds ht)
  rw [contactHamiltonianVectorField_hoContactHamiltonian] at hγt
  have hf1 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.1.val) :=
    PosRealGroup.contMDiff_val.comp contMDiff_fst
  have hf2 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.2.1) := contMDiff_fst.comp contMDiff_snd
  have hf3 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.2.2) := contMDiff_snd.comp contMDiff_snd
  have hρ' : HasDerivAt (fun u ↦ (γ u).1.val)
      ((1 + (γ t).1.val ^ 2) * Real.cos ((γ t).2.1 - (γ t).2.2)) t := by
    have h1 := (hf1.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t hγt
    refine hasDerivAt_iff_hasFDerivAt.2
      (h1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_))
    change mfderiv IHO3 𝓘(ℝ, ℝ) (PosRealGroup.val ∘ Prod.fst) (γ t) _ = _
    rw [mfderiv_comp (γ t) (PosRealGroup.contMDiff_val.mdifferentiable (by simp) _)
        mdifferentiableAt_fst,
      ContinuousLinearMap.comp_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_posRealVal, mfderiv_fst]; rfl
  have hθ : HasDerivAt (fun u ↦ (γ u).2.1) ((γ t).1.val * Real.sin ((γ t).2.1 - (γ t).2.2)) t := by
    have h2 := (hf2.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t hγt
    refine hasDerivAt_iff_hasFDerivAt.2
      (h2.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_))
    change mfderiv IHO3 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.snd) (γ t) _ = _
    rw [mfderiv_comp (γ t) mdifferentiableAt_fst mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]; rfl
  have hθ' : HasDerivAt (fun u ↦ (γ u).2.2)
      (Real.sin ((γ t).2.1 - (γ t).2.2) / (γ t).1.val) t := by
    have h3 := (hf3.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t hγt
    refine hasDerivAt_iff_hasFDerivAt.2
      (h3.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_))
    change mfderiv IHO3 𝓘(ℝ, ℝ) (Prod.snd ∘ Prod.snd) (γ t) _ = _
    rw [mfderiv_comp (γ t) mdifferentiableAt_snd mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl
  set c₀ := 1 + (γ 0).1.val ^ 2
  set d := fun u : ℝ ↦ 1 + (γ u).1.val ^ 2
  have hd : HasDerivAt d
      (2 * (γ t).1.val * ((1 + (γ t).1.val ^ 2) * Real.cos ((γ t).2.1 - (γ t).2.2))) t := by
    simpa [d] using ((hρ'.pow 2).const_add 1)
  have hd_ne : d t ≠ 0 := by dsimp [d]; positivity
  have hq : HasDerivAt (fun u ↦ c₀ / d u)
      (-c₀ * (2 * (γ t).1.val * ((1 + (γ t).1.val ^ 2) * Real.cos ((γ t).2.1 - (γ t).2.2))) /
        d t ^ 2) t := by
    convert ((hasDerivAt_const t c₀).div hd hd_ne) using 1; ring
  have hq_pos : 0 < c₀ / d t := by dsimp [c₀, d]; positivity
  set ρval := fun u : ℝ ↦ ρ₀.val * Real.sqrt (c₀ / d u)
  have hρ_deriv : HasDerivAt ρval
      (-(ρval t * (γ t).1.val) * Real.cos ((γ t).2.1 - (γ t).2.2)) t := by
    have h1 := (hq.sqrt hq_pos.ne').const_mul ρ₀.val
    have hsq : Real.sqrt (c₀ / d t) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hsq2 : Real.sqrt (c₀ / d t) ^ 2 = c₀ / d t := Real.sq_sqrt hq_pos.le
    convert h1 using 1
    dsimp [ρval, d] at hsq hsq2 ⊢
    have hc₀ : c₀ ≠ 0 := by dsimp [c₀]; positivity
    field_simp [hd_ne, hsq, hc₀]; rw [hsq2]; field_simp [hd_ne, hc₀]
  have hr'_deriv : HasDerivAt (fun u ↦ ρval u * (γ u).1.val)
      (ρval t * Real.cos ((γ t).2.1 - (γ t).2.2)) t := by
    convert hρ_deriv.mul hρ' using 1; dsimp [ρval, d]; ring
  have hcomp1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u ↦ (hoReconstructCurve ρ₀ γ u).1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-(ρval t * (γ t).1.val) * Real.cos ((γ t).2.1 - (γ t).2.2))) :=
    hasMFDerivAt_posRealMk (fun u ↦ mul_pos ρ₀.pos (Real.sqrt_pos.mpr (div_pos (by positivity)
      (by positivity)))) hρ_deriv
  have hcomp3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u ↦ (hoReconstructCurve ρ₀ γ u).2.2.1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ρval t * Real.cos ((γ t).2.1 - (γ t).2.2))) :=
    hasMFDerivAt_posRealMk (fun u ↦ mul_pos (mul_pos ρ₀.pos (Real.sqrt_pos.mpr
      (div_pos (by positivity) (by positivity)))) (γ u).1.pos) hr'_deriv
  have h1234 := hcomp1.prodMk (hθ.hasFDerivAt.hasMFDerivAt.prodMk
    (hcomp3.prodMk hθ'.hasFDerivAt.hasMFDerivAt))
  refine h1234.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  have hv := (ho4TangentCoords_eq _).symm.trans
    (ho4TangentCoords_hamiltonianVectorField_hoHamiltonian (hoReconstructCurve ρ₀ γ t))
  have hρ₀ne : ρ₀.val ≠ 0 := ρ₀.pos.ne'
  have hsqne : Real.sqrt (c₀ / d t) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hγne : (γ t).1.val ≠ 0 := (γ t).1.pos.ne'
  let ur : ℝ := u
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ur * _ = ur * -(hoSymplecticForm.hamiltonianVectorField hoHamiltonian _).1
    rw [congrArg Prod.fst hv]; simp [hoReconstructCurve, ρval, c₀, d]
  · change ur * _ = ur * -(hoSymplecticForm.hamiltonianVectorField hoHamiltonian _).2.1
    rw [congrArg (fun z ↦ z.2.1) hv]
    simp only [hoReconstructCurve, PosRealGroup.val_mul]; field_simp [hρ₀ne, hsqne]
  · refine Prod.ext ?_ ?_
    · change ur * _ = ur * -(hoSymplecticForm.hamiltonianVectorField hoHamiltonian _).2.2.1
      rw [congrArg (fun z ↦ z.2.2.1) hv]; simp [hoReconstructCurve, ρval, c₀, d]
    · change ur * _ = ur * -(hoSymplecticForm.hamiltonianVectorField hoHamiltonian _).2.2.2
      rw [congrArg (fun z ↦ z.2.2.2) hv]
      simp only [hoReconstructCurve, PosRealGroup.val_mul]; field_simp [hρ₀ne, hsqne, hγne]

end Papers.arxiv_2307_04177
