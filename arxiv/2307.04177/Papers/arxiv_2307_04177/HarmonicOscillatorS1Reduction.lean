module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v3), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04177.HarmonicOscillatorS1

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Symplectic.Liouville.Radial
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Contact Reduction, Jacobi Brackets, and Reconstruction on Genuine `Circle` (`S¹`) Manifolds

Contact reduction, twice-reduced Kirillov/Jacobi dynamics, and Section 7.2 trajectory
reconstruction for the 2D harmonic oscillator on `HO4S1 = ℝ⁺ × S¹ × ℝ⁺ × S¹` and
`HOCS1 = ℝ⁺ × S¹ × S¹` in Bravetti, Grillo, Marrero, and Padrón (`arXiv:2307.04177v3`), under
standard Lean axioms:

1. **Tangent frame on `HOCS1` and `HOKS1`, and contact 1-form `η`** (Example 3.2): `ho3S1Basis₁..₃`,
   `ho2S1Basis₁..₂`, `hoContactFormS1`, `isContactForm_hoContactFormS1`, and Reeb vector field.
2. **Contact Hamiltonian field and Jacobi bracket (Eqs. (16), (17))**:
   `contactHamiltonianVectorField_hoContactFormS1_apply`, `jacobiBracket_neg_hoContactFormS1_apply`,
   `negHoContactJacobiBracketS1`, `hoContactHamiltonianS1`, and
   `mfderiv_hoScaleQuotientS1_hamiltonianVectorField`.
3. **Double reduction (Examples 4.4, 5.5, Theorem 6.1)**: `reducedHamiltonianP_hoS1_apply`,
   `mfderiv_hoStdQuotientS1_hamiltonianVectorField`, `hoTwiceReducedJacobiBracketS1_apply`
   (Eqs. (36), (48)), `hoTwiceReducedVectorFieldS1` (Eq. (37)), and
   `ho_equivalence_reducedDynamicsS1`.
4. **Section 7.2 reconstruction**: `hoEnergyQuotientDiffeoS1`, `hoReconstructCurveS1`, and
   `isMIntegralCurveOn_hoReconstructCurveS1`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2307_04177

attribute [local instance] ContMDiffMul.boundarylessManifold finrank_real_complex_fact'

private lemma cmd_md' {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'} (hf : ContMDiff I J ∞ f) (x : M) :
    MDifferentiableAt I J f x :=
  (hf.mdifferentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)) x

private lemma circle_conj_div' (g a b : Circle) : g * a * (g * b)⁻¹ = a * b⁻¹ := by
  rw [mul_inv, mul_assoc, mul_left_comm a g⁻¹ b⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]

/-! ### 1. Tangent calculus on `HOCS1` & `HOKS1`, contact 1-form, and Reeb field (Example 3.2) -/

/-- Standard basis vector `∂_{ρ'}` on `HOCS1`. -/
def ho3S1Basis₁ (c : HOCS1) : TangentSpace IHOCS1 c := ((1 : ℝ), (0, 0))
/-- Standard basis vector `∂_θ` on `HOCS1`. -/
def ho3S1Basis₂ (c : HOCS1) : TangentSpace IHOCS1 c := (0, (circleBasis c.2.1, 0))
/-- Standard basis vector `∂_{θ'}` on `HOCS1`. -/
def ho3S1Basis₃ (c : HOCS1) : TangentSpace IHOCS1 c := (0, (0, circleBasis c.2.2))

/-- Linear equivalence `TangentSpace IHOCS1 c ≃ₗ[ℝ] ℝ × ℝ × ℝ`. -/
def ho3S1TangentEquiv (c : HOCS1) : TangentSpace IHOCS1 c ≃ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun v := (v.1, circleCoord c.2.1 v.2.1, circleCoord c.2.2 v.2.2)
  invFun u := (u.1, u.2.1 • circleBasis c.2.1, u.2.2 • circleBasis c.2.2)
  left_inv v := Prod.ext rfl (Prod.ext (eq_circleCoord_smul_basis c.2.1 v.2.1).symm
    (eq_circleCoord_smul_basis c.2.2 v.2.2).symm)
  right_inv u := by simp
  map_add' _ _ := Prod.ext rfl (Prod.ext (circleCoord_add _ _ _) (circleCoord_add _ _ _))
  map_smul' _ _ := Prod.ext rfl (Prod.ext (circleCoord_smul _ _ _) (circleCoord_smul _ _ _))

/-- Coordinate tuple of `v ∈ TangentSpace IHOCS1 c` in the frame `ho3S1Basis₁..₃`. -/
def ho3S1TangentCoords {c : HOCS1} (v : TangentSpace IHOCS1 c) : ℝ × ℝ × ℝ :=
  ho3S1TangentEquiv c v
@[simp] theorem ho3S1TangentCoords_add {c : HOCS1} (v w : TangentSpace IHOCS1 c) :
    ho3S1TangentCoords (v + w) = ho3S1TangentCoords v + ho3S1TangentCoords w :=
  (ho3S1TangentEquiv c).map_add v w
@[simp] theorem ho3S1TangentCoords_smul {c : HOCS1} (a : ℝ) (v : TangentSpace IHOCS1 c) :
    ho3S1TangentCoords (a • v) = a • ho3S1TangentCoords v := (ho3S1TangentEquiv c).map_smul a v
@[simp] theorem ho3S1TangentCoords_neg {c : HOCS1} (v : TangentSpace IHOCS1 c) :
    ho3S1TangentCoords (-v) = -ho3S1TangentCoords v := (ho3S1TangentEquiv c).map_neg v
@[simp] theorem ho3S1TangentCoords_basis₁ (c : HOCS1) :
    ho3S1TangentCoords (ho3S1Basis₁ c) = (1, 0, 0) := by
  change ((1 : ℝ), circleCoord c.2.1 0, circleCoord c.2.2 0) = _; simp
@[simp] theorem ho3S1TangentCoords_basis₂ (c : HOCS1) :
    ho3S1TangentCoords (ho3S1Basis₂ c) = (0, 1, 0) := by
  change ((0 : ℝ), circleCoord c.2.1 (circleBasis c.2.1), circleCoord c.2.2 0) = _; simp
@[simp] theorem ho3S1TangentCoords_basis₃ (c : HOCS1) :
    ho3S1TangentCoords (ho3S1Basis₃ c) = (0, 0, 1) := by
  change ((0 : ℝ), circleCoord c.2.1 0, circleCoord c.2.2 (circleBasis c.2.2)) = _; simp
@[simp] theorem ho3S1TangentCoords_mk (c : HOCS1) (v₁ : ℝ) (v₂ : TangentSpace (𝓡 1) c.2.1)
    (v₃ : TangentSpace (𝓡 1) c.2.2) :
    ho3S1TangentCoords (c := c) (v₁, v₂, v₃) =
      (v₁, circleCoord c.2.1 v₂, circleCoord c.2.2 v₃) := by rfl

/-- Tangent map of `hoCCover` at `c : HOC`. -/
theorem mfderiv_hoCCover (c : HOC) (w : TangentSpace IHO3 c) :
    mfderiv IHO3 IHOCS1 hoCCover c w =
      (w.1, w.2.1 • circleBasis (Circle.exp c.2.1), w.2.2 • circleBasis (Circle.exp c.2.2)) := by
  have hcc : hoCCover = fun x : HOC ↦ (x.1, Circle.exp x.2.1, Circle.exp x.2.2) :=
    funext hoCCover_apply
  rw [hcc]
  have h1 : ContMDiff IHO3 𝓘(ℝ, ℝ) ∞ (fun x : HOC ↦ x.1) := contMDiff_fst
  have h2 : ContMDiff IHO3 (𝓡 1) ∞ (fun x : HOC ↦ Circle.exp x.2.1) :=
    contMDiff_circleExp.comp (contMDiff_fst.comp contMDiff_snd)
  have h3 : ContMDiff IHO3 (𝓡 1) ∞ (fun x : HOC ↦ Circle.exp x.2.2) :=
    contMDiff_circleExp.comp (contMDiff_snd.comp contMDiff_snd)
  let w₂ : ℝ := w.2.1
  let w₃ : ℝ := w.2.2
  refine (mfderiv_prod3 (cmd_md' h1 c) (cmd_md' h2 c) (cmd_md' h3 c) w).trans
    (Prod.ext (by rw [mfderiv_fst]; rfl) (Prod.ext ?_ ?_))
  · have hc := ContinuousLinearMap.ext_iff.mp (mfderiv_comp c (cmd_md' contMDiff_circleExp c.2.1)
      (cmd_md' (contMDiff_fst.comp contMDiff_snd) c)) w
    have hc2 := ContinuousLinearMap.ext_iff.mp
      (mfderiv_comp c mdifferentiableAt_fst mdifferentiableAt_snd) w
    change mfderiv IHO3 (𝓡 1) (Circle.exp ∘ (Prod.fst ∘ Prod.snd)) c w =
      w₂ • circleBasis (Circle.exp c.2.1)
    rw [hc, ContinuousLinearMap.comp_apply]
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp c.2.1
      (mfderiv IHO3 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.snd) c w) = _
    rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]
    exact mfderiv_circleExp _ _
  · have hc := ContinuousLinearMap.ext_iff.mp (mfderiv_comp c (cmd_md' contMDiff_circleExp c.2.2)
      (cmd_md' (contMDiff_snd.comp contMDiff_snd) c)) w
    have hc2 := ContinuousLinearMap.ext_iff.mp
      (mfderiv_comp c mdifferentiableAt_snd mdifferentiableAt_snd) w
    change mfderiv IHO3 (𝓡 1) (Circle.exp ∘ (Prod.snd ∘ Prod.snd)) c w =
      w₃ • circleBasis (Circle.exp c.2.2)
    rw [hc, ContinuousLinearMap.comp_apply]
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp c.2.2
      (mfderiv IHO3 𝓘(ℝ, ℝ) (Prod.snd ∘ Prod.snd) c w) = _
    rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]
    exact mfderiv_circleExp _ _

/-- Standard basis vector `∂_{ρ'}` on `HOKS1`. -/
def ho2S1Basis₁ (k : HOKS1) : TangentSpace IHOKS1 k := ((1 : ℝ), 0)
/-- Standard basis vector `∂_σ` on `HOKS1`. -/
def ho2S1Basis₂ (k : HOKS1) : TangentSpace IHOKS1 k := (0, circleBasis k.2)

/-- Euler / scaling generator `Δ = (1/2)(r ∂_r + r' ∂_{r'})` on `HO4S1`. -/
def hoScalingGeneratorS1 (p : HO4S1) : TangentSpace IHO4S1 p :=
  (2⁻¹ * p.1.val, (0, 2⁻¹ * p.2.2.1.val, 0))

/-- Pushforward of `hoScalingGeneratorS1` by `polarMapS1` is `(1/2) • polarMapS1 p`. -/
theorem mvfderiv_polarMapS1_scalingGenerator (p : HO4S1) :
    mvfderiv IHO4S1 polarMapS1 p (hoScalingGeneratorS1 p) = (2⁻¹ : ℝ) • polarMapS1 p := by
  have hc : ho4S1TangentCoords (hoScalingGeneratorS1 p) =
      (2⁻¹ * p.1.val, (0, 2⁻¹ * p.2.2.1.val, 0)) := by
    rw [hoScalingGeneratorS1]
    exact (ho4S1TangentCoords_mk p (2⁻¹ * p.1.val) (0 : TangentSpace (𝓡 1) p.2.1)
      (2⁻¹ * p.2.2.1.val) (0 : TangentSpace (𝓡 1) p.2.2.2)).trans (by simp)
  rw [mvfderiv_polarMapS1, polarMapS1_def, hc]
  simp only [Prod.smul_mk, smul_eq_mul]; refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ring

/-- Canonical section `ι : HOCS1 → HO4S1`, `(ρ', θ, θ') ↦ (1, θ, ρ', θ')`. -/
def hoContactInclusionS1 (c : HOCS1) : HO4S1 := (1, c.2.1, c.1, c.2.2)
theorem hoScaleQuotientS1_proj_contactInclusion (c : HOCS1) :
    hoScaleQuotientS1.proj (hoContactInclusionS1 c) = c := by ext <;> simp [hoContactInclusionS1]
/-- Smoothness of `hoContactInclusionS1`. -/
theorem contMDiff_hoContactInclusionS1 : ContMDiff IHOCS1 IHO4S1 ∞ hoContactInclusionS1 :=
  contMDiff_const.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))

private lemma mfderiv_hoContactInclusionS1 (c : HOCS1) (v : TangentSpace IHOCS1 c) :
    mfderiv IHOCS1 IHO4S1 hoContactInclusionS1 c v = (0, (v.2.1, (v.1, v.2.2))) := by
  have h1 : ContMDiff IHOCS1 𝓘(ℝ, ℝ) ∞ (fun _ : HOCS1 ↦ (1 : PosRealGroup)) := contMDiff_const
  have h2 : ContMDiff IHOCS1 (𝓡 1) ∞ (fun x : HOCS1 ↦ x.2.1) := contMDiff_fst.comp contMDiff_snd
  have h3 : ContMDiff IHOCS1 𝓘(ℝ, ℝ) ∞ (fun x : HOCS1 ↦ x.1) := contMDiff_fst
  have h4 : ContMDiff IHOCS1 (𝓡 1) ∞ (fun x : HOCS1 ↦ x.2.2) := contMDiff_snd.comp contMDiff_snd
  refine (mfderiv_prod2 (cmd_md' h1 c) (cmd_md' (h2.prodMk (h3.prodMk h4)) c) v).trans
    (Prod.ext (by rw [mfderiv_const]; rfl)
      ((mfderiv_prod3 (cmd_md' h2 c) (cmd_md' h3 c) (cmd_md' h4 c) v).trans (Prod.ext ?_
        (Prod.ext (by rw [mfderiv_fst]; rfl) ?_))))
  · change mfderiv IHOCS1 (𝓡 1) (Prod.fst ∘ Prod.snd) c v = v.2.1
    rw [mfderiv_comp c mdifferentiableAt_fst mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]; rfl
  · change mfderiv IHOCS1 (𝓡 1) (Prod.snd ∘ Prod.snd) c v = v.2.2
    rw [mfderiv_comp c mdifferentiableAt_snd mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl

/-- **Global reduced contact 1-form `η = ι^*(i_Δ ω_Q)` on `HOCS1 = ℝ⁺ × S¹ × S¹`** (Example 3.2).
-/
def hoContactFormS1 : SmoothForm IHOCS1 HOCS1 ℝ 1 :=
  SmoothForm.mpullback (polarMapS1 ∘ hoContactInclusionS1)
    (contMDiff_polarMapS1.comp contMDiff_hoContactInclusionS1) canonicalSymplecticR4.radialPrimitive

/-- Characterization of `hoContactFormS1` as `ι^*(i_Δ ω_Q)`. -/
theorem hoContactFormS1_eq_mpullback_interior :
    hoContactFormS1.1 = TauCeti.mpullback IHOCS1 IHO4S1 hoContactInclusionS1
      (RoughForm.interior hoScalingGeneratorS1 hoSymplecticFormS1.1) := by
  ext c v; obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  rw [hoContactFormS1, SmoothForm.mpullback_apply, TauCeti.mpullback_apply,
    RoughForm.interior_apply]
  have hv1 : (fun i : Fin 1 ↦ mfderiv IHOCS1 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
      (polarMapS1 ∘ hoContactInclusionS1) c (![w] i)) =
      ![mfderiv IHOCS1 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMapS1 ∘ hoContactInclusionS1) c w] := by
    ext i; fin_cases i; rfl
  have hv2 : (fun i : Fin 1 ↦ mfderiv IHOCS1 IHO4S1 hoContactInclusionS1 c (![w] i)) =
      ![mfderiv IHOCS1 IHO4S1 hoContactInclusionS1 c w] := by ext i; fin_cases i; rfl
  rw [hv1, hv2, ← SmoothBundleForm.eval₂_apply, hoSymplecticFormS1_def,
    SmoothForm.eval₂_mpullback, canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq,
    mvfderiv_polarMapS1_scalingGenerator, canonicalSymplecticR4.radialPrimitive_apply]
  have hc := mvfderiv_comp_apply c (cmd_md' contMDiff_polarMapS1 (hoContactInclusionS1 c))
    (cmd_md' contMDiff_hoContactInclusionS1 c) w
  have hm : (mfderiv IHOCS1 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMapS1 ∘ hoContactInclusionS1) c w :
      (ℝ × ℝ) × (ℝ × ℝ)) = mvfderiv IHOCS1 (polarMapS1 ∘ hoContactInclusionS1) c w := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
  change 2⁻¹ * canonicalSymplecticR4 (polarMapS1 (hoContactInclusionS1 c))
      (mfderiv IHOCS1 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMapS1 ∘ hoContactInclusionS1) c w) = _
  rw [hm, hc, canonicalSymplecticR4_apply, canonicalSymplecticR4_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma mvfderiv_polar_contactInclusion (c : HOCS1) (v : TangentSpace IHOCS1 c) :
    mvfderiv IHOCS1 (polarMapS1 ∘ hoContactInclusionS1) c v =
      ((-(c.2.1 : ℂ).im * (ho3S1TangentCoords v).2.1, (c.2.1 : ℂ).re * (ho3S1TangentCoords v).2.1),
       ((c.2.2 : ℂ).re * (ho3S1TangentCoords v).1 -
          c.1.val * (c.2.2 : ℂ).im * (ho3S1TangentCoords v).2.2,
        (c.2.2 : ℂ).im * (ho3S1TangentCoords v).1 +
          c.1.val * (c.2.2 : ℂ).re * (ho3S1TangentCoords v).2.2)) := by
  have hc := mvfderiv_comp_apply c (cmd_md' contMDiff_polarMapS1 (hoContactInclusionS1 c))
    (cmd_md' contMDiff_hoContactInclusionS1 c) v
  have hdp := mvfderiv_polarMapS1 (hoContactInclusionS1 c)
    (mfderiv IHOCS1 IHO4S1 hoContactInclusionS1 c v)
  have hco : ho4S1TangentCoords (mfderiv IHOCS1 IHO4S1 hoContactInclusionS1 c v) =
      (0, ((ho3S1TangentCoords v).2.1, (ho3S1TangentCoords v).1, (ho3S1TangentCoords v).2.2)) := by
    rw [mfderiv_hoContactInclusionS1]
    let v₂ : TangentSpace (𝓡 1) c.2.1 := v.2.1
    let v₃ : TangentSpace (𝓡 1) c.2.2 := v.2.2
    exact (ho4S1TangentCoords_mk (hoContactInclusionS1 c) 0 v₂ v.1 v₃).trans rfl
  rw [hc, hdp, hco]; simp [hoContactInclusionS1]

/-- Coordinate formula for `hoContactFormS1` (Example 3.2). -/
theorem hoContactFormS1_apply (c : HOCS1) (v : TangentSpace IHOCS1 c) :
    hoContactFormS1.1 c ![v] =
      2⁻¹ * ((c.2.1 * c.2.2⁻¹ : ℂ).re * (ho3S1TangentCoords v).1 +
        c.1.val * (c.2.1 * c.2.2⁻¹ : ℂ).im *
          ((ho3S1TangentCoords v).2.1 + (ho3S1TangentCoords v).2.2)) := by
  rw [hoContactFormS1, SmoothForm.mpullback_apply]
  have hv : (fun i : Fin 1 ↦ mfderiv IHOCS1 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
      (polarMapS1 ∘ hoContactInclusionS1) c (![v] i)) =
      ![mfderiv IHOCS1 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMapS1 ∘ hoContactInclusionS1) c v] := by
    ext i; fin_cases i; rfl
  rw [hv, canonicalSymplecticR4.radialPrimitive_apply]
  have hm : (mfderiv IHOCS1 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMapS1 ∘ hoContactInclusionS1) c v :
      (ℝ × ℝ) × (ℝ × ℝ)) = mvfderiv IHOCS1 (polarMapS1 ∘ hoContactInclusionS1) c v := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
  change 2⁻¹ * canonicalSymplecticR4 (polarMapS1 (hoContactInclusionS1 c))
      (mfderiv IHOCS1 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (polarMapS1 ∘ hoContactInclusionS1) c v) = _
  rw [hm, mvfderiv_polar_contactInclusion, polarMapS1_def, canonicalSymplecticR4_apply]
  simp only [hoContactInclusionS1, PosRealGroup.val_one, one_mul, circle_div_re, circle_div_im]
  ring

/-- Exterior derivative `dη` on `HOCS1` (Example 3.2). -/
theorem mextDeriv_hoContactFormS1_apply (c : HOCS1) (v w : TangentSpace IHOCS1 c) :
    mextDeriv hoContactFormS1.1 c ![v, w] =
      (c.2.1 * c.2.2⁻¹ : ℂ).im * ((ho3S1TangentCoords v).1 * (ho3S1TangentCoords w).2.1 -
            (ho3S1TangentCoords w).1 * (ho3S1TangentCoords v).2.1) +
        c.1.val * (c.2.1 * c.2.2⁻¹ : ℂ).re *
          ((ho3S1TangentCoords v).2.1 * (ho3S1TangentCoords w).2.2 -
            (ho3S1TangentCoords w).2.1 * (ho3S1TangentCoords v).2.2) := by
  have hd : mextDeriv hoContactFormS1.1 =
      (SmoothForm.mpullback (polarMapS1 ∘ hoContactInclusionS1)
        (contMDiff_polarMapS1.comp contMDiff_hoContactInclusionS1)
        canonicalSymplecticR4.constSmooth).1 := by
    have h0 := congrArg Subtype.val (SmoothForm.mextDerivₗ_mpullback
      (polarMapS1 ∘ hoContactInclusionS1) (contMDiff_polarMapS1.comp contMDiff_hoContactInclusionS1)
      1 canonicalSymplecticR4.radialPrimitive)
    simpa only [hoContactFormS1, mextDerivₗ_apply, SmoothForm.coe_mpullback,
      canonicalSymplecticR4.mextDeriv_radialPrimitive] using h0
  rw [hd, ← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback,
    canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq, canonicalSymplecticR4_apply,
    mvfderiv_polar_contactInclusion, mvfderiv_polar_contactInclusion]
  simp only [circle_div_re, circle_div_im]; ring

/-- `hoContactFormS1` is a genuine global contact 1-form on `HOCS1 = ℝ⁺ × S¹ × S¹` (Example 3.2).
-/
theorem isContactForm_hoContactFormS1 : hoContactFormS1.IsContactForm := by
  rw [SmoothForm.isContactForm_iff]; intro c
  set cs : ℝ := (c.2.1 * c.2.2⁻¹ : ℂ).re
  set sn : ℝ := (c.2.1 * c.2.2⁻¹ : ℂ).im
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  have hcs : cs ^ 2 + sn ^ 2 = 1 := Circle.re_sq_add_im_sq (c.2.1 * c.2.2⁻¹)
  refine ⟨⟨(2 * cs) • ho3S1Basis₁ c + (2 * sn / c.1.val) • ho3S1Basis₃ c, ?_⟩, fun v hv hdeg ↦ ?_⟩
  · rw [hoContactFormS1_apply]
    have hc : ho3S1TangentCoords ((2 * cs) • ho3S1Basis₁ c + (2 * sn / c.1.val) • ho3S1Basis₃ c) =
        (2 * cs, (0, 2 * sn / c.1.val)) := by simp
    rw [hc]; change 2⁻¹ * (cs * (2 * cs) + c.1.val * sn * (0 + 2 * sn / c.1.val)) ≠ 0
    have h1 : 2⁻¹ * (cs * (2 * cs) + c.1.val * sn * (0 + 2 * sn / c.1.val)) = 1 := by
      field_simp [hr]; linear_combination 2 * hcs
    rw [h1]; exact one_ne_zero
  · let w₁ : TangentSpace IHOCS1 c := ho3S1Basis₂ c - ho3S1Basis₃ c
    let w₂ : TangentSpace IHOCS1 c := (c.1.val * sn) • ho3S1Basis₁ c - cs • ho3S1Basis₂ c
    have hw₁ : hoContactFormS1.1 c ![w₁] = 0 := by
      rw [hoContactFormS1_apply]; dsimp [w₁]; rw [sub_eq_add_neg, ho3S1TangentCoords_add,
        show ho3S1TangentCoords (-ho3S1Basis₃ c) =
            (-1 : ℝ) • ho3S1TangentCoords (ho3S1Basis₃ c) from by
          rw [← ho3S1TangentCoords_smul, neg_one_smul]]
      simp
    have hw₂ : hoContactFormS1.1 c ![w₂] = 0 := by
      rw [hoContactFormS1_apply]; dsimp [w₂]; rw [sub_eq_add_neg, ho3S1TangentCoords_add,
        show ho3S1TangentCoords (-(cs • ho3S1Basis₂ c)) = (-cs) • ho3S1TangentCoords (ho3S1Basis₂ c)
          from by rw [← ho3S1TangentCoords_smul, neg_smul]]
      simp [cs, sn]; ring
    have he0 : cs * (ho3S1TangentCoords v).1 + c.1.val * sn * ((ho3S1TangentCoords v).2.1 +
        (ho3S1TangentCoords v).2.2) = 0 := by
      rw [hoContactFormS1_apply] at hv; linarith
    have hd1 := hdeg w₁ hw₁; rw [mextDeriv_hoContactFormS1_apply] at hd1
    have hcw₁ : ho3S1TangentCoords w₁ = (0, 1, -1) := by
      dsimp [w₁]; rw [sub_eq_add_neg, ho3S1TangentCoords_add,
        show ho3S1TangentCoords (-ho3S1Basis₃ c) =
            (-1 : ℝ) • ho3S1TangentCoords (ho3S1Basis₃ c) from by
          rw [← ho3S1TangentCoords_smul, neg_one_smul]]
      simp
    rw [hcw₁] at hd1
    have hd2 := hdeg w₂ hw₂; rw [mextDeriv_hoContactFormS1_apply] at hd2
    have hcw₂ : ho3S1TangentCoords w₂ = (c.1.val * sn, -cs, 0) := by
      dsimp [w₂]; rw [sub_eq_add_neg, ho3S1TangentCoords_add,
        show ho3S1TangentCoords (-(cs • ho3S1Basis₂ c)) = (-cs) • ho3S1TangentCoords (ho3S1Basis₂ c)
          from by rw [← ho3S1TangentCoords_smul, neg_smul]]
      simp
    rw [hcw₂] at hd2
    change sn * _ + c.1.val * cs * _ = 0 at hd1 hd2
    have hd1' : sn * (ho3S1TangentCoords v).1 - c.1.val * cs * ((ho3S1TangentCoords v).2.1 +
        (ho3S1TangentCoords v).2.2) = 0 := by linear_combination hd1
    have hsum : (ho3S1TangentCoords v).2.1 + (ho3S1TangentCoords v).2.2 = 0 := by
      have hm : c.1.val * ((ho3S1TangentCoords v).2.1 + (ho3S1TangentCoords v).2.2) = 0 := by
        calc c.1.val * ((ho3S1TangentCoords v).2.1 + (ho3S1TangentCoords v).2.2)
            = c.1.val * (cs ^ 2 + sn ^ 2) *
                ((ho3S1TangentCoords v).2.1 + (ho3S1TangentCoords v).2.2) := by
              rw [hcs, mul_one]
          _ = sn * (cs * (ho3S1TangentCoords v).1 + c.1.val * sn *
                ((ho3S1TangentCoords v).2.1 + (ho3S1TangentCoords v).2.2)) -
              cs * (sn * (ho3S1TangentCoords v).1 - c.1.val * cs *
                ((ho3S1TangentCoords v).2.1 + (ho3S1TangentCoords v).2.2)) := by ring
          _ = 0 := by rw [he0, hd1']; ring
      exact (mul_eq_zero.mp hm).resolve_left hr
    have hv1' : (ho3S1TangentCoords v).1 = 0 := by
      have h0 : cs * (ho3S1TangentCoords v).1 = 0 := by
        rw [hsum, mul_zero, add_zero] at he0; exact he0
      have h0' : sn * (ho3S1TangentCoords v).1 = 0 := by
        rw [hsum, mul_zero, sub_zero] at hd1'; exact hd1'
      calc (ho3S1TangentCoords v).1
          = (cs ^ 2 + sn ^ 2) * (ho3S1TangentCoords v).1 := by rw [hcs, one_mul]
        _ = cs * (cs * (ho3S1TangentCoords v).1) + sn * (sn * (ho3S1TangentCoords v).1) := by ring
        _ = 0 := by rw [h0, h0']; ring
    have hv3 : (ho3S1TangentCoords v).2.2 = 0 := by
      have hv2_eq : (ho3S1TangentCoords v).2.1 = -(ho3S1TangentCoords v).2.2 := by linarith [hsum]
      rw [hv1', hv2_eq] at hd2
      have hc0 : c.1.val * (cs ^ 2 + sn ^ 2) * (ho3S1TangentCoords v).2.2 = 0 := by
        linear_combination hd2
      rw [hcs, mul_one] at hc0; exact (mul_eq_zero.mp hc0).resolve_left hr
    have hv2 : (ho3S1TangentCoords v).2.1 = 0 := by linarith [hsum, hv3]
    apply (ho3S1TangentEquiv c).injective
    change ho3S1TangentCoords v = ho3S1TangentEquiv c 0
    rw [map_zero]; exact Prod.ext hv1' (Prod.ext hv2 hv3)

/-- **Reeb vector field `ℛ` of `hoContactFormS1` on `HOCS1`** (Example 3.2). -/
theorem reebVectorField_hoContactFormS1 (c : HOCS1) :
    hoContactFormS1.reebVectorField c =
      (2 * (c.2.1 * c.2.2⁻¹ : ℂ).re) • ho3S1Basis₁ c +
        (2 * (c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) • ho3S1Basis₃ c := by
  let R₀ : TangentSpace IHOCS1 c := (2 * (c.2.1 * c.2.2⁻¹ : ℂ).re) • ho3S1Basis₁ c +
    (2 * (c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) • ho3S1Basis₃ c
  have hR₀ : ho3S1TangentCoords R₀ =
      (2 * (c.2.1 * c.2.2⁻¹ : ℂ).re, (0, 2 * (c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val)) := by simp [R₀]
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  have hcs : (c.2.1 * c.2.2⁻¹ : ℂ).re ^ 2 + (c.2.1 * c.2.2⁻¹ : ℂ).im ^ 2 = 1 :=
    Circle.re_sq_add_im_sq (c.2.1 * c.2.2⁻¹)
  refine (isContactForm_hoContactFormS1.eq_reebVectorField_iff_kerDistribution.2 ⟨?_, ?_⟩).symm
  · rw [hoContactFormS1_apply, hR₀]; field_simp [hr]; linear_combination 2 * hcs
  · intro w _; rw [mextDeriv_hoContactFormS1_apply, hR₀]; field_simp [hr]; ring

/-! ### 2. Contact Hamiltonian vector field, Jacobi bracket (Eq. (16)), and Eq. (17) -/

/-- Exact formula for `hoContactFormS1.contactHamiltonianVectorField h` (Example 3.2). -/
theorem contactHamiltonianVectorField_hoContactFormS1_apply {h : HOCS1 → ℝ} {c : HOCS1} :
    hoContactFormS1.contactHamiltonianVectorField h c =
      (2 * h c * (c.2.1 * c.2.2⁻¹ : ℂ).re -
          (c.2.1 * c.2.2⁻¹ : ℂ).im * mvfderiv IHOCS1 h c (ho3S1Basis₂ c) +
          (c.2.1 * c.2.2⁻¹ : ℂ).im * mvfderiv IHOCS1 h c (ho3S1Basis₃ c)) • ho3S1Basis₁ c +
      ((c.2.1 * c.2.2⁻¹ : ℂ).im * mvfderiv IHOCS1 h c (ho3S1Basis₁ c) -
          ((c.2.1 * c.2.2⁻¹ : ℂ).re / c.1.val) * mvfderiv IHOCS1 h c (ho3S1Basis₃ c)) •
        ho3S1Basis₂ c +
      ((2 * h c * (c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) -
          (c.2.1 * c.2.2⁻¹ : ℂ).im * mvfderiv IHOCS1 h c (ho3S1Basis₁ c) +
          ((c.2.1 * c.2.2⁻¹ : ℂ).re / c.1.val) * mvfderiv IHOCS1 h c (ho3S1Basis₂ c)) •
        ho3S1Basis₃ c := by
  let a₁ := 2 * h c * (c.2.1 * c.2.2⁻¹ : ℂ).re - (c.2.1 * c.2.2⁻¹ : ℂ).im *
    mvfderiv IHOCS1 h c (ho3S1Basis₂ c) + (c.2.1 * c.2.2⁻¹ : ℂ).im *
    mvfderiv IHOCS1 h c (ho3S1Basis₃ c)
  let a₂ := (c.2.1 * c.2.2⁻¹ : ℂ).im * mvfderiv IHOCS1 h c (ho3S1Basis₁ c) -
    ((c.2.1 * c.2.2⁻¹ : ℂ).re / c.1.val) * mvfderiv IHOCS1 h c (ho3S1Basis₃ c)
  let a₃ := (2 * h c * (c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) - (c.2.1 * c.2.2⁻¹ : ℂ).im *
    mvfderiv IHOCS1 h c (ho3S1Basis₁ c) + ((c.2.1 * c.2.2⁻¹ : ℂ).re / c.1.val) *
    mvfderiv IHOCS1 h c (ho3S1Basis₂ c)
  let X₀ : TangentSpace IHOCS1 c := a₁ • ho3S1Basis₁ c + a₂ • ho3S1Basis₂ c + a₃ • ho3S1Basis₃ c
  have hX₀ : ho3S1TangentCoords X₀ = (a₁, a₂, a₃) := by simp [X₀]
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  have hcs : (c.2.1 * c.2.2⁻¹ : ℂ).re ^ 2 + (c.2.1 * c.2.2⁻¹ : ℂ).im ^ 2 = 1 :=
    Circle.re_sq_add_im_sq (c.2.1 * c.2.2⁻¹)
  have h1 : hoContactFormS1.1 c ![X₀] = h c := by
    rw [hoContactFormS1_apply, hX₀]; dsimp only [a₁, a₂, a₃]; field_simp [hr]
    linear_combination 2 * h c * hcs
  have h2 : ∀ v : TangentSpace IHOCS1 c, mextDeriv hoContactFormS1.1 c ![X₀, v] =
      mvfderiv IHOCS1 h c (hoContactFormS1.reebVectorField c) * hoContactFormS1.1 c ![v] -
        mvfderiv IHOCS1 h c v := fun v ↦ by
    have hdec : v = (ho3S1TangentCoords v).1 • ho3S1Basis₁ c +
        (ho3S1TangentCoords v).2.1 • ho3S1Basis₂ c +
        (ho3S1TangentCoords v).2.2 • ho3S1Basis₃ c := by
      apply (ho3S1TangentEquiv c).injective; change ho3S1TangentCoords v = ho3S1TangentCoords _
      ext <;> simp
    have hdv : mvfderiv IHOCS1 h c v =
        (ho3S1TangentCoords v).1 * mvfderiv IHOCS1 h c (ho3S1Basis₁ c) +
          (ho3S1TangentCoords v).2.1 * mvfderiv IHOCS1 h c (ho3S1Basis₂ c) +
          (ho3S1TangentCoords v).2.2 * mvfderiv IHOCS1 h c (ho3S1Basis₃ c) := by
      conv_lhs => rw [hdec]; simp only [map_add, map_smul, smul_eq_mul]
    have hdR : mvfderiv IHOCS1 h c (hoContactFormS1.reebVectorField c) =
        2 * (c.2.1 * c.2.2⁻¹ : ℂ).re * mvfderiv IHOCS1 h c (ho3S1Basis₁ c) +
          (2 * (c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) * mvfderiv IHOCS1 h c (ho3S1Basis₃ c) := by
      rw [reebVectorField_hoContactFormS1]; simp only [map_add, map_smul, smul_eq_mul]
    rw [mextDeriv_hoContactFormS1_apply, hoContactFormS1_apply, hX₀, hdv, hdR]
    dsimp only [a₁, a₂, a₃]; field_simp [hr]
    linear_combination c.1.val * (-(ho3S1TangentCoords v).1 * mvfderiv IHOCS1 h c (ho3S1Basis₁ c) -
      (ho3S1TangentCoords v).2.1 * mvfderiv IHOCS1 h c (ho3S1Basis₂ c) -
      (ho3S1TangentCoords v).2.2 * mvfderiv IHOCS1 h c (ho3S1Basis₃ c)) * hcs
  have hcf : hoContactFormS1.contactFlat c X₀ =
      (h c + mvfderiv IHOCS1 h c (hoContactFormS1.reebVectorField c)) •
        SmoothForm.degreeOneEquiv hoContactFormS1 c - mvfderiv IHOCS1 h c := by
    ext v; simp only [SmoothForm.contactFlat_apply, h1, h2 v,
      SmoothForm.degreeOneEquiv_apply_apply_vec, sub_apply, smul_apply, smul_eq_mul]; ring
  exact (isContactForm_hoContactFormS1.isInvertible_contactFlat c).injective
    ((isContactForm_hoContactFormS1.contactFlat_contactHamiltonianVectorField h c).trans hcf.symm)

private lemma contactHamiltonianVectorField_neg_hoContactFormS1 (h : HOCS1 → ℝ) (c : HOCS1) :
    (-hoContactFormS1).contactHamiltonianVectorField h c =
      -hoContactFormS1.contactHamiltonianVectorField h c := by
  have hneg : (-hoContactFormS1).IsContactForm :=
    SmoothForm.isContactForm_neg_iff.2 isContactForm_hoContactFormS1
  have hcf : (-hoContactFormS1).contactFlat c (-hoContactFormS1.contactHamiltonianVectorField h c) =
      (h c + mvfderiv IHOCS1 h c ((-hoContactFormS1).reebVectorField c)) •
        SmoothForm.degreeOneEquiv (-hoContactFormS1) c - mvfderiv IHOCS1 h c := by
    ext v
    have h1 := isContactForm_hoContactFormS1.apply_contactHamiltonianVectorField h c
    have h2 := isContactForm_hoContactFormS1.mextDeriv_contactHamiltonianVectorField_left h c v
    have hR := isContactForm_hoContactFormS1.reebVectorField_neg c
    have hα : (-hoContactFormS1).1 c ![hoContactFormS1.contactHamiltonianVectorField h c] =
        -hoContactFormS1.1 c ![hoContactFormS1.contactHamiltonianVectorField h c] := rfl
    have hαv : (-hoContactFormS1).1 c ![v] = -hoContactFormS1.1 c ![v] := rfl
    have hdegv : (SmoothForm.degreeOneEquiv (-hoContactFormS1) c) v =
        -hoContactFormS1.1 c ![v] := by rw [SmoothForm.degreeOneEquiv_apply_apply_vec]; exact hαv
    have hαn : (-hoContactFormS1).1 c ![-hoContactFormS1.contactHamiltonianVectorField h c] =
        -(-hoContactFormS1).1 c ![hoContactFormS1.contactHamiltonianVectorField h c] := by
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_neg,
        SmoothForm.degreeOneEquiv_apply_apply_vec]
    have hd1 : mextDeriv (-hoContactFormS1).1 c
          ![-hoContactFormS1.contactHamiltonianVectorField h c, v] =
        mextDeriv hoContactFormS1.1 c ![hoContactFormS1.contactHamiltonianVectorField h c, v] := by
      have hm : mextDeriv (-hoContactFormS1).1 = -mextDeriv hoContactFormS1.1 := by
        rw [show (-hoContactFormS1).1 = -hoContactFormS1.1 from rfl, mextDeriv_neg]
      rw [hm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply, SmoothForm.mextDeriv_eq_bilinFormAt,
        map_neg, LinearMap.neg_apply, neg_neg, ← SmoothForm.mextDeriv_eq_bilinFormAt]
    rw [SmoothForm.contactFlat_apply]
    simp only [sub_apply, smul_apply, smul_eq_mul, hR, hαn, hα, hαv, h1, hd1, h2]
    rw [hdegv, map_neg]; ring
  exact (hneg.isInvertible_contactFlat c).injective
    ((hneg.contactFlat_contactHamiltonianVectorField h c).trans hcf.symm)

/-- **Jacobi bracket of `-η` on `HOCS1`** (Example 3.2, Eq. (16)). -/
theorem jacobiBracket_neg_hoContactFormS1_apply (h₁ h₂ : HOCS1 → ℝ) (c : HOCS1) :
    (-hoContactFormS1).jacobiBracket h₁ h₂ c =
      -2 * (c.2.1 * c.2.2⁻¹ : ℂ).re * (h₁ c * mvfderiv IHOCS1 h₂ c (ho3S1Basis₁ c) -
            h₂ c * mvfderiv IHOCS1 h₁ c (ho3S1Basis₁ c)) -
        (2 * (c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) * (h₁ c * mvfderiv IHOCS1 h₂ c (ho3S1Basis₃ c) -
            h₂ c * mvfderiv IHOCS1 h₁ c (ho3S1Basis₃ c)) +
        (c.2.1 * c.2.2⁻¹ : ℂ).im *
          (mvfderiv IHOCS1 h₁ c (ho3S1Basis₁ c) * mvfderiv IHOCS1 h₂ c (ho3S1Basis₃ c) -
            mvfderiv IHOCS1 h₁ c (ho3S1Basis₃ c) * mvfderiv IHOCS1 h₂ c (ho3S1Basis₁ c)) -
        (c.2.1 * c.2.2⁻¹ : ℂ).im *
          (mvfderiv IHOCS1 h₁ c (ho3S1Basis₁ c) * mvfderiv IHOCS1 h₂ c (ho3S1Basis₂ c) -
            mvfderiv IHOCS1 h₁ c (ho3S1Basis₂ c) * mvfderiv IHOCS1 h₂ c (ho3S1Basis₁ c)) -
        ((c.2.1 * c.2.2⁻¹ : ℂ).re / c.1.val) *
          (mvfderiv IHOCS1 h₁ c (ho3S1Basis₂ c) * mvfderiv IHOCS1 h₂ c (ho3S1Basis₃ c) -
            mvfderiv IHOCS1 h₁ c (ho3S1Basis₃ c) * mvfderiv IHOCS1 h₂ c (ho3S1Basis₂ c)) := by
  have hneg : (-hoContactFormS1).IsContactForm :=
    SmoothForm.isContactForm_neg_iff.2 isContactForm_hoContactFormS1
  rw [hneg.jacobiBracket_eq_mvfderiv, contactHamiltonianVectorField_neg_hoContactFormS1,
    isContactForm_hoContactFormS1.reebVectorField_neg, map_neg, map_neg,
    contactHamiltonianVectorField_hoContactFormS1_apply, reebVectorField_hoContactFormS1]
  simp only [map_add, map_smul, smul_eq_mul]; ring

private lemma contMDiff_jacobiBracket_neg_hoContactFormS1 (f₁ f₂ : C^∞⟮IHOCS1, HOCS1; ℝ⟯) :
    ContMDiff IHOCS1 𝓘(ℝ, ℝ) ∞ ((-hoContactFormS1).jacobiBracket f₁ f₂) := by
  have hneg : (-hoContactFormS1).IsContactForm :=
    SmoothForm.isContactForm_neg_iff.2 isContactForm_hoContactFormS1
  rw [funext (hneg.jacobiBracket_eq_mvfderiv f₁ f₂)]
  exact ((f₂.contMDiff.contMDiff_mvfderiv_apply le_rfl).comp
      (hneg.contMDiff_contactHamiltonianVectorField le_rfl (by simpa using f₁.contMDiff))).sub
    (f₂.contMDiff.mul
      (hneg.contMDiff_mvfderiv_reebVectorField le_rfl (by simpa using f₁.contMDiff)))

/-- Jacobi bracket bilinear operator on `C^∞(HOCS1, ℝ)` for `-hoContactFormS1`. -/
def negHoContactJacobiBracketS1 :
    C^∞⟮IHOCS1, HOCS1; ℝ⟯ →ₗ[ℝ] C^∞⟮IHOCS1, HOCS1; ℝ⟯ →ₗ[ℝ] C^∞⟮IHOCS1, HOCS1; ℝ⟯ where
  toFun f₁ :=
    { toFun := fun f₂ ↦
        ⟨(-hoContactFormS1).jacobiBracket f₁ f₂, contMDiff_jacobiBracket_neg_hoContactFormS1 f₁ f₂⟩
      map_add' := fun f₂ f₃ ↦ ContMDiffMap.ext fun _ ↦
        (-hoContactFormS1).jacobiBracket_add_right (cmd_md' f₂.contMDiff _) (cmd_md' f₃.contMDiff _)
      map_smul' := fun r _ ↦ ContMDiffMap.ext fun c ↦
        (-hoContactFormS1).jacobiBracket_const_smul_right r c }
  map_add' f₁ f₂ := LinearMap.ext fun _ ↦ ContMDiffMap.ext fun _ ↦
    (-hoContactFormS1).jacobiBracket_add_left (cmd_md' f₁.contMDiff _) (cmd_md' f₂.contMDiff _)
  map_smul' r _ := LinearMap.ext fun _ ↦ ContMDiffMap.ext fun c ↦
    (-hoContactFormS1).jacobiBracket_const_smul_left r c

/-- `negHoContactJacobiBracketS1` satisfies the Jacobi bracket axioms on `C^∞(HOCS1, ℝ)`. -/
theorem isJacobiBracket_negHoContactJacobiBracketS1 :
    negHoContactJacobiBracketS1.IsJacobiBracket := by
  have hneg : (-hoContactFormS1).IsContactForm :=
    SmoothForm.isContactForm_neg_iff.2 isContactForm_hoContactFormS1
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  refine ⟨fun f ↦ ContMDiffMap.ext fun c ↦ (-hoContactFormS1).jacobiBracket_self f c,
    fun f g h ↦ ContMDiffMap.ext fun c ↦ hneg.jacobiBracket_jacobi
      (f.contMDiff.of_le (by simp)) (g.contMDiff.of_le (by simp)) (h.contMDiff.of_le (by simp)) c,
    fun f g h ↦ ContMDiffMap.ext fun c ↦ ?_⟩
  change ((-hoContactFormS1).jacobiBracket f (⇑(g * h)) c) =
    g c * ((-hoContactFormS1).jacobiBracket f h c) +
      h c * ((-hoContactFormS1).jacobiBracket f g c) -
      g c * h c * ((-hoContactFormS1).jacobiBracket f (⇑(1 : C^∞⟮IHOCS1, HOCS1; ℝ⟯)) c)
  have hgh : (⇑(g * h) : HOCS1 → ℝ) = ⇑g * ⇑h := rfl
  have h1 : (⇑(1 : C^∞⟮IHOCS1, HOCS1; ℝ⟯) : HOCS1 → ℝ) = fun _ ↦ 1 := rfl
  rw [hgh, h1, hneg.jacobiBracket_mul_right (cmd_md' g.contMDiff c) (cmd_md' h.contMDiff c),
    hneg.jacobiBracket_const_right]; ring

/-- Contact Hamiltonian `h_H(ρ', θ, θ') = (1 + ρ'²)/2` on `HOCS1`. -/
def hoContactHamiltonianS1 : C^∞⟮IHOCS1, HOCS1; ℝ⟯ :=
  ⟨fun c ↦ (1 + c.1.val ^ 2) / 2,
   ((contMDiff_const.add ((PosRealGroup.contMDiff_val.comp contMDiff_fst).pow 2)).div_const 2)⟩
@[simp] theorem hoContactHamiltonianS1_apply (c : HOCS1) :
    hoContactHamiltonianS1 c = (1 + c.1.val ^ 2) / 2 := by rfl
@[simp] theorem hoContactHamiltonianS1_comp_hoCCover :
    (hoContactHamiltonianS1 : HOCS1 → ℝ) ∘ hoCCover = hoContactHamiltonian := by
  funext c; rw [Function.comp_apply, hoCCover_apply]; simp

/-- Coordinate formula for `X_{h_H}^η` on `HOCS1` (Eq. (17)). -/
theorem contactHamiltonianVectorField_hoContactHamiltonianS1 (c : HOCS1) :
    hoContactFormS1.contactHamiltonianVectorField hoContactHamiltonianS1 c =
      ((1 + c.1.val ^ 2) * (c.2.1 * c.2.2⁻¹ : ℂ).re) • ho3S1Basis₁ c +
        (c.1.val * (c.2.1 * c.2.2⁻¹ : ℂ).im) • ho3S1Basis₂ c +
        ((c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) • ho3S1Basis₃ c := by
  have hd : ∀ w : TangentSpace IHOCS1 c,
      mvfderiv IHOCS1 hoContactHamiltonianS1 c w = c.1.val * (ho3S1TangentCoords w).1 := fun w ↦ by
    have hv := mvfderiv_real_comp (g := fun x : ℝ ↦ (1 + x ^ 2) / 2)
      (f := fun x : HOCS1 ↦ x.1.val)
      (by simpa using ((hasDerivAt_id c.1.val).pow 2 |>.const_add 1 |>.div_const 2))
      (cmd_md' (PosRealGroup.contMDiff_val.comp contMDiff_fst) c) w
    have hfst : mvfderiv IHOCS1 (fun x : HOCS1 ↦ x.1.val) c w = (ho3S1TangentCoords w).1 :=
      (TauCeti.mvfderiv_comp_fst_apply (J := (𝓡 1).prod (𝓡 1)) PosRealGroup.val c w).trans
        (mvfderiv_posRealVal c.1 w.1)
    change mvfderiv IHOCS1 (fun x : HOCS1 ↦ (fun t : ℝ ↦ (1 + t ^ 2) / 2) x.1.val) c w = _
    rw [hv, hfst]
  rw [contactHamiltonianVectorField_hoContactFormS1_apply, hd, hd, hd]
  simp only [hoContactHamiltonianS1_apply, ho3S1TangentCoords_basis₁, ho3S1TangentCoords_basis₂,
    ho3S1TangentCoords_basis₃, mul_one, mul_zero, sub_zero, add_zero]
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  apply (ho3S1TangentEquiv c).injective; change ho3S1TangentCoords _ = ho3S1TangentCoords _
  simp only [ho3S1TangentCoords_add, ho3S1TangentCoords_smul, ho3S1TangentCoords_basis₁,
    ho3S1TangentCoords_basis₂, ho3S1TangentCoords_basis₃]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by field_simp [hr]; ring))

/-- Projection `T p(X_H^{ω_Q}) = -X_{h_H}^η` on `HO4S1 → HOCS1` (Example 3.2, Eq. (17)). -/
theorem mfderiv_hoScaleQuotientS1_hamiltonianVectorField (p : HO4S1) :
    mfderiv IHO4S1 IHOCS1 hoScaleQuotientS1.proj p
        (hoSymplecticFormS1.hamiltonianVectorField hoHamiltonianS1 p) =
      -hoContactFormS1.contactHamiltonianVectorField hoContactHamiltonianS1
        (hoScaleQuotientS1.proj p) := by
  have hr : p.1.val ≠ 0 := p.1.pos.ne'
  have hr' : p.2.2.1.val ≠ 0 := p.2.2.1.pos.ne'
  have hproj_eq : hoScaleQuotientS1.proj = fun q : HO4S1 ↦ (q.2.2.1 * q.1⁻¹, q.2.1, q.2.2.2) :=
    funext hoScaleQuotientS1_proj
  have hproj : ∀ v : TangentSpace IHO4S1 p,
      mfderiv IHO4S1 IHOCS1 hoScaleQuotientS1.proj p v =
        ((v.2.2.1 - p.2.2.1.val * p.1.val⁻¹ * v.1) * p.1.val⁻¹, (v.2.1, v.2.2.2)) := by
    intro v
    rw [hproj_eq]
    have h1 : ContMDiff IHO4S1 𝓘(ℝ, ℝ) ∞ (fun q : HO4S1 ↦ q.2.2.1 * q.1⁻¹) :=
      (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).mul contMDiff_fst.inv
    have h2 := contMDiff_ho4S1_θ
    have h3 := contMDiff_ho4S1_θ'
    have hp1 : mfderiv IHO4S1 𝓘(ℝ, ℝ) (fun q : HO4S1 ↦ q.2.2.1 * q.1⁻¹) p v =
        (v.2.2.1 - p.2.2.1.val * p.1.val⁻¹ * v.1) * p.1.val⁻¹ := by
      have hmv := congrArg (fun L : TangentSpace IHO4S1 p →L[ℝ] ℝ ↦ L v)
        (mvfderiv_mul (𝕜 := ℝ) (cmd_md' contMDiff_ho4S1_r' p)
          ((cmd_md' contMDiff_ho4S1_r p).inv hr))
      have hi := mvfderiv_real_comp (g := fun x : ℝ ↦ x⁻¹) (f := fun q : HO4S1 ↦ q.1.val)
        (hasDerivAt_inv hr) (cmd_md' contMDiff_ho4S1_r p) v
      have hf1 : mvfderiv IHO4S1 (fun q : HO4S1 ↦ q.1.val) p v = v.1 := by
        have hc := TauCeti.mvfderiv_comp_fst_apply (J := (𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
          PosRealGroup.val p v
        exact hc.trans (mvfderiv_posRealVal p.1 v.1)
      have hf3 : mvfderiv IHO4S1 (fun q : HO4S1 ↦ q.2.2.1.val) p v = v.2.2.1 := by
        let v₂ : TangentSpace ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) p.2 := v.2
        let v₃ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p.2.2 := v₂.2
        change mvfderiv IHO4S1
          ((fun x : Circle × PosRealGroup × Circle ↦ x.2.1.val) ∘ Prod.snd) p v = v₃.1
        rw [TauCeti.mvfderiv_comp_snd_apply
          (fun x : Circle × PosRealGroup × Circle ↦ x.2.1.val) p v]
        change mvfderiv ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
          ((fun y : PosRealGroup × Circle ↦ y.1.val) ∘ Prod.snd) p.2 v₂ = v₃.1
        rw [TauCeti.mvfderiv_comp_snd_apply (fun y : PosRealGroup × Circle ↦ y.1.val) p.2 v₂]
        exact (TauCeti.mvfderiv_comp_fst_apply (J := 𝓡 1) PosRealGroup.val p.2.2 v₃).trans
          (mvfderiv_posRealVal p.2.2.1 v₃.1)
      have hval := mvfderiv_comp_apply p (cmd_md' PosRealGroup.contMDiff_val (p.2.2.1 * p.1⁻¹))
        (cmd_md' h1 p) v
      have hval_eq : (mfderiv IHO4S1 𝓘(ℝ, ℝ) (fun q : HO4S1 ↦ q.2.2.1 * q.1⁻¹) p v : ℝ) =
          mvfderiv IHO4S1 (PosRealGroup.val ∘ fun q : HO4S1 ↦ q.2.2.1 * q.1⁻¹) p v := by
        rw [hval, mvfderiv_posRealVal]
      let v₁ : ℝ := v.1
      let v₃ : ℝ := v.2.2.1
      rw [hval_eq]
      change mvfderiv IHO4S1 ((fun q : HO4S1 ↦ q.2.2.1.val) * (fun q : HO4S1 ↦ q.1.val)⁻¹) p v =
        (v₃ - p.2.2.1.val * p.1.val⁻¹ * v₁) * p.1.val⁻¹
      simp only [add_apply, smul_apply, smul_eq_mul] at hmv
      have hi' : mvfderiv IHO4S1 (fun q : HO4S1 ↦ q.1.val)⁻¹ p v = -(p.1.val ^ 2)⁻¹ * v₁ := by
        change mvfderiv IHO4S1 (fun q : HO4S1 ↦ (q.1.val)⁻¹) p v = _
        rw [hi, hf1]
      rw [hmv, hf3, hi']
      exact (by field_simp [hr]; ring : p.2.2.1.val * (-(p.1.val ^ 2)⁻¹ * v₁) +
        (p.1.val)⁻¹ * v₃ = (v₃ - p.2.2.1.val * p.1.val⁻¹ * v₁) * p.1.val⁻¹)
    have hp2 : mfderiv IHO4S1 (𝓡 1) (fun q : HO4S1 ↦ q.2.1) p v = v.2.1 := by
      have hc := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p mdifferentiableAt_fst
        mdifferentiableAt_snd) v
      change mfderiv IHO4S1 (𝓡 1) (Prod.fst ∘ Prod.snd) p v = v.2.1
      rw [hc, ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]; rfl
    have hp3 : mfderiv IHO4S1 (𝓡 1) (fun q : HO4S1 ↦ q.2.2.2) p v = v.2.2.2 := by
      let v₂ : TangentSpace ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) p.2 := v.2
      let v₃ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p.2.2 := v₂.2
      let u₄ : TangentSpace (𝓡 1) p.2.2.2 := v₃.2
      have hsnd₂ : ContMDiff IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (fun q : HO4S1 ↦ q.2.2) :=
        contMDiff_snd.comp contMDiff_snd
      have hc1 := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p mdifferentiableAt_snd
        (cmd_md' hsnd₂ p)) v
      have hc2 := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p mdifferentiableAt_snd
        mdifferentiableAt_snd) v
      change mfderiv IHO4S1 (𝓡 1) (Prod.snd ∘ fun q : HO4S1 ↦ q.2.2) p v = u₄
      rw [hc1, ContinuousLinearMap.comp_apply, mfderiv_snd]
      change (mfderiv IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) (Prod.snd ∘ Prod.snd) p v).2 = u₄
      rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl
    exact (mfderiv_prod3 (cmd_md' h1 p) (cmd_md' h2 p) (cmd_md' h3 p) v).trans
      (Prod.ext hp1 (Prod.ext hp2 hp3))
  rw [hamiltonianVectorField_hoHamiltonianS1, hproj,
    contactHamiltonianVectorField_hoContactHamiltonianS1, hoScaleQuotientS1_proj]
  set X : TangentSpace IHO4S1 p :=
    (p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re) • ho4S1Basis₁ p -
      (p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.1.val) • ho4S1Basis₂ p -
      (p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re) • ho4S1Basis₃ p -
      (p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.2.2.1.val) • ho4S1Basis₄ p
  have hco : ho4S1TangentCoords X =
      (X.1, circleCoord p.2.1 X.2.1, X.2.2.1, circleCoord p.2.2.2 X.2.2.2) :=
    ho4S1TangentCoords_mk p X.1 X.2.1 X.2.2.1 X.2.2.2
  have hc4 : ho4S1TangentCoords X =
      (p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re,
       -(p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.1.val),
       -(p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re),
       -(p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.2.2.1.val)) := by
    dsimp only [X]
    simp only [ho4S1TangentCoords_sub, ho4S1TangentCoords_smul, ho4S1TangentCoords_basis₁,
      ho4S1TangentCoords_basis₂, ho4S1TangentCoords_basis₃, ho4S1TangentCoords_basis₄]
    ext <;> simp
  rw [hco] at hc4
  have h1' := congrArg Prod.fst hc4
  have h2' := congrArg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1) hc4
  have h3' := congrArg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) hc4
  have h4' := congrArg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) hc4
  dsimp at h1' h2' h3' h4'
  apply (ho3S1TangentEquiv _).injective
  change ho3S1TangentCoords _ = ho3S1TangentCoords _
  have hco3 : ho3S1TangentCoords (c := (p.2.2.1 * p.1⁻¹, p.2.1, p.2.2.2))
      ((X.2.2.1 - p.2.2.1.val * p.1.val⁻¹ * X.1) * p.1.val⁻¹, (X.2.1, X.2.2.2)) =
      ((X.2.2.1 - p.2.2.1.val * p.1.val⁻¹ * X.1) * p.1.val⁻¹,
        circleCoord p.2.1 X.2.1, circleCoord p.2.2.2 X.2.2.2) :=
    ho3S1TangentCoords_mk (p.2.2.1 * p.1⁻¹, p.2.1, p.2.2.2) _ X.2.1 X.2.2.2
  change ho3S1TangentCoords (c := (p.2.2.1 * p.1⁻¹, p.2.1, p.2.2.2))
      ((X.2.2.1 - p.2.2.1.val * p.1.val⁻¹ * X.1) * p.1.val⁻¹, (X.2.1, X.2.2.2)) = _
  rw [hco3, h1', h2', h3', h4']
  simp only [ho3S1TangentCoords_neg, ho3S1TangentCoords_add, ho3S1TangentCoords_smul,
    ho3S1TangentCoords_basis₁, ho3S1TangentCoords_basis₂, ho3S1TangentCoords_basis₃]
  ext <;> simp <;> field_simp [hr, hr']; ring

/-! ### 3. Double reduction (Example 4.4, Example 5.5, Theorem 6.1) -/

/-- Standard-reduced Hamiltonian `H_P` on `HOPS1`. -/
theorem reducedHamiltonianP_hoS1_apply (p : HO4S1) :
    reducedHamiltonianP hoCompatibleSymmetriesS1 (hoStdQuotientS1.proj p) =
      (p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2 := by
  rw [reducedHamiltonianP_proj, hoHamiltonianS1_apply]

/-- Projection of `X_H^{ω_Q}` to `HOPS1` (Example 4.4). -/
theorem mfderiv_hoStdQuotientS1_hamiltonianVectorField (p : HO4S1) :
    mfderiv IHO4S1 IHOPS1 hoStdQuotientS1.proj p
        (hoSymplecticFormS1.hamiltonianVectorField hoHamiltonianS1 p) =
      (p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re,
       (-p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re,
        ((p.1.val / p.2.2.1.val - p.2.2.1.val / p.1.val) * (p.2.1 * p.2.2.2⁻¹ : ℂ).im) •
          circleBasis (p.2.1 * p.2.2.2⁻¹))) := by
  have hproj_eq : hoStdQuotientS1.proj = fun q : HO4S1 ↦ (q.1, q.2.2.1, q.2.1 * q.2.2.2⁻¹) :=
    funext hoStdQuotientS1_proj
  have hsnd₂ : ContMDiff IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (fun q : HO4S1 ↦ q.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have h1 : ContMDiff IHO4S1 𝓘(ℝ, ℝ) ∞ (fun q : HO4S1 ↦ q.1) := contMDiff_fst
  have h2 : ContMDiff IHO4S1 𝓘(ℝ, ℝ) ∞ (fun q : HO4S1 ↦ q.2.2.1) :=
    contMDiff_fst.comp hsnd₂
  have h3 : ContMDiff IHO4S1 (𝓡 1) ∞ (fun q : HO4S1 ↦ q.2.1 * q.2.2.2⁻¹) :=
    contMDiff_ho4S1_θ.mul ((contMDiff_inv (I := 𝓡 1) (n := ∞)).comp contMDiff_ho4S1_θ')
  have hproj : ∀ v : TangentSpace IHO4S1 p,
      mfderiv IHO4S1 IHOPS1 hoStdQuotientS1.proj p v =
        (v.1, (v.2.2.1, (circleCoord p.2.1 v.2.1 - circleCoord p.2.2.2 v.2.2.2) •
          circleBasis (p.2.1 * p.2.2.2⁻¹))) := by
    intro v
    rw [hproj_eq]
    have hp1 : mfderiv IHO4S1 𝓘(ℝ, ℝ) (fun q : HO4S1 ↦ q.1) p v = v.1 := by
      rw [mfderiv_fst]; rfl
    have hp2 : mfderiv IHO4S1 𝓘(ℝ, ℝ) (fun q : HO4S1 ↦ q.2.2.1) p v = v.2.2.1 := by
      let v₂ : TangentSpace ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) p.2 := v.2
      let v₃ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p.2.2 := v₂.2
      let r₃ : ℝ := v₃.1
      have hc1 := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p mdifferentiableAt_fst
        (cmd_md' hsnd₂ p)) v
      have hc2 := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p mdifferentiableAt_snd
        mdifferentiableAt_snd) v
      change mfderiv IHO4S1 𝓘(ℝ, ℝ) (Prod.fst ∘ fun q : HO4S1 ↦ q.2.2) p v = r₃
      rw [hc1, ContinuousLinearMap.comp_apply, mfderiv_fst]
      change (mfderiv IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) (Prod.snd ∘ Prod.snd) p v).1 = r₃
      rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl
    have hp3 : mfderiv IHO4S1 (𝓡 1) (fun q : HO4S1 ↦ q.2.1 * q.2.2.2⁻¹) p v =
        (circleCoord p.2.1 v.2.1 - circleCoord p.2.2.2 v.2.2.2) •
          circleBasis (p.2.1 * p.2.2.2⁻¹) := by
      let pair : HO4S1 → Circle × Circle := fun q ↦ (q.2.1, q.2.2.2)
      have hpair : ContMDiff IHO4S1 ((𝓡 1).prod (𝓡 1)) ∞ pair :=
        contMDiff_ho4S1_θ.prodMk contMDiff_ho4S1_θ'
      have hdiv : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (fun q : Circle × Circle ↦ q.1 * q.2⁻¹) :=
        contMDiff_fst.mul ((contMDiff_inv (I := 𝓡 1) (n := ∞)).comp contMDiff_snd)
      have hc := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p (cmd_md' hdiv (p.2.1, p.2.2.2))
        (cmd_md' hpair p)) v
      change mfderiv IHO4S1 (𝓡 1) ((fun q : Circle × Circle ↦ q.1 * q.2⁻¹) ∘ pair) p v = _
      rw [hc, ContinuousLinearMap.comp_apply, mfderiv_circleDiv]
      have hpv : mfderiv IHO4S1 ((𝓡 1).prod (𝓡 1)) pair p v = (v.2.1, v.2.2.2) := by
        have ha : mfderiv IHO4S1 (𝓡 1) (fun q : HO4S1 ↦ q.2.1) p v = v.2.1 := by
          have hc1 := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p mdifferentiableAt_fst
            mdifferentiableAt_snd) v
          change mfderiv IHO4S1 (𝓡 1) (Prod.fst ∘ Prod.snd) p v = v.2.1
          rw [hc1, ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]; rfl
        have hb : mfderiv IHO4S1 (𝓡 1) (fun q : HO4S1 ↦ q.2.2.2) p v = v.2.2.2 := by
          let v₂ : TangentSpace ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) p.2 := v.2
          let v₃ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p.2.2 := v₂.2
          let u₄ : TangentSpace (𝓡 1) p.2.2.2 := v₃.2
          have hc1 := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p mdifferentiableAt_snd
            (cmd_md' hsnd₂ p)) v
          have hc2 := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p mdifferentiableAt_snd
            mdifferentiableAt_snd) v
          change mfderiv IHO4S1 (𝓡 1) (Prod.snd ∘ fun q : HO4S1 ↦ q.2.2) p v = u₄
          rw [hc1, ContinuousLinearMap.comp_apply, mfderiv_snd]
          change (mfderiv IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) (Prod.snd ∘ Prod.snd) p v).2 = u₄
          rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl
        exact (mfderiv_prod2 (cmd_md' contMDiff_ho4S1_θ p) (cmd_md' contMDiff_ho4S1_θ' p) v).trans
          (Prod.ext ha hb)
      rw [hpv]
    exact (mfderiv_prod3 (cmd_md' h1 p) (cmd_md' h2 p) (cmd_md' h3 p) v).trans
      (Prod.ext hp1 (Prod.ext hp2 hp3))
  rw [hamiltonianVectorField_hoHamiltonianS1, hproj]
  set X : TangentSpace IHO4S1 p :=
    (p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re) • ho4S1Basis₁ p -
      (p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.1.val) • ho4S1Basis₂ p -
      (p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re) • ho4S1Basis₃ p -
      (p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.2.2.1.val) • ho4S1Basis₄ p
  have hco : ho4S1TangentCoords X =
      (X.1, circleCoord p.2.1 X.2.1, X.2.2.1, circleCoord p.2.2.2 X.2.2.2) :=
    ho4S1TangentCoords_mk p X.1 X.2.1 X.2.2.1 X.2.2.2
  have hc4 : ho4S1TangentCoords X =
      (p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re,
       -(p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.1.val),
       -(p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re),
       -(p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.2.2.1.val)) := by
    dsimp only [X]
    simp only [ho4S1TangentCoords_sub, ho4S1TangentCoords_smul, ho4S1TangentCoords_basis₁,
      ho4S1TangentCoords_basis₂, ho4S1TangentCoords_basis₃, ho4S1TangentCoords_basis₄]
    ext <;> simp
  rw [hco] at hc4
  have h1' := congrArg Prod.fst hc4
  have h2' := congrArg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1) hc4
  have h3' := congrArg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) hc4
  have h4' := congrArg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) hc4
  dsimp at h1' h2' h3' h4'
  change (X.1, (X.2.2.1, (circleCoord p.2.1 X.2.1 - circleCoord p.2.2.2 X.2.2.2) •
    circleBasis (p.2.1 * p.2.2.2⁻¹))) = _
  rw [h1', h2', h3', h4']
  simp only [Circle.coe_inv]
  refine Prod.ext rfl (Prod.ext (by ring)
    (congrArg (· • circleBasis (p.2.1 * p.2.2.2⁻¹)) (by ring)))

private lemma mfderiv_hoStdQuotientCS1_proj (c : HOCS1) (w : TangentSpace IHOCS1 c) :
    mfderiv IHOCS1 IHOKS1 hoStdQuotientCS1.proj c w = (w.1,
      (circleCoord c.2.1 w.2.1 - circleCoord c.2.2 w.2.2) • circleBasis (c.2.1 * c.2.2⁻¹)) := by
  rw [hoStdQuotientCS1_proj_def]
  have h1 : ContMDiff IHOCS1 𝓘(ℝ, ℝ) ∞ (fun x : HOCS1 ↦ x.1) := contMDiff_fst
  have h2 : ContMDiff IHOCS1 (𝓡 1) ∞ (fun x : HOCS1 ↦ x.2.1 * x.2.2⁻¹) :=
    (contMDiff_fst.comp contMDiff_snd).mul
      ((contMDiff_inv (I := 𝓡 1) (n := ∞)).comp (contMDiff_snd.comp contMDiff_snd))
  refine (mfderiv_prod2 (cmd_md' h1 c) (cmd_md' h2 c) w).trans
    (Prod.ext (by rw [mfderiv_fst]; rfl) ?_)
  have hm : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (fun q : Circle × Circle ↦ q.1 * q.2⁻¹) :=
    contMDiff_fst.mul ((contMDiff_inv (I := 𝓡 1) (n := ∞)).comp contMDiff_snd)
  have hc := ContinuousLinearMap.ext_iff.mp
    (mfderiv_comp c (cmd_md' hm c.2) mdifferentiableAt_snd) w
  change mfderiv IHOCS1 (𝓡 1) ((fun q : Circle × Circle ↦ q.1 * q.2⁻¹) ∘ Prod.snd) c w = _
  rw [hc, ContinuousLinearMap.comp_apply, mfderiv_snd]; exact mfderiv_circleDiv c.2 w.2

private lemma mfderiv_circle_hocS1 (g : Circle) (c : HOCS1) (w : TangentSpace IHOCS1 c) :
    mfderiv IHOCS1 IHOCS1 (fun x : HOCS1 ↦ g • x) c w =
      (w.1, (circleCoord c.2.1 w.2.1 • circleBasis (g * c.2.1),
        circleCoord c.2.2 w.2.2 • circleBasis (g * c.2.2))) := by
  rw [show (fun x : HOCS1 ↦ g • x) = fun x : HOCS1 ↦ (x.1, g * x.2.1, g * x.2.2) from
    funext (circle_smul_hocS1 g)]
  have h1 : ContMDiff IHOCS1 𝓘(ℝ, ℝ) ∞ (fun x : HOCS1 ↦ x.1) := contMDiff_fst
  have hl : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle ↦ g * z) := contMDiff_const.mul contMDiff_id
  have h2a : ContMDiff IHOCS1 (𝓡 1) ∞ (fun x : HOCS1 ↦ g * x.2.1) :=
    hl.comp (contMDiff_fst.comp contMDiff_snd)
  have h2b : ContMDiff IHOCS1 (𝓡 1) ∞ (fun x : HOCS1 ↦ g * x.2.2) :=
    hl.comp (contMDiff_snd.comp contMDiff_snd)
  refine (mfderiv_prod3 (cmd_md' h1 c) (cmd_md' h2a c) (cmd_md' h2b c) w).trans
    (Prod.ext (by rw [mfderiv_fst]; rfl) (Prod.ext ?_ ?_))
  · have hc := ContinuousLinearMap.ext_iff.mp (mfderiv_comp c (cmd_md' hl c.2.1)
      (cmd_md' (contMDiff_fst.comp contMDiff_snd) c)) w
    have hc2 := ContinuousLinearMap.ext_iff.mp
      (mfderiv_comp c mdifferentiableAt_fst mdifferentiableAt_snd) w
    change mfderiv IHOCS1 (𝓡 1) ((fun z : Circle ↦ g * z) ∘ (Prod.fst ∘ Prod.snd)) c w = _
    rw [hc, ContinuousLinearMap.comp_apply]
    change mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ g * z) c.2.1
      (mfderiv IHOCS1 (𝓡 1) (Prod.fst ∘ Prod.snd) c w) = _
    rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]
    exact mfderiv_circleLeftMul g c.2.1 w.2.1
  · have hc := ContinuousLinearMap.ext_iff.mp (mfderiv_comp c (cmd_md' hl c.2.2)
      (cmd_md' (contMDiff_snd.comp contMDiff_snd) c)) w
    have hc2 := ContinuousLinearMap.ext_iff.mp
      (mfderiv_comp c mdifferentiableAt_snd mdifferentiableAt_snd) w
    change mfderiv IHOCS1 (𝓡 1) ((fun z : Circle ↦ g * z) ∘ (Prod.snd ∘ Prod.snd)) c w = _
    rw [hc, ContinuousLinearMap.comp_apply]
    change mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ g * z) c.2.2
      (mfderiv IHOCS1 (𝓡 1) (Prod.snd ∘ Prod.snd) c w) = _
    rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]
    exact mfderiv_circleLeftMul g c.2.2 w.2.2

private lemma negHoContactJacobiBracketS1_circle_invariant (f₁ f₂ : C^∞⟮IHOCS1, HOCS1; ℝ⟯)
    (hf₁ : ∀ (g : Circle) (c : HOCS1), f₁ (g • c) = f₁ c)
    (hf₂ : ∀ (g : Circle) (c : HOCS1), f₂ (g • c) = f₂ c) (g : Circle) (c : HOCS1) :
    negHoContactJacobiBracketS1 f₁ f₂ (g • c) = negHoContactJacobiBracketS1 f₁ f₂ c := by
  have hdiff : ∀ (f : C^∞⟮IHOCS1, HOCS1; ℝ⟯)
      (hf : ∀ (g' : Circle) (c' : HOCS1), f (g' • c') = f c') (v : TangentSpace IHOCS1 c),
      mvfderiv IHOCS1 f (g • c) (mfderiv IHOCS1 IHOCS1 (fun x : HOCS1 ↦ g • x) c v) =
        mvfderiv IHOCS1 f c v := fun f hf v ↦ by
    have hc := mvfderiv_comp_apply c (cmd_md' f.contMDiff (g • c))
      (cmd_md' (contMDiff_const_smul g) c) v
    rw [show (f : HOCS1 → ℝ) ∘ (fun x : HOCS1 ↦ g • x) = f from funext (hf g)] at hc; exact hc.symm
  have hb1 : mfderiv IHOCS1 IHOCS1 (fun x : HOCS1 ↦ g • x) c (ho3S1Basis₁ c) =
      ho3S1Basis₁ (g • c) := by
    rw [mfderiv_circle_hocS1]; dsimp [ho3S1Basis₁, circle_smul_hocS1]
    change (1, circleCoord c.2.1 0 • circleBasis (g * c.2.1),
      circleCoord c.2.2 0 • circleBasis (g * c.2.2)) = (1, 0, 0)
    simp only [circleCoord_zero, zero_smul]
  have hb2 : mfderiv IHOCS1 IHOCS1 (fun x : HOCS1 ↦ g • x) c (ho3S1Basis₂ c) =
      ho3S1Basis₂ (g • c) := by
    rw [mfderiv_circle_hocS1]; dsimp [ho3S1Basis₂, circle_smul_hocS1]
    change (0, circleCoord c.2.1 (circleBasis c.2.1) • circleBasis (g * c.2.1),
      circleCoord c.2.2 0 • circleBasis (g * c.2.2)) = (0, circleBasis (g * c.2.1), 0)
    simp only [circleCoord_basis, one_smul, circleCoord_zero, zero_smul]
  have hb3 : mfderiv IHOCS1 IHOCS1 (fun x : HOCS1 ↦ g • x) c (ho3S1Basis₃ c) =
      ho3S1Basis₃ (g • c) := by
    rw [mfderiv_circle_hocS1]; dsimp [ho3S1Basis₃, circle_smul_hocS1]
    change (0, circleCoord c.2.1 0 • circleBasis (g * c.2.1),
      circleCoord c.2.2 (circleBasis c.2.2) • circleBasis (g * c.2.2)) =
      (0, 0, circleBasis (g * c.2.2))
    simp only [circleCoord_zero, zero_smul, circleCoord_basis, one_smul]
  change (-hoContactFormS1).jacobiBracket f₁ f₂ (g • c) = (-hoContactFormS1).jacobiBracket f₁ f₂ c
  rw [jacobiBracket_neg_hoContactFormS1_apply, jacobiBracket_neg_hoContactFormS1_apply,
    hf₁ g c, hf₂ g c, ← hb1, ← hb2, ← hb3,
    hdiff f₁ hf₁ (ho3S1Basis₁ c), hdiff f₂ hf₂ (ho3S1Basis₁ c),
    hdiff f₁ hf₁ (ho3S1Basis₂ c), hdiff f₂ hf₂ (ho3S1Basis₂ c),
    hdiff f₁ hf₁ (ho3S1Basis₃ c), hdiff f₂ hf₂ (ho3S1Basis₃ c)]
  have hmul : (g • c).2.1 * (g • c).2.2⁻¹ = c.2.1 * c.2.2⁻¹ := circle_conj_div' g c.2.1 c.2.2
  have hre : (((g • c).2.1 : ℂ) * ↑(g • c).2.2⁻¹).re = ((c.2.1 : ℂ) * ↑c.2.2⁻¹).re := by
    rw [← Circle.coe_mul, ← Circle.coe_mul]; exact congrArg (fun z : Circle ↦ (z : ℂ).re) hmul
  have him : (((g • c).2.1 : ℂ) * ↑(g • c).2.2⁻¹).im = ((c.2.1 : ℂ) * ↑c.2.2⁻¹).im := by
    rw [← Circle.coe_mul, ← Circle.coe_mul]; exact congrArg (fun z : Circle ↦ (z : ℂ).im) hmul
  have h1v : (g • c).1.val = c.1.val := rfl
  rw [hre, him, h1v]

/-- **Twice-reduced Jacobi bracket on `K = ℝ⁺ × S¹`** (Example 4.4, Example 5.5). -/
def hoTwiceReducedJacobiBracketS1 :
    C^∞⟮IHOKS1, HOKS1; ℝ⟯ →ₗ[ℝ] C^∞⟮IHOKS1, HOKS1; ℝ⟯ →ₗ[ℝ] C^∞⟮IHOKS1, HOKS1; ℝ⟯ :=
  reducedJacobiBracket hoStdQuotientCS1 isJacobiBracket_negHoContactJacobiBracketS1
    negHoContactJacobiBracketS1_circle_invariant

/-- Explicit formula for `hoTwiceReducedJacobiBracketS1` (Eqs. (36), (48)). -/
theorem hoTwiceReducedJacobiBracketS1_apply (f₁ f₂ : C^∞⟮IHOKS1, HOKS1; ℝ⟯) (k : HOKS1) :
    hoTwiceReducedJacobiBracketS1 f₁ f₂ k =
      -2 * (k.2 : ℂ).re * (f₁ k * mvfderiv IHOKS1 f₂ k (ho2S1Basis₁ k) -
            f₂ k * mvfderiv IHOKS1 f₁ k (ho2S1Basis₁ k)) +
        (2 * (k.2 : ℂ).im / k.1.val) * (f₁ k * mvfderiv IHOKS1 f₂ k (ho2S1Basis₂ k) -
            f₂ k * mvfderiv IHOKS1 f₁ k (ho2S1Basis₂ k)) -
        2 * (k.2 : ℂ).im *
          (mvfderiv IHOKS1 f₁ k (ho2S1Basis₁ k) * mvfderiv IHOKS1 f₂ k (ho2S1Basis₂ k) -
            mvfderiv IHOKS1 f₁ k (ho2S1Basis₂ k) * mvfderiv IHOKS1 f₂ k (ho2S1Basis₁ k)) := by
  let c : HOCS1 := (k.1, k.2, 1)
  have hc_proj : hoStdQuotientCS1.proj c = k := by ext <;> simp [c]
  have hfn : ∀ f : C^∞⟮IHOKS1, HOKS1; ℝ⟯,
      (⇑(f.comp hoStdQuotientCS1.projMap) : HOCS1 → ℝ) = fun x ↦ f (hoStdQuotientCS1.proj x) :=
    fun f ↦ funext fun x ↦ by simp [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply]
  have hdc : ∀ (f : C^∞⟮IHOKS1, HOKS1; ℝ⟯) (w : TangentSpace IHOCS1 c),
      mvfderiv IHOCS1 (fun x : HOCS1 ↦ f (hoStdQuotientCS1.proj x)) c w =
        mvfderiv IHOKS1 f k (((ho3S1TangentCoords w).1,
          ((ho3S1TangentCoords w).2.1 - (ho3S1TangentCoords w).2.2) • circleBasis k.2) :
            TangentSpace IHOKS1 k) := fun f w ↦ by
    have hc := mvfderiv_comp_apply c (cmd_md' f.contMDiff (hoStdQuotientCS1.proj c))
      (cmd_md' hoStdQuotientCS1.contMDiff_proj c) w
    have hc2 : c.2.1 * c.2.2⁻¹ = k.2 := by simp [c]
    rw [mfderiv_hoStdQuotientCS1_proj, hc_proj, hc2] at hc
    exact hc.trans (congrArg (mvfderiv IHOKS1 f k) rfl)
  have hval : hoTwiceReducedJacobiBracketS1 f₁ f₂ (hoStdQuotientCS1.proj c) =
      (-hoContactFormS1).jacobiBracket (fun x : HOCS1 ↦ f₁ (hoStdQuotientCS1.proj x))
        (fun x : HOCS1 ↦ f₂ (hoStdQuotientCS1.proj x)) c := by
    rw [hoTwiceReducedJacobiBracketS1, reducedJacobiBracket_proj]
    change (-hoContactFormS1).jacobiBracket ⇑(f₁.comp hoStdQuotientCS1.projMap)
      ⇑(f₂.comp hoStdQuotientCS1.projMap) c = _; rw [hfn f₁, hfn f₂]
  rw [← hc_proj, hval, jacobiBracket_neg_hoContactFormS1_apply]
  have hd100 : ∀ f : C^∞⟮IHOKS1, HOKS1; ℝ⟯,
      mvfderiv IHOCS1 (fun x : HOCS1 ↦ f (hoStdQuotientCS1.proj x)) c (ho3S1Basis₁ c) =
        mvfderiv IHOKS1 f k (ho2S1Basis₁ k) := fun f ↦ by
    rw [hdc f (ho3S1Basis₁ c), ho3S1TangentCoords_basis₁]
    simp [ho2S1Basis₁]; rfl
  have hd010 : ∀ f : C^∞⟮IHOKS1, HOKS1; ℝ⟯,
      mvfderiv IHOCS1 (fun x : HOCS1 ↦ f (hoStdQuotientCS1.proj x)) c (ho3S1Basis₂ c) =
        mvfderiv IHOKS1 f k (ho2S1Basis₂ k) := fun f ↦ by
    rw [hdc f (ho3S1Basis₂ c), ho3S1TangentCoords_basis₂]
    simp [ho2S1Basis₂]
  have hd001 : ∀ f : C^∞⟮IHOKS1, HOKS1; ℝ⟯,
      mvfderiv IHOCS1 (fun x : HOCS1 ↦ f (hoStdQuotientCS1.proj x)) c (ho3S1Basis₃ c) =
        -mvfderiv IHOKS1 f k (ho2S1Basis₂ k) := fun f ↦ by
    rw [hdc f (ho3S1Basis₃ c), ho3S1TangentCoords_basis₃]
    change mvfderiv IHOKS1 f k ((0 : ℝ), ((0 : ℝ) - 1) • circleBasis k.2) =
      -mvfderiv IHOKS1 f k (ho2S1Basis₂ k)
    rw [zero_sub, neg_one_smul, ← map_neg]
    exact congrArg (mvfderiv IHOKS1 f k) (Prod.ext neg_zero.symm rfl)
  rw [hd100 f₁, hd100 f₂, hd010 f₁, hd010 f₂, hd001 f₁, hd001 f₂, hc_proj]
  have hce : (c.2.1 * c.2.2⁻¹ : ℂ) = (k.2 : ℂ) := by
    simp only [c, inv_one, Circle.coe_one, mul_one]
  rw [hce]; ring

/-- Twice-reduced vector field on `HOKS1 = ℝ⁺ × S¹` (Example 4.4 Eq. (37), Example 5.5). -/
def hoTwiceReducedVectorFieldS1 (k : HOKS1) : TangentSpace IHOKS1 k :=
  ((1 + k.1.val ^ 2) * (k.2 : ℂ).re,
    (((k.1.val ^ 2 - 1) / k.1.val) * (k.2 : ℂ).im) • circleBasis k.2)

/-- Projection of `X_{h_H}^η` to `HOKS1` equals `hoTwiceReducedVectorFieldS1` (Eq. (37)). -/
theorem mfderiv_hoStdQuotientCS1_contactHamiltonianVectorField (c : HOCS1) :
    mfderiv IHOCS1 IHOKS1 hoStdQuotientCS1.proj c
        (hoContactFormS1.contactHamiltonianVectorField hoContactHamiltonianS1 c) =
      hoTwiceReducedVectorFieldS1 (hoStdQuotientCS1.proj c) := by
  have hr : c.1.val ≠ 0 := c.1.pos.ne'
  rw [mfderiv_hoStdQuotientCS1_proj, contactHamiltonianVectorField_hoContactHamiltonianS1,
    hoTwiceReducedVectorFieldS1, hoStdQuotientCS1_proj]
  have hce : ho3S1TangentCoords
      (((1 + c.1.val ^ 2) * (c.2.1 * c.2.2⁻¹ : ℂ).re) • ho3S1Basis₁ c +
        (c.1.val * (c.2.1 * c.2.2⁻¹ : ℂ).im) • ho3S1Basis₂ c +
        ((c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) • ho3S1Basis₃ c) =
      ((1 + c.1.val ^ 2) * (c.2.1 * c.2.2⁻¹ : ℂ).re,
       c.1.val * (c.2.1 * c.2.2⁻¹ : ℂ).im, (c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) := by
    simp only [ho3S1TangentCoords_add, ho3S1TangentCoords_smul, ho3S1TangentCoords_basis₁,
      ho3S1TangentCoords_basis₂, ho3S1TangentCoords_basis₃]
    ext <;> simp
  have h1' := congrArg Prod.fst hce
  have h2' := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hce
  have h3' := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) hce
  change (((1 + c.1.val ^ 2) * (c.2.1 * c.2.2⁻¹ : ℂ).re) • ho3S1Basis₁ c +
      (c.1.val * (c.2.1 * c.2.2⁻¹ : ℂ).im) • ho3S1Basis₂ c +
      ((c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) • ho3S1Basis₃ c).1 = _ at h1'
  change circleCoord c.2.1 (((1 + c.1.val ^ 2) * (c.2.1 * c.2.2⁻¹ : ℂ).re) • ho3S1Basis₁ c +
      (c.1.val * (c.2.1 * c.2.2⁻¹ : ℂ).im) • ho3S1Basis₂ c +
      ((c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) • ho3S1Basis₃ c).2.1 = _ at h2'
  change circleCoord c.2.2 (((1 + c.1.val ^ 2) * (c.2.1 * c.2.2⁻¹ : ℂ).re) • ho3S1Basis₁ c +
      (c.1.val * (c.2.1 * c.2.2⁻¹ : ℂ).im) • ho3S1Basis₂ c +
      ((c.2.1 * c.2.2⁻¹ : ℂ).im / c.1.val) • ho3S1Basis₃ c).2.2 = _ at h3'
  rw [h1', h2', h3']
  refine Prod.ext rfl (congrArg (· • circleBasis (c.2.1 * c.2.2⁻¹))
    (by rw [Circle.coe_mul]; field_simp [hr]))

/-- Canonical base diffeomorphism `ψ` on `HOKS1` is the identity (Example 5.5, Theorem 6.1). -/
@[simp] theorem hoDoubleQuotientS1_baseDiffeomorph_apply (k : HOKS1) :
    hoDoubleQuotientS1.baseDiffeomorph k = k := by
  let p : HO4S1 := (1, k.2, k.1, 1)
  have hk : hoScaleQuotientPS1.proj (hoStdQuotientS1.proj p) = k := by ext <;> simp [p]
  rw [← hk, hoDoubleQuotientS1.baseDiffeomorph_proj]; ext <;> simp [p]

/-- **Equivalence of both reduction orders on `HO4S1`** (Theorems 4.3, 5.4, 6.1; Examples 4.4,
5.5). -/
theorem ho_equivalence_reducedDynamicsS1 (k : HOKS1) :
    mfderiv IHOKS1 IHOKS1 hoDoubleQuotientS1.baseDiffeomorph k
      (IsKirillovBracket.symbolVectorField
        (IsPoissonScalingAction.isKirillovBracket_paperKirillovBracket
          (isPoissonScalingAction_reducedP hoScaleQuotientPS1
            hoDoubleQuotientS1.proj_std_smul_scale hoCompatibleSymmetriesS1))
        (isPoissonScalingAction_reducedP hoScaleQuotientPS1
          hoDoubleQuotientS1.proj_std_smul_scale hoCompatibleSymmetriesS1).reducedSection k) =
      IsKirillovBracket.symbolVectorField
        ((equivariantContactQuotient hoScaleQuotientS1 hoStdQuotientCS1
            hoDoubleQuotientS1.proj_scale_smul_std posRealCharacter
          ).isKirillovBracket_reducedKirillovBracket
          (isCompatibleKirillov_contact hoStdQuotientCS1
            hoDoubleQuotientS1.proj_scale_smul_std hoCompatibleSymmetriesS1))
        ((equivariantContactQuotient hoScaleQuotientS1 hoStdQuotientCS1
            hoDoubleQuotientS1.proj_scale_smul_std posRealCharacter).descendSection
          hoCompatibleSymmetriesS1.symplecticScaling.isPoissonScalingAction.reducedSection
          (isEquivariantSection_contactReduced hoStdQuotientCS1
            hoDoubleQuotientS1.proj_scale_smul_std hoCompatibleSymmetriesS1))
        (hoDoubleQuotientS1.baseDiffeomorph k) :=
  hoDoubleQuotientS1.mfderiv_baseDiffeomorph_reducedHamiltonian hoCompatibleSymmetriesS1 k

/-! ### 4. Section 7.2 2D harmonic oscillator reconstruction on `HO4S1` -/

private lemma contMDiff_posRealMk' {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] {f : M → ℝ} (hf_pos : ∀ x, 0 < f x) (hf : ContMDiff IM 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun x ↦ (⟨f x, hf_pos x⟩ : PosRealGroup)) :=
  ContMDiff.of_comp_isOpenEmbedding PosRealGroup.isOpenEmbedding_val hf

private lemma hasMFDerivAt_posRealMk' {f : ℝ → ℝ} {f' t : ℝ} (hf_pos : ∀ u, 0 < f u)
    (hf : HasDerivAt f f' t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u ↦ (⟨f u, hf_pos u⟩ : PosRealGroup)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight f') := by
  refine ⟨PosRealGroup.isOpenEmbedding_val.isInducing.continuousAt_iff.2 hf.continuousAt, ?_⟩
  have h1 : HasFDerivAt f ((1 : ℝ →L[ℝ] ℝ).smulRight f') t :=
    hf.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp [smul_eq_mul, mul_comm])
  exact h1.hasFDerivWithinAt

/-- Global energy-quotient diffeomorphism `(H, p) : HO4S1 ≃ₘ PosRealGroup × HOCS1` (Section 7.2).
-/
def hoEnergyQuotientDiffeoS1 :
    HO4S1 ≃ₘ⟮IHO4S1, 𝓘(ℝ, ℝ).prod IHOCS1⟯ (PosRealGroup × HOCS1) where
  toFun p := (⟨(p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2, by have := p.1.pos; positivity⟩,
    hoScaleQuotientS1.proj p)
  invFun q :=
    let ρ : PosRealGroup := ⟨Real.sqrt (2 * q.1.val / (1 + q.2.1.val ^ 2)),
      Real.sqrt_pos.mpr (div_pos (mul_pos two_pos q.1.pos) (by positivity))⟩
    (ρ, q.2.2.1, ρ * q.2.1, q.2.2.2)
  left_inv p := by
    dsimp only; rw [hoScaleQuotientS1_proj]
    have hr := p.1.pos.ne'; have hden : 1 + (p.2.2.1.val * (p.1.val)⁻¹) ^ 2 ≠ 0 := by positivity
    have hsq : Real.sqrt (2 * ((p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2) /
        (1 + (p.2.2.1.val * (p.1.val)⁻¹) ^ 2)) = p.1.val := by
      rw [show 2 * ((p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2) /
          (1 + (p.2.2.1.val * (p.1.val)⁻¹) ^ 2) = p.1.val ^ 2 by field_simp [hr, hden],
        Real.sqrt_sq p.1.pos.le]
    refine Prod.ext (PosRealGroup.ext hsq) (Prod.ext rfl (Prod.ext (PosRealGroup.ext ?_) rfl))
    simp only [PosRealGroup.val_mul, PosRealGroup.val_inv]; rw [hsq]; field_simp [hr]
  right_inv q := by
    dsimp only; rw [hoScaleQuotientS1_proj]
    have hq1 := q.1.pos; have hden : 1 + q.2.1.val ^ 2 ≠ 0 := by positivity
    have hsq : Real.sqrt (2 * q.1.val / (1 + q.2.1.val ^ 2)) ^ 2 =
        2 * q.1.val / (1 + q.2.1.val ^ 2) := Real.sq_sqrt (by positivity)
    have hr : Real.sqrt (2 * q.1.val / (1 + q.2.1.val ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    refine Prod.ext (PosRealGroup.ext ?_) (Prod.ext (PosRealGroup.ext ?_) (Prod.ext rfl rfl))
    · change (Real.sqrt _ ^ 2 + (Real.sqrt _ * q.2.1.val) ^ 2) / 2 = q.1.val
      rw [mul_pow, hsq]; field_simp [hden]
    · change (Real.sqrt _ * q.2.1.val) * (Real.sqrt _)⁻¹ = q.2.1.val; field_simp [hr]
  contMDiff_toFun :=
    (contMDiff_posRealMk' (fun p : HO4S1 ↦
        div_pos (add_pos (sq_pos_of_pos p.1.pos) (sq_pos_of_pos p.2.2.1.pos)) two_pos)
      (((contMDiff_ho4S1_r.pow 2).add (contMDiff_ho4S1_r'.pow 2)).div_const 2)).prodMk
      hoScaleQuotientS1.contMDiff_proj
  contMDiff_invFun := by
    have hnum : ContMDiff (𝓘(ℝ, ℝ).prod IHOCS1) 𝓘(ℝ, ℝ) ∞
        (fun q : PosRealGroup × HOCS1 ↦ 2 * q.1.val) :=
      contMDiff_const.mul (PosRealGroup.contMDiff_val.comp contMDiff_fst)
    have hden : ContMDiff (𝓘(ℝ, ℝ).prod IHOCS1) 𝓘(ℝ, ℝ) ∞
        (fun q : PosRealGroup × HOCS1 ↦ 1 + q.2.1.val ^ 2) :=
      contMDiff_const.add
        ((PosRealGroup.contMDiff_val.comp (contMDiff_fst.comp contMDiff_snd)).pow 2)
    have hρP : ContMDiff (𝓘(ℝ, ℝ).prod IHOCS1) 𝓘(ℝ, ℝ) ∞
        (fun q : PosRealGroup × HOCS1 ↦ (⟨Real.sqrt (2 * q.1.val / (1 + q.2.1.val ^ 2)),
          Real.sqrt_pos.mpr (div_pos (mul_pos two_pos q.1.pos) (by positivity))⟩ : PosRealGroup)) :=
      contMDiff_posRealMk' _ fun q ↦ by
        have hinv := (((contDiffAt_inv (𝕜 := ℝ) (x := 1 + q.2.1.val ^ 2)
          (by positivity)).contMDiffAt).comp q (hden q))
        have hdiv := ((hnum q).mul hinv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
        exact (((contDiffAt_id (x := 2 * q.1.val / (1 + q.2.1.val ^ 2))).sqrt
          (div_pos (mul_pos two_pos q.1.pos) (by positivity)).ne').contMDiffAt).comp q hdiv
    exact hρP.prodMk ((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).prodMk
      ((hρP.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))))

/-- Reconstructed trajectory `Γ(t) = (H, p)⁻¹(E₀, γ(t))` on `HO4S1` (Section 7.2). -/
def hoReconstructCurveS1 (ρ₀ : PosRealGroup) (γ : ℝ → HOCS1) (t : ℝ) : HO4S1 :=
  let ρt : PosRealGroup :=
    ⟨ρ₀.val * Real.sqrt ((1 + (γ 0).1.val ^ 2) / (1 + (γ t).1.val ^ 2)),
      mul_pos ρ₀.pos (Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)))⟩
  (ρt, (γ t).2.1, ρt * (γ t).1, (γ t).2.2)

/-- Initial value of `hoReconstructCurveS1` at `t = 0`. -/
@[simp] theorem hoReconstructCurveS1_zero (ρ₀ : PosRealGroup) (γ : ℝ → HOCS1) :
    hoReconstructCurveS1 ρ₀ γ 0 = (ρ₀, (γ 0).2.1, ρ₀ * (γ 0).1, (γ 0).2.2) := by
  have hden : 1 + (γ 0).1.val ^ 2 ≠ 0 := by positivity
  simp [hoReconstructCurveS1, div_self hden]

/-- **Section 7.2 reconstruction theorem on `HO4S1`**: integral curves of `X_{h_H}^η` lift to
integral curves of `X_H^{ω_Q} = -hoSymplecticFormS1.hamiltonianVectorField hoHamiltonianS1`. -/
theorem isMIntegralCurveOn_hoReconstructCurveS1 (ρ₀ : PosRealGroup) {γ : ℝ → HOCS1} {s : Set ℝ}
    (hs : IsOpen s)
    (hγ : IsMIntegralCurveOn γ
      (hoContactFormS1.contactHamiltonianVectorField hoContactHamiltonianS1) s) :
    IsMIntegralCurveOn (hoReconstructCurveS1 ρ₀ γ)
      (fun p ↦ -hoSymplecticFormS1.hamiltonianVectorField hoHamiltonianS1 p) s := by
  intro t ht; have hγt := (hγ t ht).hasMFDerivAt (hs.mem_nhds ht)
  rw [contactHamiltonianVectorField_hoContactHamiltonianS1] at hγt
  have hf1 : ContMDiff IHOCS1 𝓘(ℝ, ℝ) ∞ (fun x : HOCS1 ↦ x.1.val) :=
    PosRealGroup.contMDiff_val.comp contMDiff_fst
  have hf2 : ContMDiff IHOCS1 (𝓡 1) ∞ (fun x : HOCS1 ↦ x.2.1) := contMDiff_fst.comp contMDiff_snd
  have hf3 : ContMDiff IHOCS1 (𝓡 1) ∞ (fun x : HOCS1 ↦ x.2.2) := contMDiff_snd.comp contMDiff_snd
  have hf1_apply : ∀ (c : HOCS1) (v₀ : TangentSpace IHOCS1 c),
      mfderiv IHOCS1 𝓘(ℝ, ℝ) (fun x : HOCS1 ↦ x.1.val) c v₀ = (v₀.1 : ℝ) := fun c v₀ ↦ by
    have hf1e : mfderiv IHOCS1 𝓘(ℝ, ℝ) (fun x : HOCS1 ↦ x.1.val) c =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) PosRealGroup.val c.1).comp
          (mfderiv IHOCS1 𝓘(ℝ, ℝ) Prod.fst c) :=
      mfderiv_comp c (cmd_md' PosRealGroup.contMDiff_val c.1) mdifferentiableAt_fst
    rw [hf1e, ContinuousLinearMap.comp_apply, mfderiv_fst, ← mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_posRealVal]; rfl
  have hf2_apply : ∀ (c : HOCS1) (v₀ : TangentSpace IHOCS1 c),
      mfderiv IHOCS1 (𝓡 1) (fun x : HOCS1 ↦ x.2.1) c v₀ = v₀.2.1 := fun c v₀ ↦ by
    have hf2e : mfderiv IHOCS1 (𝓡 1) (fun x : HOCS1 ↦ x.2.1) c =
        (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) Prod.fst c.2).comp
          (mfderiv IHOCS1 ((𝓡 1).prod (𝓡 1)) Prod.snd c) :=
      mfderiv_comp c mdifferentiableAt_fst mdifferentiableAt_snd
    rw [hf2e, ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]; rfl
  have hf3_apply : ∀ (c : HOCS1) (v₀ : TangentSpace IHOCS1 c),
      mfderiv IHOCS1 (𝓡 1) (fun x : HOCS1 ↦ x.2.2) c v₀ = v₀.2.2 := fun c v₀ ↦ by
    have hf3e : mfderiv IHOCS1 (𝓡 1) (fun x : HOCS1 ↦ x.2.2) c =
        (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) Prod.snd c.2).comp
          (mfderiv IHOCS1 ((𝓡 1).prod (𝓡 1)) Prod.snd c) :=
      mfderiv_comp c mdifferentiableAt_snd mdifferentiableAt_snd
    rw [hf3e, ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl
  have hρ' : HasDerivAt (fun u ↦ (γ u).1.val)
      ((1 + (γ t).1.val ^ 2) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re) t := by
    refine hasDerivAt_iff_hasFDerivAt.2 (((cmd_md' hf1 (γ t)).hasMFDerivAt.comp t hγt).hasFDerivAt
      |>.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_))
    change mfderiv IHOCS1 𝓘(ℝ, ℝ) (fun x : HOCS1 ↦ x.1.val) (γ t)
      (((1 : ℝ →L[ℝ] ℝ).smulRight _) u) = _
    rw [hf1_apply]
    let r : ℝ := u
    have hc₀ : ho3S1TangentCoords
        (((1 + (γ t).1.val ^ 2) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re) • ho3S1Basis₁ (γ t) +
          ((γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im) • ho3S1Basis₂ (γ t) +
          (((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) • ho3S1Basis₃ (γ t)) =
        ((1 + (γ t).1.val ^ 2) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
         (γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im,
         ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) := by
      simp only [ho3S1TangentCoords_add, ho3S1TangentCoords_smul, ho3S1TangentCoords_basis₁,
        ho3S1TangentCoords_basis₂, ho3S1TangentCoords_basis₃]
      ext <;> simp
    exact congrArg (fun x : ℝ ↦ r * x) (congrArg Prod.fst hc₀)
  have hθ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun u ↦ (γ u).2.1) t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (((γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im) • circleBasis (γ t).2.1)) := by
    refine ((cmd_md' hf2 (γ t)).hasMFDerivAt.comp t hγt).congr_mfderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    change mfderiv IHOCS1 (𝓡 1) (fun x : HOCS1 ↦ x.2.1) (γ t)
      (((1 : ℝ →L[ℝ] ℝ).smulRight _) u) = _
    rw [hf2_apply]
    let r : ℝ := u
    let v₀ : TangentSpace IHOCS1 (γ t) :=
      ((1 + (γ t).1.val ^ 2) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re) • ho3S1Basis₁ (γ t) +
      ((γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im) • ho3S1Basis₂ (γ t) +
      (((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) • ho3S1Basis₃ (γ t)
    have hc₀ : ho3S1TangentCoords v₀ =
        ((1 + (γ t).1.val ^ 2) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
         (γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im,
         ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) := by
      dsimp only [v₀]
      simp only [ho3S1TangentCoords_add, ho3S1TangentCoords_smul, ho3S1TangentCoords_basis₁,
        ho3S1TangentCoords_basis₂, ho3S1TangentCoords_basis₃]
      ext <;> simp
    have hv2 : v₀.2.1 =
        ((γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im) • circleBasis (γ t).2.1 := by
      conv_lhs => rw [eq_circleCoord_smul_basis (γ t).2.1 v₀.2.1]
      exact congrArg (· • circleBasis (γ t).2.1) (congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hc₀)
    exact congrArg (fun z : TangentSpace (𝓡 1) (γ t).2.1 ↦ r • z) hv2
  have hθ' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun u ↦ (γ u).2.2) t ((1 : ℝ →L[ℝ] ℝ).smulRight
      ((((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) • circleBasis (γ t).2.2)) := by
    refine ((cmd_md' hf3 (γ t)).hasMFDerivAt.comp t hγt).congr_mfderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    change mfderiv IHOCS1 (𝓡 1) (fun x : HOCS1 ↦ x.2.2) (γ t)
      (((1 : ℝ →L[ℝ] ℝ).smulRight _) u) = _
    rw [hf3_apply]
    let r : ℝ := u
    let v₀ : TangentSpace IHOCS1 (γ t) :=
      ((1 + (γ t).1.val ^ 2) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re) • ho3S1Basis₁ (γ t) +
      ((γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im) • ho3S1Basis₂ (γ t) +
      (((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) • ho3S1Basis₃ (γ t)
    have hc₀ : ho3S1TangentCoords v₀ =
        ((1 + (γ t).1.val ^ 2) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
         (γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im,
         ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) := by
      dsimp only [v₀]
      simp only [ho3S1TangentCoords_add, ho3S1TangentCoords_smul, ho3S1TangentCoords_basis₁,
        ho3S1TangentCoords_basis₂, ho3S1TangentCoords_basis₃]
      ext <;> simp
    have hv3 : v₀.2.2 =
        (((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) • circleBasis (γ t).2.2 := by
      conv_lhs => rw [eq_circleCoord_smul_basis (γ t).2.2 v₀.2.2]
      exact congrArg (· • circleBasis (γ t).2.2) (congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) hc₀)
    exact congrArg (fun z : TangentSpace (𝓡 1) (γ t).2.2 ↦ r • z) hv3
  set c₀ := 1 + (γ 0).1.val ^ 2; set d := fun u : ℝ ↦ 1 + (γ u).1.val ^ 2
  have hd : HasDerivAt d
      (2 * (γ t).1.val * ((1 + (γ t).1.val ^ 2) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re)) t := by
    simpa [d] using ((hρ'.pow 2).const_add 1)
  have hd_ne : d t ≠ 0 := by dsimp [d]; positivity
  have hq : HasDerivAt (fun u ↦ c₀ / d u)
      (-c₀ * (2 * (γ t).1.val * ((1 + (γ t).1.val ^ 2) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re)) /
        d t ^ 2) t := by convert ((hasDerivAt_const t c₀).div hd hd_ne) using 1; ring
  have hq_pos : 0 < c₀ / d t := by dsimp [c₀, d]; positivity
  set ρval := fun u : ℝ ↦ ρ₀.val * Real.sqrt (c₀ / d u)
  have hρ_deriv : HasDerivAt ρval
      (-(ρval t * (γ t).1.val) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re) t := by
    have h1 := (hq.sqrt hq_pos.ne').const_mul ρ₀.val
    have hsq : Real.sqrt (c₀ / d t) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hsq2 : Real.sqrt (c₀ / d t) ^ 2 = c₀ / d t := Real.sq_sqrt hq_pos.le
    convert h1 using 1; dsimp [ρval, d] at hsq hsq2 ⊢
    have hc₀ : c₀ ≠ 0 := by dsimp [c₀]; positivity
    field_simp [hd_ne, hsq, hc₀]; rw [hsq2]; field_simp [hd_ne, hc₀]
  have hr'_deriv : HasDerivAt (fun u ↦ ρval u * (γ u).1.val)
      (ρval t * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re) t := by
    convert hρ_deriv.mul hρ' using 1; dsimp [ρval, d]; ring
  have hcomp1 := hasMFDerivAt_posRealMk' (fun u ↦ mul_pos ρ₀.pos (Real.sqrt_pos.mpr
    (div_pos (by positivity) (by positivity)))) hρ_deriv
  have hcomp3 := hasMFDerivAt_posRealMk' (fun u ↦ mul_pos (mul_pos ρ₀.pos (Real.sqrt_pos.mpr
    (div_pos (by positivity) (by positivity)))) (γ u).1.pos) hr'_deriv
  refine (hcomp1.prodMk (hθ.prodMk (hcomp3.prodMk hθ'))).hasMFDerivWithinAt.congr_mfderiv
    (ContinuousLinearMap.ext fun u ↦ ?_)
  have hv := hamiltonianVectorField_hoHamiltonianS1 (hoReconstructCurveS1 ρ₀ γ t)
  have hρ₀ne : ρ₀.val ≠ 0 := ρ₀.pos.ne'; have hsqne : Real.sqrt (c₀ / d t) ≠ 0 :=
    (Real.sqrt_pos.mpr hq_pos).ne'; have hγne : (γ t).1.val ≠ 0 := (γ t).1.pos.ne'
  have hρval : ρval t ≠ 0 := mul_ne_zero hρ₀ne hsqne
  have hv_eq : -hoSymplecticFormS1.hamiltonianVectorField hoHamiltonianS1
      (hoReconstructCurveS1 ρ₀ γ t) =
      (-(ρval t * (γ t).1.val) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
       (((γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im) • circleBasis (γ t).2.1,
        (ρval t * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
         (((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) • circleBasis (γ t).2.2))) := by
    have hrc1 : (hoReconstructCurveS1 ρ₀ γ t).1.val = ρval t := rfl
    have hrc2 : (hoReconstructCurveS1 ρ₀ γ t).2.1 = (γ t).2.1 := rfl
    have hrc3 : (hoReconstructCurveS1 ρ₀ γ t).2.2.1.val = ρval t * (γ t).1.val := rfl
    have hrc4 : (hoReconstructCurveS1 ρ₀ γ t).2.2.2 = (γ t).2.2 := rfl
    have hlhs : ho4S1TangentCoords (-hoSymplecticFormS1.hamiltonianVectorField hoHamiltonianS1
        (hoReconstructCurveS1 ρ₀ γ t)) =
        (-(ρval t * (γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re),
         ρval t * (γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / ρval t,
         ρval t * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
         ρval t * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (ρval t * (γ t).1.val)) := by
      rw [hv]
      simp only [ho4S1TangentCoords_neg, ho4S1TangentCoords_sub, ho4S1TangentCoords_smul,
        ho4S1TangentCoords_basis₁, ho4S1TangentCoords_basis₂, ho4S1TangentCoords_basis₃,
        ho4S1TangentCoords_basis₄]
      rw [hrc1, hrc2, hrc3, hrc4]; ext <;> simp
    have hrhs : ho4S1TangentCoords (p := hoReconstructCurveS1 ρ₀ γ t)
        (-(ρval t * (γ t).1.val) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
         (((γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im) • circleBasis (γ t).2.1,
          (ρval t * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
           (((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) • circleBasis (γ t).2.2))) =
        (-(ρval t * (γ t).1.val) * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
         (γ t).1.val * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im,
         ρval t * ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).re,
         ((γ t).2.1 * (γ t).2.2⁻¹ : ℂ).im / (γ t).1.val) := by
      refine (ho4S1TangentCoords_mk (hoReconstructCurveS1 ρ₀ γ t) _ _ _ _).trans ?_
      rw [hrc2, hrc4]; simp
    apply ho4S1TangentCoords_injective
    refine hlhs.trans (Eq.trans ?_ hrhs.symm)
    ext <;> field_simp [hρval, hγne]
  change ((1 : ℝ →L[ℝ] ℝ).smulRight _).prod _ u =
    (1 : ℝ →L[ℝ] ℝ).smulRight (-hoSymplecticFormS1.hamiltonianVectorField hoHamiltonianS1
      (hoReconstructCurveS1 ρ₀ γ t)) u
  rw [hv_eq]; rfl

end Papers.arxiv_2307_04177
