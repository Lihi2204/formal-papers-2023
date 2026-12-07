module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v4), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HilbertComplexification
public import Papers.arxiv_2303_00156.PlaneMeasure
public import Papers.arxiv_2303_00156.WickSurfaceIntegrals

import Mathlib.Tactic.FinCases

/-!
# Surface Inner Products on Rectangular Pieces

Formalizes the piece-level Euclidean and Wick-rotated surface inner products from Section 3
(Definitions `d.inn.1`, `d.inn.2`, and the parametrization-independence remark) of Adrian P. C.
Lim, *An unitary representation of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ using surfaces
in $\mathbb{R}^4$* (`arXiv:2303.00156v4`), under standard Lean axioms:

- `rectParam`: standard parametrization of a Lorentz-transformed and translated planar rectangle
  and its identification with `planeMeasure` and `wickAbsIntegral`.
- `euclidSurfaceInner`, `euclidRectInner` (Definition `d.inn.1`), reparametrization invariance
  (`euclidSurfaceInner_reparam`), and failure of transverse boost invariance
  (`euclidRectInner_not_boost_invariant`).
- `wickSesqIntegral` (parametrized Definition `d.inn.2`), reparametrization invariance
  (`wickSesqIntegral_reparam`), basis expansion (`wickSesqIntegral_ofBasisCoeff`), Lorentz
  invariance (`wickSesqIntegral_lorentz_add`), and null-boundary unit-square reduction
  (`setIntegral_eq_setIntegral_unitSquare_of_subset`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00156

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

/-! ### Bridge Between `planeMeasure` and `wickAbsIntegral` -/

/-- Parametrization $[0, 1]^2 \to \mathbb{R}^4$ of a Lorentz-transformed and translated planar
rectangle in the frame spanned by $\Lambda e_2, \Lambda e_3$. -/
def rectParam (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Spacetime :=
  (Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a

theorem rectParam_def (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ) :
    rectParam Λ a₀ a b₂ b₃ = fun p ↦
      (Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a := by rfl

@[simp]
theorem rectParam_apply (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    rectParam Λ a₀ a b₂ b₃ p =
      (Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a := by rfl

private theorem rectParam_eq_affinePlanar (Λ : LorentzGroup4) (a₀ a : Spacetime)
    (b₂ b₃ : ℝ) :
    rectParam Λ a₀ a b₂ b₃ = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((Λ : Spacetime ≃L[ℝ] Spacetime) a₀ + a) +
        p 0 • (Λ : Spacetime ≃L[ℝ] Spacetime) (b₂ • e₂) +
        p 1 • (Λ : Spacetime ≃L[ℝ] Spacetime) (b₃ • e₃) := by
  funext p
  rw [rectParam_apply, affineRectParam_apply]
  change (Λ : Spacetime ≃L[ℝ] Spacetime) (a₀ + p 0 • (b₂ • e₂) + p 1 • (b₃ • e₃)) + a = _
  rw [map_add, map_add, map_smul (Λ : Spacetime ≃L[ℝ] Spacetime) (p 0),
    map_smul (Λ : Spacetime ≃L[ℝ] Spacetime) (p 1)]
  abel

/-- First parameter partial derivative of `rectParam`. -/
theorem paramD1_rectParam (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    paramD1 (rectParam Λ a₀ a b₂ b₃) p = (Λ : Spacetime → Spacetime) (b₂ • e₂) := by
  rw [rectParam_eq_affinePlanar]
  exact paramD1_affinePlanar _ _ _ p

/-- Second parameter partial derivative of `rectParam`. -/
theorem paramD2_rectParam (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    paramD2 (rectParam Λ a₀ a b₂ b₃) p = (Λ : Spacetime → Spacetime) (b₃ • e₃) := by
  rw [rectParam_eq_affinePlanar]
  exact paramD2_affinePlanar _ _ _ p

/-- The Minkowski Gram determinant of `rectParam Λ a₀ a b₂ b₃` equals `(b₂ * b₃) ^ 2`. -/
theorem wickGramDet_rectParam (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    wickGramDet (rectParam Λ a₀ a b₂ b₃) p = (b₂ * b₃) ^ 2 := by
  rw [wickGramDet_def, paramD1_rectParam, paramD2_rectParam,
    lorentzGroup4_map_minkowskiInner, lorentzGroup4_map_minkowskiInner,
    lorentzGroup4_map_minkowskiInner, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_left,
    minkowskiInner_smul_right, minkowskiInner_e₂_self, minkowskiInner_e₃_self]
  have h23 : minkowskiInner e₂ e₃ = 0 := by
    rw [e₂_def, e₃_def, minkowskiInner_stdBasis]
    simp
  rw [h23]
  ring

/-- Pointwise Wick integrand of `rectParam Λ a₀ a b₂ b₃` equals `|b₂| * |b₃|`. -/
theorem wickIntegrand_rectParam (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    wickIntegrand (rectParam Λ a₀ a b₂ b₃) p = ((|b₂| * |b₃| : ℝ) : ℂ) := by
  rw [wickIntegrand_eq_csqrtReal, wickGramDet_rectParam, csqrtReal_of_nonneg (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_mul]

/-- Euclidean norm of `wickIntegrand (rectParam Λ a₀ a b₂ b₃) p` equals `|b₂| * |b₃|`. -/
theorem norm_wickIntegrand_rectParam (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖wickIntegrand (rectParam Λ a₀ a b₂ b₃) p‖ = |b₂| * |b₃| := by
  rw [wickIntegrand_rectParam, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (abs_nonneg b₂) (abs_nonneg b₃))]

/-- The Wick-rotated modulus integral of `rectParam Λ a₀ a b₂ b₃` equals `|b₂| * |b₃|`. -/
theorem wickAbsIntegral_rectParam (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ) :
    wickAbsIntegral (rectParam Λ a₀ a b₂ b₃) = |b₂| * |b₃| := by
  simp only [wickAbsIntegral_def, norm_wickIntegrand_rectParam, MeasureTheory.setIntegral_const,
    Measure.real, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- Identification of `(planeMeasure F (frameCoord F a) S).toReal` with
`wickAbsIntegral (rectParam Λ a₀ a b₂ b₃)` on any space-like rectangular piece. -/
theorem wickAbsIntegral_eq_planeMeasure_toReal {F : SpacelikeFrame} {S : Set Spacetime}
    (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin 2)))
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hopen : openUnitSquare ⊆ Q) (hsub : Q ⊆ unitSquare)
    (hS : S = rectParam Λ a₀ a b₂ b₃ '' Q) :
    (planeMeasure F (frameCoord F a) S).toReal = wickAbsIntegral (rectParam Λ a₀ a b₂ b₃) := by
  have hS' : S = (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
      (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q) := by
    rw [hS, Set.image_image]
    rfl
  have hmeas := planeMeasure_spacelikeRect_eq (F := F) (S := S) Λ a₀ a b₂ b₃ Q ha0 ha1 hb₂ hb₃
    (fun p hp ↦ hopen ((mem_openUnitSquare_iff p).mpr hp))
    (fun p hp ↦ (mem_unitSquare_iff p).mp (hsub hp)) h₀ h₁ hS'
  rw [hmeas, ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg b₂) (abs_nonneg b₃)),
    wickAbsIntegral_rectParam]

/-- Two-dimensional Lebesgue volume of the open unit square `(0, 1)²` equals `1`. -/
theorem volume_openUnitSquare : MeasureTheory.volume openUnitSquare = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hpre : openUnitSquare = e ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext p
    simp only [mem_openUnitSquare_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, e, MeasurableEquiv.toLp_symm_apply]
    exact ⟨fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2], fun h ↦ ⟨h 0, h 1⟩⟩
  rw [hpre, he.measure_preimage hm.nullMeasurableSet, Real.volume_pi_Ioo, Fin.prod_univ_two]
  simp

/-- The boundary `unitSquare \ openUnitSquare` has two-dimensional Lebesgue measure zero. -/
theorem volume_unitSquare_diff_openUnitSquare :
    MeasureTheory.volume (unitSquare \ openUnitSquare) = 0 := by
  rw [MeasureTheory.measure_sdiff openUnitSquare_subset_unitSquare
      measurableSet_openUnitSquare.nullMeasurableSet
      (by rw [volume_openUnitSquare]; exact ENNReal.one_ne_top),
    volume_unitSquare, volume_openUnitSquare, tsub_self]

/-- Bochner set integrals over any domain `Q` satisfying `openUnitSquare ⊆ Q ⊆ unitSquare` coincide
with the set integral over `unitSquare`. -/
theorem setIntegral_eq_setIntegral_unitSquare_of_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : openUnitSquare ⊆ Q) (hsub : Q ⊆ unitSquare)
    (h : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ p in Q, h p = ∫ p in unitSquare, h p := by
  have hae : (Q : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] unitSquare := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp), ?_⟩
    exact measure_mono_null (Set.sdiff_subset_sdiff_right hopen)
      volume_unitSquare_diff_openUnitSquare
  rw [MeasureTheory.setIntegral_congr_set hae]

/-- Change-of-variables bridge identifying Bochner integration with respect to `planeMeasure` on a
planar rectangular piece with integration against the Wick density `‖wickIntegrand σ p‖`. -/
theorem setIntegral_planeMeasure_eq_wickIntegrand {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hmQ : MeasurableSet Q) (h : Spacetime → E) :
    ∫ x in rectParam Λ a₀ a b₂ b₃ '' Q, h x ∂(planeMeasure F (frameCoord F a)) =
      ∫ p in Q, ‖wickIntegrand (rectParam Λ a₀ a b₂ b₃) p‖ • h (rectParam Λ a₀ a b₂ b₃ p) := by
  have himg : rectParam Λ a₀ a b₂ b₃ '' Q =
      (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q) := by
    rw [Set.image_image]
    rfl
  rw [himg, setIntegral_planeMeasure_rect h₀ h₁ ha0 ha1 hb₂ hb₃ hmQ h,
    ← MeasureTheory.integral_smul]
  refine MeasureTheory.setIntegral_congr_fun hmQ fun p _ ↦ ?_
  rw [norm_wickIntegrand_rectParam, rectParam_apply]

/-- Complex sesquilinear integral bridge matching Eq. `d.inn.2`. -/
theorem setIntegral_planeMeasure_sesqInner_eq_wickIntegrand {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hmQ : MeasurableSet Q)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) :
    ∫ x in rectParam Λ a₀ a b₂ b₃ '' Q,
        WithLp.sesqInner (f x) (g x) ∂(planeMeasure F (frameCoord F a)) =
      ∫ p in Q,
        WithLp.sesqInner (f (rectParam Λ a₀ a b₂ b₃ p)) (g (rectParam Λ a₀ a b₂ b₃ p)) *
          (‖wickIntegrand (rectParam Λ a₀ a b₂ b₃) p‖ : ℂ) := by
  rw [setIntegral_planeMeasure_eq_wickIntegrand h₀ h₁ ha0 ha1 hb₂ hb₃ hmQ]
  refine MeasureTheory.setIntegral_congr_fun hmQ fun p _ ↦ ?_
  rw [Complex.real_smul, mul_comm]

/-- Change-of-variables bridge for any partial-boundary domain `openUnitSquare ⊆ Q ⊆ unitSquare`
without requiring Borel measurability of `Q`. -/
theorem setIntegral_planeMeasure_eq_wickIntegrand_of_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : openUnitSquare ⊆ Q) (hsub : Q ⊆ unitSquare) (h : Spacetime → E) :
    ∫ x in rectParam Λ a₀ a b₂ b₃ '' Q, h x ∂(planeMeasure F (frameCoord F a)) =
      ∫ p in unitSquare,
        ‖wickIntegrand (rectParam Λ a₀ a b₂ b₃) p‖ • h (rectParam Λ a₀ a b₂ b₃ p) := by
  have himg : rectParam Λ a₀ a b₂ b₃ '' Q =
      (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q) := by
    rw [Set.image_image]
    rfl
  rw [himg, setIntegral_planeMeasure_rect_of_subset h₀ h₁ ha0 ha1 hb₂ hb₃ hopen hsub h,
    setIntegral_eq_setIntegral_unitSquare_of_subset hopen hsub, ← MeasureTheory.integral_smul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare fun p _ ↦ ?_
  rw [norm_wickIntegrand_rectParam, rectParam_apply]

/-- Complex sesquilinear integral bridge matching Eq. `d.inn.2` on any partial-boundary domain
`openUnitSquare ⊆ Q ⊆ unitSquare` without requiring Borel measurability of `Q`. -/
theorem setIntegral_planeMeasure_sesqInner_eq_wickIntegrand_of_subset {𝒱 : Type*}
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : openUnitSquare ⊆ Q) (hsub : Q ⊆ unitSquare)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) :
    ∫ x in rectParam Λ a₀ a b₂ b₃ '' Q,
        WithLp.sesqInner (f x) (g x) ∂(planeMeasure F (frameCoord F a)) =
      ∫ p in unitSquare,
        WithLp.sesqInner (f (rectParam Λ a₀ a b₂ b₃ p)) (g (rectParam Λ a₀ a b₂ b₃ p)) *
          (‖wickIntegrand (rectParam Λ a₀ a b₂ b₃) p‖ : ℂ) := by
  rw [setIntegral_planeMeasure_eq_wickIntegrand_of_subset h₀ h₁ ha0 ha1 hb₂ hb₃ hopen hsub]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare fun p _ ↦ ?_
  rw [Complex.real_smul, mul_comm]

/-! ### Euclidean-Area Inner Product (`d.inn.1`) and Boost Non-Invariance -/

/-- Definition `d.inn.1`: the naive Euclidean-area inner product on parametrized pieces with
frames $F_1, F_2$, returning `0` unless $\{\hat{f}_0, \hat{f}_1\} = \{\hat{g}_0, \hat{g}_1\}$. -/
def euclidSurfaceInner {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F₁ F₂ : SpacelikeFrame) (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) : ℂ :=
  @ite ℂ (({F₁.f₀, F₁.f₁} : Set Spacetime) = {F₂.f₀, F₂.f₁}) (Classical.propDecidable _)
    (∫ p in unitSquare,
      WithLp.sesqInner (f (σ p)) (g (σ p)) * (euclidSurfaceDensity σ p : ℂ))
    0

theorem euclidSurfaceInner_def {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F₁ F₂ : SpacelikeFrame) (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) :
    euclidSurfaceInner F₁ F₂ σ f g =
      @ite ℂ (({F₁.f₀, F₁.f₁} : Set Spacetime) = {F₂.f₀, F₂.f₁}) (Classical.propDecidable _)
        (∫ p in unitSquare,
          WithLp.sesqInner (f (σ p)) (g (σ p)) * (euclidSurfaceDensity σ p : ℂ))
        0 := by rfl

theorem euclidSurfaceInner_of_frame_ne {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F₁ F₂ : SpacelikeFrame} (hF : F₁ ≠ F₂) (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) :
    euclidSurfaceInner F₁ F₂ σ f g = 0 := by
  rw [euclidSurfaceInner_def, ite_eq_right_iff.mpr]
  intro heq
  exact absurd ((frame_pair_eq_iff _ _).mp heq) hF

/-- Reparametrization invariance of Definition `d.inn.1` (`main.tex:331-333`): `euclidSurfaceInner`
is independent of the choice of regular parametrization $\varphi$ of $[0, 1]^2$. -/
theorem euclidSurfaceInner_reparam {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F₁ F₂ : SpacelikeFrame) {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱))
    (hinj : Set.InjOn φ unitSquare) (himg : φ '' unitSquare = unitSquare)
    (hφ : ∀ p ∈ unitSquare, DifferentiableAt ℝ φ p)
    (hσ : ∀ p ∈ unitSquare, DifferentiableAt ℝ σ (φ p)) :
    euclidSurfaceInner F₁ F₂ (σ ∘ φ) f g = euclidSurfaceInner F₁ F₂ σ f g := by
  rw [euclidSurfaceInner_def, euclidSurfaceInner_def]
  split_ifs with hF
  · have hre := setIntegral_euclidSurfaceDensity_reparam
      (fun x ↦ WithLp.sesqInner (f x) (g x)) hinj himg hφ hσ
    simp_rw [Complex.real_smul, mul_comm] at hre
    exact hre
  · rfl

/-- Decomposition of `euclidSurfaceInner` into the coordinate-pair sum
$\sum_{0 \le a < b \le 3} \rho_\sigma^{ab} |J_{ab}^\sigma|$ from Definition `d.inn.1`. -/
theorem euclidSurfaceInner_eq_sum_rhoSigma {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] (F : SpacelikeFrame) (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱))
    (hint : ∀ q ∈ orderedPairs4, IntegrableOn (fun p ↦
      WithLp.sesqInner (f (σ p)) (g (σ p)) *
        ((rhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
          absDetJacobian2 σ q.1 q.2 p : ℝ) : ℂ)) unitSquare) :
    euclidSurfaceInner F F σ f g =
      ∑ q ∈ orderedPairs4, ∫ p in unitSquare,
        WithLp.sesqInner (f (σ p)) (g (σ p)) *
          ((rhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
            absDetJacobian2 σ q.1 q.2 p : ℝ) : ℂ) := by
  rw [euclidSurfaceInner_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ← MeasureTheory.integral_finsetSum orderedPairs4 hint]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare fun p _ ↦ ?_
  simp only [← Finset.mul_sum, ← Complex.ofReal_sum, sum_rhoSigma_mul_absDetJacobian2]

/-- Definition `d.inn.1` specialized to a planar rectangular parametrization `rectParam`. -/
def euclidRectInner {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F₁ F₂ : SpacelikeFrame) (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) : ℂ :=
  euclidSurfaceInner F₁ F₂ (rectParam Λ a₀ a b₂ b₃) f g

theorem euclidRectInner_def {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F₁ F₂ : SpacelikeFrame) (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) :
    euclidRectInner F₁ F₂ Λ a₀ a b₂ b₃ f g =
      euclidSurfaceInner F₁ F₂ (rectParam Λ a₀ a b₂ b₃) f g := by rfl

private theorem euclidSurfaceDensity_boostX2_rectParam (ζ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    euclidSurfaceDensity (rectParam (boostX2 ζ : LorentzGroup4) 0 0 1 1) p =
      Real.sqrt (Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2) := by
  let v₁ : Spacetime := ((boostX2 ζ : LorentzGroup4) : Spacetime → Spacetime) ((1 : ℝ) • e₂)
  let v₂ : Spacetime := ((boostX2 ζ : LorentzGroup4) : Spacetime → Spacetime) ((1 : ℝ) • e₃)
  rw [euclidSurfaceDensity_def, paramD1_rectParam, paramD2_rectParam]
  change ‖exteriorPower.ιMulti ℝ 2 ![v₁, v₂]‖ = _
  have hv₁ : v₁ = Real.sinh ζ • e₀ + Real.cosh ζ • e₂ := by
    ext i
    dsimp only [v₁]
    rw [one_smul]
    change ((boostX2 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) e₂ i = _
    rw [boostX2_apply]
    fin_cases i <;> simp
  have hv₂ : v₂ = e₃ := by
    ext i
    dsimp only [v₂]
    rw [one_smul]
    change ((boostX2 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) e₃ i = _
    rw [boostX2_apply]
    fin_cases i <;> simp
  rw [hv₁, hv₂]
  have hsq : ‖exteriorPower.ιMulti ℝ 2 ![Real.sinh ζ • e₀ + Real.cosh ζ • e₂, e₃]‖ ^ 2 =
      Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2 := by
    rw [exteriorPower.norm_ιMulti_sq, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀_apply, e₂_apply, e₃_apply,
      Fin.isValue, ↓reduceIte, show (0 : Fin 4) ≠ 2 from by decide,
      show (0 : Fin 4) ≠ 3 from by decide, show (1 : Fin 4) ≠ 0 from by decide,
      show (1 : Fin 4) ≠ 2 from by decide, show (1 : Fin 4) ≠ 3 from by decide,
      show (2 : Fin 4) ≠ 0 from by decide, show (2 : Fin 4) ≠ 3 from by decide,
      show (3 : Fin 4) ≠ 0 from by decide, show (3 : Fin 4) ≠ 2 from by decide,
      mul_one, mul_zero, add_zero, zero_add]
    ring
  have hnn : 0 ≤ Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2 := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hsq.trans (Real.sq_sqrt hnn).symm)

/-- Under a boost `boostX2 ζ`, the Euclidean-area inner product `euclidRectInner` of the
$x^2$-$x^3$ unit square with unit constant section equals
$\sqrt{\cosh^2 \zeta + \sinh^2 \zeta}$. -/
theorem euclidRectInner_boostX2 {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (ζ : ℝ) {e : 𝒱} (he : ‖e‖ = 1) :
    let F := (boostX2 ζ : LorentzGroup4) • stdFrame
    let u := WithLp.complexificationOfRealLI e
    euclidRectInner F F (boostX2 ζ : LorentzGroup4) 0 0 1 1 (fun _ ↦ u) (fun _ ↦ u) =
      ((Real.sqrt (Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2) : ℝ) : ℂ) := by
  intro F u
  have hu : WithLp.sesqInner u u = (1 : ℂ) := by
    rw [WithLp.sesqInner_complexificationOfRealLI,
      real_inner_self_eq_norm_sq, he, one_pow, Complex.ofReal_one]
  rw [euclidRectInner_def, euclidSurfaceInner_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simp_rw [hu, one_mul, euclidSurfaceDensity_boostX2_rectParam, MeasureTheory.setIntegral_const,
    Measure.real, volume_unitSquare, ENNReal.toReal_one, one_smul]

/-- For nonzero rapidity $\zeta \neq 0$, `euclidRectInner` on the boosted $x^2$-$x^3$ unit square
strictly exceeds `1`, hence is not equal to `1`. -/
theorem euclidRectInner_boostX2_ne {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {ζ : ℝ} (hζ : ζ ≠ 0) {e : 𝒱} (he : ‖e‖ = 1) :
    let F := (boostX2 ζ : LorentzGroup4) • stdFrame
    let u := WithLp.complexificationOfRealLI e
    euclidRectInner F F (boostX2 ζ : LorentzGroup4) 0 0 1 1 (fun _ ↦ u) (fun _ ↦ u) ≠ 1 := by
  intro F u
  rw [euclidRectInner_boostX2 ζ he]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  have hsh : 0 < Real.sinh ζ ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr hζ)
  have hch : 1 ≤ Real.cosh ζ ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq ζ, sq_nonneg (Real.sinh ζ)]
  have hgt : 1 < Real.sqrt (Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

/-- Non-invariance of Definition `d.inn.1` under Lorentz boosts (`main.tex:314`): the Euclidean
inner product on the boosted $x^2$-$x^3$ unit square differs from the unboosted one for every
$\zeta \neq 0$. -/
theorem euclidRectInner_not_boost_invariant {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] {ζ : ℝ} (hζ : ζ ≠ 0) :
    ∃ (u : WithLp 2 (TauCeti.Complexification 𝒱)), ‖u‖ = 1 ∧
      euclidRectInner ((boostX2 ζ : LorentzGroup4) • stdFrame)
          ((boostX2 ζ : LorentzGroup4) • stdFrame) (boostX2 ζ : LorentzGroup4) 0 0 1 1
          (fun _ ↦ u) (fun _ ↦ u) ≠
        euclidRectInner stdFrame stdFrame 1 0 0 1 1 (fun _ ↦ u) (fun _ ↦ u) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : 𝒱)
  let e : 𝒱 := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let u := WithLp.complexificationOfRealLI e
  refine ⟨u, by simpa [u] using he, ?_⟩
  have h0 : euclidRectInner stdFrame stdFrame 1 0 0 1 1 (fun _ ↦ u) (fun _ ↦ u) = 1 := by
    have hz := euclidRectInner_boostX2 (𝒱 := 𝒱) 0 he
    simp only [boostX2_zero, Subgroup.coe_one, one_smul, Real.cosh_zero, one_pow,
      Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one, Complex.ofReal_one] at hz
    exact hz
  rw [h0]
  exact euclidRectInner_boostX2_ne hζ he

/-! ### Parametrized Wick-Rotated Inner Product (`d.inn.2`) -/

/-- Definition `d.inn.2`: parametrized Wick-rotated sesquilinear inner product on pieces with
frames $F_1, F_2$, returning `0` unless $\{\hat{f}_0, \hat{f}_1\} = \{\hat{g}_0, \hat{g}_1\}$. -/
def wickSesqIntegral {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F₁ F₂ : SpacelikeFrame) (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) : ℂ :=
  @ite ℂ (({F₁.f₀, F₁.f₁} : Set Spacetime) = {F₂.f₀, F₂.f₁}) (Classical.propDecidable _)
    (∫ p in unitSquare,
      WithLp.sesqInner (f (σ p)) (g (σ p)) * (‖wickIntegrand σ p‖ : ℂ))
    0

theorem wickSesqIntegral_def {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F₁ F₂ : SpacelikeFrame) (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) :
    wickSesqIntegral F₁ F₂ σ f g =
      @ite ℂ (({F₁.f₀, F₁.f₁} : Set Spacetime) = {F₂.f₀, F₂.f₁}) (Classical.propDecidable _)
        (∫ p in unitSquare,
          WithLp.sesqInner (f (σ p)) (g (σ p)) * (‖wickIntegrand σ p‖ : ℂ))
        0 := by rfl

theorem wickSesqIntegral_of_frame_ne {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F₁ F₂ : SpacelikeFrame} (hF : F₁ ≠ F₂) (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) :
    wickSesqIntegral F₁ F₂ σ f g = 0 := by
  rw [wickSesqIntegral_def, ite_eq_right_iff.mpr]
  intro heq
  exact absurd ((frame_pair_eq_iff _ _).mp heq) hF

theorem wickSesqIntegral_of_frame_pair_ne {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] {F₁ F₂ : SpacelikeFrame}
    (hF : ({F₁.f₀, F₁.f₁} : Set Spacetime) ≠ {F₂.f₀, F₂.f₁})
    (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)) :
    wickSesqIntegral F₁ F₂ σ f g = 0 := by
  rw [wickSesqIntegral_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hF

/-- Reparametrization invariance of Definition `d.inn.2` (`main.tex:331-333`): `wickSesqIntegral`
is independent of the choice of regular parametrization $\varphi$ of $[0, 1]^2$. -/
theorem wickSesqIntegral_reparam {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F₁ F₂ : SpacelikeFrame) {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱))
    (hinj : Set.InjOn φ unitSquare) (himg : φ '' unitSquare = unitSquare)
    (hφ : ∀ p ∈ unitSquare, DifferentiableAt ℝ φ p)
    (hσ : ∀ p ∈ unitSquare, DifferentiableAt ℝ σ (φ p)) :
    wickSesqIntegral F₁ F₂ (σ ∘ φ) f g = wickSesqIntegral F₁ F₂ σ f g := by
  rw [wickSesqIntegral_def, wickSesqIntegral_def]
  split_ifs with hF
  · have hre := setIntegral_norm_wickIntegrand_reparam
      (fun x ↦ WithLp.sesqInner (f x) (g x)) hinj himg hφ hσ
    simp_rw [Complex.real_smul, mul_comm] at hre
    exact hre
  · rfl

/-- Constant-section evaluation of `wickSesqIntegral` via `wickAbsIntegral`. -/
theorem wickSesqIntegral_const {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : SpacelikeFrame) (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (v w : WithLp 2 (TauCeti.Complexification 𝒱)) :
    wickSesqIntegral F F σ (fun _ ↦ v) (fun _ ↦ w) =
      WithLp.sesqInner v w * (wickAbsIntegral σ : ℂ) := by
  rw [wickSesqIntegral_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), wickAbsIntegral_def,
    MeasureTheory.integral_const_mul]
  congr 1
  exact integral_ofReal

/-- Basis expansion of `wickSesqIntegral` matching Definition `d.inn.2` (`main.tex:323-325`). -/
theorem wickSesqIntegral_ofBasisCoeff {ι : Type*} [Fintype ι] {𝒱 : Type*}
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] (F : SpacelikeFrame)
    (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (b : OrthonormalBasis ι ℝ 𝒱)
    (f g : ι → Spacetime → ℂ)
    (hint : ∀ α β : ι, IntegrableOn (fun p ↦
      f α (σ p) * star (g β (σ p)) * (‖wickIntegrand σ p‖ : ℂ)) unitSquare) :
    wickSesqIntegral F F σ
        (fun x ↦ ∑ α, f α x • b.complexifyL2 α)
        (fun x ↦ ∑ β, g β x • b.complexifyL2 β) =
      ∑ α, ∑ β,
        (∫ p in unitSquare, f α (σ p) * star (g β (σ p)) * (‖wickIntegrand σ p‖ : ℂ)) *
          ((⟪b α, b β⟫_ℝ : ℝ) : ℂ) := by
  rw [wickSesqIntegral_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hcongr : Set.EqOn
      (fun p ↦ WithLp.sesqInner
        (∑ α : ι, f α (σ p) • b.complexifyL2 α) (∑ β : ι, g β (σ p) • b.complexifyL2 β) *
        (‖wickIntegrand σ p‖ : ℂ))
      (fun p ↦ ∑ α : ι, ∑ β : ι,
        f α (σ p) * star (g β (σ p)) * (‖wickIntegrand σ p‖ : ℂ) *
          ((⟪b α, b β⟫_ℝ : ℝ) : ℂ))
      unitSquare := by
    intro p _
    simp_rw [b.complexifyL2_apply]
    rw [WithLp.sesqInner_sum_smul_complexificationOfRealLI Finset.univ Finset.univ
      (fun α ↦ f α (σ p)) (fun β ↦ g β (σ p)) b b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  have hint_term : ∀ α β : ι, IntegrableOn (fun p ↦
      f α (σ p) * star (g β (σ p)) * (‖wickIntegrand σ p‖ : ℂ) *
        ((⟪b α, b β⟫_ℝ : ℝ) : ℂ)) unitSquare :=
    fun α β ↦ (hint α β).mul_const _
  have hint_sum : ∀ α ∈ (Finset.univ : Finset ι), IntegrableOn (fun p ↦ ∑ β : ι,
      f α (σ p) * star (g β (σ p)) * (‖wickIntegrand σ p‖ : ℂ) *
        ((⟪b α, b β⟫_ℝ : ℝ) : ℂ)) unitSquare :=
    fun α _ ↦ MeasureTheory.integrable_finsetSum Finset.univ fun β _ ↦ hint_term α β
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare hcongr,
    MeasureTheory.integral_finsetSum Finset.univ hint_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun β _ ↦ hint_term α β)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact MeasureTheory.integral_mul_const _ _

/-- Poincaré and unimodular-phase invariance of `wickSesqIntegral`. -/
theorem wickSesqIntegral_lorentz_add {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F₁ F₂ : SpacelikeFrame) (Γ : LorentzGroup4) (a : Spacetime)
    (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (f g : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱))
    {c : ℂ} (hc : ‖c‖ = 1) :
    wickSesqIntegral (Γ • F₁) (Γ • F₂) (fun p ↦ (Γ : Spacetime → Spacetime) (σ p) + a)
        (fun y ↦ c • f ((Γ : Spacetime ≃L[ℝ] Spacetime).symm (y - a)))
        (fun y ↦ c • g ((Γ : Spacetime ≃L[ℝ] Spacetime).symm (y - a))) =
      wickSesqIntegral F₁ F₂ σ f g := by
  have hiff : ({(Γ • F₁).f₀, (Γ • F₁).f₁} : Set Spacetime) = {(Γ • F₂).f₀, (Γ • F₂).f₁} ↔
      ({F₁.f₀, F₁.f₁} : Set Spacetime) = {F₂.f₀, F₂.f₁} := by
    rw [frame_pair_eq_iff, frame_pair_eq_iff]
    exact ⟨fun h ↦ by simpa using congrArg (Γ⁻¹ • ·) h, fun h ↦ by rw [h]⟩
  rw [wickSesqIntegral_def, wickSesqIntegral_def]
  by_cases hF : ({F₁.f₀, F₁.f₁} : Set Spacetime) = {F₂.f₀, F₂.f₁}
  · have hF' : ({(Γ • F₁).f₀, (Γ • F₁).f₁} : Set Spacetime) = {(Γ • F₂).f₀, (Γ • F₂).f₁} :=
      hiff.mpr hF
    simp only [hF', hF, ↓reduceIte]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare fun p _ ↦ ?_
    have hback : (Γ : Spacetime ≃L[ℝ] Spacetime).symm
        (((Γ : Spacetime → Spacetime) (σ p) + a) - a) = σ p := by
      rw [add_sub_cancel_right]
      exact lorentzGroup4_inv_apply_self Γ (σ p)
    have hc1 : c * star c = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow,
        Complex.ofReal_one]
    have hwick : wickIntegrand (fun q ↦ (Γ : Spacetime → Spacetime) (σ q) + a) p =
        wickIntegrand σ p := by
      rw [wickIntegrand_add_const]
      exact wickIntegrand_lorentz_invariant σ Γ p
    rw [hback, hwick, WithLp.sesqInner_smul_left, WithLp.sesqInner_smul_right,
      ← mul_assoc c, hc1, one_mul]
  · have hF' : ({(Γ • F₁).f₀, (Γ • F₁).f₁} : Set Spacetime) ≠ {(Γ • F₂).f₀, (Γ • F₂).f₁} :=
      mt hiff.mp hF
    simp only [hF', hF, ↓reduceIte]

end Papers.arxiv_2303_00156
