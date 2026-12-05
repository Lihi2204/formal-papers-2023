module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Dissipation and the
   information content of the deviation from hamiltonian dynamics", arXiv:2304.14158,
   https://arxiv.org/abs/2304.14158, DOI: https://doi.org/10.56082/annalsarscimath.2023.1-2.366.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14158.DissipativeDynamics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rate-Independent Processes in Dissipative Hamiltonian Dynamics

This module formalizes the rate-independent processes application in Section 4 of Marius Buliga,
*Dissipation and the information content of the deviation from hamiltonian dynamics*
(`arXiv:2304.14158v1`, Version: 27.04.2023), over general locally convex topological dual pairs
with convex lower semicontinuous positively 1-homogeneous dissipation potentials `f`:

* Support set `C = {z'' | ∀ z, ω(z, z'') ≤ f(z)}`, polar `f^{*R}_ω = χ_C`, and separable
  bipotential `b_ω(z, z', z'') = f(z') + χ_C(z'')` (`\label{supportset}`, `main.tex:585-598`).
* Rate-independent gap set and dynamical inclusion (`\label{dynhom}`,
  `main.tex:600-607`) on locally convex dual pairs.
* Temperedness for `f ≥ 0`, rate-independent dissipation functional (`main.tex:609`), and
  Theorem 3.4 specializations (`main.tex:610`).

## Formalization notes

* In `main.tex:585, 591`, the right symplectic polar is written with subscript `d` (`f^{*R}_d(z'')`)
  instead of `\omega` (`f^{*R}_\omega(z'')`). Formalized with
  `rightPolar (dualitySymplecticForm hB).toBilinForm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14158

open MeasureTheory TauCeti

/-! ### Private helpers -/

section Helpers

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  calc
    f (a • x₁ + b • x₂) ≤ a • f x₁ + b • f x₂ :=
      hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    _ ≤ a * r₁ + b * r₂ := by
      simp only [smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)

private lemma ereal_sub_add_cancel (x : EReal) (r : ℝ) :
    x - (r : EReal) + (r : EReal) = x := by
  induction x with
  | bot => simp
  | top => rw [EReal.top_sub_coe r, EReal.top_add_of_ne_bot (EReal.coe_ne_bot r)]
  | coe s => rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

private lemma lowerSemicontinuous_coe_ereal_of_lowerSemicontinuous
    {E : Type*} [TopologicalSpace E] {f : E → ℝ} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous fun w : E ↦ (f w : EReal) := by
  refine lowerSemicontinuous_iff_isOpen_preimage.2 fun y ↦ ?_
  induction y with
  | bot => simp only [Set.preimage, Set.mem_Ioi, EReal.bot_lt_coe, Set.ofPred_true, isOpen_univ]
  | top => simp
  | coe r =>
    simpa only [Set.preimage, Set.mem_Ioi, EReal.coe_lt_coe_iff] using
      lowerSemicontinuous_iff_isOpen_preimage.1 hf r

private lemma isLikelihood_sepRightLikelihood_of_lsc
    {Q P : Type*}
    [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {f : (Q × P) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f) :
    IsLikelihood
      (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal))) :=
  isLikelihood_sepRightLikelihood
    (dualitySymplecticForm_continuous_left hPair)
    (dualitySymplecticForm_continuous_right hPair)
    (dualitySymplecticForm_represents_dual_right hPair)
    (convex_epigraph_coe_of_convexOn hf_conv)
    (lowerSemicontinuous_coe_ereal_of_lowerSemicontinuous hf_lsc)
    (fun _ ↦ EReal.coe_ne_bot _) (z₀ := 0) (EReal.coe_ne_top _)

end Helpers

/-! ### Support set, polar, and separable bipotential -/

section RateIndependentAlgebra

attribute [local instance] Classical.propDecidable

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- The *elastic domain / support set* `C = {z'' ∈ Q × P | ∀ z, ω(z, z'') ≤ f(z)}` associated to a
positively 1-homogeneous dissipation potential `f`. -/
@[expose] def rateIndependentSupportSet {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (f : (Q × P) → ℝ) : Set (Q × P) :=
  {z'' : Q × P | ∀ z : Q × P, dualitySymplecticForm hB z z'' ≤ f z}

/-- `0 ∈ C` whenever `f` is nonnegative. -/
theorem zero_mem_rateIndependentSupportSet {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {f : (Q × P) → ℝ} (hf_nn : ∀ z, 0 ≤ f z) :
    (0 : Q × P) ∈ rateIndependentSupportSet hB f := fun z ↦ by
  simp [dualitySymplecticForm_apply, hf_nn z]

/-- The support set `C` is convex. -/
theorem convex_rateIndependentSupportSet {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (f : (Q × P) → ℝ) :
    Convex ℝ (rateIndependentSupportSet hB f) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab z
  have hlin : dualitySymplecticForm hB z (a • z₁ + b • z₂) =
      a * dualitySymplecticForm hB z z₁ + b * dualitySymplecticForm hB z z₂ := by
    change (dualitySymplecticForm hB).toBilinForm z (a • z₁ + b • z₂) =
      a * (dualitySymplecticForm hB).toBilinForm z z₁ +
        b * (dualitySymplecticForm hB).toBilinForm z z₂
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  calc
    a * dualitySymplecticForm hB z z₁ + b * dualitySymplecticForm hB z z₂
        ≤ a * f z + b * f z :=
          add_le_add (mul_le_mul_of_nonneg_left (hz₁ z) ha) (mul_le_mul_of_nonneg_left (hz₂ z) hb)
    _ = (a + b) * f z := by ring
    _ = f z := by rw [hab, one_mul]

/-- For a positively 1-homogeneous potential `f`, `f^{*R}_ω = χ_C` is the indicator
function of `C = rateIndependentSupportSet hB f`. -/
theorem rightPolar_symp_of_posHom {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {f : (Q × P) → ℝ}
    (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z) (z'' : Q × P) :
    rightPolar (dualitySymplecticForm hB).toBilinForm (fun z ↦ (f z : EReal)) z'' =
      if z'' ∈ rateIndependentSupportSet hB f then (0 : EReal) else ⊤ := by
  rw [rightPolar_def, fenchelConjugate_apply]
  have hf0 : f 0 = 0 := by
    have h2 := hf_hom 2 zero_lt_two 0
    rw [smul_zero] at h2
    linarith
  by_cases hz'' : z'' ∈ rateIndependentSupportSet hB f
  · simp only [hz'', ite_true]
    refine le_antisymm (iSup_le fun z ↦ ?_) ?_
    · rw [← EReal.coe_sub, EReal.coe_nonpos, sub_nonpos]
      exact hz'' z
    · have h0 : (0 : EReal) =
          ((dualitySymplecticForm hB).toBilinForm 0 z'' : EReal) - (f 0 : EReal) := by
        simp [hf0]
      rw [h0]
      exact le_iSup
        (fun z : Q × P ↦
          ((dualitySymplecticForm hB).toBilinForm z z'' : EReal) - (f z : EReal)) 0
  · simp only [hz'', reduceIte]
    simp only [rateIndependentSupportSet, Set.mem_ofPred_eq, not_forall, not_le] at hz''
    obtain ⟨z₀, hz₀⟩ := hz''
    refine eq_top_iff.2 (le_of_forall_lt fun r hr ↦ ?_)
    induction r with
    | bot =>
      exact lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (le_trans (by simp [hf0])
          (le_iSup (fun z : Q × P ↦
            ((dualitySymplecticForm hB).toBilinForm z z'' : EReal) - (f z : EReal)) 0))
    | top => exact absurd hr (lt_irrefl _)
    | coe r =>
      have hgap : 0 < dualitySymplecticForm hB z₀ z'' - f z₀ := sub_pos.2 hz₀
      set a : ℝ := max 1 ((r + 1) / (dualitySymplecticForm hB z₀ z'' - f z₀))
      have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have ha_ge : (r + 1) / (dualitySymplecticForm hB z₀ z'' - f z₀) ≤ a := le_max_right _ _
      have hlin : (dualitySymplecticForm hB).toBilinForm (a • z₀) z'' =
          a * dualitySymplecticForm hB z₀ z'' := by
        change (dualitySymplecticForm hB).toBilinForm.flip z'' (a • z₀) =
          a * (dualitySymplecticForm hB).toBilinForm.flip z'' z₀
        rw [map_smul, smul_eq_mul]
      have hlt : r < a * dualitySymplecticForm hB z₀ z'' - a * f z₀ := by
        have hmul : r + 1 ≤ a * (dualitySymplecticForm hB z₀ z'' - f z₀) :=
          (div_le_iff₀ hgap).1 ha_ge
        linarith
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hlt) ?_
      have hterm : ((a * dualitySymplecticForm hB z₀ z'' - a * f z₀ : ℝ) : EReal) =
          ((dualitySymplecticForm hB).toBilinForm (a • z₀) z'' : EReal) -
            (f (a • z₀) : EReal) := by
        rw [hlin, hf_hom a ha z₀, ← EReal.coe_sub]
      rw [hterm]
      exact le_iSup
        (fun z : Q × P ↦
          ((dualitySymplecticForm hB).toBilinForm z z'' : EReal) - (f z : EReal)) (a • z₀)

/-- Separable bipotential for a rate-independent potential `f`:
`b_ω(z, z', z'') = f(z') + χ_C(z'')`. -/
theorem separableBipotential_symp_of_posHom {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {f : (Q × P) → ℝ}
    (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z) (z' z'' : Q × P) :
    separableBipotential (dualitySymplecticForm hB).toBilinForm (fun w ↦ (f w : EReal)) z' z'' =
      (f z' : EReal) + if z'' ∈ rateIndependentSupportSet hB f then (0 : EReal) else ⊤ := by
  rw [separableBipotential_def]
  exact congrArg ((f z' : EReal) + ·) (rightPolar_symp_of_posHom hB hf_hom z'')

private lemma sympBipotential_sepRightLikelihood_of_posHom
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) {f : (Q × P) → ℝ}
    (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z) (z z' z'' : Q × P) :
    sympBipotential hB
        (sepRightLikelihood (dualitySymplecticForm hB).toBilinForm (fun w ↦ (f w : EReal)))
        z z' z'' =
      (f z' : EReal) + if z'' ∈ rateIndependentSupportSet hB f then (0 : EReal) else ⊤ := by
  rw [sympBipotential_def, infoContent3_sepRightLikelihood _
    (fun _ ↦ EReal.coe_ne_bot _) (z₀ := 0) (EReal.coe_ne_top _),
    ereal_sub_add_cancel, rightPolar_symp_of_posHom hB hf_hom z'']

/-- **Rate-independent dissipation functional (`main.tex:609`)**:
`Diss^π(c, 0, t) = ∫_0^t (f(dc(τ)) + χ_C(dc(τ) - XH(c(τ), τ))) dτ`. -/
theorem dissipationFunctional_rateIndependent
    [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    (H : (Q × P) → ℝ → ℝ) {f : (Q × P) → ℝ}
    (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z)
    (c dc : ℝ → Q × P) (t : ℝ) :
    dissipationFunctional hPair.nondegenerate H
        (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
          (fun w ↦ (f w : EReal))) c dc t =
      ((∫⁻ τ in Set.Ioc (0 : ℝ) t,
        ((f (dc τ) : EReal) +
          if dc τ - symplecticGradient B H (c τ) τ ∈ rateIndependentSupportSet hPair.nondegenerate f
          then (0 : EReal) else ⊤).toENNReal : ENNReal) : EReal) := by
  rw [dissipationFunctional_def]
  refine congrArg (fun x : ENNReal ↦ (x : EReal)) (lintegral_congr fun τ ↦ ?_)
  rw [sympBipotential_sepRightLikelihood_of_posHom hPair.nondegenerate hf_hom]

end RateIndependentAlgebra

/-! ### Rate-independent gap sets, dynamics, temperedness, and energy balance -/

section RateIndependentTVS

attribute [local instance] Classical.propDecidable

variable {Q P : Type*}
  [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
  [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
  [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]

/-- **Rate-independent gap set formula**:
`Gap(z, t) = {z'' ∈ C | f(z'' + XH(z, t)) = ω(XH(z, t), z'')}` on locally convex dual pairs. -/
theorem gapSet_rateIndependent
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    (H : (Q × P) → ℝ → ℝ) {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z)
    (z : Q × P) (t : ℝ) :
    gapSet B H (dualitySymplecticForm hPair.nondegenerate).toBilinForm
      (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal))) z t =
      {z'' ∈ rateIndependentSupportSet hPair.nondegenerate f |
        f (z'' + symplecticGradient B H z t) =
          dualitySymplecticForm hPair.nondegenerate (symplecticGradient B H z t) z''} := by
  have hlik := isLikelihood_sepRightLikelihood_of_lsc hPair hf_conv hf_lsc
  ext z''
  rw [mem_gapSet_iff_bipotential_eq (B := B) (H := H)
    (d := (dualitySymplecticForm hPair.nondegenerate).toBilinForm)
    (dualitySymplecticForm_continuous_left hPair)
    (dualitySymplecticForm_continuous_right hPair) hlik, bipotentialOf_def,
    infoContent3_sepRightLikelihood _ (fun _ ↦ EReal.coe_ne_bot _) (z₀ := 0) (EReal.coe_ne_top _),
    ereal_sub_add_cancel,
    rightPolar_symp_of_posHom hPair.nondegenerate hf_hom z'']
  have hω : (dualitySymplecticForm hPair.nondegenerate).toBilinForm
      (z'' + symplecticGradient B H z t) z'' =
      dualitySymplecticForm hPair.nondegenerate (symplecticGradient B H z t) z'' := by
    have hlin : dualitySymplecticForm hPair.nondegenerate (z'' + symplecticGradient B H z t) z'' =
        dualitySymplecticForm hPair.nondegenerate z'' z'' +
          dualitySymplecticForm hPair.nondegenerate (symplecticGradient B H z t) z'' :=
      map_add ((dualitySymplecticForm hPair.nondegenerate).toBilinForm.flip z'') z''
        (symplecticGradient B H z t)
    change dualitySymplecticForm hPair.nondegenerate (z'' + symplecticGradient B H z t) z'' = _
    rw [hlin, (dualitySymplecticForm hPair.nondegenerate).self_eq_zero, zero_add]
  rw [hω]
  simp only [Set.mem_sep_iff]
  by_cases hz'' : z'' ∈ rateIndependentSupportSet hPair.nondegenerate f
  · simp only [hz'', ↓reduceIte, add_zero, EReal.coe_eq_coe_iff, true_and]
  · simp only [hz'', ↓reduceIte, EReal.coe_add_top, EReal.top_ne_coe, false_and]

/-- **Rate-independent evolution inclusion**: `(c, η)` solves the dissipative
system for `f` on locally convex dual pairs if and only if `c(0) = z₀`,
`η(t) = c'(t) - XH(c(t), t) ∈ C`, and `f(c'(t)) = ω(XH(c(t), t), c'(t) - XH(c(t), t))`. -/
theorem isDissipativeSolution_rateIndependent_iff
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H
        (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
          (fun w ↦ (f w : EReal)))
        z₀ T c η ↔
      c 0 = z₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          dc t - symplecticGradient B H (c t) t ∈ rateIndependentSupportSet hPair.nondegenerate f ∧
            f (dc t) =
              dualitySymplecticForm hPair.nondegenerate (symplecticGradient B H (c t) t)
                (dc t - symplecticGradient B H (c t) t)) := by
  have : T2Space Q := hPair.t2Space_left
  have : T2Space P := hPair.t2Space_right
  have hlik := isLikelihood_sepRightLikelihood_of_lsc hPair hf_conv hf_lsc
  rw [isDissipativeSolution_iff_gapSet
    (dualitySymplecticForm_continuous_left hPair)
    (dualitySymplecticForm_continuous_right hPair) hlik hdc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [gapSet_rateIndependent hPair H hf_conv hf_lsc hf_hom, Set.mem_sep_iff, sub_add_cancel]

/-- When `f` is convex, lower semicontinuous, nonnegative, and positively 1-homogeneous, its
separable right likelihood `π^R_f` is a **tempered likelihood**. -/
theorem isTemperedLikelihood_rateIndependent
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z) :
    IsTemperedLikelihood hPair.nondegenerate
      (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal))) := by
  have hlik := isLikelihood_sepRightLikelihood_of_lsc hPair hf_conv hf_lsc
  refine (isTemperedLikelihood_iff_sympBipotential_nonneg hPair.nondegenerate hlik).2 ?_
  intro z z' z''
  rw [sympBipotential_sepRightLikelihood_of_posHom hPair.nondegenerate hf_hom z z' z'']
  refine add_nonneg (EReal.coe_nonneg.2 (hf_nn z')) ?_
  split_ifs
  · exact le_rfl
  · exact le_top

/-- **Instantaneous dissipation inequality (Theorem 3.4 (b), `main.tex:610`)** for a
rate-independent dissipative solution. -/
theorem deriv_hamiltonian_sub_partialT_nonpos_rateIndependent
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hsol : IsDissipativeSolution B H
      (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal))) z₀ T c η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (htU : (c t, t) ∈ U) :
    deriv (fun τ : ℝ ↦ H (c τ) τ) t - partialT H (c t).1 (c t).2 t ≤ 0 :=
  deriv_hamiltonian_sub_partialT_nonpos_of_isDissipativeSolution hPair hH hU
    (isTemperedLikelihood_rateIndependent hPair hf_conv hf_lsc hf_nn hf_hom) hdc hsol ht htU

/-- **Energy balance (Theorem 3.4 (a), `main.tex:610`)** for a rate-independent dissipative
solution: `H(c(t), t) = H(z₀, 0) + ∫_0^t ∂H/∂t(c(τ), τ) dτ - ∫_0^t f(dc(τ)) dτ`. -/
theorem energy_balance_real_rateIndependent
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hsol : IsDissipativeSolution B H
      (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal))) z₀ T c η)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hdc_cont : ContinuousOn dc (Set.Icc (0 : ℝ) t))
    (hcU : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c τ, τ) ∈ U) :
    H (c t) t =
      H z₀ 0 + (∫ τ in (0 : ℝ)..t, partialT H (c τ).1 (c τ).2 τ) -
        ∫ τ in (0 : ℝ)..t, f (dc τ) := by
  have he := energy_balance_real hPair hH hU hdc hsol ht0 htT hdc_cont hcU
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      dc τ - symplecticGradient B H (c τ) τ ∈ rateIndependentSupportSet hPair.nondegenerate f :=
    fun τ hτ ↦ (((isDissipativeSolution_rateIndependent_iff hPair hf_conv hf_lsc hf_hom hdc).1
      hsol).2.2 τ ⟨hτ.1, hτ.2.trans htT⟩).1
  have hdiss : realDissipationFunctional hPair.nondegenerate H
      (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal))) c dc t = ∫ τ in (0 : ℝ)..t, f (dc τ) := by
    rw [realDissipationFunctional_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht0] at hτ
    rw [sympBipotential_sepRightLikelihood_of_posHom hPair.nondegenerate hf_hom]
    simp only [hmem τ hτ, ↓reduceIte, add_zero, EReal.toReal_coe]
  rwa [hdiss] at he

/-- **General minimal dissipation principle (Theorem 3.4 (b), `\ref{mindiss}`, `main.tex:610`)**
for a rate-independent dissipative solution, including the time-derivative term
`-\int_0^t ∂H/∂t(c(τ), τ) dτ`. -/
theorem minimal_dissipation_principle_rateIndependent
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z)
    {z₀ : Q × P} {T : ℝ} {c dc η c' dc' : ℝ → Q × P} {t : ℝ}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hdc_cont : ContinuousOn dc (Set.Icc (0 : ℝ) t))
    (hsol : IsDissipativeSolution B H
      (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal))) z₀ T c η)
    (hdc' : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt c' (dc' τ) τ)
    (hdc'_cont : ContinuousOn dc' (Set.Icc (0 : ℝ) t))
    (hc0 : c' 0 = c 0) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hcU : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c τ, τ) ∈ U) (hc'U : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c' τ, τ) ∈ U) :
    dissipationFunctional hPair.nondegenerate H
        (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
          (fun w ↦ (f w : EReal))) c dc t +
        ((H (c t) t - ∫ τ in (0 : ℝ)..t, partialT H (c τ).1 (c τ).2 τ : ℝ) : EReal) ≤
      dissipationFunctional hPair.nondegenerate H
        (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
          (fun w ↦ (f w : EReal))) c' dc' t +
        ((H (c' t) t - ∫ τ in (0 : ℝ)..t, partialT H (c' τ).1 (c' τ).2 τ : ℝ) : EReal) :=
  minimal_dissipation_principle hPair hH hU
    (isTemperedLikelihood_rateIndependent hPair hf_conv hf_lsc hf_nn hf_hom)
    hdc hdc_cont hsol hdc' hdc'_cont hc0 ht0 htT hcU hc'U

/-- **Autonomous minimal dissipation principle (Theorem 3.4 (b), `main.tex:610`)** for a
rate-independent dissipative solution. -/
theorem minimal_dissipation_autonomous_rateIndependent
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_hom : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z)
    {z₀ : Q × P} {T : ℝ} {c dc η c' dc' : ℝ → Q × P} {t : ℝ}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hdc_cont : ContinuousOn dc (Set.Icc (0 : ℝ) t))
    (hsol : IsDissipativeSolution B H
      (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal))) z₀ T c η)
    (hdc' : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt c' (dc' τ) τ)
    (hdc'_cont : ContinuousOn dc' (Set.Icc (0 : ℝ) t))
    (hc0 : c' 0 = c 0) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hcU : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c τ, τ) ∈ U) (hc'U : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c' τ, τ) ∈ U)
    (haut : ∀ τ ∈ Set.Icc (0 : ℝ) t, partialT H (c τ).1 (c τ).2 τ = 0)
    (haut' : ∀ τ ∈ Set.Icc (0 : ℝ) t, partialT H (c' τ).1 (c' τ).2 τ = 0) :
    dissipationFunctional hPair.nondegenerate H
        (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
          (fun w ↦ (f w : EReal))) c dc t + (H (c t) t : EReal) ≤
      dissipationFunctional hPair.nondegenerate H
        (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
          (fun w ↦ (f w : EReal))) c' dc' t + (H (c' t) t : EReal) :=
  minimal_dissipation_autonomous hPair hH hU
    (isTemperedLikelihood_rateIndependent hPair hf_conv hf_lsc hf_nn hf_hom)
    hdc hdc_cont hsol hdc' hdc'_cont hc0 ht0 htT hcU hc'U haut haut'

end RateIndependentTVS

end Papers.arxiv_2304_14158

end
