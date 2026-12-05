module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Ulander, "Boundary-preserving Lamperti-splitting schemes for some stochastic differential
equations", arXiv:2308.04075 (v2), https://arxiv.org/abs/2308.04075. Original paper copyright
(c) 2023 Johan Ulander, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.Diffusion.AdditiveNoise
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2308_04075.Lamperti

import PaperLib.Probability.FunctionalLimit.Donsker

/-!
# Exact Strong Solution, Lamperti Equivalence, Itô Expansion, and Boundary Unattainability

This module formalizes Sections 2.1–2.2 of Johan Ulander, *Boundary-preserving Lamperti-splitting
schemes for some stochastic differential equations* (`arXiv:2308.04075v2`), establishing global
strong existence, pathwise uniqueness, Lamperti Itô equivalence, the $C^2$ Itô increment formula
for the shifted drift $H(Y)$, boundary unattainability, and a concrete realization on standard
Wiener space:

1. **Transformed additive-noise SDE solution (`transformedProcess`)**: canonical pathwise solution
   $Y_t = \Phi(x_0) + \int_0^t \tilde{H}(Y_s)\,\mathrm{d}s + (B_t - B_0)$ of the Lamperti-reduced
   SDE, its sample-path continuity, interval and `Ioc 0 t ∂nnvolume` integral representations,
   strong adaptedness, strong predictability, and `IsItoProcess` realization.
2. **Exact strong SDE solution and pathwise uniqueness (`exactSolution`, `IsStrongSDESolution`)**:
   pullback $X_t = \Phi^{-1}(Y_t) \in (l, r)$, verification of the strong Itô SDE
   $\mathrm{d}X_t = f(X_t)\,\mathrm{d}t + g(X_t)\,\mathrm{d}B_t$ with $X_0 = x_0 \in (l, r)$,
   indistinguishability uniqueness $\Phi(X) \equiv^{\mathrm{a.s.}} Y$ and
   $X \equiv^{\mathrm{a.s.}} \Phi^{-1}(Y)$ on raw filtrations, and independence of `exactSolution`
   from the interior Lamperti anchor $w_0 \in (l, r)$.
3. **Itô increment formula for $H(Y_s) - H(Y_u)$**: both the raw-filtration general
   `IsStrongSDESolution` formulation (requiring only almost-sure continuity of $B$) and the direct
   `transformedProcess` formulation for everywhere-continuous Brownian drivers.
4. **Boundary unattainability and Wiener-space witness (`boundaryHittingTime`,
   `exists_wienerSpace_strongSDESolution`)**: boundary hitting time $\tau$ on $(0, T]$, almost-sure
   and probability-one unattainability $\tau = \infty$, equivalence between $\tau = \infty$ and
   finite-horizon boundedness of $\Phi(X)$, and a concrete realization of the SIS epidemic SDE on
   standard Wiener space $(\mathbb{N} \to C([0, 1], \mathbb{R}), \mathrm{stdWienerInfinitePi})$.

## Main declarations

* `Papers.arxiv_2308_04075.transformedProcess`,
  `ae_solvesPathwiseAdditiveSDE_transformedProcess`, `transformedProcess_integral_Ioc_brownian_ae`,
  `stronglyAdapted_transformedProcess`, `isStronglyPredictable_transformedProcess`,
  `isItoProcess_transformedProcess`.
* `Papers.arxiv_2308_04075.exactSolution`, `exactSolution_mem_Ioo`,
  `exactSolution_zero`, `lampertiTransform_exactSolution`,
  `Papers.arxiv_2308_04075.IsStrongSDESolution`, `isStrongSDESolution_exactSolution`,
  `IsStrongSDESolution.lampertiTransform_indist_transformedProcess`,
  `IsStrongSDESolution.indist_exactSolution`, `IsStrongSDESolution.unique_indist`,
  `exactSolution_anchor_indist`.
* `Papers.arxiv_2308_04075.IsStrongSDESolution.isItoProcess_lampertiTransform`,
  `IsStrongSDESolution.brownianIntegrable_deriv_lampertiH`,
  `IsStrongSDESolution.ito_lampertiH_sub_ae`,
  `IsStrongSDESolution.brownianIntegrable_deriv_lampertiH_transformedProcess`,
  `IsStrongSDESolution.ito_lampertiH_transformedProcess_sub_ae`,
  `brownianIntegrable_deriv_lampertiH_transformedProcess`, `ito_lampertiH_sub_ae`.
* `Papers.arxiv_2308_04075.boundaryHittingTime`,
  `boundaryHittingTime_eq_top_iff`, `boundaryHittingTime_eq_top_iff_mem_Ioo`,
  `IsStrongSDESolution.ae_boundaryHittingTime_eq_top`,
  `ae_boundaryHittingTime_exactSolution_eq_top`, `prob_boundaryHittingTime_eq_top`,
  `boundaryHittingTime_eq_top_iff_bounded_lampertiTransform`, `ae_bdd_transformedProcess_on_Icc`,
  `exists_wienerSpace_strongSDESolution`.

## Source correspondence

Sections 2.1–2.2 and Section 3.2 / 4.2 Itô increment steps of `arXiv:2308.04075`
`Boundary-preserving_Lamperti-Splitting_for_some_Stochastic_Differential_Equations.tex`:
* `\label{eq:SDE-Lamp}`, `\label{eq:SDE-LampMain}`: `transformedProcess`,
  `ae_solvesPathwiseAdditiveSDE_transformedProcess`, `transformedProcess_integral_Ioc_ae`,
  `transformedProcess_integral_Ioc_brownian_ae`, `transformedProcess_intervalIntegral_ae`,
  `isItoProcess_transformedProcess`.
* `\label{eq:SDEmain}` (lines 206–220): `exactSolution`, `IsStrongSDESolution`,
  `isStrongSDESolution_exactSolution`,
  `IsStrongSDESolution.lampertiTransform_indist_transformedProcess`,
  `IsStrongSDESolution.indist_exactSolution`, `IsStrongSDESolution.unique_indist`,
  `exactSolution_anchor_indist`.
* `\label{eq:Hito1}`, `\label{eq:Hito}`: `IsStrongSDESolution.isItoProcess_lampertiTransform`,
  `IsStrongSDESolution.brownianIntegrable_deriv_lampertiH`,
  `IsStrongSDESolution.ito_lampertiH_sub_ae`,
  `IsStrongSDESolution.brownianIntegrable_deriv_lampertiH_transformedProcess`,
  `IsStrongSDESolution.ito_lampertiH_transformedProcess_sub_ae`,
  `brownianIntegrable_deriv_lampertiH_transformedProcess`, `ito_lampertiH_sub_ae`.
* `\label{sec:BB}` (lines 221–231): `boundaryHittingTime`, `boundaryHittingTime_eq_top_iff`,
  `boundaryHittingTime_eq_top_iff_mem_Ioo`, `IsStrongSDESolution.ae_boundaryHittingTime_eq_top`,
  `ae_boundaryHittingTime_exactSolution_eq_top`, `prob_boundaryHittingTime_eq_top`,
  `boundaryHittingTime_eq_top_iff_bounded_lampertiTransform`, `ae_bdd_transformedProcess_on_Icc`,
  `exists_wienerSpace_strongSDESolution`.

## Formalization Notes

In the Itô expansion displays preceding `\label{eq:Hito1}` (Section 3.2) and `\label{eq:Hito}`
(Section 4.2), the drift integrand of $H(Y_s) - H(Y_{t_k})$ is written as $H(Y_r) H'(Y_r)$ rather
than $(H(Y_r) + \mu) H'(Y_r) = \tilde{H}(Y_r) H'(Y_r)$ (and `\label{eq:Hito1}`/`\label{eq:Hito}`
flip the subtraction order on the left-hand side and print $\int_{t_{k+1}}^{t_{k+1}}$ on the
second integral). Because $|\tilde{H}(y)| \le L_H \le L_H + |\mu|$, the subsequent upper bounds in
the paper remain valid unchanged; here we formalize the exact Itô identity with $\tilde{H}(Y_r)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_04075

/-! ### Private analytical and measure-theoretic helpers -/

section PrivateHelpers

private lemma lampertiH_zero_eq_lampertiTildeH (l r : ℝ) (f g : ℝ → ℝ) (w₀ : ℝ) :
    lampertiH l r f g w₀ 0 = lampertiTildeH l r f g w₀ := by
  ext y; simp

private lemma lipschitzWith_lampertiTildeH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    LipschitzWith (Real.toNNReal (lampertiHConst l r f g w₀)) (lampertiTildeH l r f g w₀) := by
  rw [← lampertiH_zero_eq_lampertiTildeH]
  exact lipschitzWith_lampertiH hfg hw₀ 0

private lemma map_coe_nnvolume_restrict_Ioc (u v : ℝ≥0) :
    (nnvolume.restrict (Ioc u v)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (u : ℝ) (v : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (u : ℝ) (v : ℝ) = Ioc u v := by
    ext s; simp
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict_of_subset]
  intro x hx
  exact le_trans u.coe_nonneg hx.1.le

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (F : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, F s ∂nnvolume = ∫ x in (0 : ℝ)..(t : ℝ), F x.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 t)) (g := fun x : ℝ ↦ F x.toNNReal)
  rw [map_coe_nnvolume_restrict_Ioc, NNReal.coe_zero] at hmap
  rw [intervalIntegral.integral_of_le t.coe_nonneg, hmap]
  exact integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

private lemma lampertiTransform_eq_zero_of_notMem_Ioo {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {x : ℝ} (hx : x ∉ Ioo l r) :
    lampertiTransform g w₀ x = 0 := by
  rw [lampertiTransform_apply]
  rcases le_or_gt x l with hxl | hxl
  · have hxw : x ≤ w₀ := hxl.trans hw₀.1.le
    rw [intervalIntegral.integral_symm x w₀, intervalIntegral.integral_of_le hxw, neg_eq_zero]
    by_contra hne
    have hi : IntegrableOn (fun u ↦ (g u)⁻¹) (Ioc x w₀) volume := by
      by_contra hni; exact hne (integral_undef hni)
    have hil : IntegrableOn (fun u ↦ (g u)⁻¹) (Ioc l w₀) volume :=
      hi.mono_set (Ioc_subset_Ioc_left hxl)
    let C : ℝ := ∫ u in Ioc l w₀, ‖(g u)⁻¹‖
    have hlow : ∀ y ∈ Ioo l w₀, -C ≤ lampertiTransform g w₀ y := fun y hy ↦ by
      have hle : |∫ u in Ioc y w₀, (g u)⁻¹| ≤ C := by
        calc |∫ u in Ioc y w₀, (g u)⁻¹|
            ≤ ∫ u in Ioc y w₀, ‖(g u)⁻¹‖ := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun u : ℝ ↦ (g u)⁻¹
          _ ≤ C := setIntegral_mono_set hil.norm (.of_forall fun _ ↦ norm_nonneg _)
              (.of_forall (Ioc_subset_Ioc_left hy.1.le))
      rw [lampertiTransform_apply, intervalIntegral.integral_symm y w₀,
        intervalIntegral.integral_of_le hy.2.le]
      have hle' : ∫ u in Ioc y w₀, (g u)⁻¹ ≤ C := (le_abs_self _).trans hle
      linarith
    have hmem : Ioo l w₀ ∈ 𝓝[>] l :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hw₀.1))
    obtain ⟨y, _, hy2⟩ :=
      (((hg.tendsto_atBot hw₀).eventually_le_atBot (-C - 1)).and hmem).exists
    linarith [hlow y hy2]
  · have hrx : r ≤ x := le_of_not_gt fun hxr ↦ hx ⟨hxl, hxr⟩
    have hwx : w₀ ≤ x := hw₀.2.le.trans hrx
    rw [intervalIntegral.integral_of_le hwx]
    by_contra hne
    have hi : IntegrableOn (fun u ↦ (g u)⁻¹) (Ioc w₀ x) volume := by
      by_contra hni; exact hne (integral_undef hni)
    have hir : IntegrableOn (fun u ↦ (g u)⁻¹) (Ioc w₀ r) volume :=
      hi.mono_set (Ioc_subset_Ioc_right hrx)
    let C : ℝ := ∫ u in Ioc w₀ r, ‖(g u)⁻¹‖
    have hupp : ∀ y ∈ Ioo w₀ r, lampertiTransform g w₀ y ≤ C := fun y hy ↦ by
      have hle : |∫ u in Ioc w₀ y, (g u)⁻¹| ≤ C := by
        calc |∫ u in Ioc w₀ y, (g u)⁻¹|
            ≤ ∫ u in Ioc w₀ y, ‖(g u)⁻¹‖ := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun u : ℝ ↦ (g u)⁻¹
          _ ≤ C := setIntegral_mono_set hir.norm (.of_forall fun _ ↦ norm_nonneg _)
              (.of_forall (Ioc_subset_Ioc_right hy.2.le))
      rw [lampertiTransform_apply, intervalIntegral.integral_of_le hy.1.le]
      exact (le_abs_self _).trans hle
    have hmem : Ioo w₀ r ∈ 𝓝[<] r :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hw₀.2)) self_mem_nhdsWithin
    obtain ⟨y, _, hy2⟩ :=
      (((hg.tendsto_atTop hw₀).eventually_ge_atTop (C + 1)).and hmem).exists
    linarith [hupp y hy2]

private lemma measurable_lampertiTransform_of_isLampertiDiffusion {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    Measurable (lampertiTransform g w₀) := by
  classical
  have hind : lampertiTransform g w₀ = (Ioo l r).indicator (lampertiTransform g w₀) := by
    ext x
    by_cases hx : x ∈ Ioo l r
    · exact (indicator_of_mem hx _).symm
    · rw [indicator_of_notMem hx, lampertiTransform_eq_zero_of_notMem_Ioo hg hw₀ hx]
  rw [hind]
  intro S hS
  have hsub_cont : Continuous ((Ioo l r).domRestrict (lampertiTransform g w₀)) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_lampertiTransform hg hw₀)
  have hemb : MeasurableEmbedding (Subtype.val : Ioo l r → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  have hA : MeasurableSet {x ∈ Ioo l r | lampertiTransform g w₀ x ∈ S} := by
    have himg : Subtype.val '' ((Ioo l r).domRestrict (lampertiTransform g w₀) ⁻¹' S) =
        {x ∈ Ioo l r | lampertiTransform g w₀ x ∈ S} := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hyS, rfl⟩; exact ⟨hy, hyS⟩
      · rintro ⟨hx, hxS⟩; exact ⟨⟨x, hx⟩, hxS, rfl⟩
    rw [← himg]
    exact hemb.measurableSet_image.mpr (hsub_cont.measurable hS)
  have hpre : (Ioo l r).indicator (lampertiTransform g w₀) ⁻¹' S =
      {x ∈ Ioo l r | lampertiTransform g w₀ x ∈ S} ∪
        if (0 : ℝ) ∈ S then (Ioo l r)ᶜ else ∅ := by
    ext x
    simp only [mem_preimage, mem_union, mem_ofPred_eq]
    by_cases hx : x ∈ Ioo l r <;> by_cases h0 : (0 : ℝ) ∈ S
    · rw [indicator_of_mem hx, ite_eq_left h0, mem_compl_iff]; tauto
    · rw [indicator_of_mem hx, ite_eq_right h0, mem_empty_iff_false]; tauto
    · rw [indicator_of_notMem hx, ite_eq_left h0, mem_compl_iff]; tauto
    · rw [indicator_of_notMem hx, ite_eq_right h0, mem_empty_iff_false]; tauto
  rw [hpre]
  refine hA.union ?_
  split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

private lemma deriv_deriv_lampertiInvOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (y : ℝ) :
    deriv (deriv (lampertiInvOn l r g w₀)) y =
      deriv g (lampertiInvOn l r g w₀ y) * g (lampertiInvOn l r g w₀ y) := by
  rw [show deriv (lampertiInvOn l r g w₀) = fun z ↦ g (lampertiInvOn l r g w₀ z) from
    funext (deriv_lampertiInvOn hg hw₀)]
  have hx : lampertiInvOn l r g w₀ y ∈ Ioo l r := lampertiInvOn_mem_Ioo hg hw₀ y
  have hdiff_g : DifferentiableAt ℝ g (lampertiInvOn l r g w₀ y) :=
    ((hg.contDiffOn.mono Ioo_subset_Icc_self).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  exact (hdiff_g.hasDerivAt.comp y (hasDerivAt_lampertiInvOn hg hw₀ y)).deriv

private lemma deriv_deriv_lampertiTransform_on {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {x : ℝ} (hx : x ∈ Ioo l r) :
    deriv (deriv (lampertiTransform g w₀)) x = -deriv g x / (g x) ^ 2 := by
  have hev : deriv (lampertiTransform g w₀) =ᶠ[𝓝 x] fun u ↦ (g u)⁻¹ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun u hu ↦
      deriv_lampertiTransform_on hg hw₀ hu
  have hdiff_g : DifferentiableAt ℝ g x :=
    ((hg.contDiffOn.mono Ioo_subset_Icc_self).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  exact hev.deriv_eq.trans (hdiff_g.hasDerivAt.inv (hg.ne_zero_of_mem_Ioo hx)).deriv

end PrivateHelpers

/-! ### 1. Transformed additive-noise SDE solution -/

section TransformedProcess

/-- Canonical pathwise solution $Y_t(\omega)$ of the Lamperti-transformed additive-noise SDE
$\mathrm{d}Y_t = \tilde{H}(Y_t)\,\mathrm{d}t + \mathrm{d}B_t$ starting at $Y_0 = \Phi(x_0)$,
defined via `ProbabilityTheory.pathwiseAdditiveSDESolution`. -/
def transformedProcess {Ω : Type*} (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  pathwiseAdditiveSDESolution (lampertiTildeH l r f g w₀) (lampertiTransform g w₀ x₀)
    (fun s ↦ B s ω) t

/-- Definitional function equality for `transformedProcess`. -/
lemma transformedProcess_def {Ω : Type*} (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) :
    transformedProcess l r f g w₀ x₀ B = fun t ω ↦
      pathwiseAdditiveSDESolution (lampertiTildeH l r f g w₀) (lampertiTransform g w₀ x₀)
        (fun s ↦ B s ω) t := rfl

/-- Pointwise evaluation of `transformedProcess`. -/
@[simp, grind =]
lemma transformedProcess_apply {Ω : Type*} (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    transformedProcess l r f g w₀ x₀ B t ω =
      pathwiseAdditiveSDESolution (lampertiTildeH l r f g w₀) (lampertiTransform g w₀ x₀)
        (fun s ↦ B s ω) t := rfl

/-- Initial value `transformedProcess l r f g w₀ x₀ B 0 = fun _ ↦ lampertiTransform g w₀ x₀`. -/
@[simp]
lemma transformedProcess_zero {Ω : Type*} (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) :
    transformedProcess l r f g w₀ x₀ B 0 = fun _ ↦ lampertiTransform g w₀ x₀ := by
  ext ω; simp

/-- Along any continuous trajectory $t \mapsto B_t(\omega)$, `transformedProcess` solves the
pathwise additive-noise integral equation with drift $\tilde{H}$ and initial state $\Phi(x_0)$. -/
theorem solvesPathwiseAdditiveSDE_transformedProcess_of_continuous {Ω : Type*}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : Continuous (fun t ↦ B t ω)) :
    SolvesPathwiseAdditiveSDE (lampertiTildeH l r f g w₀) (lampertiTransform g w₀ x₀)
      (fun s ↦ B s ω) (fun t ↦ transformedProcess l r f g w₀ x₀ B t ω) :=
  (lipschitzWith_lampertiTildeH hfg hw₀).solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
    (lampertiTransform g w₀ x₀) hω

/-- Deterministic sample-path continuity of `transformedProcess` whenever $t \mapsto B_t(\omega)$
is continuous. -/
theorem continuous_transformedProcess_of_continuous {Ω : Type*}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : Continuous (fun t ↦ B t ω)) :
    Continuous (fun t ↦ transformedProcess l r f g w₀ x₀ B t ω) :=
  (solvesPathwiseAdditiveSDE_transformedProcess_of_continuous hfg hw₀ x₀ hω).continuous

/-- Almost-sure pathwise additive-noise SDE solution property of `transformedProcess` when the
driver $B$ has $P$-almost surely continuous sample paths. -/
theorem ae_solvesPathwiseAdditiveSDE_transformedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) :
    ∀ᵐ ω ∂P, SolvesPathwiseAdditiveSDE (lampertiTildeH l r f g w₀) (lampertiTransform g w₀ x₀)
      (fun s ↦ B s ω) (fun t ↦ transformedProcess l r f g w₀ x₀ B t ω) :=
  hc.mono fun _ hω ↦ solvesPathwiseAdditiveSDE_transformedProcess_of_continuous hfg hw₀ x₀ hω

/-- Almost-sure sample-path continuity of `transformedProcess` when $B$ has $P$-almost surely
continuous sample paths. -/
theorem ae_continuous_transformedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ transformedProcess l r f g w₀ x₀ B t ω) :=
  hc.mono fun _ hω ↦ continuous_transformedProcess_of_continuous hfg hw₀ x₀ hω

/-- Simultaneous almost-sure interval-integral representation of `transformedProcess` on
`0..(t : ℝ)` under almost-sure path continuity of $B$. -/
theorem transformedProcess_intervalIntegral_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      transformedProcess l r f g w₀ x₀ B t ω =
        lampertiTransform g w₀ x₀ +
          (∫ s in (0 : ℝ)..(t : ℝ),
            lampertiTildeH l r f g w₀ (transformedProcess l r f g w₀ x₀ B s.toNNReal ω)) +
          (B t ω - B 0 ω) :=
  (ae_solvesPathwiseAdditiveSDE_transformedProcess hfg hw₀ x₀ hc).mono fun _ hY t ↦ hY.eq_at t

/-- Simultaneous almost-sure `Ioc 0 t ∂nnvolume` integral representation of `transformedProcess`
with increment `B t ω - B 0 ω`. -/
theorem transformedProcess_integral_Ioc_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      transformedProcess l r f g w₀ x₀ B t ω =
        lampertiTransform g w₀ x₀ +
          (∫ s in Ioc 0 t,
            lampertiTildeH l r f g w₀ (transformedProcess l r f g w₀ x₀ B s ω) ∂nnvolume) +
          (B t ω - B 0 ω) := by
  refine (transformedProcess_intervalIntegral_ae hfg hw₀ x₀ hc).mono fun ω hω t ↦ ?_
  rw [integral_Ioc_nnvolume_eq_intervalIntegral]
  exact hω t

/-- Simultaneous almost-sure `Ioc 0 t ∂nnvolume` integral representation of `transformedProcess`
driven by a filtered Brownian motion $B$ (for which $B_0 = 0$ almost surely). -/
theorem transformedProcess_integral_Ioc_brownian_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ)
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      transformedProcess l r f g w₀ x₀ B t ω =
        lampertiTransform g w₀ x₀ +
          (∫ s in Ioc 0 t,
            lampertiTildeH l r f g w₀ (transformedProcess l r f g w₀ x₀ B s ω) ∂nnvolume) +
          B t ω := by
  filter_upwards [transformedProcess_integral_Ioc_ae hfg hw₀ x₀ hc, hB.eval_zero_ae_eq_zero]
    with ω hY hB0 t
  simpa [hB0] using hY t

/-- Strong $(\mathcal{F}_t)$-adaptedness of `transformedProcess` when $B$ is a filtered
pre-Brownian motion with everywhere continuous sample paths. -/
theorem stronglyAdapted_transformedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) :
    StronglyAdapted ℱ (transformedProcess l r f g w₀ x₀ B) :=
  (lipschitzWith_lampertiTildeH hfg hw₀).stronglyAdapted_pathwiseAdditiveSDESolution
    (lampertiTransform g w₀ x₀) hB.adapted.stronglyAdapted hBc

/-- Strong $(\mathcal{F}_t)$-predictability of `transformedProcess` when $B$ is a filtered
pre-Brownian motion with everywhere continuous sample paths. -/
theorem isStronglyPredictable_transformedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) :
    IsStronglyPredictable ℱ (transformedProcess l r f g w₀ x₀ B) :=
  (stronglyAdapted_transformedProcess hfg hw₀ x₀ hB hBc).isStronglyPredictable_of_continuous
    fun ω ↦ continuous_transformedProcess_of_continuous hfg hw₀ x₀ (hBc ω)

/-- `transformedProcess` is a one-dimensional continuous Brownian Itô process with drift
$\tilde{H}(Y_t)$ and unit diffusion `1`. -/
theorem isItoProcess_transformedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) :
    IsItoProcess ℱ B P (transformedProcess l r f g w₀ x₀ B)
      (fun t ω ↦ lampertiTildeH l r f g w₀ (transformedProcess l r f g w₀ x₀ B t ω))
      (fun _ _ ↦ 1) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hYp := isStronglyPredictable_transformedProcess hfg hw₀ x₀ hB hBc
  have hH_cont : Continuous (lampertiTildeH l r f g w₀) :=
    (lipschitzWith_lampertiTildeH hfg hw₀).continuous
  refine ⟨hB, .of_forall hBc, hYp,
    .of_forall fun ω ↦ continuous_transformedProcess_of_continuous hfg hw₀ x₀ (hBc ω),
    hH_cont.comp_stronglyMeasurable hYp,
    .of_forall fun ω T ↦ ((hH_cont.comp
      (continuous_transformedProcess_of_continuous hfg hw₀ x₀
        (hBc ω))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [transformedProcess_integral_Ioc_brownian_ae hfg hw₀ x₀ hB (.of_forall hBc),
    hB.localItoIntegral_one_indist (.of_forall hBc)] with ω hY h1 t
  have h1t : hB.localItoIntegral 1 t ω = B t ω := h1 t
  have h0 : transformedProcess l r f g w₀ x₀ B 0 ω = lampertiTransform g w₀ x₀ := by simp
  rw [h0]
  exact (hY t).trans (by rw [← h1t]; rfl)

end TransformedProcess

/-! ### 2. Exact strong solution and pathwise uniqueness -/

section ExactStrongSolution

/-- Canonical strong solution $X_t(\omega) = \Phi^{-1}(Y_t(\omega))$ of the scalar Itô SDE
$\mathrm{d}X_t = f(X_t)\,\mathrm{d}t + g(X_t)\,\mathrm{d}B_t$ on $(l, r)$, obtained by applying
`lampertiInvOn` to `transformedProcess`. -/
def exactSolution {Ω : Type*} (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  lampertiInvOn l r g w₀ (transformedProcess l r f g w₀ x₀ B t ω)

/-- Definitional function equality for `exactSolution`. -/
lemma exactSolution_def {Ω : Type*} (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    exactSolution l r f g w₀ x₀ B = fun t ω ↦
      lampertiInvOn l r g w₀ (transformedProcess l r f g w₀ x₀ B t ω) := rfl

/-- Pointwise evaluation of `exactSolution`. -/
@[simp, grind =]
lemma exactSolution_apply {Ω : Type*} (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    exactSolution l r f g w₀ x₀ B t ω =
      lampertiInvOn l r g w₀ (transformedProcess l r f g w₀ x₀ B t ω) := rfl

/-- Range confinement `exactSolution l r f g w₀ x₀ B t ω ∈ Ioo l r` for all $t$ and $\omega$. -/
theorem exactSolution_mem_Ioo {Ω : Type*} {l r : ℝ} (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    exactSolution l r f g w₀ x₀ B t ω ∈ Ioo l r := by
  rw [exactSolution_apply]
  exact lampertiInvOn_mem_Ioo hg hw₀ _

/-- Initial condition `exactSolution l r f g w₀ x₀ B 0 ω = x₀` when $x_0 \in (l, r)$. -/
theorem exactSolution_zero {Ω : Type*} {l r : ℝ} (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (hx₀ : x₀ ∈ Ioo l r)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    exactSolution l r f g w₀ x₀ B 0 ω = x₀ := by
  rw [exactSolution_apply, transformedProcess_apply, pathwiseAdditiveSDESolution_apply_zero,
    lampertiInvOn_lampertiTransform hg hw₀ hx₀]

/-- Applying `lampertiTransform` to `exactSolution` recovers `transformedProcess` everywhere. -/
theorem lampertiTransform_exactSolution {Ω : Type*} {l r : ℝ} (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lampertiTransform g w₀ (exactSolution l r f g w₀ x₀ B t ω) =
      transformedProcess l r f g w₀ x₀ B t ω := by
  rw [exactSolution_apply]
  exact lampertiTransform_lampertiInvOn hg hw₀ _

/-- **Strong solution of the scalar Itô SDE**: $X$ is a continuous
$(\mathcal{F}_t)$-predictable Brownian Itô process with drift $f(X_t)$ and diffusion $g(X_t)$,
starting at $X_0 = x_0$ almost surely and confined to the open state space $(l, r)$ almost
surely. -/
structure IsStrongSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (l r : ℝ) (f g : ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Continuous Brownian Itô-process equation $\mathrm{d}X_t = f(X_t)\,\mathrm{d}t +
  g(X_t)\,\mathrm{d}B_t$. -/
  isItoProcess : IsItoProcess ℱ B P X (fun t ω ↦ f (X t ω)) (fun t ω ↦ g (X t ω))
  /-- Almost-sure deterministic initial condition $X_0 = x_0$. -/
  init_ae : X 0 =ᵐ[P] fun _ ↦ x₀
  /-- Almost-sure global confinement of all sample paths to the open domain $(l, r)$. -/
  ae_mem_Ioo : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Set.Ioo l r

/-- Logical characterization of `IsStrongSDESolution`. -/
@[simp, grind =]
theorem isStrongSDESolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} :
    IsStrongSDESolution ℱ B P l r f g x₀ X ↔
      IsItoProcess ℱ B P X (fun t ω ↦ f (X t ω)) (fun t ω ↦ g (X t ω)) ∧
        (X 0 =ᵐ[P] fun _ ↦ x₀) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Set.Ioo l r) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- **Global strong existence**: under `IsLampertiCoeffs l r f g` with $w_0, x_0 \in (l, r)$ and an
everywhere-continuous filtered Brownian motion $B$, `exactSolution l r f g w₀ x₀ B` is a global
strong solution of $\mathrm{d}X_t = f(X_t)\,\mathrm{d}t + g(X_t)\,\mathrm{d}B_t$, $X_0 = x_0$. -/
theorem isStrongSDESolution_exactSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (hx₀ : x₀ ∈ Ioo l r)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) :
    IsStrongSDESolution ℱ B P l r f g x₀ (exactSolution l r f g w₀ x₀ B) := by
  have hY := isItoProcess_transformedProcess hfg hw₀ x₀ hB hBc
  have hΨ_c2 : ContDiff ℝ 2 (lampertiInvOn l r g w₀) :=
    (contDiff_lampertiInvOn_four hfg.diffusion hw₀).of_le (by norm_num)
  have hcomp := hY.comp_contDiff hΨ_c2
  have hμ_eq : (fun t ω ↦
        deriv (lampertiInvOn l r g w₀) (transformedProcess l r f g w₀ x₀ B t ω) *
          lampertiTildeH l r f g w₀ (transformedProcess l r f g w₀ x₀ B t ω) +
        (1 / 2) * deriv (deriv (lampertiInvOn l r g w₀))
          (transformedProcess l r f g w₀ x₀ B t ω) * (1 : ℝ) ^ 2) =
      fun t ω ↦ f (exactSolution l r f g w₀ x₀ B t ω) := by
    ext t ω
    set y := transformedProcess l r f g w₀ x₀ B t ω
    have hx : lampertiInvOn l r g w₀ y ∈ Ioo l r := lampertiInvOn_mem_Ioo hfg.diffusion hw₀ y
    have hne : g (lampertiInvOn l r g w₀ y) ≠ 0 := hfg.diffusion.ne_zero_of_mem_Ioo hx
    rw [deriv_lampertiInvOn hfg.diffusion hw₀ y, deriv_deriv_lampertiInvOn hfg.diffusion hw₀ y,
      lampertiTildeH_apply, exactSolution_apply]
    field_simp [hne]
    ring
  have hσ_eq : (fun t ω ↦
        deriv (lampertiInvOn l r g w₀) (transformedProcess l r f g w₀ x₀ B t ω) * (1 : ℝ)) =
      fun t ω ↦ g (exactSolution l r f g w₀ x₀ B t ω) := by
    ext t ω
    rw [deriv_lampertiInvOn hfg.diffusion hw₀, mul_one, exactSolution_apply]
  rw [hμ_eq, hσ_eq] at hcomp
  exact ⟨hcomp, .of_forall fun ω ↦ exactSolution_zero f hfg.diffusion hw₀ hx₀ B ω,
    .of_forall fun ω t ↦ exactSolution_mem_Ioo f hfg.diffusion hw₀ x₀ B t ω⟩

/-- **Lamperti Itô equivalence**: for any strong solution $X$ of
`\label{eq:SDEmain}` on a raw filtration $\mathcal{F}$ (requiring only almost-sure continuity of
$B$), the transformed process $t \mapsto \Phi(X_t)$ is a continuous Brownian Itô process with drift
$\tilde{H}(\Phi(X_t))$ and unit diffusion `1`. -/
theorem IsStrongSDESolution.isItoProcess_lampertiTransform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    IsItoProcess ℱ B P (fun t ω ↦ lampertiTransform g w₀ (X t ω))
      (fun t ω ↦ lampertiTildeH l r f g w₀ (lampertiTransform g w₀ (X t ω)))
      (fun _ _ ↦ 1) := by
  have hB := hX.isItoProcess.isFilteredPreBrownian
  have hcB := hX.isItoProcess.ae_continuous_W
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hΦ_c2 : ContDiffOn ℝ 2 (lampertiTransform g w₀) (Ioo l r) :=
    (contDiffOn_lampertiTransform hfg.diffusion hw₀).of_le (by norm_num)
  have hΦ_meas : Measurable (lampertiTransform g w₀) :=
    measurable_lampertiTransform_of_isLampertiDiffusion hfg.diffusion hw₀
  have hcomp := hX.isItoProcess.comp_contDiffOn isOpen_Ioo hΦ_c2 hΦ_meas hX.ae_mem_Ioo
  have hH_cont : Continuous (lampertiTildeH l r f g w₀) :=
    (lipschitzWith_lampertiTildeH hfg hw₀).continuous
  have hμ_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      deriv (lampertiTransform g w₀) (X s ω) * f (X s ω) +
          (1 / 2) * deriv (deriv (lampertiTransform g w₀)) (X s ω) * (g (X s ω)) ^ 2 =
        lampertiTildeH l r f g w₀ (lampertiTransform g w₀ (X s ω)) := by
    refine hX.ae_mem_Ioo.mono fun ω hω s ↦ ?_
    have hx := hω s
    have hne := hfg.diffusion.ne_zero_of_mem_Ioo hx
    rw [deriv_lampertiTransform_on hfg.diffusion hw₀ hx,
      deriv_deriv_lampertiTransform_on hfg.diffusion hw₀ hx,
      lampertiTildeH_lampertiTransform f hfg.diffusion hw₀ hx]
    field_simp [hne]
    ring
  have hσ_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      deriv (lampertiTransform g w₀) (X s ω) * g (X s ω) = 1 := by
    refine hX.ae_mem_Ioo.mono fun ω hω s ↦ ?_
    rw [deriv_lampertiTransform_on hfg.diffusion hw₀ (hω s),
      inv_mul_cancel₀ (hfg.diffusion.ne_zero_of_mem_Ioo (hω s))]
  have hloc_congr : hB.localItoIntegral
        (fun s ω ↦ deriv (lampertiTransform g w₀) (X s ω) * g (X s ω)) ≡ᵐ[P]
      hB.localItoIntegral (fun _ _ ↦ 1) :=
    hB.localItoIntegral_congr_indist hcB hcomp.locallyBrownianIntegrable_diff
      stronglyMeasurable_const fun T ↦ hσ_ae.mono fun ω hω ↦ .of_forall fun s ↦ hω s
  refine ⟨hB, hcB, hcomp.isStronglyPredictable_X, hcomp.ae_continuous_X,
    hH_cont.comp_stronglyMeasurable hcomp.isStronglyPredictable_X,
    hcomp.ae_continuous_X.mono fun ω hcY T ↦
      ((hH_cont.comp hcY).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hcomp.eq_indist, hμ_ae, hloc_congr] with ω heq hμω hloc t
  have hint_eq : ∫ s in Ioc 0 t,
        (deriv (lampertiTransform g w₀) (X s ω) * f (X s ω) +
          (1 / 2) * deriv (deriv (lampertiTransform g w₀)) (X s ω) * (g (X s ω)) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t, lampertiTildeH l r f g w₀ (lampertiTransform g w₀ (X s ω)) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hμω s
  rw [heq t, hint_eq, hloc t]

/-- **Pathwise uniqueness in transformed coordinates**: for any strong solution $X$ of
`\label{eq:SDEmain}`, $\Phi(X)$ is $P$-indistinguishable from `transformedProcess`. -/
theorem IsStrongSDESolution.lampertiTransform_indist_transformedProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    (fun t ω ↦ lampertiTransform g w₀ (X t ω)) ≡ᵐ[P] transformedProcess l r f g w₀ x₀ B := by
  have hY := hX.isItoProcess_lampertiTransform hfg hw₀
  have hB := hY.isFilteredPreBrownian
  have hcB := hY.ae_continuous_W
  filter_upwards [hcB, hY.ae_continuous_X, hY.eq_indist, hX.init_ae,
    hB.localItoIntegral_one_indist hcB, hB.eval_zero_ae_eq_zero]
    with ω hBω hYω heq hx0 h1 hB0
  have hsol : SolvesPathwiseAdditiveSDE (lampertiTildeH l r f g w₀)
      (lampertiTransform g w₀ x₀) (fun s ↦ B s ω)
      (fun t ↦ lampertiTransform g w₀ (X t ω)) := by
    refine ⟨hYω, fun t ↦ ?_⟩
    have ht := heq t
    have h1t : hB.localItoIntegral (fun _ _ ↦ 1) t ω = B t ω := h1 t
    rw [hx0, integral_Ioc_nnvolume_eq_intervalIntegral, h1t] at ht
    simpa [hB0] using ht
  have hlip := lipschitzWith_lampertiTildeH hfg hw₀
  have huniq := hlip.eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE hBω hsol
  intro t
  exact congrFun huniq t

/-- **Pathwise uniqueness against `exactSolution`**: any strong solution $X$ of
`\label{eq:SDEmain}` is $P$-indistinguishable from `exactSolution l r f g w₀ x₀ B`. -/
theorem IsStrongSDESolution.indist_exactSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    X ≡ᵐ[P] exactSolution l r f g w₀ x₀ B := by
  filter_upwards [hX.ae_mem_Ioo, hX.lampertiTransform_indist_transformedProcess hfg hw₀]
    with ω hmem hY t
  calc X t ω
      = lampertiInvOn l r g w₀ (lampertiTransform g w₀ (X t ω)) :=
        (lampertiInvOn_lampertiTransform hfg.diffusion hw₀ (hmem t)).symm
    _ = lampertiInvOn l r g w₀ (transformedProcess l r f g w₀ x₀ B t ω) := by rw [hY t]
    _ = exactSolution l r f g w₀ x₀ B t ω := rfl

/-- **Pathwise uniqueness for `\label{eq:SDEmain}`**: any two strong solutions $X_1, X_2$ driven by
the same filtered Brownian motion $(B, \mathcal{F}, P)$ with the same initial state $x_0$ are
$P$-indistinguishable. -/
theorem IsStrongSDESolution.unique_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X₁ X₂ : ℝ≥0 → Ω → ℝ}
    (hX₁ : IsStrongSDESolution ℱ B P l r f g x₀ X₁)
    (hX₂ : IsStrongSDESolution ℱ B P l r f g x₀ X₂)
    (hfg : IsLampertiCoeffs l r f g) :
    X₁ ≡ᵐ[P] X₂ := by
  have hw₀ : (l + r) / 2 ∈ Ioo l r :=
    ⟨by linarith [hfg.lt], by linarith [hfg.lt]⟩
  exact (hX₁.indist_exactSolution hfg hw₀).trans (hX₂.indist_exactSolution hfg hw₀).symm

/-- **Anchor independence of `exactSolution`**: for any two interior anchors $w_0, w_1 \in (l, r)$
and $x_0 \in (l, r)$, `exactSolution l r f g w₀ x₀ B` and `exactSolution l r f g w₁ x₀ B` are
$P$-indistinguishable whenever $B$ has $P$-almost surely continuous sample paths. -/
theorem exactSolution_anchor_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ w₁ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (hw₁ : w₁ ∈ Ioo l r) (hx₀ : x₀ ∈ Ioo l r)
    {B : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) :
    exactSolution l r f g w₀ x₀ B ≡ᵐ[P] exactSolution l r f g w₁ x₀ B := by
  let c : ℝ := lampertiTransform g w₀ w₁
  have hinv_shift : ∀ y : ℝ, lampertiInvOn l r g w₁ (y - c) = lampertiInvOn l r g w₀ y := by
    intro y
    have hx : lampertiInvOn l r g w₀ y ∈ Ioo l r := lampertiInvOn_mem_Ioo hfg.diffusion hw₀ y
    have htr : lampertiTransform g w₁ (lampertiInvOn l r g w₀ y) = y - c := by
      rw [lampertiTransform_anchor_shift hfg.diffusion.continuousOn
        (fun _ ↦ hfg.diffusion.pos_of_mem_Ioo) hw₀ hw₁ hx,
        lampertiTransform_lampertiInvOn hfg.diffusion hw₀ y]
    rw [← htr, lampertiInvOn_lampertiTransform hfg.diffusion hw₁ hx]
  have hH_shift : ∀ y : ℝ,
      lampertiTildeH l r f g w₁ (y - c) = lampertiTildeH l r f g w₀ y := fun y ↦ by
    simp only [lampertiTildeH_apply, hinv_shift y]
  refine hc.mono fun ω hBω t ↦ ?_
  have hY0 := solvesPathwiseAdditiveSDE_transformedProcess_of_continuous hfg hw₀ x₀ hBω
  have hY1_sol : SolvesPathwiseAdditiveSDE (lampertiTildeH l r f g w₁)
      (lampertiTransform g w₁ x₀) (fun s ↦ B s ω)
      (fun s ↦ transformedProcess l r f g w₀ x₀ B s ω - c) := by
    refine ⟨hY0.continuous.sub continuous_const, fun s ↦ ?_⟩
    have hs := hY0.eq_at s
    have hx0_shift : lampertiTransform g w₁ x₀ = lampertiTransform g w₀ x₀ - c :=
      lampertiTransform_anchor_shift hfg.diffusion.continuousOn
        (fun _ ↦ hfg.diffusion.pos_of_mem_Ioo) hw₀ hw₁ hx₀
    have hint : ∫ u in (0 : ℝ)..(s : ℝ),
          lampertiTildeH l r f g w₁ (transformedProcess l r f g w₀ x₀ B u.toNNReal ω - c) =
        ∫ u in (0 : ℝ)..(s : ℝ),
          lampertiTildeH l r f g w₀ (transformedProcess l r f g w₀ x₀ B u.toNNReal ω) :=
      intervalIntegral.integral_congr fun u _ ↦ hH_shift _
    rw [hx0_shift, hint]
    linarith
  have hlip₁ := lipschitzWith_lampertiTildeH hfg hw₁
  have hY_eq := congrFun
    (hlip₁.eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE hBω hY1_sol) t
  rw [exactSolution_apply, exactSolution_apply, transformedProcess_apply l r f g w₁, ← hY_eq,
    hinv_shift]

end ExactStrongSolution

/-! ### 3. Itô increment formula for $H(Y_s) - H(Y_u)$ -/

section ItoLampertiH

private lemma brownianIntegrable_deriv_lampertiH_of_isStronglyPredictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ : ℝ)
    {Y : ℝ≥0 → Ω → ℝ} (hYp : IsStronglyPredictable ℱ Y) :
    BrownianIntegrable ℱ P (fun s ω ↦ deriv (lampertiH l r f g w₀ μ) (Y s ω)) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ deriv (lampertiH l r f g w₀ μ) (Y s ω)) :=
    (lipschitzWith_deriv_lampertiH hfg hw₀ μ).continuous.comp_stronglyMeasurable hYp
  refine ⟨hpred, fun T ↦ (memLp_const (lampertiHConst l r f g w₀)).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (lampertiHConst_nonneg l r f g w₀)]
  exact abs_deriv_lampertiH_le hfg hw₀ μ (Y p.1 p.2)

private lemma ito_lampertiH_sub_ae_of_isItoProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ : ℝ) {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsItoProcess ℱ B P Y (fun t ω ↦ lampertiTildeH l r f g w₀ (Y t ω)) (fun _ _ ↦ 1)) :
    ∀ᵐ ω ∂P, ∀ u s : ℝ≥0, u ≤ s →
      lampertiH l r f g w₀ μ (Y s ω) - lampertiH l r f g w₀ μ (Y u ω) =
        (∫ τ in Ioc u s,
          (deriv (lampertiH l r f g w₀ μ) (Y τ ω) * lampertiTildeH l r f g w₀ (Y τ ω) +
            (1 / 2) * deriv (deriv (lampertiH l r f g w₀ μ)) (Y τ ω)) ∂nnvolume) +
        (hY.isFilteredPreBrownian.itoIntegral
            (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ) (Y τ ω')) s ω -
          hY.isFilteredPreBrownian.itoIntegral
            (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ) (Y τ ω')) u ω) := by
  have hB := hY.isFilteredPreBrownian
  have hcB := hY.ae_continuous_W
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let H := lampertiH l r f g w₀ μ
  have hH_c2 : ContDiff ℝ 2 H := contDiff_lampertiH hfg hw₀ μ
  have hbi : BrownianIntegrable ℱ P (fun τ ω ↦ deriv H (Y τ ω)) :=
    brownianIntegrable_deriv_lampertiH_of_isStronglyPredictable hfg hw₀ μ hY.isStronglyPredictable_X
  have hcomp := hY.comp_contDiff hH_c2
  have hH'_cont : Continuous (deriv H) := (lipschitzWith_deriv_lampertiH hfg hw₀ μ).continuous
  have hH''_cont : Continuous (deriv (deriv H)) := (hH_c2.deriv' (n := 1)).continuous_deriv_one
  have hHt_cont : Continuous (lampertiTildeH l r f g w₀) :=
    (lipschitzWith_lampertiTildeH hfg hw₀).continuous
  filter_upwards [hcomp.eq_indist, hB.localItoIntegral_eq_itoIntegral_indist hcB hbi,
    hY.ae_continuous_X] with ω heq hloc hcY u s hus
  have hD_cont : Continuous (fun τ : ℝ≥0 ↦
      deriv H (Y τ ω) * lampertiTildeH l r f g w₀ (Y τ ω) +
        (1 / 2) * deriv (deriv H) (Y τ ω)) :=
    ((hH'_cont.comp hcY).mul (hHt_cont.comp hcY)).add
      (continuous_const.mul (hH''_cont.comp hcY))
  have hD_int (T : ℝ≥0) : IntegrableOn (fun τ : ℝ≥0 ↦
      deriv H (Y τ ω) * lampertiTildeH l r f g w₀ (Y τ ω) +
        (1 / 2) * deriv (deriv H) (Y τ ω)) (Ioc 0 T) nnvolume :=
    (hD_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hs_eq := heq s
  have hu_eq := heq u
  simp only [one_pow, mul_one] at hs_eq hu_eq
  rw [hloc s] at hs_eq
  rw [hloc u] at hu_eq
  have hadj : ∫ τ in Ioc 0 s,
        (deriv H (Y τ ω) * lampertiTildeH l r f g w₀ (Y τ ω) +
          (1 / 2) * deriv (deriv H) (Y τ ω)) ∂nnvolume =
      (∫ τ in Ioc 0 u,
          (deriv H (Y τ ω) * lampertiTildeH l r f g w₀ (Y τ ω) +
            (1 / 2) * deriv (deriv H) (Y τ ω)) ∂nnvolume) +
        ∫ τ in Ioc u s,
          (deriv H (Y τ ω) * lampertiTildeH l r f g w₀ (Y τ ω) +
            (1 / 2) * deriv (deriv H) (Y τ ω)) ∂nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hus]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hD_int u) ((hD_int s).mono_set (Ioc_subset_Ioc_left zero_le))
  dsimp only [H] at hs_eq hu_eq hadj ⊢
  linarith

/-- **Raw-filtration Brownian integrability of $H'(\Phi(X))$**: for any strong solution $X$ of
`\label{eq:SDEmain}` (requiring only almost-sure path continuity of $B$), the process
$(t, \omega) \mapsto H'(\Phi(X_t(\omega)))$ belongs to `BrownianIntegrable ℱ P`. -/
theorem IsStrongSDESolution.brownianIntegrable_deriv_lampertiH
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ : ℝ) :
    BrownianIntegrable ℱ P
      (fun t ω ↦ deriv (lampertiH l r f g w₀ μ) (lampertiTransform g w₀ (X t ω))) := by
  have := (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  exact brownianIntegrable_deriv_lampertiH_of_isStronglyPredictable hfg hw₀ μ
    (hX.isItoProcess_lampertiTransform hfg hw₀).isStronglyPredictable_X

/-- **Simultaneous Itô increment formula for $H(\Phi(X))$ on raw filtrations**: for any strong
solution $X$ of `\label{eq:SDEmain}`, almost surely for all $0 \le u \le s$,
$$H(\Phi(X_s)) - H(\Phi(X_u))
  = \int_{(u, s]} \bigl(H'(\Phi(X_\tau))\,\tilde{H}(\Phi(X_\tau))
    + \tfrac{1}{2} H''(\Phi(X_\tau))\bigr)\,\mathrm{d}\tau
  + \int_u^s H'(\Phi(X_\tau))\,\mathrm{d}B_\tau.$$ -/
theorem IsStrongSDESolution.ito_lampertiH_sub_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ : ℝ) :
    ∀ᵐ ω ∂P, ∀ u s : ℝ≥0, u ≤ s →
      lampertiH l r f g w₀ μ (lampertiTransform g w₀ (X s ω)) -
          lampertiH l r f g w₀ μ (lampertiTransform g w₀ (X u ω)) =
        (∫ τ in Ioc u s,
          (deriv (lampertiH l r f g w₀ μ) (lampertiTransform g w₀ (X τ ω)) *
              lampertiTildeH l r f g w₀ (lampertiTransform g w₀ (X τ ω)) +
            (1 / 2) * deriv (deriv (lampertiH l r f g w₀ μ))
              (lampertiTransform g w₀ (X τ ω))) ∂nnvolume) +
        (hX.isItoProcess.isFilteredPreBrownian.itoIntegral
            (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ)
              (lampertiTransform g w₀ (X τ ω'))) s ω -
          hX.isItoProcess.isFilteredPreBrownian.itoIntegral
            (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ)
              (lampertiTransform g w₀ (X τ ω'))) u ω) :=
  ito_lampertiH_sub_ae_of_isItoProcess hfg hw₀ μ (hX.isItoProcess_lampertiTransform hfg hw₀)

/-- **Brownian integrability of $H'(Y)$ for `transformedProcess`** when $B$ is a filtered
pre-Brownian motion with everywhere continuous sample paths. -/
theorem brownianIntegrable_deriv_lampertiH_transformedProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) (μ : ℝ) :
    BrownianIntegrable ℱ P
      (fun t ω ↦ deriv (lampertiH l r f g w₀ μ) (transformedProcess l r f g w₀ x₀ B t ω)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact brownianIntegrable_deriv_lampertiH_of_isStronglyPredictable hfg hw₀ μ
    (isStronglyPredictable_transformedProcess hfg hw₀ x₀ hB hBc)

/-- **Simultaneous Itô increment formula for $H(Y_s) - H(Y_u)$** directly in terms of
`transformedProcess` for an everywhere-continuous
filtered Brownian motion $B$. -/
theorem ito_lampertiH_sub_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) (μ : ℝ) :
    ∀ᵐ ω ∂P, ∀ u s : ℝ≥0, u ≤ s →
      lampertiH l r f g w₀ μ (transformedProcess l r f g w₀ x₀ B s ω) -
          lampertiH l r f g w₀ μ (transformedProcess l r f g w₀ x₀ B u ω) =
        (∫ τ in Ioc u s,
          (deriv (lampertiH l r f g w₀ μ) (transformedProcess l r f g w₀ x₀ B τ ω) *
              lampertiTildeH l r f g w₀ (transformedProcess l r f g w₀ x₀ B τ ω) +
            (1 / 2) * deriv (deriv (lampertiH l r f g w₀ μ))
              (transformedProcess l r f g w₀ x₀ B τ ω)) ∂nnvolume) +
        (hB.itoIntegral
            (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ)
              (transformedProcess l r f g w₀ x₀ B τ ω')) s ω -
          hB.itoIntegral
            (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ)
              (transformedProcess l r f g w₀ x₀ B τ ω')) u ω) :=
  ito_lampertiH_sub_ae_of_isItoProcess hfg hw₀ μ
    (isItoProcess_transformedProcess hfg hw₀ x₀ hB hBc)

/-- `IsStrongSDESolution` projection of `brownianIntegrable_deriv_lampertiH_transformedProcess`. -/
theorem IsStrongSDESolution.brownianIntegrable_deriv_lampertiH_transformedProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) (μ : ℝ) :
    BrownianIntegrable ℱ P
      (fun t ω ↦ deriv (lampertiH l r f g w₀ μ) (transformedProcess l r f g w₀ x₀ B t ω)) :=
  Papers.arxiv_2308_04075.brownianIntegrable_deriv_lampertiH_transformedProcess hfg hw₀ x₀
    hX.isItoProcess.isFilteredPreBrownian hBc μ

/-- `IsStrongSDESolution` projection of `ito_lampertiH_sub_ae` written directly in terms of
`transformedProcess`. -/
theorem IsStrongSDESolution.ito_lampertiH_transformedProcess_sub_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) (μ : ℝ) :
    ∀ᵐ ω ∂P, ∀ u s : ℝ≥0, u ≤ s →
      lampertiH l r f g w₀ μ (transformedProcess l r f g w₀ x₀ B s ω) -
          lampertiH l r f g w₀ μ (transformedProcess l r f g w₀ x₀ B u ω) =
        (∫ τ in Ioc u s,
          (deriv (lampertiH l r f g w₀ μ) (transformedProcess l r f g w₀ x₀ B τ ω) *
              lampertiTildeH l r f g w₀ (transformedProcess l r f g w₀ x₀ B τ ω) +
            (1 / 2) * deriv (deriv (lampertiH l r f g w₀ μ))
              (transformedProcess l r f g w₀ x₀ B τ ω)) ∂nnvolume) +
        (hX.isItoProcess.isFilteredPreBrownian.itoIntegral
            (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ)
              (transformedProcess l r f g w₀ x₀ B τ ω')) s ω -
          hX.isItoProcess.isFilteredPreBrownian.itoIntegral
            (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ)
              (transformedProcess l r f g w₀ x₀ B τ ω')) u ω) :=
  Papers.arxiv_2308_04075.ito_lampertiH_sub_ae hfg hw₀ x₀
    hX.isItoProcess.isFilteredPreBrownian hBc μ

end ItoLampertiH

/-! ### 4. Boundary unattainability and Wiener-space realization -/

section BoundaryUnattainability

/-- First hitting time $\tau = \inf\{t \in (0, T] : X_t(\omega) \in \{l, r\}\}$ of the domain
boundary $\partial D = \{l, r\}$ on $(0, T]$, valued in `WithTop ℝ≥0` (so $\tau = \top$ when the
boundary is not hit on $(0, T]$). -/
def boundaryHittingTime {Ω : Type*} (l r : ℝ) (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t ∈ Set.Ioc 0 T | X t ω = l ∨ X t ω = r})

/-- Definitional unfolding for `boundaryHittingTime`. -/
lemma boundaryHittingTime_def {Ω : Type*} (l r : ℝ) (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    boundaryHittingTime l r T X ω =
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t ∈ Set.Ioc 0 T | X t ω = l ∨ X t ω = r}) :=
  rfl

/-- Logical characterization of $\tau = \top$: the boundary $\{l, r\}$ is never visited during
$(0, T]$. -/
@[simp, grind =]
theorem boundaryHittingTime_eq_top_iff {Ω : Type*} {l r : ℝ} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω} :
    boundaryHittingTime l r T X ω = ⊤ ↔ ∀ t ∈ Set.Ioc 0 T, X t ω ≠ l ∧ X t ω ≠ r := by
  rw [boundaryHittingTime_def, sInf_eq_top]
  constructor
  · intro h t ht
    exact not_or.mp fun hor ↦ WithTop.coe_ne_top (h (t : WithTop ℝ≥0) ⟨t, ⟨ht, hor⟩, rfl⟩)
  · rintro h _ ⟨t, ⟨ht, hor⟩, rfl⟩
    exact absurd hor (not_or.mpr (h t ht))

/-- For a path continuous on $[0, T]$ starting at $X_0(\omega) \in (l, r)$, the boundary hitting
time satisfies $\tau(\omega) = \top$ if and only if $X_t(\omega) \in (l, r)$ for all
$t \in [0, T]$. -/
theorem boundaryHittingTime_eq_top_iff_mem_Ioo {Ω : Type*} {l r : ℝ} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) (hx0 : X 0 ω ∈ Set.Ioo l r) :
    boundaryHittingTime l r T X ω = ⊤ ↔ ∀ t ∈ Set.Icc 0 T, X t ω ∈ Set.Ioo l r := by
  rw [boundaryHittingTime_eq_top_iff]
  refine ⟨fun hno t ht ↦ ?_, fun hmem t ht ↦
    ⟨(hmem t ⟨zero_le, ht.2⟩).1.ne', (hmem t ⟨zero_le, ht.2⟩).2.ne⟩⟩
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · exact hx0
  · have hne := hno t ⟨ht_pos, ht.2⟩
    have hc_real : ContinuousOn (fun s : ℝ ↦ X s.toNNReal ω) (Icc 0 (t : ℝ)) :=
      hc.comp continuous_real_toNNReal.continuousOn fun s hs ↦
        ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht.2))⟩
    refine ⟨lt_of_le_of_ne ?_ hne.1.symm, lt_of_le_of_ne ?_ hne.2⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' t.coe_nonneg hc_real
        ⟨by simpa using hlt.le, by simpa using hx0.1.le⟩
      have hs0 : s ≠ 0 := fun h0 ↦ by
        subst h0
        simp only [Real.toNNReal_zero] at hs_eq
        exact hx0.1.ne' hs_eq
      have hs_pos : (0 : ℝ≥0) < s.toNNReal :=
        Real.toNNReal_pos.mpr (lt_of_le_of_ne hs_mem.1 (Ne.symm hs0))
      have hs_le_T : s.toNNReal ≤ T :=
        Real.toNNReal_le_iff_le_coe.mpr (hs_mem.2.trans (NNReal.coe_le_coe.mpr ht.2))
      exact (hno s.toNNReal ⟨hs_pos, hs_le_T⟩).1 hs_eq
    · by_contra hgt
      push Not at hgt
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc t.coe_nonneg hc_real
        ⟨by simpa using hx0.2.le, by simpa using hgt.le⟩
      have hs0 : s ≠ 0 := fun h0 ↦ by
        subst h0
        simp only [Real.toNNReal_zero] at hs_eq
        exact hx0.2.ne hs_eq
      have hs_pos : (0 : ℝ≥0) < s.toNNReal :=
        Real.toNNReal_pos.mpr (lt_of_le_of_ne hs_mem.1 (Ne.symm hs0))
      have hs_le_T : s.toNNReal ≤ T :=
        Real.toNNReal_le_iff_le_coe.mpr (hs_mem.2.trans (NNReal.coe_le_coe.mpr ht.2))
      exact (hno s.toNNReal ⟨hs_pos, hs_le_T⟩).2 hs_eq

/-- **Almost-sure boundary unattainability**: for any strong solution $X$ and any horizon
$T \ge 0$, $\tau = \top$ almost surely. -/
theorem IsStrongSDESolution.ae_boundaryHittingTime_eq_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, boundaryHittingTime l r T X ω = ⊤ :=
  hX.ae_mem_Ioo.mono fun _ hω ↦
    boundaryHittingTime_eq_top_iff.mpr fun t _ ↦ ⟨(hω t).1.ne', (hω t).2.ne⟩

/-- Almost-sure boundary unattainability $\tau = \top$ for `exactSolution`. -/
theorem ae_boundaryHittingTime_exactSolution_eq_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {l r : ℝ} (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, boundaryHittingTime l r T (exactSolution l r f g w₀ x₀ B) ω = ⊤ :=
  .of_forall fun ω ↦ boundaryHittingTime_eq_top_iff.mpr fun t _ ↦
    let h := exactSolution_mem_Ioo f hg hw₀ x₀ B t ω
    ⟨h.1.ne', h.2.ne⟩

/-- **Probability-one boundary unattainability (`\PP(\tau = \infty) = 1`)**: for any strong
solution $X$ and any horizon $T \ge 0$, $P\{\omega : \tau(\omega) = \top\} = 1$. -/
theorem prob_boundaryHittingTime_eq_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X) (T : ℝ≥0) :
    P {ω | boundaryHittingTime l r T X ω = ⊤} = 1 := by
  have := (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  let S : Set Ω := {ω | boundaryHittingTime l r T X ω = ⊤}
  have hSc : P Sᶜ = 0 := ae_iff.mp (hX.ae_boundaryHittingTime_eq_top T)
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞)
      = P univ := measure_univ.symm
    _ = P (S ∪ Sᶜ) := by rw [union_compl_self]
    _ ≤ P S + P Sᶜ := measure_union_le S Sᶜ
    _ = P S := by rw [hSc, add_zero]

/-- **Pathwise non-blowup equivalence**: for a path $X(\cdot, \omega)$ continuous on $[0, T]$
starting at $X_0(\omega) \in (l, r)$ under `IsLampertiDiffusion l r g`, the boundary hitting time
satisfies $\tau(\omega) = \top$ if and only if $t \mapsto \Phi(X_t(\omega))$ is bounded on
$[0, T]$. -/
theorem boundaryHittingTime_eq_top_iff_bounded_lampertiTransform
    {Ω : Type*} {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) (hx0 : X 0 ω ∈ Set.Ioo l r) :
    boundaryHittingTime l r T X ω = ⊤ ↔
      ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, |lampertiTransform g w₀ (X t ω)| ≤ M := by
  rw [boundaryHittingTime_eq_top_iff_mem_Ioo hc hx0]
  refine ⟨fun hmem ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · have hΦX_cont : ContinuousOn (fun t ↦ lampertiTransform g w₀ (X t ω)) (Icc 0 T) :=
      (continuousOn_lampertiTransform hg hw₀).comp hc hmem
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦX_cont
    exact ⟨M, fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht⟩
  · by_contra hnot
    push Not at hnot
    let S : Set ℝ≥0 := {t ∈ Icc 0 T | X t ω ∉ Ioo l r}
    have hS_ne : S.Nonempty := let ⟨t₁, ht₁, hnot₁⟩ := hnot; ⟨t₁, ht₁, hnot₁⟩
    have hS_closed : IsClosed S := by
      have heq : S = Subtype.val ''
          ((Icc (0 : ℝ≥0) T).domRestrict (fun t ↦ X t ω) ⁻¹' (Ioo l r)ᶜ) := by
        ext t
        constructor
        · rintro ⟨ht, hnot'⟩; exact ⟨⟨t, ht⟩, hnot', rfl⟩
        · rintro ⟨⟨u, hu⟩, hnot', rfl⟩; exact ⟨hu, hnot'⟩
      rw [heq]
      exact (IsClosed.isClosedEmbedding_subtypeVal isClosed_Icc).isClosedMap _
        (isOpen_Ioo.isClosed_compl.preimage (continuousOn_iff_continuous_domRestrict.mp hc))
    have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ ht ↦ ht.1
    let t₀ : ℝ≥0 := sInf S
    have ht₀_mem : t₀ ∈ S := hS_cpt.sInf_mem hS_ne
    have ht₀_ne0 : t₀ ≠ 0 := fun h0 ↦ by
      have hmem0 : (0 : ℝ≥0) ∈ S := h0 ▸ ht₀_mem
      exact hmem0.2 hx0
    have ht₀_pos : 0 < t₀ := pos_iff_ne_zero.mpr ht₀_ne0
    have hbefore : ∀ t ∈ Ico 0 t₀, X t ω ∈ Ioo l r := fun t ht ↦ by
      by_contra hbad
      exact ht.2.not_ge (csInf_le ⟨0, fun _ hz ↦ hz.1.1⟩ ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hbad⟩)
    have hIoo_lt : Ioo 0 t₀ ∈ 𝓝[<] t₀ :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_pos)) self_mem_nhdsWithin
    have hnhds_sub : 𝓝[<] t₀ ≤ 𝓝[Icc 0 T] t₀ :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIoo_lt fun t ht ↦
        ⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩)
    have hlim_t₀ : Tendsto (fun t ↦ X t ω) (𝓝[<] t₀) (𝓝 (X t₀ ω)) :=
      (hc t₀ ht₀_mem.1).tendsto.mono_left hnhds_sub
    have h_neBot : (𝓝[<] t₀).NeBot := by
      have ht₀_real : (0 : ℝ) < (t₀ : ℝ) := NNReal.coe_pos.mpr ht₀_pos
      refine Filter.neBot_iff.mpr fun hemp ↦ ?_
      have h1 : ∅ ∈ 𝓝[<] t₀ := hemp ▸ Filter.mem_bot
      obtain ⟨u, hu1, hu2⟩ := exists_between ht₀_real
      have hmem_u : u.toNNReal ∈ Ioo 0 t₀ :=
        ⟨Real.toNNReal_pos.mpr hu1, by
          simpa [Real.toNNReal_coe] using (Real.toNNReal_lt_toNNReal_iff ht₀_real).mpr hu2⟩
      rcases Metric.mem_nhdsWithin_iff.mp h1 with ⟨ε, hε, hball⟩
      let v : ℝ≥0 := max u.toNNReal (t₀ - Real.toNNReal (ε / 2))
      have hv_lt : v < t₀ := max_lt hmem_u.2 (by
        by_cases hle : Real.toNNReal (ε / 2) ≤ t₀
        · rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle, Real.coe_toNNReal _ (by positivity)]
          linarith
        · rw [tsub_eq_zero_of_le (le_of_not_ge hle)]
          exact ht₀_pos)
      refine (hball ⟨?_, hv_lt⟩).elim
      rw [Metric.mem_ball, NNReal.dist_eq,
        abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hv_lt)), neg_sub]
      have hge : t₀ - Real.toNNReal (ε / 2) ≤ v := le_max_right _ _
      by_cases hle : Real.toNNReal (ε / 2) ≤ t₀
      · have hle' := NNReal.coe_le_coe.mpr hge
        rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (by positivity)] at hle'
        linarith
      · push Not at hle
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)] at hle
        linarith [v.coe_nonneg]
    have hx_Icc : X t₀ ω ∈ Icc l r :=
      isClosed_Icc.mem_of_tendsto hlim_t₀
        (Filter.Eventually.mono hIoo_lt fun t ht ↦
          Ioo_subset_Icc_self (hbefore t ⟨ht.1.le, ht.2⟩))
    rcases eq_or_lt_of_le hx_Icc.1 with hxl | hxl
    · have htend_l : Tendsto (fun t ↦ X t ω) (𝓝[<] t₀) (𝓝[>] l) :=
        tendsto_nhdsWithin_iff.mpr ⟨hxl ▸ hlim_t₀,
          Filter.Eventually.mono hIoo_lt fun t ht ↦ (hbefore t ⟨ht.1.le, ht.2⟩).1⟩
      have hdiv := (hg.tendsto_atBot hw₀).comp htend_l
      obtain ⟨t, ht1, ht2⟩ :=
        ((hdiv.eventually_le_atBot (-|M| - 1)).and hIoo_lt).exists
      dsimp only [Function.comp_apply] at ht1
      have habs := hM t ⟨ht2.1.le, ht2.2.le.trans ht₀_mem.1.2⟩
      linarith [le_abs_self M, neg_abs_le (lampertiTransform g w₀ (X t ω))]
    · have hxr : X t₀ ω = r := eq_of_le_of_not_lt hx_Icc.2 fun hlt ↦ ht₀_mem.2 ⟨hxl, hlt⟩
      have htend_r : Tendsto (fun t ↦ X t ω) (𝓝[<] t₀) (𝓝[<] r) :=
        tendsto_nhdsWithin_iff.mpr ⟨hxr ▸ hlim_t₀,
          Filter.Eventually.mono hIoo_lt fun t ht ↦ (hbefore t ⟨ht.1.le, ht.2⟩).2⟩
      have hdiv := (hg.tendsto_atTop hw₀).comp htend_r
      obtain ⟨t, ht1, ht2⟩ :=
        ((hdiv.eventually_ge_atTop (|M| + 1)).and hIoo_lt).exists
      dsimp only [Function.comp_apply] at ht1
      have habs := hM t ⟨ht2.1.le, ht2.2.le.trans ht₀_mem.1.2⟩
      linarith [le_abs_self M, le_abs_self (lampertiTransform g w₀ (X t ω))]

/-- **Almost-sure finite-horizon boundedness of `transformedProcess`**: on every compact interval
$[0, T]$, the transformed additive-noise solution $Y$ does not blow up whenever $B$ has almost
surely continuous sample paths. -/
theorem ae_bdd_transformedProcess_on_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T,
      |transformedProcess l r f g w₀ x₀ B t ω| ≤ M := by
  refine (ae_continuous_transformedProcess hfg hw₀ x₀ hc).mono fun ω hcY ↦ ?_
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcY.continuousOn
  exact ⟨M, fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht⟩

/-- **Non-vacuity realization on standard Wiener space**: for the SIS epidemic SDE
$\mathrm{d}X_t = X_t(1 - X_t)\,\mathrm{d}t + \lambda X_t(1 - X_t)\,\mathrm{d}B_t$ on $(0, 1)$
with $\lambda > 0$ and $x_0 \in (0, 1)$, standard Wiener space
$(\mathbb{N} \to C([0, 1], \mathbb{R}), \mathrm{stdWienerInfinitePi})$ with
`gluedWienerProcess` carries a genuine global strong solution $X$ with
$P\{\tau = \top\} = 1$ on every finite horizon $[0, T]$. -/
theorem exists_wienerSpace_strongSDESolution {lam x₀ : ℝ} (hlam : 0 < lam)
    (hx₀ : x₀ ∈ Set.Ioo 0 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ B t ω)) ∧
      IsStrongSDESolution ℱ B P 0 1
        (fun x ↦ x * (1 - x)) (fun x ↦ lam * x * (1 - x)) x₀ X ∧
      ∀ T : ℝ≥0, P {ω | boundaryHittingTime 0 1 T X ω = ⊤} = 1 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hB : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hBc : ∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω) := continuous_gluedWienerProcess
  have hfg := isLampertiCoeffs_sis hlam
  have hw₀ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let X := exactSolution 0 1 (fun x ↦ x * (1 - x)) (fun x ↦ lam * x * (1 - x))
    (1 / 2) x₀ gluedWienerProcess
  have hX := isStrongSDESolution_exactSolution hfg hw₀ hx₀ hB hBc
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, X,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hBc, hX, fun T ↦ prob_boundaryHittingTime_eq_top hX T⟩

end BoundaryUnattainability

end Papers.arxiv_2308_04075

end
end
