module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2312_12931.PoissonFourierModes
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Fubini–Study Inner Product on $\mathcal{H}(\Omega)$ and Orthogonality of Poisson Fourier Modes

Formalization of the Fubini–Study inner product $\langle F, G \rangle_\Omega$ on the Fr\'echet
algebra $\mathcal{H}(\Omega)$ via restriction to the compact rotated diagonal
$\mathrm{L}_{\widehat{\mathbb{C}}} \subseteq \Omega$, its sesquilinearity, strict positive
definiteness via the two-variable rotated-diagonal identity principle, joint continuity for the
compact-open topology, and the Jacobi-polynomial orthogonality relations for the Poisson Fourier
modes $P_n^{-m} \in \mathcal{H}(\Omega)$ from Annika Moucha, *Spectral synthesis of the invariant
Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`), verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2312_12931.rotDiagonalCompacts`, `omegaPairing`, `integrable_omegaPairing`,
  `norm_omegaPairing_le`.
* `Papers.arxiv_2312_12931.omegaPairing_conj_symm`, `omegaPairing_self_eq_ofReal_integral`,
  `omegaPairing_self_re_nonneg`, `omegaPairing_self_eq_zero_iff`, `omegaPairing_self_re_pos`.
* `Papers.arxiv_2312_12931.continuous_omegaPairing`, `omegaLinearLeft`,
  `HasSum.omegaPairing_left`.
* `Papers.arxiv_2312_12931.omegaPairing_pfmOmega`, `omegaPairing_pfmOmega_of_ne`,
  `omegaPairing_pfmOmega_self`, `omegaPairing_pfmOmega_self_ne_zero`, `pfmOmega_ne_zero`,
  `pfmOmega_eq_zero_iff`.

## Source correspondence

* `\label{eq:scalarproductonOmegaIntro}` & `\label{rem:scalarproductIntro}` (`l.540–549`):
  `rotDiagonalCompacts`, `omegaPairing`, `integrable_omegaPairing`, `norm_omegaPairing_le`,
  `omegaPairing_self_eq_zero_iff`, `continuous_omegaPairing`, `omegaLinearLeft`,
  `HasSum.omegaPairing_left`.
* `\label{prop:Jacobiorthogonality}` & `\label{eq:Jacobiorthogonality}` (`l.517–523`,
  proof `l.619–631`): `omegaPairing_pfmOmega`, `omegaPairing_pfmOmega_of_ne`,
  `omegaPairing_pfmOmega_self`, `omegaPairing_pfmOmega_self_ne_zero`, `pfmOmega_ne_zero`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric OnePoint Polynomial Set TopologicalSpace
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Fubini–Study pairing $\langle F, G \rangle_\Omega$ on $\mathcal{H}(\Omega)$ -/

/-- The rotated diagonal $\mathrm{L}_{\widehat{\mathbb{C}}} \subseteq \Omega$ bundled as an
element of `Compacts OmegaDomain`. -/
def rotDiagonalCompacts : Compacts OmegaDomain :=
  ⟨rotDiagonal, isCompact_rotDiagonal⟩

theorem rotDiagonalCompacts_def :
    rotDiagonalCompacts = ⟨rotDiagonal, isCompact_rotDiagonal⟩ := by
  rw [rotDiagonalCompacts]

@[simp] theorem coe_rotDiagonalCompacts :
    (rotDiagonalCompacts : Set OmegaDomain) = rotDiagonal := by
  rw [rotDiagonalCompacts]; rfl

/-- The Fubini–Study pairing $\langle F, G \rangle_\Omega$ on $\mathcal{H}(\Omega)$, linear in
the first argument `F` and conjugate-linear in the second argument `G`:
$$\langle F, G \rangle_\Omega = \int_{\mathbb{C}} F(z, -\bar{z})\, \overline{G(z, -\bar{z})}\,
  \frac{dA(z)}{\pi (1 + |z|^2)^2}.$$ -/
def omegaPairing (F G : holomorphicFunctionsOmega) : ℂ :=
  ∫ z : ℂ, (F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) *
    conj ((G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
    (OnePoint.fubiniStudyDensity z : ℂ)

theorem omegaPairing_def (F G : holomorphicFunctionsOmega) :
    omegaPairing F G =
      ∫ z : ℂ, (F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) *
        conj ((G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
        (OnePoint.fubiniStudyDensity z : ℂ) := by
  rw [omegaPairing]

private lemma integrable_fubiniStudyDensity : Integrable OnePoint.fubiniStudyDensity :=
  integrable_of_integral_eq_one OnePoint.integral_fubiniStudyDensity

private lemma norm_eval_ellHatC_le (F : holomorphicFunctionsOmega) (z : OnePoint ℂ) :
    ‖(F : C(OmegaDomain, ℂ)) (ellHatC z)‖ ≤
      ‖(F : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts‖ := by
  have hz : ellHatC z ∈ (rotDiagonalCompacts : Set OmegaDomain) := by
    rw [coe_rotDiagonalCompacts, ← range_ellHatC]
    exact ⟨z, rfl⟩
  exact ContinuousMap.norm_coe_le_norm
    ((F : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts) ⟨ellHatC z, hz⟩

private lemma continuous_omegaPairing_integrand (F G : holomorphicFunctionsOmega) :
    Continuous (fun z : ℂ ↦ (F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) *
      conj ((G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
      (OnePoint.fubiniStudyDensity z : ℂ)) := by
  have hF : Continuous (fun z : ℂ ↦ (F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) :=
    (F : C(OmegaDomain, ℂ)).continuous.comp (continuous_ellHatC.comp OnePoint.continuous_coe)
  have hG : Continuous (fun z : ℂ ↦ conj ((G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)))) :=
    Complex.continuous_conj.comp
      ((G : C(OmegaDomain, ℂ)).continuous.comp (continuous_ellHatC.comp OnePoint.continuous_coe))
  have hD : Continuous (fun z : ℂ ↦ (OnePoint.fubiniStudyDensity z : ℂ)) :=
    Complex.continuous_ofReal.comp (OnePoint.contDiff_fubiniStudyDensity (n := 1)).continuous
  exact (hF.mul hG).mul hD

private lemma norm_omegaPairing_integrand_le (F G : holomorphicFunctionsOmega) (z : ℂ) :
    ‖(F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) *
        conj ((G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
        (OnePoint.fubiniStudyDensity z : ℂ)‖ ≤
      (‖(F : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts‖ *
        ‖(G : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts‖) *
        OnePoint.fubiniStudyDensity z := by
  have hpos : 0 ≤ OnePoint.fubiniStudyDensity z := (OnePoint.fubiniStudyDensity_pos z).le
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (norm_eval_ellHatC_le F (z : OnePoint ℂ))
      (norm_eval_ellHatC_le G (z : OnePoint ℂ)) (norm_nonneg _) (norm_nonneg _))
    hpos

/-- For every `F, G ∈ holomorphicFunctionsOmega`, the Fubini–Study pairing integrand is Bochner
integrable on `ℂ`. -/
theorem integrable_omegaPairing (F G : holomorphicFunctionsOmega) :
    Integrable (fun z : ℂ ↦ (F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) *
      conj ((G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
      (OnePoint.fubiniStudyDensity z : ℂ)) :=
  (integrable_fubiniStudyDensity.const_mul _).mono'
    (continuous_omegaPairing_integrand F G).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_omegaPairing_integrand_le F G))

/-- Uniform bound on `omegaPairing F G` in terms of the supremum norms of `F` and `G` on the
compact rotated diagonal `rotDiagonalCompacts`. -/
theorem norm_omegaPairing_le (F G : holomorphicFunctionsOmega) :
    ‖omegaPairing F G‖ ≤
      ‖(F : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts‖ *
        ‖(G : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts‖ := by
  rw [omegaPairing_def]
  calc ‖∫ z : ℂ, (F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) *
          conj ((G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
          (OnePoint.fubiniStudyDensity z : ℂ)‖
      ≤ ∫ z : ℂ, ‖(F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) *
          conj ((G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
          (OnePoint.fubiniStudyDensity z : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℂ, (‖(F : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts‖ *
          ‖(G : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts‖) *
          OnePoint.fubiniStudyDensity z :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_fubiniStudyDensity.const_mul _)
          (Filter.Eventually.of_forall (norm_omegaPairing_integrand_le F G))
    _ = ‖(F : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts‖ *
          ‖(G : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts‖ := by
        rw [integral_const_mul, OnePoint.integral_fubiniStudyDensity, mul_one]

/-! ### 2. Sesquilinearity, strict positive definiteness, and continuity -/

@[simp] theorem omegaPairing_zero_left (G : holomorphicFunctionsOmega) :
    omegaPairing 0 G = 0 := by
  simp [omegaPairing_def]

@[simp] theorem omegaPairing_zero_right (F : holomorphicFunctionsOmega) :
    omegaPairing F 0 = 0 := by
  simp [omegaPairing_def]

theorem omegaPairing_add_left (F₁ F₂ G : holomorphicFunctionsOmega) :
    omegaPairing (F₁ + F₂) G = omegaPairing F₁ G + omegaPairing F₂ G := by
  simp only [omegaPairing_def]
  rw [← integral_add (integrable_omegaPairing F₁ G) (integrable_omegaPairing F₂ G)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change (((F₁ : C(OmegaDomain, ℂ)) + (F₂ : C(OmegaDomain, ℂ))) (ellHatC (z : OnePoint ℂ))) * _ *
      _ = _
  rw [ContinuousMap.add_apply]; ring

theorem omegaPairing_smul_left (c : ℂ) (F G : holomorphicFunctionsOmega) :
    omegaPairing (c • F) G = c * omegaPairing F G := by
  simp only [omegaPairing_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change ((c • (F : C(OmegaDomain, ℂ))) (ellHatC (z : OnePoint ℂ))) * _ * _ = _
  rw [ContinuousMap.smul_apply, smul_eq_mul]; ring

@[simp] theorem omegaPairing_neg_left (F G : holomorphicFunctionsOmega) :
    omegaPairing (-F) G = -omegaPairing F G := by
  have h := omegaPairing_smul_left (-1 : ℂ) F G
  simpa using h

theorem omegaPairing_sub_left (F₁ F₂ G : holomorphicFunctionsOmega) :
    omegaPairing (F₁ - F₂) G = omegaPairing F₁ G - omegaPairing F₂ G := by
  rw [sub_eq_add_neg, omegaPairing_add_left, omegaPairing_neg_left, sub_eq_add_neg]

theorem omegaPairing_sum_left {ι : Type*} (s : Finset ι) (f : ι → holomorphicFunctionsOmega)
    (G : holomorphicFunctionsOmega) :
    omegaPairing (∑ i ∈ s, f i) G = ∑ i ∈ s, omegaPairing (f i) G := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, omegaPairing_add_left, ih, Finset.sum_insert hi]

/-- Conjugate symmetry $\langle G, F \rangle_\Omega = \overline{\langle F, G \rangle_\Omega}$. -/
theorem omegaPairing_conj_symm (F G : holomorphicFunctionsOmega) :
    omegaPairing G F = conj (omegaPairing F G) := by
  simp only [omegaPairing_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

theorem omegaPairing_add_right (F G₁ G₂ : holomorphicFunctionsOmega) :
    omegaPairing F (G₁ + G₂) = omegaPairing F G₁ + omegaPairing F G₂ := by
  apply (starRingEnd ℂ).injective
  rw [map_add, ← omegaPairing_conj_symm, ← omegaPairing_conj_symm, ← omegaPairing_conj_symm,
    omegaPairing_add_left]

theorem omegaPairing_smul_right (c : ℂ) (F G : holomorphicFunctionsOmega) :
    omegaPairing F (c • G) = conj c * omegaPairing F G := by
  apply (starRingEnd ℂ).injective
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← omegaPairing_conj_symm,
    ← omegaPairing_conj_symm, omegaPairing_smul_left]

@[simp] theorem omegaPairing_neg_right (F G : holomorphicFunctionsOmega) :
    omegaPairing F (-G) = -omegaPairing F G := by
  have h := omegaPairing_smul_right (-1 : ℂ) F G
  simpa using h

theorem omegaPairing_sub_right (F G₁ G₂ : holomorphicFunctionsOmega) :
    omegaPairing F (G₁ - G₂) = omegaPairing F G₁ - omegaPairing F G₂ := by
  rw [sub_eq_add_neg, omegaPairing_add_right, omegaPairing_neg_right, sub_eq_add_neg]

/-- Diagonal pairing $\langle F, F \rangle_\Omega$ equals the real Fubini–Study $L^2$ integral of
`F ∘ ellHatC`. -/
theorem omegaPairing_self_eq_ofReal_integral (F : holomorphicFunctionsOmega) :
    omegaPairing F F =
      ((∫ z : ℂ, ‖(F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))‖ ^ 2 *
        OnePoint.fubiniStudyDensity z : ℝ) : ℂ) := by
  rw [omegaPairing_def]
  have hcongr : (fun z : ℂ ↦ (F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) *
        conj ((F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
        (OnePoint.fubiniStudyDensity z : ℂ)) =
      fun z : ℂ ↦ ((‖(F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))‖ ^ 2 *
        OnePoint.fubiniStudyDensity z : ℝ) : ℂ) := by
    ext z
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hcongr]
  exact integral_ofReal

@[simp] theorem omegaPairing_self_im (F : holomorphicFunctionsOmega) :
    (omegaPairing F F).im = 0 := by
  rw [omegaPairing_self_eq_ofReal_integral, Complex.ofReal_im]

theorem omegaPairing_self_re_nonneg (F : holomorphicFunctionsOmega) :
    0 ≤ (omegaPairing F F).re := by
  rw [omegaPairing_self_eq_ofReal_integral, Complex.ofReal_re]
  exact integral_nonneg fun z ↦
    mul_nonneg (sq_nonneg _) (OnePoint.fubiniStudyDensity_pos z).le

/-- **Strict positive definiteness of $\langle \cdot, \cdot \rangle_\Omega$**:
$\langle F, F \rangle_\Omega = 0$ if and only if $F = 0$, proved via continuity on $\mathbb{C}$,
positivity of the Fubini–Study density, and the rotated-diagonal identity principle. -/
@[simp] theorem omegaPairing_self_eq_zero_iff {F : holomorphicFunctionsOmega} :
    omegaPairing F F = 0 ↔ F = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hF ↦ by rw [hF, omegaPairing_zero_left]⟩
  let g : ℂ → ℝ := fun z ↦
    ‖(F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))‖ ^ 2 * OnePoint.fubiniStudyDensity z
  have hg_int_zero : ∫ z : ℂ, g z = 0 := by
    rw [omegaPairing_self_eq_ofReal_integral] at h0
    exact Complex.ofReal_eq_zero.mp h0
  have hg_cont : Continuous g :=
    (((F : C(OmegaDomain, ℂ)).continuous.comp
      (continuous_ellHatC.comp OnePoint.continuous_coe)).norm.pow 2).mul
      (OnePoint.contDiff_fubiniStudyDensity (n := 1)).continuous
  have hg_integrable : Integrable g := by
    have hre := (integrable_omegaPairing F F).re
    refine hre.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hg_nonneg : 0 ≤ g := fun z ↦
    mul_nonneg (sq_nonneg _) (OnePoint.fubiniStudyDensity_pos z).le
  have hg_ae : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hg_integrable).mp hg_int_zero
  have hg_zero : ∀ z : ℂ, g z = 0 := fun z₀ ↦ by
    by_contra hz₀
    have hU : IsOpen {z : ℂ | g z ≠ 0} := isOpen_ne.preimage hg_cont
    have hmeas_ne : volume {z : ℂ | g z ≠ 0} ≠ 0 := hU.measure_ne_zero volume ⟨z₀, hz₀⟩
    exact hmeas_ne (ae_iff.mp hg_ae)
  refine eq_zero_of_eqOn_rotDiagonal_nhds_coe F (z₀ := 0) (Filter.Eventually.of_forall fun z ↦ ?_)
  have hmul : ‖(F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))‖ ^ 2 *
      OnePoint.fubiniStudyDensity z = 0 := hg_zero z
  rcases mul_eq_zero.mp hmul with hnorm | hdens
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · exact absurd hdens (OnePoint.fubiniStudyDensity_pos z).ne'

theorem omegaPairing_self_re_pos {F : holomorphicFunctionsOmega} (hF : F ≠ 0) :
    0 < (omegaPairing F F).re := by
  refine lt_of_le_of_ne (omegaPairing_self_re_nonneg F) fun hre ↦ hF ?_
  rw [← omegaPairing_self_eq_zero_iff]
  exact Complex.ext hre.symm (omegaPairing_self_im F)

private lemma continuous_restrict_rotDiagonal :
    Continuous (fun F : holomorphicFunctionsOmega ↦
      (F : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts) := by
  let L := ContinuousMap.compCLM ℂ ℂ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(rotDiagonalCompacts, OmegaDomain))
  exact L.continuous.comp continuous_subtype_val

/-- `omegaPairing` is jointly continuous on `holomorphicFunctionsOmega × holomorphicFunctionsOmega`
for the topology of locally uniform convergence on `OmegaDomain`. -/
theorem continuous_omegaPairing :
    Continuous (fun p : holomorphicFunctionsOmega × holomorphicFunctionsOmega ↦
      omegaPairing p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨F₀, G₀⟩
  rw [Metric.continuousAt_iff']
  let res : holomorphicFunctionsOmega → C(rotDiagonalCompacts, ℂ) :=
    fun F ↦ (F : C(OmegaDomain, ℂ)).restrict rotDiagonalCompacts
  have hres_sub : ∀ A B : holomorphicFunctionsOmega, res (A - B) = res A - res B :=
    fun _ _ ↦ by ext x; rfl
  have hF_norm : Tendsto (fun p : holomorphicFunctionsOmega × holomorphicFunctionsOmega ↦
      ‖res p.1 - res F₀‖) (𝓝 (F₀, G₀)) (𝓝 0) := by
    have hc : Continuous (fun p : holomorphicFunctionsOmega × holomorphicFunctionsOmega ↦
        ‖res p.1 - res F₀‖) :=
      continuous_norm.comp
        ((continuous_restrict_rotDiagonal.comp continuous_fst).sub continuous_const)
    simpa only [sub_self, norm_zero] using (hc.continuousAt (x := (F₀, G₀))).tendsto
  have hG_norm : Tendsto (fun p : holomorphicFunctionsOmega × holomorphicFunctionsOmega ↦
      ‖res p.2‖) (𝓝 (F₀, G₀)) (𝓝 ‖res G₀‖) :=
    ((continuous_norm.comp (continuous_restrict_rotDiagonal.comp continuous_snd)).continuousAt
      (x := (F₀, G₀))).tendsto
  have hG_sub : Tendsto (fun p : holomorphicFunctionsOmega × holomorphicFunctionsOmega ↦
      ‖res p.2 - res G₀‖) (𝓝 (F₀, G₀)) (𝓝 0) := by
    have hc : Continuous (fun p : holomorphicFunctionsOmega × holomorphicFunctionsOmega ↦
        ‖res p.2 - res G₀‖) :=
      continuous_norm.comp
        ((continuous_restrict_rotDiagonal.comp continuous_snd).sub continuous_const)
    simpa only [sub_self, norm_zero] using (hc.continuousAt (x := (F₀, G₀))).tendsto
  have hbound : Tendsto (fun p : holomorphicFunctionsOmega × holomorphicFunctionsOmega ↦
      ‖res p.1 - res F₀‖ * ‖res p.2‖ + ‖res F₀‖ * ‖res p.2 - res G₀‖)
      (𝓝 (F₀, G₀)) (𝓝 0) := by
    simpa using (hF_norm.mul hG_norm).add (tendsto_const_nhds.mul hG_sub)
  intro ε hε
  filter_upwards [hbound (Metric.ball_mem_nhds 0 hε)] with ⟨F, G⟩ hFG
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hFG
  have hdiff : omegaPairing F G - omegaPairing F₀ G₀ =
      omegaPairing (F - F₀) G + omegaPairing F₀ (G - G₀) := by
    rw [omegaPairing_sub_left, omegaPairing_sub_right]; ring
  have hle : dist (omegaPairing F G) (omegaPairing F₀ G₀) ≤
      ‖res F - res F₀‖ * ‖res G‖ + ‖res F₀‖ * ‖res G - res G₀‖ := by
    rw [dist_eq_norm, hdiff, ← hres_sub, ← hres_sub]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_omegaPairing_le (F - F₀) G) (norm_omegaPairing_le F₀ (G - G₀)))
  exact hle.trans_lt ((le_abs_self _).trans_lt hFG)

/-- Continuous $\mathbb{C}$-linear functional $F \mapsto \langle F, G \rangle_\Omega$ on
`holomorphicFunctionsOmega`. -/
def omegaLinearLeft (G : holomorphicFunctionsOmega) : holomorphicFunctionsOmega →L[ℂ] ℂ where
  toFun F := omegaPairing F G
  map_add' F₁ F₂ := omegaPairing_add_left F₁ F₂ G
  map_smul' c F := by simp [omegaPairing_smul_left]
  cont := continuous_omegaPairing.comp (continuous_id.prodMk continuous_const)

@[simp] theorem omegaLinearLeft_apply (G F : holomorphicFunctionsOmega) :
    omegaLinearLeft G F = omegaPairing F G := by
  rw [omegaLinearLeft]; rfl

/-- Unconditional series in `holomorphicFunctionsOmega` commute with `omegaPairing` in the first
slot. -/
theorem HasSum.omegaPairing_left {ι : Type*} {f : ι → holomorphicFunctionsOmega}
    {F : holomorphicFunctionsOmega} (hf : HasSum f F) (G : holomorphicFunctionsOmega) :
    HasSum (fun i ↦ omegaPairing (f i) G) (omegaPairing F G) := by
  simpa only [Function.comp_def, omegaLinearLeft_apply] using (omegaLinearLeft G).hasSum hf

/-! ### 3. Polar-Jacobi evaluation and orthogonality of Poisson Fourier modes -/

private def radialJacobiMap (r : ℝ) : ℝ :=
  (r ^ 2 - 1) / (r ^ 2 + 1)

private def pfmRadial (m : ℕ) (n : ℤ) (r : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * (if 0 ≤ n then (-1 : ℝ) ^ n.natAbs else 1) *
    (r ^ n.natAbs / (1 + r ^ 2) ^ n.natAbs) *
    (jacobiPoly ℝ (n.natAbs : ℝ) (n.natAbs : ℝ) (m - n.natAbs)).eval (radialJacobiMap r)

private lemma polarCoord_symm_eq_mul_exp (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

private lemma pfmOmega_ellHatC_polarCoord {m : ℕ} {n : ℤ} (hnm : n.natAbs ≤ m) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) :
    ((pfmOmega m n : C(OmegaDomain, ℂ))
        (ellHatC ((Complex.polarCoord.symm (r, θ) : ℂ) : OnePoint ℂ))) =
      (pfmRadial m n r : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  let z : ℂ := Complex.polarCoord.symm (r, θ)
  let d : ℕ := n.natAbs
  have hnorm : ‖z‖ = r := by rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have hprod : z * (-conj z) = -((r : ℂ) ^ 2) := by
    rw [mul_neg, Complex.mul_conj', hnorm]
  have hr2_pos : 0 < r ^ 2 + 1 := by positivity
  have hr2C_ne : (r : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast hr2_pos.ne'
  have hzw : z * (-conj z) ≠ 1 := by
    rw [hprod]
    intro h
    have h0 : (r : ℂ) ^ 2 + 1 = 0 := by linear_combination -h
    exact hr2C_ne h0
  have hell : ellHatC (z : OnePoint ℂ) = coeProdOmega z (-conj z) hzw :=
    OmegaDomain.ext (by simp [negConjOnePoint_coe])
  rw [show Complex.polarCoord.symm (r, θ) = z from rfl, hell,
    pfmOmega_coeProd_eq_jacobiPoly hnm hzw]
  have h1sub : 1 - z * (-conj z) = ((1 + r ^ 2 : ℝ) : ℂ) := by
    rw [hprod]; push_cast; ring
  have harg : (z * (-conj z) + 1) / (z * (-conj z) - 1) = (radialJacobiMap r : ℂ) := by
    rw [hprod, radialJacobiMap]; push_cast
    have hden : -((r : ℂ) ^ 2) - 1 ≠ 0 := by
      rw [show -((r : ℂ) ^ 2) - 1 = -((r : ℂ) ^ 2 + 1) by ring]
      exact neg_ne_zero.mpr hr2C_ne
    field_simp [hden, hr2C_ne]; ring
  have hjac : (jacobiPoly ℂ (d : ℂ) (d : ℂ) (m - d)).eval (radialJacobiMap r : ℂ) =
      (((jacobiPoly ℝ (d : ℝ) (d : ℝ) (m - d)).eval (radialJacobiMap r) : ℝ) : ℂ) := by
    have hmap := Polynomial.map_jacobiPoly Complex.ofRealHom (d : ℝ) (d : ℝ) (m - d)
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_natCast] at hmap
    rw [← hmap, show (radialJacobiMap r : ℂ) = Complex.ofRealHom (radialJacobiMap r) from rfl,
      Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
  have hz_exp : z = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := polarCoord_symm_eq_mul_exp r θ
  have hpow : (if 0 ≤ n then (-conj z) ^ d else z ^ d) =
      (((if 0 ≤ n then (-1 : ℝ) ^ d else 1) * r ^ d : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
    split_ifs with hn
    · have hnC : (n : ℂ) = (d : ℂ) := by
        have hi : (d : ℤ) = n := Int.natAbs_of_nonneg hn
        exact_mod_cast hi.symm
      have hnc : -conj z = (-1 : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
        rw [hz_exp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal]
        ring
      have hexp : Complex.exp ((d : ℂ) * (-Complex.I * (θ : ℂ))) =
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
        rw [hnC]; congr 1; ring
      rw [hnc, mul_pow, mul_pow, ← Complex.exp_nat_mul, hexp]
      push_cast; ring
    · have hn_le : n ≤ 0 := le_of_not_ge hn
      have hnC : (n : ℂ) = -(d : ℂ) := by
        have hi : (d : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn_le
        have hiC : (d : ℂ) = -(n : ℂ) := by exact_mod_cast hi
        linear_combination hiC
      have hexp : Complex.exp ((d : ℂ) * (Complex.I * (θ : ℂ))) =
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
        rw [hnC]; congr 1; ring
      rw [hz_exp, mul_pow, ← Complex.exp_nat_mul, hexp]
      push_cast; ring
  rw [show n.natAbs = d from rfl, h1sub, harg, hjac, hpow, pfmRadial]
  push_cast; ring

private lemma angular_integral_exp (k : ℤ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul]
    push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    let c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (θ : ℂ))) θ := fun θ _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ :=
        ((hasDerivAt_id θ).ofReal_comp.const_mul c).congr_deriv (by simp)
      exact ((hd1.cexp).div_const c).congr_deriv (mul_div_cancel_right₀ _ hc)
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (c * (θ : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    have heq : (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (c * (θ : ℂ)) := rfl
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [c, Complex.ofReal_neg]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

private lemma hasDerivAt_radialJacobiMap (r : ℝ) :
    HasDerivAt radialJacobiMap (4 * r / (r ^ 2 + 1) ^ 2) r := by
  have hden : r ^ 2 + 1 ≠ 0 := by positivity
  have hnum_d : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const (1 : ℝ)
  have hden_d : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (1 : ℝ)
  exact (hnum_d.div hden_d hden).congr_deriv (by congr 1; ring)

private lemma monotoneOn_radialJacobiMap : MonotoneOn radialJacobiMap (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  rw [mem_Ioi] at ha hb
  have ha2 : 0 < a ^ 2 + 1 := by positivity
  have hb2 : 0 < b ^ 2 + 1 := by positivity
  rw [radialJacobiMap, radialJacobiMap, div_le_div_iff₀ ha2 hb2]
  have hsq : a ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hab
  nlinarith

private lemma image_radialJacobiMap_Ioi :
    radialJacobiMap '' Ioi (0 : ℝ) = Ioo (-1 : ℝ) 1 := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    rw [mem_Ioi] at hr
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hden : 0 < r ^ 2 + 1 := by positivity
    rw [mem_Ioo, radialJacobiMap, lt_div_iff₀ hden, div_lt_iff₀ hden]
    constructor <;> linarith
  · rintro ⟨hx1, hx2⟩
    have h1x_pos : 0 < 1 - x := by linarith
    have h1px_pos : 0 < 1 + x := by linarith
    let r : ℝ := √((1 + x) / (1 - x))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos h1px_pos h1x_pos)
    refine ⟨r, hr_pos, ?_⟩
    have hr_sq : r ^ 2 = (1 + x) / (1 - x) := Real.sq_sqrt (div_nonneg h1px_pos.le h1x_pos.le)
    rw [radialJacobiMap, hr_sq]
    have hden2 : (1 + x) / (1 - x) + 1 ≠ 0 := by positivity
    field_simp [h1x_pos.ne', hden2]; ring

private lemma radial_jacobi_integral (m p d : ℕ) (hdm : d ≤ m) (hdp : d ≤ p) (n : ℤ)
    (hd : n.natAbs = d) :
    (∫ r in Ioi (0 : ℝ),
        2 * r * pfmRadial m n r * pfmRadial p n r / (1 + r ^ 2) ^ 2) =
      if m = p then
        (m.choose d : ℝ) / ((2 * (m : ℝ) + 1) * ((m + d).choose d : ℝ))
      else 0 := by
  let g : ℝ → ℝ := fun x ↦
    (-1 : ℝ) ^ (m + p) / (2 * 4 ^ d) *
      ((1 - x) ^ (d : ℝ) * (1 + x) ^ (d : ℝ) *
        (jacobiPoly ℝ (d : ℝ) (d : ℝ) (m - d)).eval x *
        (jacobiPoly ℝ (d : ℝ) (d : ℝ) (p - d)).eval x)
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      2 * r * pfmRadial m n r * pfmRadial p n r / (1 + r ^ 2) ^ 2 =
        (4 * r / (r ^ 2 + 1) ^ 2) • g (radialJacobiMap r) := fun r _ ↦ by
    have hden : r ^ 2 + 1 ≠ 0 := by positivity
    have h1r : 1 + r ^ 2 ≠ 0 := by positivity
    have hsign : (if 0 ≤ n then (-1 : ℝ) ^ d else 1) * (if 0 ≤ n then (-1 : ℝ) ^ d else 1) =
        1 := by
      split_ifs
      · rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
      · ring
    have h1sub : 1 - radialJacobiMap r = 2 / (r ^ 2 + 1) := by
      rw [radialJacobiMap]; field_simp [hden]; ring
    have h1add : 1 + radialJacobiMap r = 2 * r ^ 2 / (r ^ 2 + 1) := by
      rw [radialJacobiMap]; field_simp [hden]; ring
    have hweight : (1 - radialJacobiMap r) ^ (d : ℝ) * (1 + radialJacobiMap r) ^ (d : ℝ) =
        4 ^ d * (r ^ d / (1 + r ^ 2) ^ d) * (r ^ d / (1 + r ^ 2) ^ d) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, h1sub, h1add, ← mul_pow]
      have hbase : 2 / (r ^ 2 + 1) * (2 * r ^ 2 / (r ^ 2 + 1)) =
          4 * (r / (1 + r ^ 2)) * (r / (1 + r ^ 2)) := by
        field_simp [hden, h1r]; ring
      rw [hbase, mul_pow, mul_pow, div_pow]
    simp only [g, pfmRadial, hd, smul_eq_mul]
    rw [hweight, pow_add (-1 : ℝ) m p]
    have h4d : (4 : ℝ) ^ d ≠ 0 := by positivity
    have h1rd : (1 + r ^ 2) ^ d ≠ 0 := pow_ne_zero d h1r
    calc 2 * r *
          ((-1 : ℝ) ^ m * (if 0 ≤ n then (-1 : ℝ) ^ d else 1) * (r ^ d / (1 + r ^ 2) ^ d) *
            (jacobiPoly ℝ (d : ℝ) (d : ℝ) (m - d)).eval (radialJacobiMap r)) *
          ((-1 : ℝ) ^ p * (if 0 ≤ n then (-1 : ℝ) ^ d else 1) * (r ^ d / (1 + r ^ 2) ^ d) *
            (jacobiPoly ℝ (d : ℝ) (d : ℝ) (p - d)).eval (radialJacobiMap r)) /
          (1 + r ^ 2) ^ 2
        = 2 * r * (-1 : ℝ) ^ m * (-1 : ℝ) ^ p *
            ((if 0 ≤ n then (-1 : ℝ) ^ d else 1) * (if 0 ≤ n then (-1 : ℝ) ^ d else 1)) *
            (r ^ d / (1 + r ^ 2) ^ d) * (r ^ d / (1 + r ^ 2) ^ d) *
            (jacobiPoly ℝ (d : ℝ) (d : ℝ) (m - d)).eval (radialJacobiMap r) *
            (jacobiPoly ℝ (d : ℝ) (d : ℝ) (p - d)).eval (radialJacobiMap r) /
            (1 + r ^ 2) ^ 2 := by ring
      _ = 4 * r / (r ^ 2 + 1) ^ 2 *
            ((-1 : ℝ) ^ m * (-1 : ℝ) ^ p / (2 * 4 ^ d) *
              (4 ^ d * (r ^ d / (1 + r ^ 2) ^ d) * (r ^ d / (1 + r ^ 2) ^ d) *
                (jacobiPoly ℝ (d : ℝ) (d : ℝ) (m - d)).eval (radialJacobiMap r) *
                (jacobiPoly ℝ (d : ℝ) (d : ℝ) (p - d)).eval (radialJacobiMap r))) := by
          rw [hsign, mul_one]
          field_simp [hden, h1r, h4d, h1rd]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
      (fun r _ ↦ (hasDerivAt_radialJacobiMap r).hasDerivWithinAt) monotoneOn_radialJacobiMap g,
    image_radialJacobiMap_Ioi, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [g, intervalIntegral.integral_const_mul]
  have hd_gt : -1 < (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  by_cases hmp : m = p
  · subst hmp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsq_int :
        (∫ x in (-1 : ℝ)..1,
            (1 - x) ^ (d : ℝ) * (1 + x) ^ (d : ℝ) *
              (jacobiPoly ℝ (d : ℝ) (d : ℝ) (m - d)).eval x *
              (jacobiPoly ℝ (d : ℝ) (d : ℝ) (m - d)).eval x) =
          ∫ x in (-1 : ℝ)..1,
            (1 - x) ^ (d : ℝ) * (1 + x) ^ (d : ℝ) *
              ((jacobiPoly ℝ (d : ℝ) (d : ℝ) (m - d)).eval x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    rw [hsq_int, Polynomial.integral_jacobiPoly_sq hd_gt hd_gt (m - d) (Or.inr (by positivity))]
    have hsign_mm : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hpow2 : (2 : ℝ) ^ ((d : ℝ) + (d : ℝ) + 1) = 2 * 4 ^ d := by
      have hexp : (d : ℝ) + (d : ℝ) + 1 = ((2 * d + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_add, pow_one, pow_mul]; ring
    have hkd : ((m - d : ℕ) : ℝ) + (d : ℝ) = (m : ℝ) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hdm]
    have hlin : 2 * ((m - d : ℕ) : ℝ) + (d : ℝ) + (d : ℝ) + 1 = 2 * (m : ℝ) + 1 := by
      linear_combination 2 * hkd
    have hgam1 : Real.Gamma (((m - d : ℕ) : ℝ) + (d : ℝ) + 1) = (m.factorial : ℝ) := by
      rw [hkd, Real.Gamma_nat_eq_factorial]
    have hgam2 : Real.Gamma (((m - d : ℕ) : ℝ) + (d : ℝ) + (d : ℝ) + 1) =
        ((m + d).factorial : ℝ) := by
      have harg : ((m - d : ℕ) : ℝ) + (d : ℝ) + (d : ℝ) + 1 = ((m + d : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_add]; linear_combination hkd
      rw [harg, Real.Gamma_nat_eq_factorial]
    rw [hsign_mm, hpow2, hlin, hgam1, hgam2]
    have hnat : m.choose d * ((m + d).factorial * (m - d).factorial) =
        (m + d).choose d * (m.factorial * m.factorial) := by
      have hc1 : m.choose d * d.factorial * (m - d).factorial = m.factorial :=
        Nat.choose_mul_factorial_mul_factorial hdm
      have hc2 : (m + d).choose d * d.factorial * m.factorial = (m + d).factorial := by
        simpa [Nat.add_sub_cancel] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d m)
      calc m.choose d * ((m + d).factorial * (m - d).factorial)
          = m.choose d * (((m + d).choose d * d.factorial * m.factorial) * (m - d).factorial) := by
            rw [hc2]
        _ = (m + d).choose d * m.factorial * (m.choose d * d.factorial * (m - d).factorial) := by
            ring
        _ = (m + d).choose d * (m.factorial * m.factorial) := by rw [hc1]; ring
    have hnatR : (m.choose d : ℝ) * (((m + d).factorial : ℝ) * ((m - d).factorial : ℝ)) =
        ((m + d).choose d : ℝ) * ((m.factorial : ℝ) * (m.factorial : ℝ)) := by exact_mod_cast hnat
    have h4d_ne : (2 : ℝ) * 4 ^ d ≠ 0 := by positivity
    have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have hmd_fac : ((m + d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub_fac : ((m - d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_ne : ((m + d).choose d : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left d m)).ne'
    field_simp [h4d_ne, h2m1_ne, hmd_fac, hsub_fac, hch_ne]
    linear_combination -hnatR
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmp]
    have hne : m - d ≠ p - d := by omega
    rw [Polynomial.integral_jacobiPoly_mul_eq_zero hd_gt hd_gt hne, mul_zero]

/-- **Orthogonality of Poisson Fourier modes on $\mathcal{H}(\Omega)$**: for all `m, p : ℕ` and
`n, q : ℤ`,
$$\langle P_n^{-m}, P_q^{-p} \rangle_\Omega =
  \frac{\binom{m}{|n|} \, \delta_{m, p} \, \delta_{n, q}}{(2 m + 1) \binom{m + |n|}{|n|}}.$$ -/
theorem omegaPairing_pfmOmega (m p : ℕ) (n q : ℤ) :
    omegaPairing (pfmOmega m n) (pfmOmega p q) =
      if m = p ∧ n = q then
        (m.choose n.natAbs : ℂ) /
          ((2 * (m : ℂ) + 1) * ((m + n.natAbs).choose n.natAbs : ℂ))
      else 0 := by
  by_cases hnm : n.natAbs ≤ m
  · by_cases hpq : q.natAbs ≤ p
    · rw [omegaPairing_def, ← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target]
      let fRad : ℝ → ℂ := fun r ↦
        ((r * pfmRadial m n r * pfmRadial p q r *
          (Real.pi * (1 + r ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)
      let fAng : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * ((q - n : ℤ) : ℂ) * (θ : ℂ))
      have hcongr : ∀ x ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          x.1 • (((pfmOmega m n : C(OmegaDomain, ℂ))
              (ellHatC ((Complex.polarCoord.symm x : ℂ) : OnePoint ℂ))) *
            conj (((pfmOmega p q : C(OmegaDomain, ℂ))
              (ellHatC ((Complex.polarCoord.symm x : ℂ) : OnePoint ℂ)))) *
            (OnePoint.fubiniStudyDensity (Complex.polarCoord.symm x) : ℂ)) =
          fRad x.1 * fAng x.2 := by
        rintro ⟨r, θ⟩ ⟨hr, _⟩
        dsimp only at hr ⊢
        rw [mem_Ioi] at hr
        rw [pfmOmega_ellHatC_polarCoord hnm hr θ, pfmOmega_ellHatC_polarCoord hpq hr θ,
          OnePoint.fubiniStudyDensity_def, Complex.norm_polarCoord_symm, abs_of_pos hr,
          map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, map_neg,
          Complex.conj_I, neg_neg, map_intCast, Complex.conj_ofReal,
          Complex.real_smul]
        have hexp : Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)) = fAng θ := by
          rw [← Complex.exp_add]; simp only [fAng, Int.cast_sub]; congr 1; ring
        calc (r : ℂ) *
              (((pfmRadial m n r : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) *
                ((pfmRadial p q r : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))) *
                (((Real.pi * (1 + r ^ 2) ^ 2)⁻¹ : ℝ) : ℂ))
            = ((r : ℂ) * (pfmRadial m n r : ℂ) * (pfmRadial p q r : ℂ) *
                (((Real.pi * (1 + r ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)) *
                (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
                  Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))) := by ring
          _ = fRad r * fAng θ := by rw [hexp]; simp only [fRad]; push_cast; ring
      rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
        Measure.volume_eq_prod, setIntegral_prod_mul, angular_integral_exp (q - n)]
      by_cases hnq : n = q
      · subst hnq
        simp only [sub_self, ↓reduceIte, and_true]
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        have hrad_pull : (∫ r in Ioi (0 : ℝ), fRad r) * (2 * (Real.pi : ℂ)) =
            ((∫ r in Ioi (0 : ℝ),
              2 * r * pfmRadial m n r * pfmRadial p n r / (1 + r ^ 2) ^ 2 : ℝ) : ℂ) := by
          have hfRad_ofReal : (∫ r in Ioi (0 : ℝ), fRad r) =
              ((∫ r in Ioi (0 : ℝ),
                r * pfmRadial m n r * pfmRadial p n r *
                  (Real.pi * (1 + r ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := integral_ofReal
          have h2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
          rw [hfRad_ofReal, h2pi, ← Complex.ofReal_mul, ← integral_mul_const]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          field_simp [hpi]
        rw [hrad_pull, radial_jacobi_integral m p n.natAbs hnm hpq n rfl]
        split_ifs
        · push_cast; rfl
        · simp
      · have hqn : q - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnq)
        simp [hqn, hnq]
    · have hp_lt : p < q.natAbs := not_le.mp hpq
      rw [pfmOmega_eq_zero_of_lt hp_lt, omegaPairing_zero_right]
      symm; refine ite_eq_right_iff.mpr ?_
      rintro ⟨rfl, rfl⟩
      omega
  · have hm_lt : m < n.natAbs := not_le.mp hnm
    rw [pfmOmega_eq_zero_of_lt hm_lt, omegaPairing_zero_left]
    by_cases h : m = p ∧ n = q
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, Nat.choose_eq_zero_of_lt hm_lt]
      simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Distinct Poisson Fourier modes are orthogonal with respect to `omegaPairing`. -/
theorem omegaPairing_pfmOmega_of_ne {m p : ℕ} {n q : ℤ} (h : m ≠ p ∨ n ≠ q) :
    omegaPairing (pfmOmega m n) (pfmOmega p q) = 0 := by
  rw [omegaPairing_pfmOmega]
  split_ifs with hc
  · rcases h with hm | hn
    · exact absurd hc.1 hm
    · exact absurd hc.2 hn
  · rfl

/-- Squared Fubini–Study norm of the Poisson Fourier mode `pfmOmega m n`. -/
@[simp] theorem omegaPairing_pfmOmega_self (m : ℕ) (n : ℤ) :
    omegaPairing (pfmOmega m n) (pfmOmega m n) =
      (m.choose n.natAbs : ℂ) /
        ((2 * (m : ℂ) + 1) * ((m + n.natAbs).choose n.natAbs : ℂ)) := by
  rw [omegaPairing_pfmOmega, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]

/-- Every nontrivial Poisson Fourier mode (`|n| ≤ m`) has nonzero Fubini–Study self-pairing. -/
theorem omegaPairing_pfmOmega_self_ne_zero {m : ℕ} {n : ℤ} (hnm : n.natAbs ≤ m) :
    omegaPairing (pfmOmega m n) (pfmOmega m n) ≠ 0 := by
  rw [omegaPairing_pfmOmega_self]
  have hnum : (m.choose n.natAbs : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hnm).ne'
  have h2m1 : 2 * (m : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : (2 * (m : ℝ) + 1) ≠ 0)
  have hch : ((m + n.natAbs).choose n.natAbs : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  exact div_ne_zero hnum (mul_ne_zero h2m1 hch)

/-- Every Poisson Fourier mode `pfmOmega m n` with `|n| ≤ m` is nonzero in
`holomorphicFunctionsOmega`. -/
theorem pfmOmega_ne_zero {m : ℕ} {n : ℤ} (hnm : n.natAbs ≤ m) :
    pfmOmega m n ≠ 0 :=
  fun h0 ↦ omegaPairing_pfmOmega_self_ne_zero hnm (omegaPairing_self_eq_zero_iff.mpr h0)

/-- Characterization of vanishing Poisson Fourier modes: `pfmOmega m n = 0` iff `m < |n|`. -/
theorem pfmOmega_eq_zero_iff {m : ℕ} {n : ℤ} :
    pfmOmega m n = 0 ↔ m < n.natAbs :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦ pfmOmega_ne_zero hle h, pfmOmega_eq_zero_of_lt⟩

end

end Papers.arxiv_2312_12931

end
