module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Mathieu, Francois Schulz,
   "Invertibility preserving mappings onto finite $C^*$-algebras", arXiv:2301.00208,
   https://arxiv.org/abs/2301.00208v1, DOI: https://doi.org/10.4064/sm230101-27-3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00208.SpectralStates
public import Papers.arxiv_2301_00208.HarmonicTraceLog

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.SeparatingSpace

/-!
# Automatic Continuity, Bivariate Exponential Perturbations, and the Main Jordan Theorem

This module formalizes under standard Lean axioms the automatic continuity theorem, the bivariate
exponential perturbation expansion and trace-logarithm lemmas, the main theorem that every
surjective unital invertibility-preserving linear mapping from a unital complex Banach algebra onto
a unital finite $C^*$-algebra is a Jordan homomorphism, its faithful-family, spectrum-preserving,
simple-$C^*$, and principal-component / exponential-spectrum generalizations, and a concrete
noncommutative intended-domain witness on $\mathrm{M}_2(\mathbb{C})$.

## Main declarations

* Automatic continuity: `spectralRadius_map_le_nnnorm_of_preserves_exp`,
  `spectralRadius_map_le_norm_of_preserves_exp`,
  `continuous_of_surjective_preserves_exp_faithfulFamily`,
  `continuous_of_surjective_preserves_exp`,
  `continuous_of_surjective_isUnitalInvertibilityPreserving`.
* Exponential perturbation & Taylor jet: `expPerturb`, `expPerturbJet3`, `isUnit_expPerturb`,
  `differentiable_expPerturb`, `norm_expPerturb_sub_jet3_le`.
* Trace-logarithm bounds & Mercator series: `exp_traceLogAbs_le_norm`,
  `exp_traceLogAbs_expPerturb_le_norm`, `exists_radius_two_re_eq_trace_log_eq_neg_tsum`,
  `exists_separately_entire_and_radius_trace_log_expansion`, `traceLogAbs_expPerturb_eq_zero`,
  `trace_cfc_log_star_mul_expPerturb_eq_zero`,
  `eventually_trace_cfc_log_star_mul_expPerturb_eq_zero`.
* Main Jordan theorem: `trace_map_mul_sub_eq_zero`, `trace_cubic_coeff_eq_zero`,
  `trace_map_sq_mul_eq`, `isJordanHom_of_surjective_preserves_two_exp_faithfulFamily`,
  `isJordanHom_of_surjective_isUnitalInvertibilityPreserving`,
  `satisfiesKaplanskyAupetit_of_isFiniteCStarAlgebra`.
* Corollaries & $\mathrm{M}_2(\mathbb{C})$ witness: `isUnit_map_of_isJordanHom`,
  `isSpectrumPreserving_of_bijective_isJordanHom`, `isSpectralIsometry_of_bijective_isJordanHom`,
  `isJordanIso_of_surjective_isSpectrumPreserving_codomain`,
  `isJordanIso_of_surjective_isSpectrumPreserving_domain`,
  `continuous_of_surjective_isSpectrumPreserving_domain`,
  `isJordanHom_of_surjective_isSimpleCStarAlgebra`,
  `isJordanHom_of_surjective_maps_principalComponent`,
  `isJordanHom_of_surjective_spectrum_subset_exponentialSpectrum`, `cstarMatrixTranspose`,
  `cstarMatrix_finTwo_transpose_witness`.

## Source correspondence

* `main.tex` (`arXiv:2301.00208v1`): §1, §2, §3, and §4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ComplexOrder ENNReal NNReal Nat

namespace Papers.arxiv_2301_00208

/-! ### 1. Automatic Continuity via Spectral Radius Bounds and Separating Spaces -/

section AutomaticContinuity

section NormedTarget

variable {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormedRing A] [NormedAlgebra ℂ A]

/-- If a unital $\mathbb{C}$-linear mapping $T : B \to A$ from a unital complex Banach algebra $B$
into a unital normed $\mathbb{C}$-algebra $A$ maps every exponential $\exp(x)$ to a unit of $A$,
then $\rho(T x) \le \|x\|_+ \in \mathbb{R}_{\ge 0}^\infty$ for every $x \in B$. -/
theorem spectralRadius_map_le_nnnorm_of_preserves_exp {T : B →ₗ[ℂ] A} (h1 : T 1 = 1)
    (hexp : ∀ x : B, IsUnit (T (NormedSpace.exp x))) (x : B) :
    spectralRadius ℂ (T x) ≤ (‖x‖₊ : ℝ≥0∞) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  by_contra! hlt
  obtain ⟨w, hw⟩ :=
    NormedSpace.sub_smul_one_mem_range_exp (g := x) (c := μ) (by exact_mod_cast hlt)
  have hmap : T (NormedSpace.exp w) = -(algebraMap ℂ A μ - T x) := by
    rw [hw, map_sub, map_smul, h1, ← Algebra.algebraMap_eq_smul_one, neg_sub]
  have hu : IsUnit (algebraMap ℂ A μ - T x) := by
    have hu' := (hmap ▸ hexp w).neg; rwa [neg_neg] at hu'
  exact spectrum.mem_iff.mp hμ hu

/-- Real-valued spectral-radius domination $(\rho(T x)).\mathrm{toReal} \le \|x\|$ for any unital
$\mathbb{C}$-linear mapping $T : B \to A$ sending exponentials of the Banach algebra $B$ to units
of $A$ (without requiring $\|1_B\| = 1$). -/
theorem spectralRadius_map_le_norm_of_preserves_exp {T : B →ₗ[ℂ] A} (h1 : T 1 = 1)
    (hexp : ∀ x : B, IsUnit (T (NormedSpace.exp x))) (x : B) :
    (spectralRadius ℂ (T x)).toReal ≤ ‖x‖ :=
  (ENNReal.toReal_mono ENNReal.coe_ne_top
    (spectralRadius_map_le_nnnorm_of_preserves_exp h1 hexp x)).trans_eq (ENNReal.coe_toReal ‖x‖₊)

private lemma spectralRadius_sq_map_le_norm_sq_of_preserves_exp {T : B →ₗ[ℂ] A} (h1 : T 1 = 1)
    (hexp : ∀ x : B, IsUnit (T (NormedSpace.exp x))) (v : B) :
    (spectralRadius ℂ (T v ^ 2)).toReal ≤ ‖v‖ ^ 2 := by
  have hv_spec : ∀ z ∈ spectrum ℂ (T v), ‖z‖ ≤ ‖v‖ := fun z hz ↦ by
    have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (T v) := by
      rw [spectralRadius_eq_of_unital]; exact le_biSup (fun w : ℂ ↦ (‖w‖₊ : ℝ≥0∞)) hz
    exact_mod_cast hle.trans (spectralRadius_map_le_nnnorm_of_preserves_exp h1 hexp v)
  have hsq_nn : spectralRadius ℂ (T v ^ 2) ≤ (‖v‖₊ ^ 2 : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq μ zero_lt_two
    by_contra! hlt
    rw [← ENNReal.coe_pow] at hlt
    have hw_gt : ‖v‖ ^ 2 < ‖w‖ ^ 2 := by
      simpa [norm_pow] using (show (‖v‖ ^ 2 : ℝ) < ‖w ^ 2‖ by exact_mod_cast hlt)
    have hv_lt_w : ‖v‖ < ‖w‖ := by nlinarith [norm_nonneg v, norm_nonneg w]
    have hu1 : IsUnit (algebraMap ℂ A w - T v) :=
      not_not.mp (spectrum.mem_iff.not.mp fun hm ↦ (hv_spec w hm).not_gt hv_lt_w)
    have hu2' : IsUnit (algebraMap ℂ A (-w) - T v) :=
      not_not.mp (spectrum.mem_iff.not.mp fun hm ↦
        (hv_spec (-w) hm).not_gt (by simpa using hv_lt_w))
    have hu2 : IsUnit (algebraMap ℂ A w + T v) :=
      (show -(algebraMap ℂ A (-w) - T v) = algebraMap ℂ A w + T v by rw [map_neg]; abel) ▸ hu2'.neg
    have hprod :
        (algebraMap ℂ A w - T v) * (algebraMap ℂ A w + T v) = algebraMap ℂ A (w ^ 2) - T v ^ 2 := by
      rw [sub_mul, mul_add, mul_add, ← Algebra.commutes w (T v), ← map_mul, ← sq, ← sq]; abel
    exact spectrum.mem_iff.mp hμ (hprod ▸ hu1.mul hu2)
  exact (ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.coe_ne_top) hsq_nn).trans_eq
    (by rw [ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnNorm])

end NormedTarget

section CStarTarget

variable {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Automatic continuity under a faithful family of tracial states**: if $B$ is a unital complex
Banach algebra, $A$ is a unital $C^*$-algebra admitting a faithful family $\{\tau_i\}_{i \in \iota}$
of tracial states, and $T : B \to A$ is a surjective unital $\mathbb{C}$-linear mapping sending
every exponential $\exp(x)$ ($x \in B$) to an invertible element of $A$, then $T$ is continuous. -/
theorem continuous_of_surjective_preserves_exp_faithfulFamily
    {ι : Type*} {τ : ι → A →ₚ[ℂ] ℂ} (hτ : ∀ i, (τ i).IsTracialState)
    (hfaith : ∀ a : A, (∀ i, τ i (star a * a) = 0) → a = 0)
    {T : B →ₗ[ℂ] A} (hsurj : Function.Surjective T)
    (h1 : T 1 = 1) (hexp : ∀ x : B, IsUnit (T (NormedSpace.exp x))) : Continuous T := by
  rw [T.continuous_iff_separatingSpace_eq_bot, Submodule.eq_bot_iff]; intro c hc
  obtain ⟨x, hx0, hTx⟩ := (T.mem_separatingSpace_iff_exists_seq (y := c)).mp hc
  obtain ⟨u, hu⟩ := hsurj (star c)
  refine hfaith c fun i ↦ ?_
  let τL : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass (τ i)
  let P : ℂ → ℂ := fun ζ ↦ τ i ((star c + ζ • c) ^ 2)
  have hP_bound (ζ : ℂ) : ‖P ζ‖ ≤ ‖u‖ ^ 2 := by
    have hv_tend : Tendsto (fun n : ℕ ↦ ‖u + ζ • x n‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
      simpa using ((tendsto_const_nhds.add (hx0.const_smul ζ)).norm.pow 2)
    have hy_tend : Tendsto (fun n : ℕ ↦ ‖τ i (T (u + ζ • x n) ^ 2)‖) atTop (𝓝 ‖P ζ‖) := by
      have hlin (n : ℕ) : T (u + ζ • x n) = star c + ζ • (T ∘ x) n := by
        rw [map_add, hu, map_smul, Function.comp_apply]
      simp_rw [hlin]
      exact ((continuous_norm.comp (τL.continuous.comp (continuous_pow 2))).tendsto
        (star c + ζ • c)).comp (tendsto_const_nhds.add (hTx.const_smul ζ))
    exact le_of_tendsto_of_tendsto hy_tend hv_tend (Eventually.of_forall fun n ↦
      (norm_tracialState_apply_le_spectralRadius (hτ i) (T (u + ζ • x n) ^ 2)).trans
        (spectralRadius_sq_map_le_norm_sq_of_preserves_exp h1 hexp (u + ζ • x n)))
  have hP_eq (ζ : ℂ) :
      P ζ = τ i (star c ^ 2) + (2 * ζ) * τ i (star c * c) + ζ ^ 2 * τ i (c ^ 2) := by
    have hexp_sq :
        (star c + ζ • c) ^ 2 = star c ^ 2 + ζ • (star c * c + c * star c) + (ζ ^ 2) • c ^ 2 := by
      rw [sq, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
        ← sq, ← sq, ← sq, smul_add]; abel
    change τ i ((star c + ζ • c) ^ 2) = _
    rw [hexp_sq, map_add, map_add, map_smul, map_smul, map_add, (hτ i).map_mul_comm c (star c),
      smul_eq_mul, smul_eq_mul]; ring
  have hP_diff : Differentiable ℂ P := by rw [funext hP_eq]; fun_prop
  have hP_bdd : Bornology.IsBounded (Set.range P) :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨‖u‖ ^ 2, by
      rintro _ ⟨ζ, rfl⟩; simpa [Metric.mem_closedBall] using hP_bound ζ⟩
  have hconst : P 1 = P (-1) := hP_diff.apply_eq_apply_of_bounded hP_bdd 1 (-1)
  rw [hP_eq 1, hP_eq (-1)] at hconst
  exact (mul_eq_zero.mp (show (4 : ℂ) * τ i (star c * c) = 0 by linear_combination hconst)
    ).resolve_left (by norm_num)

/-- Automatic continuity for surjective unital mappings preserving invertible exponentials onto a
finite $C^*$-algebra. -/
theorem continuous_of_surjective_preserves_exp (hA : IsFiniteCStarAlgebra A) {T : B →ₗ[ℂ] A}
    (hsurj : Function.Surjective T) (h1 : T 1 = 1)
    (hexp : ∀ x : B, IsUnit (T (NormedSpace.exp x))) : Continuous T := by
  obtain ⟨τ, hτ, hfaith⟩ := hA
  exact continuous_of_surjective_preserves_exp_faithfulFamily (ι := Unit) (τ := fun _ ↦ τ)
    (fun _ ↦ hτ) (fun a ha ↦ hfaith a (ha ())) hsurj h1 hexp

/-- Every surjective unital invertibility-preserving $\mathbb{C}$-linear mapping from a unital
complex Banach algebra onto a finite unital $C^*$-algebra is automatically continuous. -/
theorem continuous_of_surjective_isUnitalInvertibilityPreserving (hA : IsFiniteCStarAlgebra A)
    {T : B →ₗ[ℂ] A} (hsurj : Function.Surjective T) (hT : T.IsUnitalInvertibilityPreserving) :
    Continuous T := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  exact continuous_of_surjective_preserves_exp hA hsurj hT.map_one
    fun x ↦ hT.isUnit_map (NormedSpace.isUnit_exp x)

end CStarTarget

end AutomaticContinuity

/-! ### 2. Bivariate Exponential Perturbation, Series Expansion, and Trace-Logarithm Lemmas -/

section ExponentialPerturbation

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add3_le _ _ _) le_rfl)

/-- The bivariate exponential perturbation
$g(z, w) = T(e^{z a} e^{w b}) e^{-z T a} e^{-w T b}$ associated with a linear mapping $T : B \to A$
and elements $a, b \in B$. -/
def expPerturb {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedRing A] [NormedAlgebra ℂ A]
    (T : B →ₗ[ℂ] A) (a b : B) (z w : ℂ) : A :=
  T (NormedSpace.exp (z • a) * NormedSpace.exp (w • b)) *
    NormedSpace.exp (-(z • T a)) * NormedSpace.exp (-(w • T b))

/-- Definitional unfolding of `expPerturb`. -/
theorem expPerturb_def {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedRing A] [NormedAlgebra ℂ A]
    (T : B →ₗ[ℂ] A) (a b : B) (z w : ℂ) :
    expPerturb T a b z w =
      T (NormedSpace.exp (z • a) * NormedSpace.exp (w • b)) *
        NormedSpace.exp (-(z • T a)) * NormedSpace.exp (-(w • T b)) := rfl

/-- When $T 1 = 1$, the perturbation `expPerturb T a b` evaluates to $1$ at $(0, 0)$. -/
@[simp, grind =]
theorem expPerturb_zero_zero {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedRing A] [NormedAlgebra ℂ A]
    {T : B →ₗ[ℂ] A} (h1 : T 1 = 1) (a b : B) :
    expPerturb T a b 0 0 = 1 := by simp [expPerturb, h1]

private def expPerturbQuad {B A : Type*} [Ring B] [Module ℂ B] [Ring A] [Module ℂ A]
    (T : B →ₗ[ℂ] A) (a b : B) (z w : ℂ) : A :=
  (z ^ 2 / 2) • (T (a ^ 2) - T a ^ 2) + (w ^ 2 / 2) • (T (b ^ 2) - T b ^ 2) +
    (z * w) • (T (a * b) - T b * T a)

private def expPerturbCubic {B A : Type*} [Ring B] [Module ℂ B] [Ring A] [Module ℂ A]
    (T : B →ₗ[ℂ] A) (a b : B) (z w : ℂ) : A :=
  (z ^ 3 / 6) • (T (a ^ 3) + (2 : ℂ) • T a ^ 3 - (3 : ℂ) • (T (a ^ 2) * T a)) +
    (z ^ 2 * w / 2) • (T (a ^ 2 * b) + T a ^ 2 * T b + T b * T a ^ 2 -
      T (a ^ 2) * T b - (2 : ℂ) • (T (a * b) * T a)) +
    (z * w ^ 2 / 2) • (T (a * b ^ 2) + (2 : ℂ) • (T b * T a * T b) -
      (2 : ℂ) • (T (a * b) * T b) - T (b ^ 2) * T a) +
    (w ^ 3 / 6) • (T (b ^ 3) + (2 : ℂ) • T b ^ 3 - (3 : ℂ) • (T (b ^ 2) * T b))

/-- The degree-$3$ bivariate Taylor polynomial of `expPerturb T a b z w` at $(0, 0)$. -/
def expPerturbJet3 {B A : Type*} [Ring B] [Module ℂ B] [Ring A] [Module ℂ A]
    (T : B →ₗ[ℂ] A) (a b : B) (z w : ℂ) : A :=
  1 + (z ^ 2 / 2) • (T (a ^ 2) - T a ^ 2) + (w ^ 2 / 2) • (T (b ^ 2) - T b ^ 2) +
    (z * w) • (T (a * b) - T b * T a) +
    (z ^ 3 / 6) • (T (a ^ 3) + (2 : ℂ) • T a ^ 3 - (3 : ℂ) • (T (a ^ 2) * T a)) +
    (z ^ 2 * w / 2) • (T (a ^ 2 * b) + T a ^ 2 * T b + T b * T a ^ 2 -
      T (a ^ 2) * T b - (2 : ℂ) • (T (a * b) * T a)) +
    (z * w ^ 2 / 2) • (T (a * b ^ 2) + (2 : ℂ) • (T b * T a * T b) -
      (2 : ℂ) • (T (a * b) * T b) - T (b ^ 2) * T a) +
    (w ^ 3 / 6) • (T (b ^ 3) + (2 : ℂ) • T b ^ 3 - (3 : ℂ) • (T (b ^ 2) * T b))

/-- Definitional unfolding of `expPerturbJet3`. -/
theorem expPerturbJet3_def {B A : Type*} [Ring B] [Module ℂ B] [Ring A] [Module ℂ A]
    (T : B →ₗ[ℂ] A) (a b : B) (z w : ℂ) :
    expPerturbJet3 T a b z w =
      1 + (z ^ 2 / 2) • (T (a ^ 2) - T a ^ 2) + (w ^ 2 / 2) • (T (b ^ 2) - T b ^ 2) +
        (z * w) • (T (a * b) - T b * T a) +
        (z ^ 3 / 6) • (T (a ^ 3) + (2 : ℂ) • T a ^ 3 - (3 : ℂ) • (T (a ^ 2) * T a)) +
        (z ^ 2 * w / 2) • (T (a ^ 2 * b) + T a ^ 2 * T b + T b * T a ^ 2 -
          T (a ^ 2) * T b - (2 : ℂ) • (T (a * b) * T a)) +
        (z * w ^ 2 / 2) • (T (a * b ^ 2) + (2 : ℂ) • (T b * T a * T b) -
          (2 : ℂ) • (T (a * b) * T b) - T (b ^ 2) * T a) +
        (w ^ 3 / 6) • (T (b ^ 3) + (2 : ℂ) • T b ^ 3 - (3 : ℂ) • (T (b ^ 2) * T b)) := rfl

private lemma expPerturbJet3_eq_one_add {B A : Type*} [Ring B] [Module ℂ B] [Ring A] [Module ℂ A]
    (T : B →ₗ[ℂ] A) (a b : B) (z w : ℂ) :
    expPerturbJet3 T a b z w = 1 + expPerturbQuad T a b z w + expPerturbCubic T a b z w := by
  simp only [expPerturbJet3, expPerturbQuad, expPerturbCubic]; abel

private lemma expPerturbQuad_smul {B A : Type*} [Ring B] [Module ℂ B] [Ring A] [Algebra ℂ A]
    (T : B →ₗ[ℂ] A) (a b : B) (t z w : ℂ) :
    expPerturbQuad T a b (t * z) (t * w) = (t ^ 2) • expPerturbQuad T a b z w := by
  simp only [expPerturbQuad, smul_add, smul_smul]
  congr 1; · congr 1 <;> (congr 1; ring)
  · congr 1; ring

private lemma expPerturbCubic_smul {B A : Type*} [Ring B] [Module ℂ B] [Ring A] [Algebra ℂ A]
    (T : B →ₗ[ℂ] A) (a b : B) (t z w : ℂ) :
    expPerturbCubic T a b (t * z) (t * w) = (t ^ 3) • expPerturbCubic T a b z w := by
  simp only [expPerturbCubic, smul_add, smul_smul]
  congr 1
  · congr 1; · congr 1 <;> (congr 1; ring)
    · congr 1; ring
  · congr 1; ring

/-! #### Quartic Taylor remainder bound on the bidisc $\|z\| \le 1$, $\|w\| \le 1$ -/

private def IsHomogBound {E : Type*} [Norm E] (d : ℕ) (f : ℂ → ℂ → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖f z w‖ ≤ C * (‖z‖ + ‖w‖) ^ d

private lemma IsHomogBound.add {E : Type*} [SeminormedAddCommGroup E] {d : ℕ} {f g : ℂ → ℂ → E}
    (hf : IsHomogBound d f) (hg : IsHomogBound d g) : IsHomogBound d (fun z w ↦ f z w + g z w) := by
  obtain ⟨C₁, hC₁, hf⟩ := hf; obtain ⟨C₂, hC₂, hg⟩ := hg
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun z w hz hw ↦ (norm_add_le _ _).trans
    ((add_le_add (hf z w hz hw) (hg z w hz hw)).trans_eq (by ring))⟩

private lemma IsHomogBound.neg {E : Type*} [SeminormedAddCommGroup E] {d : ℕ} {f : ℂ → ℂ → E}
    (hf : IsHomogBound d f) : IsHomogBound d (fun z w ↦ -f z w) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun z w hz hw ↦ (norm_neg _).trans_le (hf z w hz hw)⟩

private lemma IsHomogBound.sub {E : Type*} [SeminormedAddCommGroup E] {d : ℕ} {f g : ℂ → ℂ → E}
    (hf : IsHomogBound d f) (hg : IsHomogBound d g) : IsHomogBound d (fun z w ↦ f z w - g z w) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma IsHomogBound.clm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] {d : ℕ} (L : E →L[ℂ] F) {f : ℂ → ℂ → E}
    (hf : IsHomogBound d f) : IsHomogBound d (fun z w ↦ L (f z w)) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨‖L‖ * C, mul_nonneg (norm_nonneg L) hC, fun z w hz hw ↦ (L.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hf z w hz hw) (norm_nonneg L)).trans_eq (by ring))⟩

private lemma IsHomogBound.mul {E : Type*} [SeminormedRing E] {d₁ d₂ : ℕ} {f g : ℂ → ℂ → E}
    (hf : IsHomogBound d₁ f) (hg : IsHomogBound d₂ g) :
    IsHomogBound (d₁ + d₂) (fun z w ↦ f z w * g z w) := by
  obtain ⟨C₁, hC₁, hf⟩ := hf; obtain ⟨C₂, hC₂, hg⟩ := hg
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun z w hz hw ↦ (norm_mul_le _ _).trans ?_⟩
  exact (mul_le_mul (hf z w hz hw) (hg z w hz hw) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [pow_add]; ring)

private lemma IsHomogBound.mono_deg {E : Type*} [Norm E] {d₁ d₂ : ℕ} (hd : d₂ ≤ d₁)
    {f : ℂ → ℂ → E} (hf : IsHomogBound d₁ f) : IsHomogBound d₂ f := by
  obtain ⟨C, hC, hf⟩ := hf
  let k : ℕ := d₁ - d₂
  have hk : d₁ = k + d₂ := (Nat.sub_add_cancel hd).symm
  refine ⟨C * (2 : ℝ) ^ k, by positivity, fun z w hz hw ↦ (hf z w hz hw).trans ?_⟩
  have hs2 : ‖z‖ + ‖w‖ ≤ 2 := by linarith
  have hpow : (‖z‖ + ‖w‖) ^ d₁ ≤ (2 : ℝ) ^ k * (‖z‖ + ‖w‖) ^ d₂ := by
    rw [hk, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs2 k) (by positivity)
  exact (mul_le_mul_of_nonneg_left hpow hC).trans_eq (by ring)

private lemma IsHomogBound.mul_sub_mul {E : Type*} [NormedRing E] {f₁ g₁ f₂ g₂ : ℂ → ℂ → E}
    (hf₂ : IsHomogBound 0 f₂) (hg₁ : IsHomogBound 0 g₁)
    (hd₁ : IsHomogBound 4 (fun z w ↦ f₁ z w - g₁ z w))
    (hd₂ : IsHomogBound 4 (fun z w ↦ f₂ z w - g₂ z w)) :
    IsHomogBound 4 (fun z w ↦ f₁ z w * f₂ z w - g₁ z w * g₂ z w) := by
  have heq : (fun z w ↦ f₁ z w * f₂ z w - g₁ z w * g₂ z w) =
      fun z w ↦ (f₁ z w - g₁ z w) * f₂ z w + g₁ z w * (f₂ z w - g₂ z w) :=
    funext fun _ ↦ funext fun _ ↦ by noncomm_ring
  rw [heq]; exact (hd₁.mul hf₂).add (by simpa using hg₁.mul hd₂)

private lemma isHomogBound_smul_monom {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (X : E) (i j : ℕ) (c : ℂ) : IsHomogBound (i + j) (fun z w ↦ (c * z ^ i * w ^ j) • X) := by
  refine ⟨‖c‖ * ‖X‖, by positivity, fun z w _ _ ↦ ?_⟩
  rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_pow, pow_add]
  have hp : ‖z‖ ^ i * ‖w‖ ^ j ≤ (‖z‖ + ‖w‖) ^ i * (‖z‖ + ‖w‖) ^ j := mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_right (norm_nonneg w)) i)
    (pow_le_pow_left₀ (norm_nonneg w) (le_add_of_nonneg_left (norm_nonneg z)) j)
    (by positivity) (by positivity)
  calc ‖c‖ * ‖z‖ ^ i * ‖w‖ ^ j * ‖X‖ = (‖c‖ * ‖X‖) * (‖z‖ ^ i * ‖w‖ ^ j) := by ring
    _ ≤ (‖c‖ * ‖X‖) * ((‖z‖ + ‖w‖) ^ i * (‖z‖ + ‖w‖) ^ j) := by gcongr

private lemma isHomogBound_quad_form {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (X Y Z : E) :
    IsHomogBound 2 (fun z w : ℂ ↦ (z ^ 2 / 2) • X + (w ^ 2 / 2) • Y + (z * w) • Z) := by
  have heq : (fun z w : ℂ ↦ (z ^ 2 / 2) • X + (w ^ 2 / 2) • Y + (z * w) • Z) =
      fun z w ↦ ((2⁻¹ : ℂ) * z ^ 2 * w ^ 0) • X + ((2⁻¹ : ℂ) * z ^ 0 * w ^ 2) • Y +
        ((1 : ℂ) * z ^ 1 * w ^ 1) • Z := by ext z w; simp only [pow_zero, pow_one]; module
  rw [heq]
  exact ((isHomogBound_smul_monom X 2 0 2⁻¹).add (isHomogBound_smul_monom Y 0 2 2⁻¹)).add
    (isHomogBound_smul_monom Z 1 1 1)

private lemma isHomogBound_cubic_form {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (X₁ X₂ X₃ X₄ : E) : IsHomogBound 3 (fun z w : ℂ ↦
      (z ^ 3 / 6) • X₁ + (z ^ 2 * w / 2) • X₂ + (z * w ^ 2 / 2) • X₃ + (w ^ 3 / 6) • X₄) := by
  have heq : (fun z w : ℂ ↦
      (z ^ 3 / 6) • X₁ + (z ^ 2 * w / 2) • X₂ + (z * w ^ 2 / 2) • X₃ + (w ^ 3 / 6) • X₄) =
      fun z w ↦ ((6⁻¹ : ℂ) * z ^ 3 * w ^ 0) • X₁ + ((2⁻¹ : ℂ) * z ^ 2 * w ^ 1) • X₂ +
        ((2⁻¹ : ℂ) * z ^ 1 * w ^ 2) • X₃ + ((6⁻¹ : ℂ) * z ^ 0 * w ^ 3) • X₄ := by
    ext z w; simp only [pow_zero, pow_one]; module
  rw [heq]
  exact (((isHomogBound_smul_monom X₁ 3 0 6⁻¹).add (isHomogBound_smul_monom X₂ 2 1 2⁻¹)).add
    (isHomogBound_smul_monom X₃ 1 2 2⁻¹)).add (isHomogBound_smul_monom X₄ 0 3 6⁻¹)

private lemma IsHomogBound.swap {E : Type*} [Norm E] {d : ℕ} {f : ℂ → ℂ → E}
    (hf : IsHomogBound d f) : IsHomogBound d (fun z w ↦ f w z) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun z w hz hw ↦ by simpa only [add_comm ‖w‖ ‖z‖] using hf w z hw hz⟩

private lemma norm_exp_le_max_norm_one_mul_exp {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (x : E) : ‖NormedSpace.exp x‖ ≤ max ‖(1 : E)‖ 1 * Real.exp ‖x‖ := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℂ E
  refine TauCeti.norm_exp_le_mul_exp_of_norm_pow_le fun n ↦ ?_
  cases n with
  | zero => rw [pow_zero, pow_zero, mul_one]; exact le_max_left _ _
  | succ m =>
    refine (norm_pow_le' x m.succ_pos).trans ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_right ‖(1 : E)‖ 1) (pow_nonneg (norm_nonneg x) (m + 1))

private def expJet3 {E : Type*} [Ring E] [Module ℂ E] (x : E) (z : ℂ) : E :=
  1 + z • x + (z ^ 2 / 2) • x ^ 2 + (z ^ 3 / 6) • x ^ 3

private lemma isHomogBound_exp_fst {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] (x : E) :
    IsHomogBound 0 (fun z _ : ℂ ↦ NormedSpace.exp (z • x)) :=
  ⟨max ‖(1 : E)‖ 1 * Real.exp ‖x‖, by positivity, fun z _ hz _ ↦ by
    simpa [pow_zero, mul_one] using (norm_exp_le_max_norm_one_mul_exp (z • x)).trans <| by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg x) hz)) (by positivity)⟩

private lemma isHomogBound_exp_snd {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] (x : E) :
    IsHomogBound 0 (fun _ w : ℂ ↦ NormedSpace.exp (w • x)) := (isHomogBound_exp_fst x).swap

private lemma isHomogBound_expJet3_fst {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] (x : E) :
    IsHomogBound 0 (fun z _ : ℂ ↦ expJet3 x z) :=
  ⟨‖(1 : E)‖ + ‖x‖ + ‖x ^ 2‖ + ‖x ^ 3‖, by positivity, fun z _ hz _ ↦ by
    have hz2 : ‖z ^ 2 / (2 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      linarith [pow_le_one₀ (norm_nonneg z) hz (n := 2)]
    have hz3 : ‖z ^ 3 / (6 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
      linarith [pow_le_one₀ (norm_nonneg z) hz (n := 3)]
    dsimp only; rw [pow_zero, mul_one, expJet3]
    refine (norm_add4_le _ _ _ _).trans ?_
    simp only [norm_smul]
    calc ‖(1 : E)‖ + ‖z‖ * ‖x‖ + ‖z ^ 2 / 2‖ * ‖x ^ 2‖ + ‖z ^ 3 / 6‖ * ‖x ^ 3‖
        ≤ ‖(1 : E)‖ + 1 * ‖x‖ + 1 * ‖x ^ 2‖ + 1 * ‖x ^ 3‖ := by gcongr
      _ = ‖(1 : E)‖ + ‖x‖ + ‖x ^ 2‖ + ‖x ^ 3‖ := by ring⟩

private lemma isHomogBound_expJet3_snd {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] (x : E) :
    IsHomogBound 0 (fun _ w : ℂ ↦ expJet3 x w) := (isHomogBound_expJet3_fst x).swap

private lemma isHomogBound_exp_sub_jet3_fst {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] (x : E) :
    IsHomogBound 4 (fun z _ : ℂ ↦ NormedSpace.exp (z • x) - expJet3 x z) := by
  refine ⟨‖x‖ ^ 4 * Real.exp ‖x‖, by positivity, fun z w hz _ ↦ ?_⟩
  have hsplit := (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • x)).sum_add_tsum_nat_add 4
  have hjet : (∑ n ∈ Finset.range 4, (n !⁻¹ : ℂ) • (z • x) ^ n) = expJet3 x z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, smul_pow, smul_smul, expJet3]
    norm_num [div_eq_mul_inv, mul_comm]
  dsimp only; rw [congrFun (NormedSpace.exp_eq_tsum ℂ) (z • x), ← hsplit, hjet, add_sub_cancel_left]
  have htail_norm : Summable (fun k : ℕ ↦ ‖((k + 4)!⁻¹ : ℂ) • (z • x) ^ (k + 4)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (z • x)).comp_injective (add_left_injective 4)
  have hexp_sum : HasSum (fun k : ℕ ↦ (k !⁻¹ : ℝ) * ‖x‖ ^ k) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  have hterm_le (k : ℕ) : ‖((k + 4)!⁻¹ : ℂ) • (z • x) ^ (k + 4)‖ ≤
      (‖x‖ ^ 4 * ‖z‖ ^ 4) * ((k !⁻¹ : ℝ) * ‖x‖ ^ k) := by
    rw [smul_pow, smul_smul, norm_smul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    have hpow_x : ‖x ^ (k + 4)‖ ≤ ‖x‖ ^ (k + 4) := norm_pow_le' x (by omega)
    have hpow_z : ‖z‖ ^ (k + 4) ≤ ‖z‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg z) hz (by omega)
    have hfac : ((k + 4)! : ℝ)⁻¹ ≤ (k ! : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k 4))
    calc ((k + 4)! : ℝ)⁻¹ * ‖z‖ ^ (k + 4) * ‖x ^ (k + 4)‖
        ≤ (k ! : ℝ)⁻¹ * ‖z‖ ^ 4 * ‖x‖ ^ (k + 4) := by gcongr
      _ = (‖x‖ ^ 4 * ‖z‖ ^ 4) * ((k !⁻¹ : ℝ) * ‖x‖ ^ k) := by rw [pow_add ‖x‖ k 4]; ring
  have hz4 : ‖z‖ ^ 4 ≤ (‖z‖ + ‖w‖) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_right (norm_nonneg w)) 4
  have hts : (∑' k : ℕ, (‖x‖ ^ 4 * ‖z‖ ^ 4) * ((k !⁻¹ : ℝ) * ‖x‖ ^ k)) =
      (‖x‖ ^ 4 * Real.exp ‖x‖) * ‖z‖ ^ 4 := by rw [tsum_mul_left, hexp_sum.tsum_eq]; ring
  exact (norm_tsum_le_tsum_norm htail_norm).trans ((htail_norm.tsum_le_tsum hterm_le
    (hexp_sum.summable.mul_left _)).trans (hts.trans_le
      (mul_le_mul_of_nonneg_left hz4 (by positivity))))

private lemma isHomogBound_exp_sub_jet3_snd {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] (x : E) :
    IsHomogBound 4 (fun _ w : ℂ ↦ NormedSpace.exp (w • x) - expJet3 x w) :=
  (isHomogBound_exp_sub_jet3_fst x).swap

private def expProdLin {E : Type*} [Add E] [SMul ℂ E] (x y : E) (z w : ℂ) : E := z • x + w • y

private def expProdQuad {E : Type*} [Ring E] [Module ℂ E] (x y : E) (z w : ℂ) : E :=
  (z ^ 2 / 2) • x ^ 2 + (w ^ 2 / 2) • y ^ 2 + (z * w) • (x * y)

private def expProdCubic {E : Type*} [Ring E] [Module ℂ E] (x y : E) (z w : ℂ) : E :=
  (z ^ 3 / 6) • x ^ 3 + (z ^ 2 * w / 2) • (x ^ 2 * y) +
    (z * w ^ 2 / 2) • (x * y ^ 2) + (w ^ 3 / 6) • y ^ 3

private def expProdDegLe3 {E : Type*} [Ring E] [Module ℂ E] (x y : E) (z w : ℂ) : E :=
  1 + expProdLin x y z w + expProdQuad x y z w + expProdCubic x y z w

private def expProdDegGe4 {E : Type*} [Ring E] [Module ℂ E] (x y : E) (z w : ℂ) : E :=
  (z ^ 3 * w / 6) • (x ^ 3 * y) + (z ^ 2 * w ^ 2 / 4) • (x ^ 2 * y ^ 2) +
    (z * w ^ 3 / 6) • (x * y ^ 3) + (z ^ 3 * w ^ 2 / 12) • (x ^ 3 * y ^ 2) +
    (z ^ 2 * w ^ 3 / 12) • (x ^ 2 * y ^ 3) + (z ^ 3 * w ^ 3 / 36) • (x ^ 3 * y ^ 3)

private lemma expJet3_mul_eq {E : Type*} [Ring E] [Algebra ℂ E] (x y : E) (z w : ℂ) :
    expJet3 x z * expJet3 y w = expProdDegLe3 x y z w + expProdDegGe4 x y z w := by
  simp only [expJet3, expProdDegLe3, expProdLin, expProdQuad, expProdCubic, expProdDegGe4,
    add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

private lemma isHomogBound_expProdDegGe4 {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (x y : E) : IsHomogBound 4 (expProdDegGe4 x y) := by
  have hm (X : E) (i j : ℕ) (c : ℂ) (hij : 4 ≤ i + j) :
      IsHomogBound 4 (fun z w ↦ (c * z ^ i * w ^ j) • X) :=
    (isHomogBound_smul_monom X i j c).mono_deg hij
  have heq : expProdDegGe4 x y = fun z w ↦
      ((6⁻¹ : ℂ) * z ^ 3 * w ^ 1) • (x ^ 3 * y) + ((4⁻¹ : ℂ) * z ^ 2 * w ^ 2) • (x ^ 2 * y ^ 2) +
      ((6⁻¹ : ℂ) * z ^ 1 * w ^ 3) • (x * y ^ 3) + ((12⁻¹ : ℂ) * z ^ 3 * w ^ 2) • (x ^ 3 * y ^ 2) +
      ((12⁻¹ : ℂ) * z ^ 2 * w ^ 3) • (x ^ 2 * y ^ 3) +
      ((36⁻¹ : ℂ) * z ^ 3 * w ^ 3) • (x ^ 3 * y ^ 3) := by
    ext z w; simp only [expProdDegGe4, pow_one]; module
  rw [heq]
  exact (((((hm _ 3 1 _ (by omega)).add (hm _ 2 2 _ (by omega))).add
    (hm _ 1 3 _ (by omega))).add (hm _ 3 2 _ (by omega))).add (hm _ 2 3 _ (by omega))).add
    (hm _ 3 3 _ (by omega))

private lemma degLe3_mul_decomp {A : Type*} [Ring A] (L₁ P₂ P₃ R₂ R₃ : A) :
    (1 + L₁ + P₂ + P₃) * (1 - L₁ + R₂ - R₃) = 1 + (P₂ + R₂ - L₁ * L₁) +
      (P₃ - R₃ + L₁ * R₂ - P₂ * L₁) + (-(L₁ * R₃) + P₂ * (R₂ - R₃) + P₃ * (-L₁ + R₂ - R₃)) := by
  noncomm_ring

private lemma map_expProdDegLe3_mul_eq {B A : Type*} [Ring B] [Algebra ℂ B] [Ring A] [Algebra ℂ A]
    {T : B →ₗ[ℂ] A} (h1 : T 1 = 1) (a b : B) (z w : ℂ) :
    T (expProdDegLe3 a b z w) * expProdDegLe3 (-T a) (-T b) z w = expPerturbJet3 T a b z w +
      (-(expProdLin (T a) (T b) z w * expProdCubic (T a) (T b) z w) +
        T (expProdQuad a b z w) * (expProdQuad (T a) (T b) z w - expProdCubic (T a) (T b) z w) +
        T (expProdCubic a b z w) * (-expProdLin (T a) (T b) z w + expProdQuad (T a) (T b) z w -
          expProdCubic (T a) (T b) z w)) := by
  have hT_lhs : T (expProdDegLe3 a b z w) =
      1 + expProdLin (T a) (T b) z w + T (expProdQuad a b z w) + T (expProdCubic a b z w) := by
    simp only [expProdDegLe3, expProdLin, map_add, map_smul, h1]
  have h_rhs : expProdDegLe3 (-T a) (-T b) z w =
      1 - expProdLin (T a) (T b) z w + expProdQuad (T a) (T b) z w -
        expProdCubic (T a) (T b) z w := by
    have hn3 (u : A) : (-u) ^ 3 = -(u ^ 3) := by rw [pow_three, pow_three]; noncomm_ring
    simp only [expProdDegLe3, expProdLin, expProdQuad, expProdCubic, hn3, neg_sq,
      mul_neg, neg_mul, smul_neg]; abel
  have hquad : T (expProdQuad a b z w) + expProdQuad (T a) (T b) z w -
      expProdLin (T a) (T b) z w * expProdLin (T a) (T b) z w = expPerturbQuad T a b z w := by
    simp only [expProdQuad, expProdLin, expPerturbQuad, map_add, map_smul, add_mul, mul_add,
      smul_mul_smul_comm, ← sq (T a), ← sq (T b)]; module
  have hcubic : T (expProdCubic a b z w) - expProdCubic (T a) (T b) z w +
      expProdLin (T a) (T b) z w * expProdQuad (T a) (T b) z w -
      T (expProdQuad a b z w) * expProdLin (T a) (T b) z w = expPerturbCubic T a b z w := by
    simp only [expProdCubic, expProdLin, expProdQuad, expPerturbCubic, map_add, map_smul,
      add_mul, mul_add, smul_mul_smul_comm]
    rw [show T a * T a ^ 2 = T a ^ 3 by rw [pow_three, sq],
      show T b * T b ^ 2 = T b ^ 3 by rw [pow_three, sq],
      show T b * (T a * T b) = T b * T a * T b from (mul_assoc _ _ _).symm,
      show T a * (T a * T b) = T a ^ 2 * T b by rw [← mul_assoc, ← sq]]; module
  rw [hT_lhs, h_rhs, degLe3_mul_decomp, hquad, hcubic, ← expPerturbJet3_eq_one_add]

section BanachPerturb

variable {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Whenever $T$ maps every product $\exp(x) \exp(y)$ to a unit of $A$, `expPerturb T a b z w` is a
unit of $A$ for all $a, b \in B$ and $z, w \in \mathbb{C}$. -/
theorem isUnit_expPerturb {T : B →ₗ[ℂ] A}
    (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    (a b : B) (z w : ℂ) : IsUnit (expPerturb T a b z w) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact ((hexp2 (z • a) (w • b)).mul (NormedSpace.isUnit_exp _)).mul (NormedSpace.isUnit_exp _)

variable [CompleteSpace B]

/-- When $T : B \to A$ is continuous, $(z, w) \mapsto \mathrm{expPerturb}\,T\,a\,b\,z\,w$ is jointly
complex-differentiable on $\mathbb{C} \times \mathbb{C}$. -/
theorem differentiable_expPerturb {T : B →ₗ[ℂ] A} (hcont : Continuous T) (a b : B) :
    Differentiable ℂ (Function.uncurry (expPerturb T a b)) := by
  let TL : B →L[ℂ] A := { toLinearMap := T, cont := hcont }
  have hexpB : Differentiable ℂ (NormedSpace.exp : B → B) :=
    fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
  have hexpA : Differentiable ℂ (NormedSpace.exp : A → A) :=
    fun y ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) y).differentiableAt
  change Differentiable ℂ fun p : ℂ × ℂ ↦
    TL (NormedSpace.exp (p.1 • a) * NormedSpace.exp (p.2 • b)) *
      NormedSpace.exp (-(p.1 • T a)) * NormedSpace.exp (-(p.2 • T b))
  exact ((TL.differentiable.comp
    ((hexpB.comp (differentiable_fst.smul_const a)).fun_mul
      (hexpB.comp (differentiable_snd.smul_const b)))).fun_mul
    (hexpA.comp (differentiable_fst.smul_const (T a)).neg)).fun_mul
    (hexpA.comp (differentiable_snd.smul_const (T b)).neg)

/-- First-variable complex differentiability of `expPerturb T a b`. -/
theorem differentiable_expPerturb_fst {T : B →ₗ[ℂ] A} (hcont : Continuous T) (a b : B) (w : ℂ) :
    Differentiable ℂ (fun z ↦ expPerturb T a b z w) :=
  (differentiable_expPerturb hcont a b).comp (differentiable_id.prodMk (differentiable_const w))

/-- Second-variable complex differentiability of `expPerturb T a b`. -/
theorem differentiable_expPerturb_snd {T : B →ₗ[ℂ] A} (hcont : Continuous T) (a b : B) (z : ℂ) :
    Differentiable ℂ (fun w ↦ expPerturb T a b z w) :=
  (differentiable_expPerturb hcont a b).comp ((differentiable_const z).prodMk differentiable_id)

/-- **Quartic Taylor expansion of `expPerturb`**: when $T : B \to A$ is continuous and $T 1 = 1$,
there exists $C \ge 0$ such that $\|\mathrm{expPerturb}\,T\,a\,b\,z\,w -
\mathrm{expPerturbJet3}\,T\,a\,b\,z\,w\| \le C (\|z\| + \|w\|)^4$ for $\|z\| \le 1$, $\|w\| \le 1$.
-/
theorem norm_expPerturb_sub_jet3_le {T : B →ₗ[ℂ] A} (hcont : Continuous T) (h1 : T 1 = 1)
    (a b : B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖expPerturb T a b z w - expPerturbJet3 T a b z w‖ ≤ C * (‖z‖ + ‖w‖) ^ 4 := by
  change IsHomogBound 4 (fun z w ↦ expPerturb T a b z w - expPerturbJet3 T a b z w)
  let TL : B →L[ℂ] A := { toLinearMap := T, cont := hcont }
  have hTprod12 : IsHomogBound 4 (fun z w ↦
      TL (NormedSpace.exp (z • a) * NormedSpace.exp (w • b)) - TL (expJet3 a z * expJet3 b w)) := by
    simpa only [← map_sub] using (IsHomogBound.mul_sub_mul (isHomogBound_exp_snd b)
      (isHomogBound_expJet3_fst a) (isHomogBound_exp_sub_jet3_fst a)
      (isHomogBound_exp_sub_jet3_snd b)).clm TL
  have htel3 := IsHomogBound.mul_sub_mul (isHomogBound_exp_fst (-T a))
    (((isHomogBound_expJet3_fst a).mul (isHomogBound_expJet3_snd b)).clm TL)
    hTprod12 (isHomogBound_exp_sub_jet3_fst (-T a))
  have htel4 : IsHomogBound 4 (fun z w ↦ expPerturb T a b z w -
      T (expJet3 a z * expJet3 b w) * expJet3 (-T a) z * expJet3 (-T b) w) := by
    change IsHomogBound 4 (fun z w ↦
      TL (NormedSpace.exp (z • a) * NormedSpace.exp (w • b)) * NormedSpace.exp (-(z • T a)) *
        NormedSpace.exp (-(w • T b)) -
      TL (expJet3 a z * expJet3 b w) * expJet3 (-T a) z * expJet3 (-T b) w)
    simpa only [smul_neg] using IsHomogBound.mul_sub_mul (isHomogBound_exp_snd (-T b))
      ((((isHomogBound_expJet3_fst a).mul (isHomogBound_expJet3_snd b)).clm TL).mul
        (isHomogBound_expJet3_fst (-T a))) htel3 (isHomogBound_exp_sub_jet3_snd (-T b))
  have hL1 : IsHomogBound 1 (expProdLin (T a) (T b)) := ⟨‖T a‖ + ‖T b‖, by positivity,
    fun z w _ _ ↦ (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, pow_one]
      nlinarith [norm_nonneg z, norm_nonneg w, norm_nonneg (T a), norm_nonneg (T b)]⟩
  have hQ_pre : IsHomogBound 2 (fun z w ↦ T (expProdQuad a b z w)) := by
    simpa only [expProdQuad, map_add, map_smul] using
      isHomogBound_quad_form (T (a ^ 2)) (T (b ^ 2)) (T (a * b))
  have hR2 := isHomogBound_quad_form (T a ^ 2) (T b ^ 2) (T a * T b)
  have hC_pre : IsHomogBound 3 (fun z w ↦ T (expProdCubic a b z w)) := by
    simpa only [expProdCubic, map_add, map_smul] using
      isHomogBound_cubic_form (T (a ^ 3)) (T (a ^ 2 * b)) (T (a * b ^ 2)) (T (b ^ 3))
  have hR3 := isHomogBound_cubic_form (T a ^ 3) (T a ^ 2 * T b) (T a * T b ^ 2) (T b ^ 3)
  have hTQ12 : IsHomogBound 0 (fun z w ↦ T (expProdDegLe3 a b z w)) := by
    have h1_bdd : IsHomogBound 0 (fun _ _ : ℂ ↦ (1 : A)) :=
      ⟨‖(1 : A)‖, norm_nonneg _, fun _ _ _ _ ↦ by simp⟩
    have heq : (fun z w ↦ T (expProdDegLe3 a b z w)) = fun z w ↦
        1 + expProdLin (T a) (T b) z w + T (expProdQuad a b z w) + T (expProdCubic a b z w) :=
      funext fun _ ↦ funext fun _ ↦ by simp only [expProdDegLe3, expProdLin, map_add, map_smul, h1]
    rw [heq]
    exact ((h1_bdd.add (hL1.mono_deg (by omega))).add (hQ_pre.mono_deg (by omega))).add
      (hC_pre.mono_deg (by omega))
  have hmid : IsHomogBound 4 (fun z w ↦
      -(expProdLin (T a) (T b) z w * expProdCubic (T a) (T b) z w) +
        T (expProdQuad a b z w) * (expProdQuad (T a) (T b) z w - expProdCubic (T a) (T b) z w) +
        T (expProdCubic a b z w) * (-expProdLin (T a) (T b) z w +
          expProdQuad (T a) (T b) z w - expProdCubic (T a) (T b) z w)) :=
    (((hL1.mul hR3).neg).add ((hQ_pre.mul (hR2.sub (hR3.mono_deg (by omega)))).mono_deg
      (by omega))).add ((hC_pre.mul ((hL1.neg.add (hR2.mono_deg (by omega))).sub
        (hR3.mono_deg (by omega)))).mono_deg (by omega))
  have hdecomp : (fun z w ↦
      T (expJet3 a z * expJet3 b w) * expJet3 (-T a) z * expJet3 (-T b) w -
        expPerturbJet3 T a b z w) = fun z w ↦
      TL (expProdDegGe4 a b z w) * (expJet3 (-T a) z * expJet3 (-T b) w) +
        T (expProdDegLe3 a b z w) * expProdDegGe4 (-T a) (-T b) z w +
        (-(expProdLin (T a) (T b) z w * expProdCubic (T a) (T b) z w) +
          T (expProdQuad a b z w) * (expProdQuad (T a) (T b) z w - expProdCubic (T a) (T b) z w) +
          T (expProdCubic a b z w) * (-expProdLin (T a) (T b) z w +
            expProdQuad (T a) (T b) z w - expProdCubic (T a) (T b) z w)) := by
    ext z w
    have h12 : T (expJet3 a z * expJet3 b w) =
        T (expProdDegLe3 a b z w) + TL (expProdDegGe4 a b z w) := by
      rw [expJet3_mul_eq a b z w, map_add]; rfl
    rw [mul_assoc (T (expJet3 a z * expJet3 b w)), h12, add_mul]
    calc (T (expProdDegLe3 a b z w) * (expJet3 (-T a) z * expJet3 (-T b) w) +
          TL (expProdDegGe4 a b z w) * (expJet3 (-T a) z * expJet3 (-T b) w)) -
          expPerturbJet3 T a b z w
        = TL (expProdDegGe4 a b z w) * (expJet3 (-T a) z * expJet3 (-T b) w) +
            T (expProdDegLe3 a b z w) *
              (expProdDegLe3 (-T a) (-T b) z w + expProdDegGe4 (-T a) (-T b) z w) -
            expPerturbJet3 T a b z w := by rw [← expJet3_mul_eq (-T a) (-T b) z w]; abel
      _ = _ := by rw [mul_add, map_expProdDegLe3_mul_eq h1 a b z w]; abel
  have ht1 : IsHomogBound 4
      (fun z w ↦ TL (expProdDegGe4 a b z w) * (expJet3 (-T a) z * expJet3 (-T b) w)) := by
    simpa using ((isHomogBound_expProdDegGe4 a b).clm TL).mul
      ((isHomogBound_expJet3_fst (-T a)).mul (isHomogBound_expJet3_snd (-T b)))
  have ht2 : IsHomogBound 4
      (fun z w ↦ T (expProdDegLe3 a b z w) * expProdDegGe4 (-T a) (-T b) z w) := by
    simpa using hTQ12.mul (isHomogBound_expProdDegGe4 (-T a) (-T b))
  have hjet_rem : IsHomogBound 4 (fun z w ↦
      T (expJet3 a z * expJet3 b w) * expJet3 (-T a) z * expJet3 (-T b) w -
        expPerturbJet3 T a b z w) := hdecomp ▸ (ht1.add ht2).add hmid
  simpa only [sub_add_sub_cancel] using htel4.add hjet_rem

private lemma hasDerivAt_expPerturb_slice_zero {T : B →ₗ[ℂ] A} (hcont : Continuous T)
    (h1 : T 1 = 1) (a b : B) (z w : ℂ) :
    HasDerivAt (fun ζ : ℂ ↦ expPerturb T a b (ζ * z) (ζ * w)) 0 0 := by
  obtain ⟨C, hC_nonneg, hrem⟩ := norm_expPerturb_sub_jet3_le hcont h1 a b
  let G : ℂ → A := fun ζ ↦ expPerturb T a b (ζ * z) (ζ * w)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let S : ℝ := ‖z‖ + ‖w‖ + 1
  have hS_pos : 0 < S := by positivity
  let K : ℝ := ‖expPerturbQuad T a b z w‖ + ‖expPerturbCubic T a b z w‖ + C * (‖z‖ + ‖w‖) ^ 4
  have hev : ∀ᶠ ζ : ℂ in 𝓝[≠] (0 : ℂ), ‖ζ⁻¹ • (G (0 + ζ) - G 0)‖ ≤ K * ‖ζ‖ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr hS_pos))] with ζ hζ
    have hζS : ‖ζ‖ * S ≤ 1 := by
      have hζ_lt : ‖ζ‖ < S⁻¹ := by simpa [Metric.mem_ball] using hζ
      simpa [inv_mul_cancel₀ hS_pos.ne'] using mul_le_mul_of_nonneg_right hζ_lt.le hS_pos.le
    have h1S : 1 ≤ S ∧ ‖z‖ ≤ S ∧ ‖w‖ ≤ S := by
      dsimp [S]; refine ⟨?_, ?_, ?_⟩ <;> linarith [norm_nonneg z, norm_nonneg w]
    have hζ1 : ‖ζ‖ ≤ 1 := by nlinarith [norm_nonneg ζ, h1S.1]
    have hζz : ‖ζ * z‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg ζ, h1S.2.1]
    have hζw : ‖ζ * w‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg ζ, h1S.2.2]
    have hG_diff : G (0 + ζ) - G 0 =
        (ζ ^ 2) • expPerturbQuad T a b z w + (ζ ^ 3) • expPerturbCubic T a b z w +
          (G ζ - expPerturbJet3 T a b (ζ * z) (ζ * w)) := by
      rw [zero_add, show G 0 = 1 by simp [G, h1], expPerturbJet3_eq_one_add,
        expPerturbQuad_smul, expPerturbCubic_smul]; abel
    have h1_r := hrem (ζ * z) (ζ * w) hζz hζw
    rw [norm_mul, norm_mul, ← mul_add, mul_pow] at h1_r
    have hr_le : ‖G ζ - expPerturbJet3 T a b (ζ * z) (ζ * w)‖ ≤ C * (‖z‖ + ‖w‖) ^ 4 * ‖ζ‖ ^ 2 :=
      h1_r.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg ζ) hζ1 (by omega : 2 ≤ 4)) (by positivity))
        hC_nonneg).trans_eq (by ring))
    have hq_le : ‖(ζ ^ 2) • expPerturbQuad T a b z w‖ ≤ ‖expPerturbQuad T a b z w‖ * ‖ζ‖ ^ 2 := by
      rw [norm_smul, norm_pow, mul_comm]
    have hc_le : ‖(ζ ^ 3) • expPerturbCubic T a b z w‖ ≤
        ‖expPerturbCubic T a b z w‖ * ‖ζ‖ ^ 2 := by
      rw [norm_smul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg ζ) hζ1 (by omega)) (norm_nonneg _)
    have hG_norm : ‖G (0 + ζ) - G 0‖ ≤ K * ‖ζ‖ ^ 2 :=
      hG_diff ▸ (norm_add3_le _ _ _).trans
        ((add_le_add (add_le_add hq_le hc_le) hr_le).trans_eq (by dsimp [K]; ring))
    rw [norm_smul, norm_inv]
    rcases eq_or_ne ‖ζ‖ 0 with h0 | hne
    · rw [h0, inv_zero, zero_mul, mul_zero]
    · exact (mul_le_mul_of_nonneg_left hG_norm (by positivity)).trans_eq (by rw [sq]; field_simp)
  have htend0 : Tendsto (fun ζ : ℂ ↦ K * ‖ζ‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_norm.tendsto (0 : ℂ))).const_mul K
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hev)

end BanachPerturb

/-! #### Norm bound for $\exp(g_\tau(u))$, Mercator series, and Borel–Carathéodory vanishing -/

/-- **Tracial logarithm exponential norm bound**: for any tracial state $\tau$ on a unital
$C^*$-algebra $A$ and any invertible element $u \in A$, $\exp(\tau(\log |u|)) \le \|u\|$. -/
theorem exp_traceLogAbs_le_norm {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {u : A} (hu : IsUnit u) :
    Real.exp (traceLogAbs τ u) ≤ ‖u‖ := by
  have _ : Nontrivial A := nontrivial_of_isTracialState hτ
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu.ne_zero
  let L : A := cstarLogAbs u
  have hL_sa : IsSelfAdjoint L := isSelfAdjoint_cstarLogAbs u
  have hexp_L : cfc Real.exp L = cstarAbs u := cfc_exp_cstarLogAbs hu
  have hsub : spectrum ℂ L ⊆ {ζ : ℂ | ζ.re ≤ Real.log ‖u‖} := fun ζ hζ ↦ by
    obtain ⟨y, hy, rfl⟩ := hL_sa.spectrumRestricts.algebraMap_image ▸ hζ
    change ((y : ℂ)).re ≤ Real.log ‖u‖; rw [Complex.ofReal_re, ← Real.log_exp y]
    have hle := norm_apply_le_norm_cfc Real.exp L hy Real.continuous_exp.continuousOn hL_sa
    rw [Real.norm_of_nonneg (Real.exp_pos y).le, hexp_L, norm_cstarAbs] at hle
    exact Real.log_le_log (Real.exp_pos y) hle
  have hre_le : traceLogAbs τ u ≤ Real.log ‖u‖ := convexHull_min hsub
    ((convex_Iic (Real.log ‖u‖)).linear_preimage Complex.reCLM.toLinearMap)
    (tracialState_apply_mem_convexHull_spectrum hτ L)
  exact (Real.exp_le_exp.mpr hre_le).trans_eq (Real.exp_log hu_pos)

section CStarPerturb

variable {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Specialization of `exp_traceLogAbs_le_norm` to `expPerturb T a b z w`. -/
theorem exp_traceLogAbs_expPerturb_le_norm {T : B →ₗ[ℂ] A}
    (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : B) (z w : ℂ) :
    Real.exp (traceLogAbs τ (expPerturb T a b z w)) ≤ ‖expPerturb T a b z w‖ :=
  exp_traceLogAbs_le_norm hτ (isUnit_expPerturb hexp2 a b z w)

variable [CompleteSpace B]

/-- **Local Mercator trace-logarithm expansion**: when $T : B \to A$ is continuous, $T 1 = 1$, and
$T(\exp x \cdot \exp y)$ is invertible for all $x, y \in B$, for any positive linear functional
$\tau : A \to_{\mathrm{p}} \mathbb{C}$ and $h : \mathbb{C} \to \mathbb{C} \to \mathbb{C}$ with
$\mathrm{Re}\,h(z, w) = g_\tau(z, w)$, there exists $r > 0$ such that on $\|z\| < r$, $\|w\| < r$,
the Mercator series converges and $2\,\mathrm{Re}\,h(z, w) = \tau(\log(g^* g)) =
-\sum_{k=0}^\infty (k+1)^{-1} \tau((1 - g^* g)^{k+1})$. -/
theorem exists_radius_two_re_eq_trace_log_eq_neg_tsum {T : B →ₗ[ℂ] A} (hcont : Continuous T)
    (h1 : T 1 = 1) (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    (τ : A →ₚ[ℂ] ℂ) (a b : B) {h : ℂ → ℂ → ℂ}
    (hh : ∀ z w : ℂ, (h z w).re = traceLogAbs τ (expPerturb T a b z w)) :
    ∃ r > 0, ∀ z w : ℂ, ‖z‖ < r → ‖w‖ < r →
      Summable (fun k : ℕ ↦
        ((k + 1 : ℂ)⁻¹) * τ ((1 - star (expPerturb T a b z w) * expPerturb T a b z w) ^ (k + 1))) ∧
      ((2 * (h z w).re : ℝ) : ℂ) =
        τ (cfc Real.log (star (expPerturb T a b z w) * expPerturb T a b z w)) ∧
      τ (cfc Real.log (star (expPerturb T a b z w) * expPerturb T a b z w)) =
        -∑' k : ℕ, ((k + 1 : ℂ)⁻¹) *
          τ ((1 - star (expPerturb T a b z w) * expPerturb T a b z w) ^ (k + 1)) := by
  let g : ℂ × ℂ → A := Function.uncurry (expPerturb T a b)
  have hg_cont : Continuous g := (differentiable_expPerturb hcont a b).continuous
  have hnorm_cont : Continuous (fun p : ℂ × ℂ ↦ ‖1 - star (g p) * g p‖) :=
    continuous_norm.comp (continuous_const.sub ((continuous_star.comp hg_cont).mul hg_cont))
  have hnhds : {p : ℂ × ℂ | ‖1 - star (g p) * g p‖ < 1} ∈ 𝓝 ((0 : ℂ), (0 : ℂ)) :=
    (isOpen_lt hnorm_cont continuous_const).mem_nhds (by simp [g, h1])
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨r, hr_pos, fun z w hz hw ↦ ?_⟩
  have hp_ball : (z, w) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; simpa using ⟨hz, hw⟩
  have h1p : ‖1 - star (expPerturb T a b z w) * expPerturb T a b z w‖ < 1 := hr_sub hp_ball
  refine ⟨summable_map_one_sub_pow_div h1p τ, ?_,
    map_cfc_log_eq_neg_tsum (IsSelfAdjoint.star_mul_self _) h1p τ⟩
  rw [hh z w]; exact ofReal_two_mul_traceLogAbs τ (isUnit_expPerturb hexp2 a b z w)

/-- Combined existence of a separately entire primitive $h : \mathbb{C} \to \mathbb{C} \to
\mathbb{C}$ with $\mathrm{Re}\,h = g_\tau$ and the local Mercator series expansion of
$\tau(\log(g^* g))$ for any tracial state $\tau$. -/
theorem exists_separately_entire_and_radius_trace_log_expansion {T : B →ₗ[ℂ] A}
    (hcont : Continuous T) (h1 : T 1 = 1)
    (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : B) :
    ∃ (h : ℂ → ℂ → ℂ) (r : ℝ),
      (∀ w : ℂ, Differentiable ℂ fun z ↦ h z w) ∧
      (∀ z : ℂ, Differentiable ℂ fun w ↦ h z w) ∧ 0 < r ∧
      (∀ z w : ℂ, (h z w).re = traceLogAbs τ (expPerturb T a b z w)) ∧
      ∀ z w : ℂ, ‖z‖ < r → ‖w‖ < r →
        Summable (fun k : ℕ ↦ ((k + 1 : ℂ)⁻¹) *
          τ ((1 - star (expPerturb T a b z w) * expPerturb T a b z w) ^ (k + 1))) ∧
        ((2 * (h z w).re : ℝ) : ℂ) =
          τ (cfc Real.log (star (expPerturb T a b z w) * expPerturb T a b z w)) ∧
        τ (cfc Real.log (star (expPerturb T a b z w) * expPerturb T a b z w)) =
          -∑' k : ℕ, ((k + 1 : ℂ)⁻¹) *
            τ ((1 - star (expPerturb T a b z w) * expPerturb T a b z w) ^ (k + 1)) := by
  obtain ⟨h, hh_fst, hh_snd, -, hh_re⟩ :=
    exists_separately_entire_re_eq_traceLogAbs hτ (differentiable_expPerturb hcont a b)
      (isUnit_expPerturb hexp2 a b)
  obtain ⟨r, hr_pos, hr_exp⟩ :=
    exists_radius_two_re_eq_trace_log_eq_neg_tsum hcont h1 hexp2 τ a b hh_re
  exact ⟨h, r, hh_fst, hh_snd, hr_pos, hh_re, hr_exp⟩

private lemma norm_exp_mul_exp_le {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (x y : E) (ζ z w : ℂ) :
    ‖NormedSpace.exp ((ζ * z) • x) * NormedSpace.exp ((ζ * w) • y)‖ ≤
      (max ‖(1 : E)‖ 1) ^ 2 * Real.exp (‖ζ‖ * (‖z‖ * ‖x‖ + ‖w‖ * ‖y‖)) := by
  have hx : ‖NormedSpace.exp ((ζ * z) • x)‖ ≤ max ‖(1 : E)‖ 1 * Real.exp (‖ζ‖ * (‖z‖ * ‖x‖)) := by
    simpa [norm_smul, norm_mul, mul_assoc] using norm_exp_le_max_norm_one_mul_exp ((ζ * z) • x)
  have hy : ‖NormedSpace.exp ((ζ * w) • y)‖ ≤ max ‖(1 : E)‖ 1 * Real.exp (‖ζ‖ * (‖w‖ * ‖y‖)) := by
    simpa [norm_smul, norm_mul, mul_assoc] using norm_exp_le_max_norm_one_mul_exp ((ζ * w) • y)
  exact (norm_mul_le _ _).trans ((mul_le_mul hx hy (norm_nonneg _) (by positivity)).trans_eq
    (by rw [mul_add, Real.exp_add]; ring))

/-- **Global vanishing of `traceLogAbs` on `expPerturb`**: for any tracial state $\tau$ on $A$, if
$T : B \to A$ is continuous, $T 1 = 1$, and $T(\exp x \cdot \exp y)$ is invertible for all
$x, y \in B$, then $g_\tau(z, w) = \tau(\log |g(z, w)|) = 0$ for all $a, b \in B$ and
$z, w \in \mathbb{C}$. -/
theorem traceLogAbs_expPerturb_eq_zero {T : B →ₗ[ℂ] A} (hcont : Continuous T) (h1 : T 1 = 1)
    (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : B) (z w : ℂ) :
    traceLogAbs τ (expPerturb T a b z w) = 0 := by
  let G : ℂ → A := fun ζ ↦ expPerturb T a b (ζ * z) (ζ * w)
  have hG_diff : Differentiable ℂ G := (differentiable_expPerturb hcont a b).comp
    ((differentiable_id.mul_const z).prodMk (differentiable_id.mul_const w))
  have hG_unit : ∀ ζ : ℂ, IsUnit (G ζ) := fun ζ ↦ isUnit_expPerturb hexp2 a b (ζ * z) (ζ * w)
  obtain ⟨F, hF_diff, hF0, hF_deriv0, hF_re⟩ := exists_entire_re_eq_traceLogAbs hτ hG_diff hG_unit
  rw [show G 0 = 1 by simp [G, h1], traceLogAbs_one, Complex.ofReal_zero] at hF0
  rw [(hasDerivAt_expPerturb_slice_zero hcont h1 a b z w).deriv, mul_zero, map_zero] at hF_deriv0
  let TL : B →L[ℂ] A := { toLinearMap := T, cont := hcont }
  let K : ℝ := max (‖TL‖ * (max ‖(1 : B)‖ 1) ^ 2 * (max ‖(1 : A)‖ 1) ^ 2) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₁ : ℝ := (‖z‖ * ‖a‖ + ‖w‖ * ‖b‖) + (‖z‖ * ‖-T a‖ + ‖w‖ * ‖-T b‖)
  have hF_lin (ζ : ℂ) : (F ζ).re ≤ Real.log K + C₁ * ‖ζ‖ := by
    have h12 := norm_exp_mul_exp_le a b ζ z w
    have h34 := norm_exp_mul_exp_le (-T a) (-T b) ζ z w
    have hG_eq (ζ : ℂ) : G ζ = TL (NormedSpace.exp ((ζ * z) • a) * NormedSpace.exp ((ζ * w) • b)) *
        (NormedSpace.exp ((ζ * z) • (-T a)) * NormedSpace.exp ((ζ * w) • (-T b))) := by
      simp only [G, expPerturb, TL, smul_neg, mul_assoc]; rfl
    have hG_le : ‖G ζ‖ ≤ K * Real.exp (C₁ * ‖ζ‖) := by
      rw [hG_eq]
      refine ((norm_mul_le _ _).trans (mul_le_mul ((TL.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h12 (norm_nonneg _))) h34 (norm_nonneg _)
        (by positivity))).trans ?_
      have heq : (‖TL‖ * ((max ‖(1 : B)‖ 1) ^ 2 * Real.exp (‖ζ‖ * (‖z‖ * ‖a‖ + ‖w‖ * ‖b‖)))) *
          ((max ‖(1 : A)‖ 1) ^ 2 * Real.exp (‖ζ‖ * (‖z‖ * ‖-T a‖ + ‖w‖ * ‖-T b‖))) =
          (‖TL‖ * (max ‖(1 : B)‖ 1) ^ 2 * (max ‖(1 : A)‖ 1) ^ 2) * Real.exp (C₁ * ‖ζ‖) := by
        rw [show C₁ * ‖ζ‖ = ‖ζ‖ * (‖z‖ * ‖a‖ + ‖w‖ * ‖b‖) +
          ‖ζ‖ * (‖z‖ * ‖-T a‖ + ‖w‖ * ‖-T b‖) by dsimp [C₁]; ring, Real.exp_add]; ring
      exact heq.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    refine Real.exp_le_exp.mp ?_
    rw [hF_re ζ, Real.exp_add, Real.exp_log hK_pos]
    exact (exp_traceLogAbs_le_norm hτ (hG_unit ζ)).trans hG_le
  have hF1 : F 1 = 0 := by
    have haff := entire_eq_affine_of_re_le_linear hF_diff ⟨Real.log K, C₁, hF_lin⟩ 1
    rwa [hF0, hF_deriv0, zero_mul, zero_add] at haff
  simpa [G, hF1] using (hF_re 1).symm

/-- **Global vanishing of $\tau(\log(g^* g))$**: under the hypotheses of
`traceLogAbs_expPerturb_eq_zero`, $\tau(\log(g(z, w)^* g(z, w))) = 0$ for all $a, b \in B$ and
$z, w \in \mathbb{C}$. -/
theorem trace_cfc_log_star_mul_expPerturb_eq_zero {T : B →ₗ[ℂ] A} (hcont : Continuous T)
    (h1 : T 1 = 1) (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : B) (z w : ℂ) :
    τ (cfc Real.log (star (expPerturb T a b z w) * expPerturb T a b z w)) = 0 := by
  rw [← ofReal_two_mul_traceLogAbs τ (isUnit_expPerturb hexp2 a b z w),
    traceLogAbs_expPerturb_eq_zero hcont h1 hexp2 hτ a b z w, mul_zero, Complex.ofReal_zero]

/-- Neighborhood form of `trace_cfc_log_star_mul_expPerturb_eq_zero`: there exists $r > 0$ such that
$\tau(\log(g(z, w)^* g(z, w))) = 0$ whenever $\|z\| < r$ and $\|w\| < r$. -/
theorem eventually_trace_cfc_log_star_mul_expPerturb_eq_zero {T : B →ₗ[ℂ] A}
    (hcont : Continuous T) (h1 : T 1 = 1)
    (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : B) :
    ∃ r > 0, ∀ z w : ℂ, ‖z‖ < r → ‖w‖ < r →
      τ (cfc Real.log (star (expPerturb T a b z w) * expPerturb T a b z w)) = 0 :=
  ⟨1, zero_lt_one, fun z w _ _ ↦
    trace_cfc_log_star_mul_expPerturb_eq_zero hcont h1 hexp2 hτ a b z w⟩

end CStarPerturb

end ExponentialPerturbation

/-! ### 3. Tracial Multiplicativity, Cubic Identity, Faithful-Family Theorem, and Main Theorem -/

section MainJordanTheorem

private lemma eq_zero_of_quadratic_cubic_le_quartic
    {A₂ A₃ r₀ K S : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hbound : ∀ t : ℝ, 0 < t → t * S ≤ r₀ → |t ^ 2 * A₂ + t ^ 3 * A₃| ≤ K * t ^ 4 * S ^ 4) :
    A₂ = 0 ∧ A₃ = 0 := by
  have hA₂ : A₂ = 0 := by
    by_contra hne
    have hpos : 0 < |A₂| := abs_pos.mpr hne
    let t₁ : ℝ := min 1 (r₀ / (S + 1))
    let t₂ : ℝ := min (|A₂| / (4 * (|A₃| + 1))) (|A₂| / (4 * (K * S ^ 4 + 1)))
    let t : ℝ := min t₁ t₂
    have ht_pos : 0 < t := lt_min (lt_min zero_lt_one (div_pos hr₀ (by positivity)))
      (lt_min (div_pos hpos (by positivity)) (div_pos hpos (by positivity)))
    have ht_le1 : t ≤ 1 := (min_le_left t₁ t₂).trans (min_le_left _ _)
    have htS : t * S ≤ r₀ := by
      have h1 := (le_div_iff₀ (by positivity : 0 < S + 1)).mp
        ((min_le_left t₁ t₂).trans (min_le_right _ _))
      nlinarith [ht_pos]
    have hb := hbound t ht_pos htS
    have htri : t ^ 2 * |A₂| ≤ |t ^ 2 * A₂ + t ^ 3 * A₃| + t ^ 3 * |A₃| := by
      have h1 := abs_add_le (t ^ 2 * A₂ + t ^ 3 * A₃) (-(t ^ 3 * A₃))
      rwa [add_neg_cancel_right, abs_neg, abs_mul, abs_mul,
        abs_of_pos (pow_pos ht_pos 2), abs_of_pos (pow_pos ht_pos 3)] at h1
    have h1_b : t * |A₃| ≤ |A₂| / 4 := by
      have h' := (le_div_iff₀ (by positivity : 0 < 4 * (|A₃| + 1))).mp
        ((min_le_right t₁ t₂).trans (min_le_left _ _))
      nlinarith [ht_pos, abs_nonneg A₃]
    have h2_b : K * t ^ 2 * S ^ 4 ≤ |A₂| / 4 := by
      have h' := (le_div_iff₀ (by positivity : 0 < 4 * (K * S ^ 4 + 1))).mp
        ((min_le_right t₁ t₂).trans (min_le_right _ _))
      nlinarith [show t ^ 2 ≤ t by nlinarith, show 0 ≤ K * S ^ 4 by positivity]
    have hcomb : t ^ 2 * |A₂| ≤ t ^ 2 * (|A₂| / 2) :=
      (show t ^ 2 * |A₂| ≤ t ^ 2 * (K * t ^ 2 * S ^ 4 + t * |A₃|) by linarith).trans
        ((mul_le_mul_of_nonneg_left (add_le_add h2_b h1_b) (by positivity)).trans_eq (by ring))
    nlinarith [pow_pos ht_pos 2]
  refine ⟨hA₂, ?_⟩
  by_contra hne3
  have hpos3 : 0 < |A₃| := abs_pos.mpr hne3
  let t : ℝ := min (r₀ / (S + 1)) (|A₃| / (2 * (K * S ^ 4 + 1)))
  have ht_pos : 0 < t := lt_min (div_pos hr₀ (by positivity)) (div_pos hpos3 (by positivity))
  have ht_l : t ≤ r₀ / (S + 1) := min_le_left _ _
  have ht_r : t ≤ |A₃| / (2 * (K * S ^ 4 + 1)) := min_le_right _ _
  have htS : t * S ≤ r₀ := by
    nlinarith [ht_pos, (le_div_iff₀ (by positivity : 0 < S + 1)).mp ht_l]
  have hb := hbound t ht_pos htS
  rw [hA₂, mul_zero, zero_add, abs_mul, abs_of_pos (pow_pos ht_pos 3)] at hb
  have hK_le : K * t * S ^ 4 ≤ |A₃| / 2 := by
    nlinarith [show 0 ≤ K * S ^ 4 by positivity,
      (le_div_iff₀ (by positivity : 0 < 2 * (K * S ^ 4 + 1))).mp ht_r]
  have hcomb : t ^ 3 * |A₃| ≤ t ^ 3 * (|A₃| / 2) :=
    (show t ^ 3 * |A₃| ≤ t ^ 3 * (K * t * S ^ 4) by linarith).trans
      (mul_le_mul_of_nonneg_left hK_le (by positivity))
  nlinarith [pow_pos ht_pos 3]

variable {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma re_trace_quad_and_cubic_eq_zero {T : B →ₗ[ℂ] A} (hcont : Continuous T)
    (h1 : T 1 = 1) (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : B) (z w : ℂ) :
    (τ (expPerturbQuad T a b z w)).re = 0 ∧ (τ (expPerturbCubic T a b z w)).re = 0 := by
  obtain ⟨C₄, hC₄_nonneg, hrem⟩ := norm_expPerturb_sub_jet3_le hcont h1 a b
  obtain ⟨K₂, hK₂, hP2_all⟩ : IsHomogBound 2 (expPerturbQuad T a b) := isHomogBound_quad_form _ _ _
  obtain ⟨K₃, hK₃, hP3_all⟩ : IsHomogBound 3 (expPerturbCubic T a b) :=
    isHomogBound_cubic_form _ _ _ _
  let τCLM : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass τ
  let C_R : ℝ := K₂ + K₃ + C₄
  let C₁ : ℝ := max (2 * C_R + C_R ^ 2) 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r₀ : ℝ := min 1 ((2 * C₁)⁻¹)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  let K_tot : ℝ := ‖τCLM‖ * C₁ ^ 2 + (2 : ℝ)⁻¹ * ‖τCLM‖ * C_R ^ 2 + ‖τCLM‖ * C₄
  have hquartic : ∀ u v : ℂ, ‖u‖ + ‖v‖ ≤ r₀ →
      |(τ (expPerturbQuad T a b u v)).re + (τ (expPerturbCubic T a b u v)).re| ≤
        K_tot * (‖u‖ + ‖v‖) ^ 4 := by
    intro u v huv
    let s : ℝ := ‖u‖ + ‖v‖
    have hs_nonneg : 0 ≤ s := by positivity
    have hs_le1 : s ≤ 1 := huv.trans (min_le_left _ _)
    have hs_inv : s ≤ (2 * C₁)⁻¹ := huv.trans (min_le_right _ _)
    have hu1 : ‖u‖ ≤ 1 := (le_add_of_nonneg_right (norm_nonneg v)).trans hs_le1
    have hv1 : ‖v‖ ≤ 1 := (le_add_of_nonneg_left (norm_nonneg u)).trans hs_le1
    have hs3 : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one hs_nonneg hs_le1 (by omega)
    have hs4 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one hs_nonneg hs_le1 (by omega)
    let R : A := expPerturb T a b u v - 1
    let J : A := expPerturbQuad T a b u v + expPerturbCubic T a b u v
    have hRJ_norm : ‖R - J‖ ≤ C₄ * s ^ 4 :=
      (show R - J = expPerturb T a b u v - expPerturbJet3 T a b u v by
        dsimp [R, J]; rw [expPerturbJet3_eq_one_add]; abel) ▸ hrem u v hu1 hv1
    have hR_le : ‖R‖ ≤ C_R * s ^ 2 :=
      ((congrArg norm (show R = expPerturbQuad T a b u v + expPerturbCubic T a b u v + (R - J) by
          dsimp [J]; abel)).trans_le (norm_add3_le _ _ _)).trans
        ((add_le_add (add_le_add (hP2_all u v hu1 hv1)
          ((hP3_all u v hu1 hv1).trans (mul_le_mul_of_nonneg_left hs3 hK₃)))
          (hRJ_norm.trans (mul_le_mul_of_nonneg_left hs4 hC₄_nonneg))).trans_eq
          (by dsimp [C_R]; ring))
    let g_uv : A := expPerturb T a b u v
    let q : A := 1 - star g_uv * g_uv
    have hq_eq : q = -(star R + R + star R * R) := by
      have hgR : g_uv = 1 + R := by dsimp [g_uv, R]; abel
      dsimp [q]; rw [hgR, star_add, star_one, add_mul, one_mul, mul_add, mul_one]; abel
    have hq_le : ‖q‖ ≤ C₁ * s ^ 2 := by
      rw [hq_eq, norm_neg]
      calc ‖star R + R + star R * R‖
          ≤ 2 * ‖R‖ + ‖R‖ ^ 2 := ((norm_add3_le _ _ _).trans
              (add_le_add le_rfl (norm_mul_le _ _))).trans_eq (by rw [norm_star]; ring)
        _ ≤ 2 * (C_R * s ^ 2) + (C_R * s ^ 2) ^ 2 := by gcongr
        _ = 2 * C_R * s ^ 2 + C_R ^ 2 * s ^ 4 := by ring
        _ ≤ 2 * C_R * s ^ 2 + C_R ^ 2 * s ^ 2 := by gcongr
        _ ≤ C₁ * s ^ 2 := (by ring : _ = (2 * C_R + C_R ^ 2) * s ^ 2).trans_le
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hq_half : ‖q‖ ≤ (2 : ℝ)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hs_inv hC₁_pos.le
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hC₁_pos.ne', one_mul] at hmul
      exact hq_le.trans
        ((mul_le_mul_of_nonneg_left (by nlinarith : s ^ 2 ≤ s) hC₁_pos.le).trans hmul)
    have hq_lt1 : ‖q‖ < 1 := hq_half.trans_lt (by norm_num)
    have htsum_zero : (∑' k : ℕ, ((k + 1 : ℂ)⁻¹) * τ (q ^ (k + 1))) = 0 := by
      have hlog0 := trace_cfc_log_star_mul_expPerturb_eq_zero hcont h1 hexp2 hτ a b u v
      rwa [map_cfc_log_eq_neg_tsum (IsSelfAdjoint.star_mul_self g_uv) hq_lt1 τ, neg_eq_zero]
        at hlog0
    have hsplit_q :=
      (summable_map_one_sub_pow_div (p := star g_uv * g_uv) hq_lt1 τ).tsum_eq_zero_add
    rw [htsum_zero] at hsplit_q
    let f_tail : ℕ → ℂ := fun k ↦ ((k + 1 + 1 : ℕ) : ℂ)⁻¹ * τ (q ^ (k + 2))
    have hτq_eq : τ q = -∑' k : ℕ, f_tail k := by
      have htail_eq :
          (∑' k : ℕ, (((k + 1 : ℕ) + 1 : ℂ)⁻¹) * τ (q ^ (k + 1 + 1))) = ∑' k : ℕ, f_tail k :=
        tsum_congr fun k ↦ by dsimp [f_tail]; push_cast; rfl
      rw [show (((0 : ℕ) + 1 : ℂ)⁻¹) * τ (q ^ (0 + 1)) = τ q by simp, htail_eq] at hsplit_q
      exact eq_neg_of_add_eq_zero_left hsplit_q.symm
    have htail_le (k : ℕ) : ‖f_tail k‖ ≤ (‖τCLM‖ * C₁ ^ 2 * s ^ 4) * (1 / 2 : ℝ) ^ k := by
      dsimp [f_tail]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hinv_le : ((k + 1 + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))
      have hpow_q : ‖q ^ (k + 2)‖ ≤ C₁ ^ 2 * s ^ 4 * ((1 / 2 : ℝ) ^ k) :=
        (norm_pow_le' q (by omega)).trans <| by
          rw [pow_add, mul_comm]
          exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg q) hq_le 2)
            (pow_le_pow_left₀ (norm_nonneg q) hq_half k) (by positivity) (by positivity)).trans_eq
            (by ring)
      exact (mul_le_mul hinv_le ((τCLM.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hpow_q (norm_nonneg _))) (norm_nonneg _) zero_le_one).trans_eq
        (by ring)
    have hf_sum : Summable (fun k ↦ ‖f_tail k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le
        (summable_geometric_two.mul_left _)
    have hτq_norm : ‖τ q‖ ≤ 2 * ‖τCLM‖ * C₁ ^ 2 * s ^ 4 := by
      rw [hτq_eq, norm_neg]
      exact (norm_tsum_le_tsum_norm hf_sum).trans
        ((hf_sum.tsum_le_tsum htail_le (summable_geometric_two.mul_left _)).trans_eq
          (by rw [tsum_mul_left, tsum_geometric_two]; ring))
    have hre_R : |2 * (τ R).re| ≤ (2 * ‖τCLM‖ * C₁ ^ 2 + ‖τCLM‖ * C_R ^ 2) * s ^ 4 := by
      have hτq_re : ((2 * (τ R).re : ℝ) : ℂ) = -τ q - τ (star R * R) := by
        have hm : τ q = -((2 * (τ R).re : ℝ) : ℂ) - τ (star R * R) := by
          rw [hq_eq, map_neg, map_add, map_add, map_star_add_self τ R, neg_add]; abel
        linear_combination hm
      have hRR_le : ‖τ (star R * R)‖ ≤ ‖τCLM‖ * C_R ^ 2 * s ^ 4 := by
        calc ‖τCLM (star R * R)‖ ≤ ‖τCLM‖ * ‖R‖ ^ 2 :=
              ((τCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
                (norm_nonneg _))).trans_eq (by rw [norm_star, sq])
          _ ≤ ‖τCLM‖ * (C_R * s ^ 2) ^ 2 := by gcongr
          _ = ‖τCLM‖ * C_R ^ 2 * s ^ 4 := by ring
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hτq_re]
      refine (norm_sub_le (-τ q) (τ (star R * R))).trans ?_
      rw [norm_neg]; exact (add_le_add hτq_norm hRR_le).trans_eq (by ring)
    have hRJ_re : |(τ R).re - (τ J).re| ≤ ‖τCLM‖ * C₄ * s ^ 4 := by
      have hsub_re : (τ R).re - (τ J).re = (τCLM (R - J)).re := by
        change (τCLM R).re - (τCLM J).re = (τCLM (R - J)).re
        rw [← Complex.sub_re, ← map_sub τCLM R J]
      exact ((congrArg abs hsub_re).trans_le
        ((Complex.abs_re_le_norm _).trans (τCLM.le_opNorm _))).trans
        ((mul_le_mul_of_nonneg_left hRJ_norm (norm_nonneg _)).trans_eq (by ring))
    have hJ_re : (τ J).re = (τ (expPerturbQuad T a b u v)).re +
        (τ (expPerturbCubic T a b u v)).re := by dsimp [J]; rw [map_add, Complex.add_re]
    have hR_half : |(τ R).re| ≤ (‖τCLM‖ * C₁ ^ 2 + (2 : ℝ)⁻¹ * ‖τCLM‖ * C_R ^ 2) * s ^ 4 := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hre_R; linarith
    have h1_abs := abs_sub_le (τ J).re (τ R).re 0
    rw [sub_zero, sub_zero, abs_sub_comm] at h1_abs
    rw [← hJ_re]; dsimp [K_tot, s] at *; linarith
  exact eq_zero_of_quadratic_cubic_le_quartic (K := K_tot) hr₀_pos (by positivity)
    (add_nonneg (norm_nonneg z) (norm_nonneg w)) fun t ht htS ↦ by
      have htz : ‖(t : ℂ) * z‖ + ‖(t : ℂ) * w‖ = t * (‖z‖ + ‖w‖) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_add]
      have hq := hquartic ((t : ℂ) * z) ((t : ℂ) * w) (htz.trans_le htS)
      have hp2 : (τ (expPerturbQuad T a b ((t : ℂ) * z) ((t : ℂ) * w))).re =
          t ^ 2 * (τ (expPerturbQuad T a b z w)).re := by
        rw [expPerturbQuad_smul, map_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have hp3 : (τ (expPerturbCubic T a b ((t : ℂ) * z) ((t : ℂ) * w))).re =
          t ^ 3 * (τ (expPerturbCubic T a b z w)).re := by
        rw [expPerturbCubic_smul, map_smul, smul_eq_mul, ← Complex.ofReal_pow,
          Complex.re_ofReal_mul]
      rw [hp2, hp3, htz] at hq
      exact hq.trans_eq (by ring : K_tot * (t * (‖z‖ + ‖w‖)) ^ 4 = K_tot * t ^ 4 * (‖z‖ + ‖w‖) ^ 4)

/-- **Tracial multiplicativity identity**: for any tracial state $\tau$ on $A$, if $T : B \to A$ is
continuous, $T 1 = 1$, and $T(\exp x \cdot \exp y)$ is invertible for all $x, y \in B$, then
$\tau(T(a b) - T a\, T b) = 0$ for all $a, b \in B$. -/
theorem trace_map_mul_sub_eq_zero {T : B →ₗ[ℂ] A} (hcont : Continuous T) (h1 : T 1 = 1)
    (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : B) :
    τ (T (a * b) - T a * T b) = 0 := by
  have hre (z w : ℂ) : (τ (expPerturbQuad T a b z w)).re = 0 :=
    (re_trace_quad_and_cubic_eq_zero hcont h1 hexp2 hτ a b z w).1
  let D : A := T (a * b) - T b * T a
  have hpol_re :
      expPerturbQuad T a b 1 1 - expPerturbQuad T a b 1 0 - expPerturbQuad T a b 0 1 = D := by
    simp only [expPerturbQuad, D]; module
  have hpol_im : expPerturbQuad T a b (-Complex.I) 1 + expPerturbQuad T a b 1 0 -
      expPerturbQuad T a b 0 1 = (-Complex.I) • D := by
    simp only [expPerturbQuad, D, neg_sq, Complex.I_sq]; module
  have hD_re : (τ D).re = 0 := by
    rw [← hpol_re, map_sub, map_sub, Complex.sub_re, Complex.sub_re,
      hre 1 1, hre 1 0, hre 0 1, sub_zero, sub_zero]
  have hD_im : (τ D).im = 0 := by
    have him : ((-Complex.I) • τ D).re = 0 := by
      rw [← map_smul, ← hpol_im, map_sub, map_add, Complex.sub_re, Complex.add_re,
        hre (-Complex.I) 1, hre 1 0, hre 0 1, add_zero, sub_zero]
    simpa [Complex.mul_re] using him
  have hD_zero : τ D = 0 := Complex.ext hD_re hD_im
  dsimp [D] at hD_zero; rwa [map_sub, hτ.map_mul_comm (T b) (T a), ← map_sub] at hD_zero

/-- **Cubic tracial identity**: under the hypotheses of `trace_map_mul_sub_eq_zero`,
$\tau(T(a^2 b) + (T a)^2 T b + T b (T a)^2 - T(a^2) T b - 2 T(a b) T a) = 0$ for all
$a, b \in B$. -/
theorem trace_cubic_coeff_eq_zero {T : B →ₗ[ℂ] A} (hcont : Continuous T) (h1 : T 1 = 1)
    (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : B) :
    τ (T (a ^ 2 * b) + T a ^ 2 * T b + T b * T a ^ 2 -
      T (a ^ 2) * T b - (2 : ℂ) • (T (a * b) * T a)) = 0 := by
  have hre (z w : ℂ) : (τ (expPerturbCubic T a b z w)).re = 0 :=
    (re_trace_quad_and_cubic_eq_zero hcont h1 hexp2 hτ a b z w).2
  let C₂₁ : A := T (a ^ 2 * b) + T a ^ 2 * T b + T b * T a ^ 2 -
    T (a ^ 2) * T b - (2 : ℂ) • (T (a * b) * T a)
  have hpol (w : ℂ) : expPerturbCubic T a b 1 w + expPerturbCubic T a b (-1) w -
      (2 : ℂ) • expPerturbCubic T a b 0 w = w • C₂₁ := by simp only [expPerturbCubic, C₂₁]; module
  have hC_re : (τ C₂₁).re = 0 := by
    simpa [hre 1 1, hre (-1) 1, hre 0 1] using (congrArg (fun x : A ↦ (τ x).re) (hpol 1)).symm
  have hC_im : (τ C₂₁).im = 0 := by
    have h0 : ((-Complex.I) • τ C₂₁).re = 0 := by
      rw [← map_smul, ← congrArg (fun x : A ↦ (τ x).re) (hpol (-Complex.I)), map_sub, map_add,
        map_smul, Complex.sub_re, Complex.add_re, hre 1 (-Complex.I), hre (-1) (-Complex.I)]
      simp [Complex.mul_re, hre 0 (-Complex.I)]
    simpa [Complex.mul_re] using h0
  exact Complex.ext hC_re hC_im

/-- **Tracial square-product identity**: under the hypotheses of `trace_map_mul_sub_eq_zero`,
$\tau((T a)^2 T b) = \tau(T(a^2) T b)$ for all $a, b \in B$. -/
theorem trace_map_sq_mul_eq {T : B →ₗ[ℂ] A} (hcont : Continuous T) (h1 : T 1 = 1)
    (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y)))
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : B) :
    τ (T a ^ 2 * T b) = τ (T (a ^ 2) * T b) := by
  have h_a2b : τ (T (a ^ 2 * b)) = τ (T (a ^ 2) * T b) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact trace_map_mul_sub_eq_zero hcont h1 hexp2 hτ (a ^ 2) b)
  have h_aab : τ (T (a ^ 2 * b)) = τ (T (a * b) * T a) := by
    have h1' : τ (T (a * (a * b))) = τ (T a * T (a * b)) := sub_eq_zero.mp <| by
      rw [← map_sub]; exact trace_map_mul_sub_eq_zero hcont h1 hexp2 hτ a (a * b)
    rw [sq, mul_assoc, h1', hτ.map_mul_comm (T a) (T (a * b))]
  have hcub := trace_cubic_coeff_eq_zero hcont h1 hexp2 hτ a b
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at hcub
  rw [hτ.map_mul_comm (T b) (T a ^ 2), h_a2b, ← h_aab, h_a2b] at hcub
  have htwo : (2 : ℂ) * (τ (T a ^ 2 * T b) - τ (T (a ^ 2) * T b)) = 0 := by linear_combination hcub
  exact sub_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left two_ne_zero)

/-- **Faithful-family two-exponential Jordan theorem**: if $B$ is a unital complex Banach algebra,
$A$ is a unital $C^*$-algebra admitting a faithful family $\{\tau_i\}_{i \in \iota}$ of tracial
states, and $T : B \to A$ is a surjective unital $\mathbb{C}$-linear mapping sending every product
of two exponentials $\exp(x) \exp(y)$ to a unit of $A$, then $T$ is a Jordan homomorphism. -/
theorem isJordanHom_of_surjective_preserves_two_exp_faithfulFamily
    {ι : Type*} {τ : ι → A →ₚ[ℂ] ℂ} (hτ : ∀ i, (τ i).IsTracialState)
    (hfaith : ∀ a : A, (∀ i, τ i (star a * a) = 0) → a = 0)
    {T : B →ₗ[ℂ] A} (hsurj : Function.Surjective T) (h1 : T 1 = 1)
    (hexp2 : ∀ x y : B, IsUnit (T (NormedSpace.exp x * NormedSpace.exp y))) :
    (∀ a : B, T (a ^ 2) = T a ^ 2) ∧
      ∀ a b : B, T (a * b + b * a) = T a * T b + T b * T a := by
  have hcont := continuous_of_surjective_preserves_exp_faithfulFamily hτ hfaith hsurj h1
    (fun x ↦ by simpa using hexp2 x 0)
  have hsq : ∀ a : B, T (a ^ 2) = T a ^ 2 := fun a ↦ by
    let d : A := T a ^ 2 - T (a ^ 2)
    obtain ⟨b, hb⟩ := hsurj (star d)
    refine (sub_eq_zero.mp (hfaith d fun i ↦ ?_)).symm
    rw [(hτ i).map_mul_comm (star d) d]
    change τ i ((T a ^ 2 - T (a ^ 2)) * star d) = 0
    rw [← hb, sub_mul, map_sub, trace_map_sq_mul_eq hcont h1 hexp2 (hτ i) a b, sub_self]
  exact ⟨hsq,
    (LinearMap.isJordanHom_iff_map_mul_add_mul h1 (isUnit_iff_ne_zero.mpr two_ne_zero)).mp hsq⟩

/-- **Main Theorem**: every surjective unital invertibility-preserving $\mathbb{C}$-linear mapping
from a unital complex Banach algebra $B$ onto a unital finite $C^*$-algebra $A$ is a Jordan
homomorphism. -/
theorem isJordanHom_of_surjective_isUnitalInvertibilityPreserving (hA : IsFiniteCStarAlgebra A)
    {T : B →ₗ[ℂ] A} (hsurj : Function.Surjective T) (hT : T.IsUnitalInvertibilityPreserving) :
    (∀ a : B, T (a ^ 2) = T a ^ 2) ∧
      ∀ a b : B, T (a * b + b * a) = T a * T b + T b * T a := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  obtain ⟨τ, hτ, hfaith⟩ := hA
  exact isJordanHom_of_surjective_preserves_two_exp_faithfulFamily
    (ι := Unit) (τ := fun _ ↦ τ) (fun _ ↦ hτ) (fun a ha ↦ hfaith a (ha ()))
    hsurj hT.map_one fun x y ↦
      hT.isUnit_map ((NormedSpace.isUnit_exp x).mul (NormedSpace.isUnit_exp y))

end MainJordanTheorem

/-- Every pair $(B, A)$ consisting of a unital complex Banach algebra $B$ and a unital finite
$C^*$-algebra $A$ satisfies the Kaplansky–Aupetit property `SatisfiesKaplanskyAupetit B A`. -/
theorem satisfiesKaplanskyAupetit_of_isFiniteCStarAlgebra (B A : Type*)
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (hA : IsFiniteCStarAlgebra A) :
    SatisfiesKaplanskyAupetit B A :=
  fun _ _ hsurj hT a ↦ (isJordanHom_of_surjective_isUnitalInvertibilityPreserving hA hsurj hT).1 a

/-! ### 4. Spectrum-Preserving, Simple-$C^*$, and Principal-Component Corollaries -/

section Corollaries

/-- Every unital Jordan homomorphism $T : B \to A$ between unital $\mathbb{C}$-algebras preserves
invertible elements. -/
theorem isUnit_map_of_isJordanHom {B A : Type*} [Ring B] [Algebra ℂ B] [Ring A] [Algebra ℂ A]
    {T : B →ₗ[ℂ] A} (h1 : T 1 = 1) (hsq : ∀ a : B, T (a ^ 2) = T a ^ 2)
    {u : B} (hu : IsUnit u) : IsUnit (T u) := by
  have haba :=
    (LinearMap.isJordanHom_iff_map_mul_self h1 (isUnit_iff_ne_zero.mpr two_ne_zero)).mp hsq
  rcases hu with ⟨u, rfl⟩
  let v : B := ↑u⁻¹
  have hl : (T (u : B) * T v ^ 2) * T (u : B) = 1 := by
    rw [← hsq v, ← haba (u : B) (v ^ 2), sq, ← mul_assoc (u : B) v v, Units.mul_inv,
      one_mul, Units.inv_mul, h1]
  have hr : T (u : B) * (T v ^ 2 * T (u : B)) = 1 := by rwa [← mul_assoc]
  have heq : T (u : B) * T v ^ 2 = T v ^ 2 * T (u : B) := by
    calc T (u : B) * T v ^ 2 = (T (u : B) * T v ^ 2) * (T (u : B) * (T v ^ 2 * T (u : B))) := by
          rw [hr, mul_one]
      _ = T v ^ 2 * T (u : B) := by
          rw [← mul_assoc (T (u : B) * T v ^ 2) (T (u : B)) (T v ^ 2 * T (u : B)), hl, one_mul]
  exact ⟨⟨T (u : B), T v ^ 2 * T (u : B), hr, heq ▸ hl⟩, rfl⟩

/-- Every bijective unital Jordan homomorphism $T : B \to A$ between unital $\mathbb{C}$-algebras
is spectrum-preserving. -/
theorem isSpectrumPreserving_of_bijective_isJordanHom {B A : Type*} [Ring B] [Algebra ℂ B]
    [Ring A] [Algebra ℂ A] {T : B →ₗ[ℂ] A} (hbij : Function.Bijective T) (h1 : T 1 = 1)
    (hsq : ∀ a : B, T (a ^ 2) = T a ^ 2) : IsSpectrumPreserving T := by
  let e : B ≃ₗ[ℂ] A := LinearEquiv.ofBijective T hbij
  have he_app (x : B) : T x = e x := rfl
  have he_one : e.symm.toLinearMap 1 = 1 := e.injective <| by
    change e (e.symm 1) = e 1; rw [e.apply_symm_apply, ← he_app, h1]
  have he_sq (y : A) : e.symm.toLinearMap (y ^ 2) = e.symm.toLinearMap y ^ 2 := e.injective <| by
    change e (e.symm (y ^ 2)) = e (e.symm y ^ 2)
    rw [e.apply_symm_apply, ← he_app, hsq (e.symm y), he_app, e.apply_symm_apply]
  intro x
  refine Subset.antisymm ((LinearMap.isUnitalInvertibilityPreserving_iff_spectrum_subset h1).mp
    ⟨h1, fun _ hu ↦ isUnit_map_of_isJordanHom h1 hsq hu⟩ x) ?_
  have hsub := (LinearMap.isUnitalInvertibilityPreserving_iff_spectrum_subset he_one).mp
    ⟨he_one, fun _ hu ↦ isUnit_map_of_isJordanHom he_one he_sq hu⟩ (T x)
  rwa [show e.symm.toLinearMap (T x) = x from e.symm_apply_apply x] at hsub

/-- Every bijective unital Jordan homomorphism $T : B \to A$ between unital normed
$\mathbb{C}$-algebras is a spectral isometry. -/
theorem isSpectralIsometry_of_bijective_isJordanHom {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedRing A] [NormedAlgebra ℂ A] {T : B →ₗ[ℂ] A} (hbij : Function.Bijective T) (h1 : T 1 = 1)
    (hsq : ∀ a : B, T (a ^ 2) = T a ^ 2) : IsSpectralIsometry T :=
  (isSpectrumPreserving_of_bijective_isJordanHom hbij h1 hsq).isSpectralIsometry

section DomainFiniteCorollaries

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private lemma isJordanIso_and_continuous_domain (hA : IsFiniteCStarAlgebra A)
    (hB : Ring.jacobson B = ⊥) {T : A →ₗ[ℂ] B} (hsurj : Function.Surjective T)
    (hspec : IsSpectrumPreserving T) :
    (Function.Bijective T ∧ T 1 = 1 ∧ (∀ a : A, T (a ^ 2) = T a ^ 2) ∧
      ∀ a b : A, T (a * b + b * a) = T a * T b + T b * T a) ∧ Continuous T := by
  have hbij : Function.Bijective T :=
    ⟨hspec.injective_of_jacobson_eq_bot (jacobson_eq_bot_of_cstarAlgebra A), hsurj⟩
  have h1 : T 1 = 1 := hspec.map_one_of_surjective hB hsurj
  let e : A ≃ₗ[ℂ] B := LinearEquiv.ofBijective T hbij
  let S : B →ₗ[ℂ] A := e.symm.toLinearMap
  have hS_one : S 1 = 1 := e.injective <| by
    change e (e.symm 1) = e 1; rw [e.apply_symm_apply]; exact h1.symm
  have hS_spec : IsSpectrumPreserving S := fun y ↦ by
    have hy : T (S y) = y := e.apply_symm_apply y; rw [← hspec (S y), hy]
  have hS_inv : S.IsUnitalInvertibilityPreserving :=
    ⟨hS_one, fun u hu ↦ (hS_spec.isUnit_iff u).mpr hu⟩
  obtain ⟨hS_sq, -⟩ :=
    isJordanHom_of_surjective_isUnitalInvertibilityPreserving hA e.symm.surjective hS_inv
  have hsq : ∀ a : A, T (a ^ 2) = T a ^ 2 := fun a ↦ e.symm.injective <| by
    change S (T (a ^ 2)) = S (T a ^ 2); rw [hS_sq (T a)]
    exact (e.symm_apply_apply (a ^ 2)).trans (congrArg (· ^ 2) (e.symm_apply_apply a)).symm
  let SL : B →L[ℂ] A :=
    { toLinearMap := S
      cont := continuous_of_surjective_isUnitalInvertibilityPreserving hA e.symm.surjective hS_inv }
  let eCL : B ≃L[ℂ] A := ContinuousLinearEquiv.ofBijective SL
    (LinearMap.ker_eq_bot.mpr e.symm.injective) (LinearMap.range_eq_top.mpr e.symm.surjective)
  have hT_eq : (T : A → B) = eCL.symm := funext fun a ↦ e.symm.injective <|
    (e.symm_apply_apply a).trans (ContinuousLinearEquiv.ofBijective_apply_symm_apply SL _ _ a).symm
  exact ⟨⟨hbij, h1, hsq,
    (LinearMap.isJordanHom_iff_map_mul_add_mul h1 (isUnit_iff_ne_zero.mpr two_ne_zero)).mp hsq⟩,
    hT_eq ▸ eCL.symm.continuous⟩

/-- **Spectrum-preserving Jordan isomorphism theorem (domain finite $C^*$-algebra)**: if $A$ is a
unital finite $C^*$-algebra, $B$ is a Jacobson-semisimple unital complex Banach algebra, and
$T : A \to B$ is a surjective spectrum-preserving $\mathbb{C}$-linear mapping, then $T$ is a unital
Jordan isomorphism. -/
theorem isJordanIso_of_surjective_isSpectrumPreserving_domain (hA : IsFiniteCStarAlgebra A)
    (hB : Ring.jacobson B = ⊥) {T : A →ₗ[ℂ] B} (hsurj : Function.Surjective T)
    (hspec : IsSpectrumPreserving T) :
    Function.Bijective T ∧ T 1 = 1 ∧ (∀ a : A, T (a ^ 2) = T a ^ 2) ∧
      ∀ a b : A, T (a * b + b * a) = T a * T b + T b * T a :=
  (isJordanIso_and_continuous_domain hA hB hsurj hspec).1

/-- Continuity in the domain-finite spectrum-preserving setting: under the hypotheses of
`isJordanIso_of_surjective_isSpectrumPreserving_domain`, $T : A \to B$ is also continuous. -/
theorem continuous_of_surjective_isSpectrumPreserving_domain (hA : IsFiniteCStarAlgebra A)
    (hB : Ring.jacobson B = ⊥) {T : A →ₗ[ℂ] B} (hsurj : Function.Surjective T)
    (hspec : IsSpectrumPreserving T) : Continuous T :=
  (isJordanIso_and_continuous_domain hA hB hsurj hspec).2

end DomainFiniteCorollaries

section CStarCodomainCorollaries

variable {B A : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Spectrum-preserving Jordan isomorphism theorem (codomain finite $C^*$-algebra)**: if $B$ is a
Jacobson-semisimple unital complex Banach algebra, $A$ is a unital finite $C^*$-algebra, and
$T : B \to A$ is a surjective spectrum-preserving $\mathbb{C}$-linear mapping, then $T$ is a
continuous unital Jordan isomorphism. -/
theorem isJordanIso_of_surjective_isSpectrumPreserving_codomain (hB : Ring.jacobson B = ⊥)
    (hA : IsFiniteCStarAlgebra A) {T : B →ₗ[ℂ] A} (hsurj : Function.Surjective T)
    (hspec : IsSpectrumPreserving T) :
    Function.Bijective T ∧ T 1 = 1 ∧ (∀ a : B, T (a ^ 2) = T a ^ 2) ∧
      (∀ a b : B, T (a * b + b * a) = T a * T b + T b * T a) ∧ Continuous T := by
  have hinj : Function.Injective T := hspec.injective_of_jacobson_eq_bot hB
  have h1 : T 1 = 1 := hspec.map_one_of_surjective (jacobson_eq_bot_of_cstarAlgebra A) hsurj
  have hT_inv : T.IsUnitalInvertibilityPreserving := ⟨h1, fun u hu ↦ (hspec.isUnit_iff u).mpr hu⟩
  obtain ⟨hsq, hanti⟩ := isJordanHom_of_surjective_isUnitalInvertibilityPreserving hA hsurj hT_inv
  exact ⟨⟨hinj, hsurj⟩, h1, hsq, hanti,
    continuous_of_surjective_isUnitalInvertibilityPreserving hA hsurj hT_inv⟩

/-- **Simple $C^*$-algebra corollary**: if $B$ is a unital complex Banach algebra, $A$ is a simple
unital $C^*$-algebra carrying a tracial state $\tau$, and $T : B \to A$ is a surjective unital
invertibility-preserving $\mathbb{C}$-linear mapping, then $T$ is a Jordan homomorphism. -/
theorem isJordanHom_of_surjective_isSimpleCStarAlgebra
    (hS : CStarAlgebra.IsSimpleCStarAlgebra A) {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {T : B →ₗ[ℂ] A} (hsurj : Function.Surjective T) (hT : T.IsUnitalInvertibilityPreserving) :
    (∀ a : B, T (a ^ 2) = T a ^ 2) ∧
      ∀ a b : B, T (a * b + b * a) = T a * T b + T b * T a :=
  isJordanHom_of_surjective_isUnitalInvertibilityPreserving
    ⟨τ, hτ, isFaithful_of_isSimpleCStarAlgebra hS hτ⟩ hsurj hT

/-- **Principal-component corollary**: if $B$ is a unital complex Banach algebra, $A$ is a unital
finite $C^*$-algebra, and $T : B \to A$ is a surjective unital $\mathbb{C}$-linear mapping sending
the principal component $G_1(B)$ into the group of units of $A$, then $T$ is a Jordan
homomorphism. -/
theorem isJordanHom_of_surjective_maps_principalComponent (hA : IsFiniteCStarAlgebra A)
    {T : B →ₗ[ℂ] A} (hsurj : Function.Surjective T) (h1 : T 1 = 1)
    (hG1 : ∀ u ∈ principalComponent B, IsUnit (T (u : B))) :
    (∀ a : B, T (a ^ 2) = T a ^ 2) ∧
      ∀ a b : B, T (a * b + b * a) = T a * T b + T b * T a := by
  obtain ⟨τ, hτ, hfaith⟩ := hA
  refine isJordanHom_of_surjective_preserves_two_exp_faithfulFamily
    (ι := Unit) (τ := fun _ ↦ τ) (fun _ ↦ hτ) (fun a ha ↦ hfaith a (ha ()))
    hsurj h1 fun x y ↦ ?_
  let u : Bˣ := expUnit x * expUnit y
  simpa [u] using hG1 u ((principalComponent_eq_prod_exp u).mpr ⟨[x, y], by simp [u]⟩)

/-- **Exponential-spectrum shrinking corollary**: if $B$ is a unital complex Banach algebra, $A$ is
a unital finite $C^*$-algebra, and $T : B \to A$ is a surjective unital $\mathbb{C}$-linear mapping
satisfying $\sigma(T x) \subseteq \sigma_\varepsilon(x)$ for all $x \in B$, then $T$ is a Jordan
homomorphism. -/
theorem isJordanHom_of_surjective_spectrum_subset_exponentialSpectrum
    (hA : IsFiniteCStarAlgebra A) {T : B →ₗ[ℂ] A}
    (hsurj : Function.Surjective T) (h1 : T 1 = 1)
    (hspec : ∀ x : B, spectrum ℂ (T x) ⊆ exponentialSpectrum x) :
    (∀ a : B, T (a ^ 2) = T a ^ 2) ∧
      ∀ a b : B, T (a * b + b * a) = T a * T b + T b * T a := by
  refine isJordanHom_of_surjective_maps_principalComponent hA hsurj h1 fun u hu ↦ ?_
  by_contra hnu
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ (T (-(u : B))) := by
    rwa [spectrum.mem_iff, map_zero, map_neg, zero_sub, neg_neg]
  exact hspec (-(u : B)) h0_mem ⟨u, hu, by simp⟩

end CStarCodomainCorollaries

end Corollaries

/-! ### 5. Noncommutative Intended-Domain Witness on $\mathrm{M}_2(\mathbb{C})$ -/

section MatrixTransposeWitness

/-- Matrix transposition on `CStarMatrix (Fin k) (Fin k) ℂ` bundled as a $\mathbb{C}$-linear map. -/
def cstarMatrixTranspose (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ where
  toFun M := CStarMatrix.ofMatrix (Matrix.transpose (CStarMatrix.ofMatrix.symm M))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Definitional formula for `cstarMatrixTranspose`. -/
theorem cstarMatrixTranspose_def (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    cstarMatrixTranspose k M =
      CStarMatrix.ofMatrix (Matrix.transpose (CStarMatrix.ofMatrix.symm M)) := rfl

/-- Entrywise evaluation of `cstarMatrixTranspose`. -/
@[simp, grind =]
theorem cstarMatrixTranspose_apply (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    cstarMatrixTranspose k M i j = M j i := rfl

private lemma cstarMatrixTranspose_mul (k : ℕ) (M N : CStarMatrix (Fin k) (Fin k) ℂ) :
    cstarMatrixTranspose k (M * N) = cstarMatrixTranspose k N * cstarMatrixTranspose k M := by
  ext i j; simp [CStarMatrix.mul_apply, mul_comm]

/-- **Concrete noncommutative witness on $\mathrm{M}_2(\mathbb{C})$**: matrix transposition
`T := cstarMatrixTranspose 2` simultaneously inhabits all hypotheses of the main theorem and its
corollaries, satisfies $T(M^2) = (T M)^2$ for all $M$, and is not multiplicative. -/
theorem cstarMatrix_finTwo_transpose_witness :
    let T := cstarMatrixTranspose 2
    IsFiniteCStarAlgebra (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      CStarAlgebra.IsSimpleCStarAlgebra (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      (CStarMatrix.normalizedTrace 2).IsTracialState ∧
      Ring.jacobson (CStarMatrix (Fin 2) (Fin 2) ℂ) = ⊥ ∧
      Function.Bijective T ∧ T.IsUnitalInvertibilityPreserving ∧
      IsSpectrumPreserving T ∧ IsSpectralIsometry T ∧
      (∀ u ∈ principalComponent (CStarMatrix (Fin 2) (Fin 2) ℂ),
        IsUnit (T (u : CStarMatrix (Fin 2) (Fin 2) ℂ))) ∧
      (∀ M : CStarMatrix (Fin 2) (Fin 2) ℂ, T (M ^ 2) = T M ^ 2) ∧
      ∃ X Y : CStarMatrix (Fin 2) (Fin 2) ℂ, T (X * Y) ≠ T X * T Y := by
  let T := cstarMatrixTranspose 2
  have hbij : Function.Bijective T := Function.Involutive.bijective fun M ↦ by ext i j; rfl
  have h1 : T 1 = 1 := by ext i j; simp [T, CStarMatrix.one_apply, eq_comm]
  have hsq : ∀ M : CStarMatrix (Fin 2) (Fin 2) ℂ, T (M ^ 2) = T M ^ 2 := fun M ↦ by
    simp [T, sq, cstarMatrixTranspose_mul]
  have hspec : IsSpectrumPreserving T := isSpectrumPreserving_of_bijective_isJordanHom hbij h1 hsq
  have hinv : T.IsUnitalInvertibilityPreserving := ⟨h1, fun u hu ↦ (hspec.isUnit_iff u).mpr hu⟩
  refine ⟨isFiniteCStarAlgebra_cstarMatrix 2,
    CStarAlgebra.isSimpleCStarAlgebra_cstarMatrix (by decide),
    (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace 2).1,
    jacobson_eq_bot_of_cstarAlgebra _, hbij, hinv, hspec, hspec.isSpectralIsometry,
    fun u _ ↦ hinv.isUnit_map u.isUnit, hsq,
    CStarMatrix.stdBasis 0 1, CStarMatrix.stdBasis 1 0, fun hEq ↦ ?_⟩
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hEq
  have htr01 : T (CStarMatrix.stdBasis 0 1) = CStarMatrix.stdBasis 1 0 := by
    ext a b; simp [T, and_comm]
  have htr10 : T (CStarMatrix.stdBasis 1 0) = CStarMatrix.stdBasis 0 1 := by
    ext a b; simp [T, and_comm]
  rw [CStarMatrix.stdBasis_mul, htr01, htr10, CStarMatrix.stdBasis_mul] at h00
  simp at h00

end MatrixTransposeWitness

end Papers.arxiv_2301_00208
