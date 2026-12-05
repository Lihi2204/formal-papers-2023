module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099 (v1),
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09099.KeyConcentration

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Exponential Cavity Concentration and Conditional Gaussian Moment Bounds

This module establishes `HasGaussianDerivMoments` for the exponential test functions
$U(x) = e^{c x}$ and $U(x) = x e^{c x}$, derives conditional Gaussian exponential moment bounds for
quenched spin functionals under MSK probes, and proves the exponential and weighted-exponential
cavity concentration corollaries from Section 2 of Wu (`arXiv:2308.09099v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_09099.hasGaussianDerivMoments_exp_mul`: $U(x) = e^{c x}$ satisfies
  `HasGaussianDerivMoments`.
- `Papers.arxiv_2308_09099.hasGaussianDerivMoments_id_mul_exp_mul`: $U(x) = x e^{c x}$ satisfies
  `HasGaussianDerivMoments`.
- `Papers.arxiv_2308_09099.cor1_exp_concentration`,
  `Papers.arxiv_2308_09099.cor1_weighted_exp_concentration`: $(2k)$-th moment concentration for
  exponential and centered-spin-weighted exponential cavity tilts (`cor1_exp_uniform`,
  `cor1_weighted_exp_uniform` uniform over empirical species weights).

## Source correspondence

In `main.tex` (`arXiv:2308.09099v1`, Section 2):
- `\label{cor:1}` (`main.tex:195-206`, proof `main.tex:208-234`): `cor1_exp_concentration`,
  `cor1_weighted_exp_concentration`, `cor1_exp_uniform`, `cor1_weighted_exp_uniform`.

## Formalization Notes

Minor typographical slips in `main.tex` corrected here:
- `main.tex:202`: summand written $\eta_j^s \bar{\sigma}_i$ for $\eta_j^s \bar{\sigma}_j$, and
  exponent $^{2k}$ omitted on the outer parentheses of the second display (`main.tex:202-203`),
  matching the $(2k)$-th moment proof (`main.tex:225-233`, `main.tex:283`).
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology Matrix.Norms.L2Operator

/-! ### 1. Exponential Test Functions and Gaussian Moments -/

section ExponentialTestFunctions

private lemma iteratedDeriv_affine_exp_mul (c : ℝ) :
    ∀ (ℓ : ℕ) (a b x : ℝ),
      iteratedDeriv ℓ (fun y : ℝ ↦ (a * y + b) * Real.exp (c * y)) x =
        (a * c ^ ℓ * x + (b * c ^ ℓ + (ℓ : ℝ) * a * c ^ (ℓ - 1))) * Real.exp (c * x)
  | 0, a, b, x => by simp
  | ℓ + 1, a, b, x => by
    have hd : deriv (fun y : ℝ ↦ (a * y + b) * Real.exp (c * y)) =
        fun y : ℝ ↦ ((a * c) * y + (a + b * c)) * Real.exp (c * y) := by
      ext y
      have h1 : HasDerivAt (fun z : ℝ ↦ a * z + b) a y := by
        simpa using ((hasDerivAt_id y).const_mul a).add_const b
      have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (c * z)) (c * Real.exp (c * y)) y := by
        simpa [mul_comm] using ((hasDerivAt_id y).const_mul c).exp
      rw [(h1.fun_mul h2).deriv]; ring
    rw [iteratedDeriv_succ', hd, iteratedDeriv_affine_exp_mul c ℓ (a * c) (a + b * c) x]
    rcases ℓ with _ | m
    · simp; ring
    · simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma iteratedDeriv_exp_mul (c : ℝ) (ℓ : ℕ) (x : ℝ) :
    iteratedDeriv ℓ (fun y : ℝ ↦ Real.exp (c * y)) x = c ^ ℓ * Real.exp (c * x) := by
  have hf : (fun y : ℝ ↦ Real.exp (c * y)) = fun y : ℝ ↦ (0 * y + 1) * Real.exp (c * y) := by
    ext y; ring
  rw [hf, iteratedDeriv_affine_exp_mul]
  ring

private lemma iteratedDeriv_id_mul_exp_mul (c : ℝ) (ℓ : ℕ) (x : ℝ) :
    iteratedDeriv ℓ (fun y : ℝ ↦ y * Real.exp (c * y)) x =
      (c ^ ℓ * x + (ℓ : ℝ) * c ^ (ℓ - 1)) * Real.exp (c * x) := by
  have hf : (fun y : ℝ ↦ y * Real.exp (c * y)) = fun y : ℝ ↦ (1 * y + 0) * Real.exp (c * y) := by
    ext y; ring
  rw [hf, iteratedDeriv_affine_exp_mul]
  ring

/-- Elementary bound $|x| \le e^x + e^{-x}$ for all $x \in \mathbb{R}$. -/
theorem abs_le_exp_add_exp_neg (x : ℝ) : |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]
    linarith [Real.add_one_le_exp (-x), Real.exp_pos x]

private lemma one_le_exp_add_exp_neg (x : ℝ) : 1 ≤ Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with hx | hx
  · linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
  · linarith [Real.add_one_le_exp (-x), Real.exp_pos x]

private lemma add_nonneg_pow_le_two_pow {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (k : ℕ) :
    (u + w) ^ k ≤ (2 : ℝ) ^ k * (u ^ k + w ^ k) := by
  rcases le_total u w with h | h
  · calc (u + w) ^ k ≤ (2 * w) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (2 : ℝ) ^ k * w ^ k := mul_pow 2 w k
      _ ≤ (2 : ℝ) ^ k * (u ^ k + w ^ k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hu k)) (by positivity)
  · calc (u + w) ^ k ≤ (2 * u) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (2 : ℝ) ^ k * u ^ k := mul_pow 2 u k
      _ ≤ (2 : ℝ) ^ k * (u ^ k + w ^ k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hw k)) (by positivity)

/-- For every $c \in \mathbb{R}$, the exponential test function $U(x) = e^{c x}$ is smooth and has
finite Gaussian derivative moments of all orders. -/
theorem hasGaussianDerivMoments_exp_mul (c : ℝ) :
    HasGaussianDerivMoments (fun x : ℝ ↦ Real.exp (c * x)) := by
  rw [hasGaussianDerivMoments_iff]
  refine ⟨Real.contDiff_exp.comp (contDiff_const.mul contDiff_id), fun ℓ k _ _ μ v ↦ ?_⟩
  have heq : (fun x : ℝ ↦ |iteratedDeriv ℓ (fun y : ℝ ↦ Real.exp (c * y)) x| ^ k) =
      fun x : ℝ ↦ |c ^ ℓ| ^ k * Real.exp (((k : ℝ) * c) * x) := by
    ext x
    rw [iteratedDeriv_exp_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [heq]
  exact (integrable_exp_mul_gaussianReal ((k : ℝ) * c)).const_mul _

/-- For every $c \in \mathbb{R}$, the weighted exponential test function $U(x) = x e^{c x}$ is
smooth and has finite Gaussian derivative moments of all orders. -/
theorem hasGaussianDerivMoments_id_mul_exp_mul (c : ℝ) :
    HasGaussianDerivMoments (fun x : ℝ ↦ x * Real.exp (c * x)) := by
  rw [hasGaussianDerivMoments_iff]
  refine ⟨contDiff_id.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)),
    fun ℓ k _ _ μ v ↦ ?_⟩
  let A : ℝ := |c ^ ℓ| + |(ℓ : ℝ) * c ^ (ℓ - 1)|
  have hA_nn : 0 ≤ A := by positivity
  have hmaj : Integrable
      (fun x : ℝ ↦ ((2 : ℝ) ^ k * A ^ k) *
        (Real.exp (((k : ℝ) * (c + 1)) * x) + Real.exp (((k : ℝ) * (c - 1)) * x)))
      (gaussianReal μ v) :=
    ((integrable_exp_mul_gaussianReal _).add (integrable_exp_mul_gaussianReal _)).const_mul _
  have hmeas : Measurable
      (fun x : ℝ ↦ |iteratedDeriv ℓ (fun y : ℝ ↦ y * Real.exp (c * y)) x| ^ k) := by
    simp_rw [iteratedDeriv_id_mul_exp_mul]
    fun_prop
  refine hmaj.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k), iteratedDeriv_id_mul_exp_mul,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  have hlin : |c ^ ℓ * x + (ℓ : ℝ) * c ^ (ℓ - 1)| ≤ A * (Real.exp x + Real.exp (-x)) := by
    have h1 := abs_add_le (c ^ ℓ * x) ((ℓ : ℝ) * c ^ (ℓ - 1))
    rw [abs_mul] at h1
    have h2 := abs_le_exp_add_exp_neg x
    have h3 := one_le_exp_add_exp_neg x
    dsimp only [A]
    nlinarith [abs_nonneg (c ^ ℓ), abs_nonneg ((ℓ : ℝ) * c ^ (ℓ - 1))]
  have hprod : (|c ^ ℓ * x + (ℓ : ℝ) * c ^ (ℓ - 1)| * Real.exp (c * x)) ≤
      A * (Real.exp ((c + 1) * x) + Real.exp ((c - 1) * x)) := by
    calc |c ^ ℓ * x + (ℓ : ℝ) * c ^ (ℓ - 1)| * Real.exp (c * x)
        ≤ (A * (Real.exp x + Real.exp (-x))) * Real.exp (c * x) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = A * (Real.exp x * Real.exp (c * x) + Real.exp (-x) * Real.exp (c * x)) := by ring
      _ = A * (Real.exp ((c + 1) * x) + Real.exp ((c - 1) * x)) := by
          have he1 : Real.exp x * Real.exp (c * x) = Real.exp ((c + 1) * x) := by
            rw [← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (-x) * Real.exp (c * x) = Real.exp ((c - 1) * x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he1, he2]
  refine (pow_le_pow_left₀ (by positivity) hprod k).trans ?_
  rw [mul_pow]
  have hp := add_nonneg_pow_le_two_pow (Real.exp_pos ((c + 1) * x)).le
    (Real.exp_pos ((c - 1) * x)).le k
  simp_rw [← Real.exp_nat_mul] at hp
  calc A ^ k * (Real.exp ((c + 1) * x) + Real.exp ((c - 1) * x)) ^ k
      ≤ A ^ k * ((2 : ℝ) ^ k *
          (Real.exp ((k : ℝ) * ((c + 1) * x)) + Real.exp ((k : ℝ) * ((c - 1) * x)))) :=
        mul_le_mul_of_nonneg_left hp (pow_nonneg hA_nn k)
    _ = ((2 : ℝ) ^ k * A ^ k) *
          (Real.exp (((k : ℝ) * (c + 1)) * x) + Real.exp (((k : ℝ) * (c - 1)) * x)) := by
        simp_rw [mul_assoc ((k : ℝ))]
        ring

/-- Standard Gaussian integral of $\exp(c \cdot (z \sigma_0))$. -/
theorem integral_exp_mul_scale_gaussianReal (c σ₀ : ℝ) :
    ∫ z : ℝ, Real.exp (c * (z * σ₀)) ∂gaussianReal 0 1 = Real.exp (c ^ 2 * σ₀ ^ 2 / 2) := by
  have heq : (fun z : ℝ ↦ Real.exp (c * (z * σ₀))) =
      fun z : ℝ ↦ Real.exp ((c * σ₀) * z) := by ext z; ring_nf
  rw [heq, TauCeti.Probability.gaussian_exp_integral]
  congr 1; ring

/-- Standard Gaussian integral of $(z \sigma_0) \exp(c \cdot (z \sigma_0))$. -/
theorem integral_id_mul_exp_mul_scale_gaussianReal (c σ₀ : ℝ) :
    ∫ z : ℝ, (z * σ₀) * Real.exp (c * (z * σ₀)) ∂gaussianReal 0 1 =
      c * σ₀ ^ 2 * Real.exp (c ^ 2 * σ₀ ^ 2 / 2) := by
  have heq : (fun z : ℝ ↦ (z * σ₀) * Real.exp (c * (z * σ₀))) =
      fun z : ℝ ↦ σ₀ * (z * Real.exp ((c * σ₀) * z)) := by
    ext z
    have he : c * (z * σ₀) = (c * σ₀) * z := by ring
    rw [he]; ring
  rw [heq, integral_const_mul, TauCeti.Probability.gaussian_x_exp_integral]
  ring_nf

end ExponentialTestFunctions

/-! ### 2. Conditional Gaussian Exponential Moment Bounds -/

section ConditionalProbeMgf

private lemma quenched_exp_probe_weighted_le {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} {s : Fin m}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hprobe : IsMskProbe Δ2 species s P g η)
    {w₀ : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw₀ : ∀ j, |w₀ j| ≤ B) (t₀ : ℝ) :
    Integrable
        (fun ω ↦ Real.exp (t₀ * ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * w₀ j))) P ∧
      ∫ ω, Real.exp (t₀ * ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * w₀ j)) ∂P ≤
        Real.exp ((t₀ ^ 2 * B ^ 2 / 2) * ∑ t : Fin m, Δ2 s t) := by
  obtain ⟨hmeas_η, hind_η, hlaw_η, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  have hid_gauss : HasGaussianLaw η P :=
    hind_η.hasGaussianLaw fun j ↦ (hlaw_η j).hasGaussianLaw
  let S_lin : (Fin N → ℝ) →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y ↦ (1 / Real.sqrt N) * ∑ j : Fin N, y j * w₀ j
          map_add' := fun x y ↦ by
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
          map_smul' := fun c x ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      cont := continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).mul continuous_const) }
  let S : Ω → ℝ := fun ω ↦ (1 / Real.sqrt N) * ∑ j : Fin N, η ω j * w₀ j
  have hS_gauss : HasGaussianLaw S P := hid_gauss.map_fun S_lin
  have hint_j : ∀ j : Fin N, Integrable (fun ω ↦ η ω j) P :=
    fun j ↦ (hlaw_η j).hasGaussianLaw.integrable
  have hmean_j : ∀ j : Fin N, ∫ ω, η ω j ∂P = 0 := fun j ↦ by
    rw [(hlaw_η j).integral_eq, integral_id_gaussianReal]
  have hS_mean : ∫ ω, S ω ∂P = 0 := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hint_j j).mul_const _]
    have hz : ∑ j : Fin N, ∫ ω, η ω j * w₀ j ∂P = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [integral_mul_const, hmean_j j, zero_mul]
    rw [hz, mul_zero]
  let v_var : ℝ≥0 := Var[S; P].toNNReal
  have hS_meas : Measurable S :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (hmeas_η j).mul_const _)
  have hS_law : HasLaw S (gaussianReal 0 v_var) P := by
    refine ⟨hS_meas.aemeasurable, ?_⟩
    rw [hS_gauss.map_eq_gaussianReal, hS_mean]
  have hint_exp : Integrable (fun ω ↦ Real.exp (t₀ * S ω)) P := by
    refine (integrable_map_measure (f := S) (g := fun x : ℝ ↦ Real.exp (t₀ * x))
      (by fun_prop) hS_meas.aemeasurable).mp ?_
    rw [hS_law.map_eq]
    exact integrable_exp_mul_gaussianReal t₀
  have hmgf_eq : ∫ ω, Real.exp (t₀ * S ω) ∂P = Real.exp ((v_var : ℝ) * t₀ ^ 2 / 2) := by
    have hm := mgf_gaussianReal hS_law t₀
    simpa [ProbabilityTheory.mgf] using hm
  have hv_le : (v_var : ℝ) ≤ B ^ 2 * ∑ t : Fin m, Δ2 s t := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _),
      variance_eq_integral hS_meas.aemeasurable, hS_mean]
    simp only [sub_zero]
    have hsq_j : ∀ j : Fin N, ∫ ω, (η ω j) ^ 2 ∂P = Δ2 s (species j) := fun j ↦ by
      have hm := (hlaw_η j).map_eq
      calc ∫ ω, (η ω j) ^ 2 ∂P
          = ∫ x : ℝ, x ^ 2 ∂(P.map fun ω ↦ η ω j) :=
            (integral_map (hlaw_η j).aemeasurable ((continuous_pow 2).aestronglyMeasurable)).symm
        _ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (Real.toNNReal (Δ2 s (species j))) := by rw [hm]
        _ = Δ2 s (species j) := by
            rw [integral_sq_gaussianReal_zero, Real.coe_toNNReal _ (hΔ2 _ _)]
    have hprod_ij : ∀ i j : Fin N, Integrable (fun ω ↦ η ω i * η ω j) P := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        have heq : (fun ω ↦ η ω i * η ω i) = fun ω ↦ (η ω i) ^ 2 := by ext ω; ring
        rw [heq]
        exact (((hlaw_η i).hasGaussianLaw).memLp (p := (2 : ℝ≥0∞))
          (by simp)).integrable_norm_pow' |>.congr (ae_of_all _ fun _ ↦ by simp)
      · exact (hind_η.indepFun hij).integrable_mul (hint_j i) (hint_j j)
    have hcov_ij : ∀ i j : Fin N,
        ∫ ω, η ω i * η ω j ∂P = if i = j then Δ2 s (species j) else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, ← sq]; exact hsq_j i
      · simp only [hij, ↓reduceIte]
        rw [(hind_η.indepFun hij).integral_fun_mul_eq_mul_integral
          (hint_j i).aestronglyMeasurable (hint_j j).aestronglyMeasurable,
          hmean_j i, hmean_j j, mul_zero]
    have hexp_sq : (fun ω ↦ S ω ^ 2) = fun ω ↦
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, (w₀ i * w₀ j) * (η ω i * η ω j) := by
      ext ω; dsimp only [S]
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← one_div, sq,
        Finset.sum_mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp_sq, integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hprod_ij i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hprod_ij _ j).const_mul _,
      integral_const_mul, hcov_ij]
    have hdiag : (∑ i : Fin N, ∑ j : Fin N,
        (w₀ i * w₀ j) * (if i = j then Δ2 s (species j) else 0)) =
        ∑ i : Fin N, w₀ i ^ 2 * Δ2 s (species i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    rw [hdiag]
    have hterm_le : ∀ i : Fin N,
        w₀ i ^ 2 * Δ2 s (species i) ≤ B ^ 2 * ∑ t : Fin m, Δ2 s t := fun i ↦ by
      have h1 : w₀ i ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (w₀ i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hw₀ i) 2
      have h2 : Δ2 s (species i) ≤ ∑ t : Fin m, Δ2 s t :=
        Finset.single_le_sum (fun t _ ↦ hΔ2 s t) (Finset.mem_univ (species i))
      exact mul_le_mul h1 h2 (hΔ2 s (species i)) (pow_nonneg hB 2)
    calc (1 / (N : ℝ)) * ∑ i : Fin N, w₀ i ^ 2 * Δ2 s (species i)
        ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (B ^ 2 * ∑ t : Fin m, Δ2 s t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) (by positivity)
      _ = B ^ 2 * ∑ t : Fin m, Δ2 s t := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
          field_simp [hN_ne]
  refine ⟨hint_exp, ?_⟩
  rw [hmgf_eq]
  refine Real.exp_le_exp.mpr ?_
  calc (v_var : ℝ) * t₀ ^ 2 / 2
      ≤ (B ^ 2 * ∑ t : Fin m, Δ2 s t) * t₀ ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le (sq_nonneg t₀)) (by norm_num)
    _ = (t₀ ^ 2 * B ^ 2 / 2) * ∑ t : Fin m, Δ2 s t := by ring

private lemma integrable_and_integral_exp_probe_weighted_le {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} {s : Fin m}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hg : IsMskDisorder Δ2 species P g)
    (hprobe : IsMskProbe Δ2 species s P g η)
    {w_fn : (Fin N → Fin N → ℝ) → Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw_upper : ∀ g₀, w_fn (matOfUpper (upperDisorder g₀)) = w_fn g₀)
    (hw_cont : ∀ j, Continuous (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦
      w_fn (matOfUpper u) j))
    (hw_bdd : ∀ g₀ j, |w_fn g₀ j| ≤ B) (t₀ : ℝ) :
    Integrable
        (fun ω ↦ Real.exp (t₀ * ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * w_fn (g ω) j))) P ∧
      ∫ ω, Real.exp (t₀ * ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * w_fn (g ω) j)) ∂P ≤
        Real.exp ((t₀ ^ 2 * B ^ 2 / 2) * ∑ t : Fin m, Δ2 s t) := by
  obtain ⟨hP, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, hind_gη⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  let ug_fn : Ω → ({p : Fin N × Fin N // p.1 < p.2} → ℝ) := fun ω ↦ upperDisorder (g ω)
  have hug_meas : Measurable ug_fn := Measurable.of_eval fun p ↦ by
    simp only [ug_fn, upperDisorder_apply]; exact hmeas_g p.1.1 p.1.2
  have hη_meas : Measurable η := Measurable.of_eval hmeas_η
  let P_ug := P.map ug_fn
  let P_η := P.map η
  have : IsProbabilityMeasure P_ug :=
    (Measure.isProbabilityMeasure_map_iff hug_meas.aemeasurable).mpr hP
  have hjoint : P.map (fun ω ↦ (ug_fn ω, η ω)) = P_ug.prod P_η :=
    (hind_gη.hasLaw_prod ⟨hug_meas.aemeasurable, rfl⟩ ⟨hη_meas.aemeasurable, rfl⟩).map_eq
  let M_bd : ℝ := Real.exp ((t₀ ^ 2 * B ^ 2 / 2) * ∑ t : Fin m, Δ2 s t)
  let G : (({p : Fin N × Fin N // p.1 < p.2} → ℝ) × (Fin N → ℝ)) → ℝ :=
    fun pair ↦ Real.exp (t₀ * ((1 / Real.sqrt N) *
      ∑ j : Fin N, pair.2 j * w_fn (matOfUpper pair.1) j))
  have hG_cont : Continuous G :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp continuous_snd).mul ((hw_cont j).comp continuous_fst))))
  let Z : Ω → ℝ :=
    fun ω ↦ Real.exp (t₀ * ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * w_fn (g ω) j))
  have hZ_eq : ∀ ω, Z ω = G (ug_fn ω, η ω) := fun ω ↦ by
    dsimp only [Z, G, ug_fn]; rw [hw_upper (g ω)]
  have hZ_meas : Measurable Z := by
    have heq : Z = fun ω ↦ G (ug_fn ω, η ω) := funext hZ_eq
    rw [heq]; exact hG_cont.measurable.comp (hug_meas.prodMk hη_meas)
  have hinner_le : ∀ u : {p : Fin N × Fin N // p.1 < p.2} → ℝ,
      (∫⁻ y, ENNReal.ofReal (G (u, y)) ∂P_η) ≤ ENNReal.ofReal M_bd := by
    intro u
    have hGu_cont : Continuous (fun y : Fin N → ℝ ↦ G (u, y)) :=
      hG_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨hint_u, hle_u⟩ := quenched_exp_probe_weighted_le hN hΔ2 hprobe hB
      (hw_bdd (matOfUpper u)) t₀
    calc ∫⁻ y, ENNReal.ofReal (G (u, y)) ∂P_η
        = ∫⁻ ω, ENNReal.ofReal (G (u, η ω)) ∂P :=
          lintegral_map (ENNReal.continuous_ofReal.comp hGu_cont).measurable hη_meas
      _ = ENNReal.ofReal (∫ ω, G (u, η ω) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hint_u
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
      _ ≤ ENNReal.ofReal M_bd := ENNReal.ofReal_le_ofReal hle_u
  have hlint_le : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) ≤ ENNReal.ofReal M_bd := by
    simp_rw [hZ_eq]
    calc ∫⁻ ω, ENNReal.ofReal (G (ug_fn ω, η ω)) ∂P
        = ∫⁻ pair, ENNReal.ofReal (G pair) ∂(P.map (fun ω ↦ (ug_fn ω, η ω))) :=
          (lintegral_map (ENNReal.continuous_ofReal.comp hG_cont).measurable
            (hug_meas.prodMk hη_meas)).symm
      _ = ∫⁻ pair, ENNReal.ofReal (G pair) ∂(P_ug.prod P_η) := by rw [hjoint]
      _ ≤ ∫⁻ u, ∫⁻ y, ENNReal.ofReal (G (u, y)) ∂P_η ∂P_ug := MeasureTheory.lintegral_prod_le _
      _ ≤ ∫⁻ _u, ENNReal.ofReal M_bd ∂P_ug := lintegral_mono hinner_le
      _ = ENNReal.ofReal M_bd := by simp [measure_univ]
  have hZ_int : Integrable Z P := by
    refine ⟨hZ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (∫⁻ ω, ENNReal.ofReal ‖Z ω‖ ∂P) = ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P :=
      lintegral_congr fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hZ_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlint_le

private lemma sum_weight_even_pow_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1) (f : ι → ℝ) (k : ℕ) :
    (∑ i : ι, w i * f i) ^ (2 * k) ≤ ∑ i : ι, w i * f i ^ (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hw_sum]
  · have hconv : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x ^ (2 * k)) :=
      Even.convexOn_pow ⟨k, by omega⟩
    have hj := hconv.map_sum_le (t := Finset.univ) (w := w) (p := f)
      (fun i _ ↦ hw_nn i) (by simpa using hw_sum) (fun _ _ ↦ Set.mem_univ _)
    simpa only [smul_eq_mul] using hj

/-- Uniform $(2k)$-th moment bound for the Gibbs average of $\exp(c N^{-1/2} \sum_j \eta_j^s
\bar{\sigma}_j)$ via conditioning on the disorder and discrete Jensen's inequality. -/
theorem gibbs_exp_probe_centeredSpin_pow_le {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} {s : Fin m}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hg : IsMskDisorder Δ2 species P g)
    (hprobe : IsMskProbe Δ2 species s P g η)
    (β' h c : ℝ) (k : ℕ) :
    Integrable
        (fun ω ↦ (mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp (c * ((1 / Real.sqrt N) *
            ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))) ^ (2 * k)) P ∧
      ∫ ω, (mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp (c * ((1 / Real.sqrt N) *
            ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))) ^ (2 * k) ∂P ≤
        Real.exp ((8 * (k : ℝ) ^ 2 * c ^ 2) * ∑ t : Fin m, Δ2 s t) := by
  obtain ⟨hP, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, hind_gη⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  let ug_fn : Ω → ({p : Fin N × Fin N // p.1 < p.2} → ℝ) := fun ω ↦ upperDisorder (g ω)
  have hug_meas : Measurable ug_fn := Measurable.of_eval fun p ↦ by
    simp only [ug_fn, upperDisorder_apply]; exact hmeas_g p.1.1 p.1.2
  have hη_meas : Measurable η := Measurable.of_eval hmeas_η
  let P_ug := P.map ug_fn
  let P_η := P.map η
  have : IsProbabilityMeasure P_ug :=
    (Measure.isProbabilityMeasure_map_iff hug_meas.aemeasurable).mpr hP
  have hjoint : P.map (fun ω ↦ (ug_fn ω, η ω)) = P_ug.prod P_η :=
    (hind_gη.hasLaw_prod ⟨hug_meas.aemeasurable, rfl⟩ ⟨hη_meas.aemeasurable, rfl⟩).map_eq
  let M_bd : ℝ := Real.exp ((8 * (k : ℝ) ^ 2 * c ^ 2) * ∑ t : Fin m, Δ2 s t)
  let G : (({p : Fin N × Fin N // p.1 < p.2} → ℝ) × (Fin N → ℝ)) → ℝ :=
    fun pair ↦ (mskExpect β' h N (matOfUpper pair.1)
      (fun σ ↦ Real.exp (c * ((1 / Real.sqrt N) *
        ∑ j : Fin N, pair.2 j * centeredSpin β' h (matOfUpper pair.1) σ j)))) ^ (2 * k)
  have hfield_c : Continuous
      (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦ mskField β' N (matOfUpper u)) := by
    refine continuous_pi fun σ ↦ ?_
    simp only [mskField_def]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦
        ((continuous_matOfUpper_apply i j).mul continuous_const).mul continuous_const)
  have hrw_c : ∀ σ : Fin N → Bool, Continuous
      (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦
        replicaWeight h (mskField β' N (matOfUpper u)) σ) := fun σ ↦ by
    have hc : Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x σ) := by
      simp only [replicaWeight_def, replicaPartition_def]
      fun_prop (disch := intro _; exact
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    exact hc.comp hfield_c
  have hcs_c : ∀ (σ : Fin N → Bool) (j : Fin N), Continuous
      (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦
        centeredSpin β' h (matOfUpper u) σ j) := fun σ j ↦ by
    simp only [centeredSpin_def, mskExpect_eq_sum_replicaWeight]
    exact continuous_const.sub (continuous_finsetSum _ fun τ _ ↦ (hrw_c τ).mul continuous_const)
  have hG_cont : Continuous G := by
    dsimp only [G]
    simp_rw [mskExpect_eq_sum_replicaWeight]
    refine (continuous_finsetSum _ fun σ _ ↦ ((hrw_c σ).comp continuous_fst).mul ?_).pow (2 * k)
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul ?_))
    exact continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp continuous_snd).mul ((hcs_c σ j).comp continuous_fst)
  let Z : Ω → ℝ := fun ω ↦ (mskExpect β' h N (g ω)
    (fun σ ↦ Real.exp (c * ((1 / Real.sqrt N) *
      ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))) ^ (2 * k)
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun _ ↦ by
    dsimp only [Z]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hZ_eq : ∀ ω, Z ω = G (ug_fn ω, η ω) := fun ω ↦ by
    dsimp only [Z, G, ug_fn]
    simp_rw [centeredSpin_matOfUpper, mskExpect_matOfUpper]
  have hZ_meas : Measurable Z := by
    have heq : Z = fun ω ↦ G (ug_fn ω, η ω) := funext hZ_eq
    rw [heq]; exact hG_cont.measurable.comp (hug_meas.prodMk hη_meas)
  have hinner_le : ∀ u : {p : Fin N × Fin N // p.1 < p.2} → ℝ,
      (∫⁻ y, ENNReal.ofReal (G (u, y)) ∂P_η) ≤ ENNReal.ofReal M_bd := by
    intro u
    obtain ⟨hw_nn, _, hw_sum⟩ := replicaWeight_bounds h (mskField β' N (matOfUpper u))
    have hσ_int_le : ∀ σ : Fin N → Bool,
        Integrable (fun ω ↦ Real.exp (((2 * k : ℝ) * c) *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (matOfUpper u) σ j))) P ∧
        ∫ ω, Real.exp (((2 * k : ℝ) * c) *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (matOfUpper u) σ j)) ∂P ≤
          M_bd := fun σ ↦ by
      obtain ⟨hi, hl⟩ := quenched_exp_probe_weighted_le hN hΔ2 hprobe (by norm_num : (0 : ℝ) ≤ 2)
        (fun j ↦ abs_centeredSpin_le_two β' h (matOfUpper u) σ j) ((2 * k : ℝ) * c)
      refine ⟨hi, hl.trans_eq ?_⟩
      dsimp only [M_bd]; congr 1; ring
    let H_maj : (Fin N → ℝ) → ℝ := fun y ↦
      ∑ σ : Fin N → Bool, replicaWeight h (mskField β' N (matOfUpper u)) σ *
        Real.exp (((2 * k : ℝ) * c) *
          ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h (matOfUpper u) σ j))
    have hH_cont : Continuous H_maj :=
      continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
          (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const))))
    have hG_le_H : ∀ y : Fin N → ℝ, G (u, y) ≤ H_maj y := fun y ↦ by
      dsimp only [G, H_maj]
      rw [mskExpect_eq_sum_replicaWeight]
      refine (sum_weight_even_pow_le hw_nn hw_sum _ k).trans_eq ?_
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hH_int_P : Integrable (fun ω ↦ H_maj (η ω)) P :=
      integrable_finsetSum _ fun σ _ ↦ (hσ_int_le σ).1.const_mul _
    have hH_nn : ∀ y, 0 ≤ H_maj y := fun y ↦
      Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hw_nn σ) (Real.exp_pos _).le
    have hH_le_M : ∫ ω, H_maj (η ω) ∂P ≤ M_bd := by
      dsimp only [H_maj]
      rw [integral_finsetSum _ fun σ _ ↦ (hσ_int_le σ).1.const_mul _]
      calc ∑ σ : Fin N → Bool,
            ∫ ω, replicaWeight h (mskField β' N (matOfUpper u)) σ *
              Real.exp (((2 * k : ℝ) * c) * ((1 / Real.sqrt N) *
                ∑ j : Fin N, η ω j * centeredSpin β' h (matOfUpper u) σ j)) ∂P
          ≤ ∑ σ : Fin N → Bool, replicaWeight h (mskField β' N (matOfUpper u)) σ * M_bd := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hσ_int_le σ).2 (hw_nn σ)
        _ = M_bd := by rw [← Finset.sum_mul, hw_sum, one_mul]
    calc ∫⁻ y, ENNReal.ofReal (G (u, y)) ∂P_η
        ≤ ∫⁻ y, ENNReal.ofReal (H_maj y) ∂P_η :=
          lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hG_le_H y)
      _ = ∫⁻ ω, ENNReal.ofReal (H_maj (η ω)) ∂P :=
          lintegral_map (ENNReal.continuous_ofReal.comp hH_cont).measurable hη_meas
      _ = ENNReal.ofReal (∫ ω, H_maj (η ω) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hH_int_P (ae_of_all _ fun ω ↦ hH_nn (η ω))).symm
      _ ≤ ENNReal.ofReal M_bd := ENNReal.ofReal_le_ofReal hH_le_M
  have hlint_le : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) ≤ ENNReal.ofReal M_bd := by
    simp_rw [hZ_eq]
    calc ∫⁻ ω, ENNReal.ofReal (G (ug_fn ω, η ω)) ∂P
        = ∫⁻ pair, ENNReal.ofReal (G pair) ∂(P.map (fun ω ↦ (ug_fn ω, η ω))) :=
          (lintegral_map (ENNReal.continuous_ofReal.comp hG_cont).measurable
            (hug_meas.prodMk hη_meas)).symm
      _ = ∫⁻ pair, ENNReal.ofReal (G pair) ∂(P_ug.prod P_η) := by rw [hjoint]
      _ ≤ ∫⁻ u, ∫⁻ y, ENNReal.ofReal (G (u, y)) ∂P_η ∂P_ug := MeasureTheory.lintegral_prod_le _
      _ ≤ ∫⁻ _u, ENNReal.ofReal M_bd ∂P_ug := lintegral_mono hinner_le
      _ = ENNReal.ofReal M_bd := by simp [measure_univ]
  have hZ_int : Integrable Z P := by
    refine ⟨hZ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (∫⁻ ω, ENNReal.ofReal ‖Z ω‖ ∂P) = ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P :=
      lintegral_congr fun ω ↦ by rw [Real.norm_of_nonneg (hZ_nn ω)]
    rw [hnorm]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hZ_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (ae_of_all _ hZ_nn)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlint_le

private lemma exp_probe_magnetization_pow_le {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} {s : Fin m}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hg : IsMskDisorder Δ2 species P g)
    (hprobe : IsMskProbe Δ2 species s P g η)
    (β' h c : ℝ) (m_pow : ℕ) :
    Integrable
        (fun ω ↦ (Real.exp (c * ((1 / Real.sqrt N) *
          ∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))))) ^ m_pow) P ∧
      ∫ ω, (Real.exp (c * ((1 / Real.sqrt N) *
          ∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))))) ^ m_pow ∂P ≤
        Real.exp (((m_pow : ℝ) ^ 2 * c ^ 2 / 2) * ∑ t : Fin m, Δ2 s t) := by
  have hfield_c : Continuous
      (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦ mskField β' N (matOfUpper u)) := by
    refine continuous_pi fun σ ↦ ?_
    simp only [mskField_def]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦
        ((continuous_matOfUpper_apply i j).mul continuous_const).mul continuous_const)
  have hrw_c : ∀ σ : Fin N → Bool, Continuous
      (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦
        replicaWeight h (mskField β' N (matOfUpper u)) σ) := fun σ ↦ by
    have hc : Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x σ) := by
      simp only [replicaWeight_def, replicaPartition_def]
      fun_prop (disch := intro _; exact
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    exact hc.comp hfield_c
  have hw_cont : ∀ j : Fin N, Continuous
      (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦
        mskExpect β' h N (matOfUpper u) (fun τ ↦ isingSpin (τ j))) := fun j ↦ by
    simp_rw [mskExpect_eq_sum_replicaWeight]
    exact continuous_finsetSum _ fun τ _ ↦ (hrw_c τ).mul continuous_const
  obtain ⟨hint, hle⟩ := integrable_and_integral_exp_probe_weighted_le hN hΔ2 hg hprobe
    zero_le_one
    (fun g₀ ↦ by ext j; exact mskExpect_matOfUpper β' h g₀ _)
    hw_cont
    (fun g₀ j ↦ abs_mskExpect_spin_le_one β' h g₀ j)
    ((m_pow : ℝ) * c)
  have heq : (fun ω ↦ (Real.exp (c * ((1 / Real.sqrt N) *
      ∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))))) ^ m_pow) =
      fun ω ↦ Real.exp (((m_pow : ℝ) * c) * ((1 / Real.sqrt N) *
        ∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j)))) := by
    ext ω; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  refine ⟨hint, hle.trans_eq ?_⟩
  congr 1; ring

private lemma young_even_pow_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N k : ℕ} (hN : 0 < N) {A B : Ω → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    {C_A M_B : ℝ}
    (hA_int : Integrable (fun ω ↦ A ω ^ (4 * k)) P)
    (hA_le : ∫ ω, A ω ^ (4 * k) ∂P ≤ C_A / (N : ℝ) ^ (2 * k))
    (hB_int : Integrable (fun ω ↦ B ω ^ (4 * k)) P)
    (hB_le : ∫ ω, B ω ^ (4 * k) ∂P ≤ M_B) :
    Integrable (fun ω ↦ (A ω * B ω) ^ (2 * k)) P ∧
      ∫ ω, (A ω * B ω) ^ (2 * k) ∂P ≤ ((C_A + M_B) / 2) / (N : ℝ) ^ k := by
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  have hpt : ∀ ω : Ω, (A ω * B ω) ^ (2 * k) ≤
      ((1 / 2 : ℝ) * (N : ℝ) ^ k) * A ω ^ (4 * k) +
        (1 / (2 * (N : ℝ) ^ k)) * B ω ^ (4 * k) := fun ω ↦ by
    have hsq : 0 ≤ ((N : ℝ) ^ k * A ω ^ (2 * k) - B ω ^ (2 * k)) ^ 2 := sq_nonneg _
    have ha4 : (A ω ^ (2 * k)) ^ 2 = A ω ^ (4 * k) := by rw [← pow_mul]; ring_nf
    have hb4 : (B ω ^ (2 * k)) ^ 2 = B ω ^ (4 * k) := by rw [← pow_mul]; ring_nf
    rw [mul_pow]
    have hexp : ((N : ℝ) ^ k * A ω ^ (2 * k) - B ω ^ (2 * k)) ^ 2 =
        ((N : ℝ) ^ k) ^ 2 * A ω ^ (4 * k) -
          2 * (N : ℝ) ^ k * (A ω ^ (2 * k) * B ω ^ (2 * k)) + B ω ^ (4 * k) := by
      calc ((N : ℝ) ^ k * A ω ^ (2 * k) - B ω ^ (2 * k)) ^ 2
          = ((N : ℝ) ^ k) ^ 2 * (A ω ^ (2 * k)) ^ 2 -
              2 * (N : ℝ) ^ k * (A ω ^ (2 * k) * B ω ^ (2 * k)) + (B ω ^ (2 * k)) ^ 2 := by ring
        _ = _ := by rw [ha4, hb4]
    rw [hexp] at hsq
    have hdiv := div_le_div_of_nonneg_right
      (show 2 * (N : ℝ) ^ k * (A ω ^ (2 * k) * B ω ^ (2 * k)) ≤
        ((N : ℝ) ^ k) ^ 2 * A ω ^ (4 * k) + B ω ^ (4 * k) by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ k)
    have hN_ne : (N : ℝ) ^ k ≠ 0 := hNk_pos.ne'
    calc A ω ^ (2 * k) * B ω ^ (2 * k)
        = (2 * (N : ℝ) ^ k * (A ω ^ (2 * k) * B ω ^ (2 * k))) / (2 * (N : ℝ) ^ k) := by
          field_simp [hN_ne]
      _ ≤ (((N : ℝ) ^ k) ^ 2 * A ω ^ (4 * k) + B ω ^ (4 * k)) / (2 * (N : ℝ) ^ k) := hdiv
      _ = ((1 / 2 : ℝ) * (N : ℝ) ^ k) * A ω ^ (4 * k) +
            (1 / (2 * (N : ℝ) ^ k)) * B ω ^ (4 * k) := by field_simp [hN_ne]
  have hmaj_int : Integrable (fun ω ↦
      ((1 / 2 : ℝ) * (N : ℝ) ^ k) * A ω ^ (4 * k) +
        (1 / (2 * (N : ℝ) ^ k)) * B ω ^ (4 * k)) P :=
    (hA_int.const_mul _).add (hB_int.const_mul _)
  have hprod_nn : ∀ ω, 0 ≤ (A ω * B ω) ^ (2 * k) := fun ω ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hprod_int : Integrable (fun ω ↦ (A ω * B ω) ^ (2 * k)) P :=
    hmaj_int.mono' ((hA_meas.mul hB_meas).pow_const (2 * k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hprod_nn ω)]; exact hpt ω)
  refine ⟨hprod_int, ?_⟩
  calc ∫ ω, (A ω * B ω) ^ (2 * k) ∂P
      ≤ ∫ ω, (((1 / 2 : ℝ) * (N : ℝ) ^ k) * A ω ^ (4 * k) +
          (1 / (2 * (N : ℝ) ^ k)) * B ω ^ (4 * k)) ∂P :=
        integral_mono hprod_int hmaj_int hpt
    _ = ((1 / 2 : ℝ) * (N : ℝ) ^ k) * (∫ ω, A ω ^ (4 * k) ∂P) +
          (1 / (2 * (N : ℝ) ^ k)) * (∫ ω, B ω ^ (4 * k) ∂P) := by
        rw [integral_add (hA_int.const_mul _) (hB_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ k) * (C_A / (N : ℝ) ^ (2 * k)) +
          (1 / (2 * (N : ℝ) ^ k)) * M_B :=
        add_le_add (mul_le_mul_of_nonneg_left hA_le (by positivity))
          (mul_le_mul_of_nonneg_left hB_le (by positivity))
    _ = ((C_A + M_B) / 2) / (N : ℝ) ^ k := by
        have hN_ne : (N : ℝ) ^ k ≠ 0 := hNk_pos.ne'
        have hN2k : (N : ℝ) ^ (2 * k) = (N : ℝ) ^ k * (N : ℝ) ^ k := by rw [two_mul, pow_add]
        rw [hN2k]; field_simp [hN_ne]

end ConditionalProbeMgf

/-! ### 3. Exponential Cavity Concentration (Corollary 2.2) -/

section Corollary22

/-- Joint measurability of quenched Gibbs magnetizations and continuous centered-spin
functionals. -/
theorem probe_gibbs_measurable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hmeas_g : ∀ i j, Measurable (fun ω ↦ g ω i j))
    (hmeas_η : ∀ j, Measurable (fun ω ↦ η ω j)) (β' h : ℝ) :
    (∀ j : Fin N,
      Measurable (fun ω ↦ mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j)))) ∧
    (∀ (φ : ℝ → ℝ), Continuous φ →
      Measurable (fun ω ↦ mskExpect β' h N (g ω)
        (fun σ ↦ φ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))) := by
  have hmf : Measurable (fun ω : Ω ↦ mskField β' N (g ω)) := by
    refine Measurable.of_eval fun σ ↦ ?_
    simp only [mskField_def]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ((hmeas_g i j).mul_const _).mul_const _)
  have hrw_m : ∀ τ : Fin N → Bool,
      Measurable (fun ω : Ω ↦ replicaWeight h (mskField β' N (g ω)) τ) := fun τ ↦ by
    have hc : Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x τ) := by
      simp only [replicaWeight_def, replicaPartition_def]
      fun_prop (disch := intro _; exact
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    exact hc.measurable.comp hmf
  have hmag_m : ∀ j : Fin N,
      Measurable (fun ω : Ω ↦ mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))) := fun j ↦ by
    simp_rw [mskExpect_eq_sum_replicaWeight]
    exact Finset.measurable_sum _ fun τ _ ↦ (hrw_m τ).mul_const _
  refine ⟨hmag_m, fun φ hφ ↦ ?_⟩
  simp_rw [mskExpect_eq_sum_replicaWeight]
  refine Finset.measurable_sum _ fun σ _ ↦ (hrw_m σ).mul ?_
  refine hφ.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
  simp only [centeredSpin_def]
  exact (hmeas_η j).mul (measurable_const.sub (hmag_m j))

/-- Uniform exponential cavity concentration: uniform over empirical species weights
$\lambda_{t, N} \ge c_{\mathrm{lam}} > 0$ with spectral radius $\le \rho_{\max}$ in the
high-temperature regime, the $(2k)$-th moment of
$\langle \exp(\frac{\varepsilon \beta}{\sqrt{N}} \sum_j \eta_j^s \sigma_j) \rangle -
\exp(\frac{1}{2} \beta^2 (\Delta^2 \Lambda_N (\mathbf{1} - \mathbf{q}))_s)
\exp(\frac{\varepsilon \beta}{\sqrt{N}} \sum_j \eta_j^s \langle \sigma_j \rangle)$
is bounded by $C / N^k$ with $C$ independent of $N$ and $h$. -/
theorem cor1_exp_uniform {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    (hΔ2_ne : ∃ a b, Δ2 a b ≠ 0) {cLam ρMax β γ θ : ℝ}
    (hcLam : 0 < cLam) (hρMax : 0 < ρMax) (hβ0 : 0 ≤ β) (hγ : 0 < γ)
    (hθ_eq : (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax ≤ θ)
    (hθ : θ < 1) (s : Fin m) (ε : Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, cLam ≤ lamN N species t) →
      mskSpectralRadius Δ2 (lamN N species) ≤ ρMax →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 (lamN N species) β h
        let vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
        Integrable (fun ω ↦
          (mskExpect β h N (g ω)
            (fun σ ↦ Real.exp ((isingSpin ε * β / Real.sqrt N) *
              ∑ j : Fin N, η ω j * isingSpin (σ j))) -
            Real.exp (β ^ 2 * vs / 2) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) ^
            (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω)
            (fun σ ↦ Real.exp ((isingSpin ε * β / Real.sqrt N) *
              ∑ j : Fin N, η ω j * isingSpin (σ j))) -
            Real.exp (β ^ 2 * vs / 2) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) ^
            (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  let c : ℝ := isingSpin ε * β
  have h2k_pos : 1 ≤ 2 * k := by omega
  obtain ⟨C_A, hCA_nn, hCA⟩ := thm_key_uniform hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax hγ hθ_eq hθ s
    h2k_pos (hasGaussianDerivMoments_exp_mul c)
  let M_B : ℝ := Real.exp (((4 * k : ℕ) : ℝ) ^ 2 * c ^ 2 / 2 * ∑ t : Fin m, Δ2 s t)
  refine ⟨(C_A + M_B) / 2, by positivity,
    fun {N} hN {species} hlb hρ_le {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  dsimp only
  set q := mskFixedPoint Δ2 (lamN N species) β h
  set vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
  have hlamN_pos : ∀ t, 0 < lamN N species t := fun t ↦ lt_of_lt_of_le hcLam (hlb t)
  have hβ_lt : β < β₀ Δ2 (lamN N species) := by
    have hρ_pos := mskSpectralRadius_pos Δ2 hlamN_pos hΔ2_ne
    have hβc_sq := βc_sq_mul_mskSpectralRadius hρ_pos
    have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
    have hmul : (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) *
        mskSpectralRadius Δ2 (lamN N species) ≤ θ :=
      (mul_le_mul_of_nonneg_left hρ_le (by positivity)).trans hθ_eq
    have h4 : 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 (lamN N species)) ^ 2 :=
      lt_of_mul_lt_mul_right (by nlinarith) hρ_pos.le
    rw [β₀_def, lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)]
    by_contra hnot; push Not at hnot
    have hsq2 := pow_le_pow_left₀ (βc_nonneg Δ2 (lamN N species)) hnot 2
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq2; linarith
  have hq_mem := (mskFixedPoint_spec hΔ2 hΔ2_symm hlamN_pos hβ0 hβ_lt h).1
  have hvs_nn : 0 ≤ vs := by
    dsimp only [vs]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (hΔ2 s t) (lamN_nonneg N species t)) (sub_nonneg.mpr (hq_mem.2 t))
  have hc_sq : c ^ 2 = β ^ 2 := by
    dsimp only [c]; rw [mul_pow]; cases ε <;> norm_num
  have hmean_eq : (∫ z : ℝ, Real.exp (c * (z * Real.sqrt vs)) ∂gaussianReal 0 1) =
      Real.exp (β ^ 2 * vs / 2) := by
    rw [integral_exp_mul_scale_gaussianReal, Real.sq_sqrt hvs_nn, hc_sq]
  obtain ⟨hA_int0, hA_le0⟩ := hCA hN hlb hρ_le hβ0 le_rfl hg hprobe h
  have h4k : 2 * (2 * k) = 4 * k := by ring
  rw [hmean_eq, h4k] at hA_int0 hA_le0
  obtain ⟨hB_int, hB_le⟩ := exp_probe_magnetization_pow_le hN hΔ2 hg hprobe β h c (4 * k)
  obtain ⟨_, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  obtain ⟨hmag_m, hexp_m⟩ := probe_gibbs_measurable hmeas_g hmeas_η β h
  have hA_meas : Measurable (fun ω : Ω ↦
      mskExpect β h N (g ω) (fun σ ↦ Real.exp (c * ((1 / Real.sqrt N) *
        ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j))) - Real.exp (β ^ 2 * vs / 2)) :=
    (hexp_m _ (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub measurable_const
  have hB_meas : Measurable (fun ω : Ω ↦ Real.exp (c * ((1 / Real.sqrt N) *
      ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ (hmeas_η j).mul (hmag_m j))))
  obtain ⟨hAB_int, hAB_le⟩ := young_even_pow_prod hN hA_meas hB_meas hA_int0 hA_le0 hB_int hB_le
  have hfactor : ∀ ω : Ω,
      mskExpect β h N (g ω) (fun σ ↦ Real.exp ((isingSpin ε * β / Real.sqrt N) *
          ∑ j : Fin N, η ω j * isingSpin (σ j))) -
        Real.exp (β ^ 2 * vs / 2) *
          Real.exp ((isingSpin ε * β / Real.sqrt N) *
            ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) =
      (mskExpect β h N (g ω) (fun σ ↦ Real.exp (c * ((1 / Real.sqrt N) *
          ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j))) - Real.exp (β ^ 2 * vs / 2)) *
        Real.exp (c * ((1 / Real.sqrt N) *
          ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) := by
    intro ω
    simp only [mskExpect_eq_sum_replicaWeight]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hexp_eq : Real.exp ((isingSpin ε * β / Real.sqrt N) *
          ∑ j : Fin N, η ω j * isingSpin (σ j)) =
          Real.exp (c * ((1 / Real.sqrt N) *
            ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j)) *
          Real.exp (c * ((1 / Real.sqrt N) *
            ∑ j : Fin N, η ω j *
              ∑ τ : Fin N → Bool, replicaWeight h (mskField β N (g ω)) τ * isingSpin (τ j))) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [c]
        have hcs : ∀ j : Fin N, centeredSpin β h (g ω) σ j = isingSpin (σ j) -
            ∑ τ : Fin N → Bool, replicaWeight h (mskField β N (g ω)) τ * isingSpin (τ j) :=
          fun j ↦ by simp only [centeredSpin_def, mskExpect_eq_sum_replicaWeight]
        simp_rw [hcs]
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, div_eq_mul_one_div, mul_assoc]
        congr 2; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp_eq]; ring
    · congr 2; dsimp only [c]; ring
  simp_rw [hfactor]
  exact ⟨hAB_int, hAB_le⟩

/-- Exponential cavity concentration at fixed species weights: in the high-temperature regime
$0 \le \beta < \beta_0(\Delta^2, \lambda)$, for any species $s$, sign
$\varepsilon \in \mathrm{Bool}$, and $k \ge 1$, there exists an $N$- and $h$-independent constant
$C \ge 0$ bounding the $(2k)$-th moment of the exponential cavity tilt difference by $C / N^k$. -/
theorem cor1_exp_concentration {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam)
    (s : Fin m) (ε : Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, lamN N species t = lam t) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 lam β h
        let vs := (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s
        Integrable (fun ω ↦
          (mskExpect β h N (g ω)
            (fun σ ↦ Real.exp ((isingSpin ε * β / Real.sqrt N) *
              ∑ j : Fin N, η ω j * isingSpin (σ j))) -
            Real.exp (β ^ 2 * vs / 2) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) ^
            (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω)
            (fun σ ↦ Real.exp ((isingSpin ε * β / Real.sqrt N) *
              ∑ j : Fin N, η ω j * isingSpin (σ j))) -
            Real.exp (β ^ 2 * vs / 2) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) ^
            (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  have hm_pos : 0 < m := by linarith [(isSpeciesWeights_iff.mp hlam).1]
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨t_min, _, ht_min⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  let cLam : ℝ := lam t_min
  have hcLam : 0 < cLam := ((isSpeciesWeights_iff.mp hlam).2.1 t_min).1
  have hβ0_pos : 0 < β₀ Δ2 lam := lt_of_le_of_lt hβ0 hβ
  have hβc_pos : 0 < βc Δ2 lam := by linarith [β₀_le_half_βc Δ2 lam]
  have hρ_pos : 0 < mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_pos, Real.sqrt_pos] at hβc_pos; exact hβc_pos
  have hΔ2_ne : ∃ a b, Δ2 a b ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : symmScaledMatrix Δ2 lam = 0 := by
      ext a b; simp [symmScaledMatrix_apply, hall a b]
    rw [mskSpectralRadius_def, hzero, norm_zero] at hρ_pos
    exact lt_irrefl 0 hρ_pos
  have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
  have hβ_mul : β * Real.sqrt (4 * indefiniteIndicator Δ2) < βc Δ2 lam := by
    rw [β₀_def] at hβ; exact (lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)).mp hβ
  have h4αβ : 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hβ_mul (mul_nonneg hβ0 (Real.sqrt_nonneg _)) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq; linarith
  let γ : ℝ := ((βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2) / 4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let ρMax : ℝ := mskSpectralRadius Δ2 lam
  let θ : ℝ := (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax
  have hθ_lt : θ < 1 := by
    have h1 := βc_sq_mul_mskSpectralRadius hρ_pos
    have h2 : 2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by dsimp [γ]; linarith
    calc (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * mskSpectralRadius Δ2 lam
        < (βc Δ2 lam) ^ 2 * mskSpectralRadius Δ2 lam := mul_lt_mul_of_pos_right h2 hρ_pos
      _ = 1 := h1
  obtain ⟨C, hC_nn, hC⟩ := cor1_exp_uniform hΔ2 hΔ2_symm hΔ2_ne hcLam hρ_pos hβ0 hγ le_rfl
    hθ_lt s ε hk
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  have hlam_fun : lamN N species = lam := funext hlam_eq
  have hlb : ∀ t, cLam ≤ lamN N species t := fun t ↦ by
    rw [hlam_eq t]; exact ht_min t (Finset.mem_univ t)
  have hρ_le : mskSpectralRadius Δ2 (lamN N species) ≤ ρMax := by rw [hlam_fun]
  simpa only [hlam_fun] using hC hN hlb hρ_le hg hprobe h

/-- Uniform centered-spin-weighted exponential cavity concentration: uniform over empirical species
weights $\lambda_{t, N} \ge c_{\mathrm{lam}} > 0$ with spectral radius $\le \rho_{\max}$, the
$(2k)$-th moment of
$\langle (N^{-1/2} \sum_j \eta_j^s \bar{\sigma}_j)
\exp(\frac{\varepsilon \beta}{\sqrt{N}} \sum_j \eta_j^s \sigma_j) \rangle -
\varepsilon \beta (\Delta^2 \Lambda_N (\mathbf{1} - \mathbf{q}))_s
\exp(\frac{1}{2} \beta^2 (\Delta^2 \Lambda_N (\mathbf{1} - \mathbf{q}))_s)
\exp(\frac{\varepsilon \beta}{\sqrt{N}} \sum_j \eta_j^s \langle \sigma_j \rangle)$
is bounded by $C / N^k$ with $C$ independent of $N$ and $h$. -/
theorem cor1_weighted_exp_uniform {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    (hΔ2_ne : ∃ a b, Δ2 a b ≠ 0) {cLam ρMax β γ θ : ℝ}
    (hcLam : 0 < cLam) (hρMax : 0 < ρMax) (hβ0 : 0 ≤ β) (hγ : 0 < γ)
    (hθ_eq : (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax ≤ θ)
    (hθ : θ < 1) (s : Fin m) (ε : Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, cLam ≤ lamN N species t) →
      mskSpectralRadius Δ2 (lamN N species) ≤ ρMax →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 (lamN N species) β h
        let vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
        Integrable (fun ω ↦
          (mskExpect β h N (g ω)
            (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * isingSpin (σ j))) -
            (isingSpin ε * β * vs) * Real.exp (β ^ 2 * vs / 2) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) ^
            (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω)
            (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * isingSpin (σ j))) -
            (isingSpin ε * β * vs) * Real.exp (β ^ 2 * vs / 2) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) ^
            (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  let c : ℝ := isingSpin ε * β
  have h2k_pos : 1 ≤ 2 * k := by omega
  obtain ⟨C_A, hCA_nn, hCA⟩ := thm_key_uniform hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax hγ hθ_eq hθ s
    h2k_pos (hasGaussianDerivMoments_id_mul_exp_mul c)
  let M_B : ℝ := Real.exp (((4 * k : ℕ) : ℝ) ^ 2 * c ^ 2 / 2 * ∑ t : Fin m, Δ2 s t)
  refine ⟨(C_A + M_B) / 2, by positivity,
    fun {N} hN {species} hlb hρ_le {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  dsimp only
  set q := mskFixedPoint Δ2 (lamN N species) β h
  set vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
  have hlamN_pos : ∀ t, 0 < lamN N species t := fun t ↦ lt_of_lt_of_le hcLam (hlb t)
  have hβ_lt : β < β₀ Δ2 (lamN N species) := by
    have hρ_pos := mskSpectralRadius_pos Δ2 hlamN_pos hΔ2_ne
    have hβc_sq := βc_sq_mul_mskSpectralRadius hρ_pos
    have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
    have hmul : (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) *
        mskSpectralRadius Δ2 (lamN N species) ≤ θ :=
      (mul_le_mul_of_nonneg_left hρ_le (by positivity)).trans hθ_eq
    have h4 : 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 (lamN N species)) ^ 2 :=
      lt_of_mul_lt_mul_right (by nlinarith) hρ_pos.le
    rw [β₀_def, lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)]
    by_contra hnot; push Not at hnot
    have hsq2 := pow_le_pow_left₀ (βc_nonneg Δ2 (lamN N species)) hnot 2
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq2; linarith
  have hq_mem := (mskFixedPoint_spec hΔ2 hΔ2_symm hlamN_pos hβ0 hβ_lt h).1
  have hvs_nn : 0 ≤ vs := by
    dsimp only [vs]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (hΔ2 s t) (lamN_nonneg N species t)) (sub_nonneg.mpr (hq_mem.2 t))
  have hc_sq : c ^ 2 = β ^ 2 := by
    dsimp only [c]; rw [mul_pow]; cases ε <;> norm_num
  have hmean_eq : (∫ z : ℝ, (z * Real.sqrt vs) *
      Real.exp (c * (z * Real.sqrt vs)) ∂gaussianReal 0 1) =
      (isingSpin ε * β * vs) * Real.exp (β ^ 2 * vs / 2) := by
    rw [integral_id_mul_exp_mul_scale_gaussianReal, Real.sq_sqrt hvs_nn, hc_sq]
  obtain ⟨hA_int0, hA_le0⟩ := hCA hN hlb hρ_le hβ0 le_rfl hg hprobe h
  have h4k : 2 * (2 * k) = 4 * k := by ring
  rw [hmean_eq, h4k] at hA_int0 hA_le0
  obtain ⟨hB_int, hB_le⟩ := exp_probe_magnetization_pow_le hN hΔ2 hg hprobe β h c (4 * k)
  obtain ⟨_, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  obtain ⟨hmag_m, hexp_m⟩ := probe_gibbs_measurable hmeas_g hmeas_η β h
  have hA_meas : Measurable (fun ω : Ω ↦
      mskExpect β h N (g ω) (fun σ ↦
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j) *
          Real.exp (c * ((1 / Real.sqrt N) *
            ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j))) -
        (isingSpin ε * β * vs) * Real.exp (β ^ 2 * vs / 2)) :=
    (hexp_m (fun x ↦ x * Real.exp (c * x))
      (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub
      measurable_const
  have hB_meas : Measurable (fun ω : Ω ↦ Real.exp (c * ((1 / Real.sqrt N) *
      ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ (hmeas_η j).mul (hmag_m j))))
  obtain ⟨hAB_int, hAB_le⟩ := young_even_pow_prod hN hA_meas hB_meas hA_int0 hA_le0 hB_int hB_le
  have hfactor : ∀ ω : Ω,
      mskExpect β h N (g ω)
        (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j) *
          Real.exp ((isingSpin ε * β / Real.sqrt N) *
            ∑ j : Fin N, η ω j * isingSpin (σ j))) -
        (isingSpin ε * β * vs) * Real.exp (β ^ 2 * vs / 2) *
          Real.exp ((isingSpin ε * β / Real.sqrt N) *
            ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) =
      (mskExpect β h N (g ω)
        (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j) *
          Real.exp (c * ((1 / Real.sqrt N) *
            ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j))) -
        (isingSpin ε * β * vs) * Real.exp (β ^ 2 * vs / 2)) *
        Real.exp (c * ((1 / Real.sqrt N) *
          ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) := by
    intro ω
    simp only [mskExpect_eq_sum_replicaWeight]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hexp_eq : Real.exp ((isingSpin ε * β / Real.sqrt N) *
          ∑ j : Fin N, η ω j * isingSpin (σ j)) =
          Real.exp (c * ((1 / Real.sqrt N) *
            ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j)) *
          Real.exp (c * ((1 / Real.sqrt N) *
            ∑ j : Fin N, η ω j *
              ∑ τ : Fin N → Bool, replicaWeight h (mskField β N (g ω)) τ * isingSpin (τ j))) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [c]
        have hcs : ∀ j : Fin N, centeredSpin β h (g ω) σ j = isingSpin (σ j) -
            ∑ τ : Fin N → Bool, replicaWeight h (mskField β N (g ω)) τ * isingSpin (τ j) :=
          fun j ↦ by simp only [centeredSpin_def, mskExpect_eq_sum_replicaWeight]
        simp_rw [hcs]
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, div_eq_mul_one_div, mul_assoc]
        congr 2; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp_eq]; ring
    · congr 2; dsimp only [c]; ring
  simp_rw [hfactor]
  exact ⟨hAB_int, hAB_le⟩

/-- Centered-spin-weighted exponential cavity concentration at fixed species weights: in the
high-temperature regime $0 \le \beta < \beta_0(\Delta^2, \lambda)$, for any species $s$, sign
$\varepsilon \in \mathrm{Bool}$, and $k \ge 1$, there exists an $N$- and $h$-independent constant
$C \ge 0$ bounding the $(2k)$-th moment of the weighted exponential cavity tilt difference by
$C / N^k$. -/
theorem cor1_weighted_exp_concentration {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam)
    (s : Fin m) (ε : Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, lamN N species t = lam t) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 lam β h
        let vs := (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s
        Integrable (fun ω ↦
          (mskExpect β h N (g ω)
            (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * isingSpin (σ j))) -
            (isingSpin ε * β * vs) * Real.exp (β ^ 2 * vs / 2) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) ^
            (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω)
            (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * isingSpin (σ j))) -
            (isingSpin ε * β * vs) * Real.exp (β ^ 2 * vs / 2) *
              Real.exp ((isingSpin ε * β / Real.sqrt N) *
                ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)))) ^
            (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  have hm_pos : 0 < m := by linarith [(isSpeciesWeights_iff.mp hlam).1]
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨t_min, _, ht_min⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  let cLam : ℝ := lam t_min
  have hcLam : 0 < cLam := ((isSpeciesWeights_iff.mp hlam).2.1 t_min).1
  have hβ0_pos : 0 < β₀ Δ2 lam := lt_of_le_of_lt hβ0 hβ
  have hβc_pos : 0 < βc Δ2 lam := by linarith [β₀_le_half_βc Δ2 lam]
  have hρ_pos : 0 < mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_pos, Real.sqrt_pos] at hβc_pos; exact hβc_pos
  have hΔ2_ne : ∃ a b, Δ2 a b ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : symmScaledMatrix Δ2 lam = 0 := by
      ext a b; simp [symmScaledMatrix_apply, hall a b]
    rw [mskSpectralRadius_def, hzero, norm_zero] at hρ_pos
    exact lt_irrefl 0 hρ_pos
  have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
  have hβ_mul : β * Real.sqrt (4 * indefiniteIndicator Δ2) < βc Δ2 lam := by
    rw [β₀_def] at hβ; exact (lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)).mp hβ
  have h4αβ : 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hβ_mul (mul_nonneg hβ0 (Real.sqrt_nonneg _)) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq; linarith
  let γ : ℝ := ((βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2) / 4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let ρMax : ℝ := mskSpectralRadius Δ2 lam
  let θ : ℝ := (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax
  have hθ_lt : θ < 1 := by
    have h1 := βc_sq_mul_mskSpectralRadius hρ_pos
    have h2 : 2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by dsimp [γ]; linarith
    calc (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * mskSpectralRadius Δ2 lam
        < (βc Δ2 lam) ^ 2 * mskSpectralRadius Δ2 lam := mul_lt_mul_of_pos_right h2 hρ_pos
      _ = 1 := h1
  obtain ⟨C, hC_nn, hC⟩ := cor1_weighted_exp_uniform hΔ2 hΔ2_symm hΔ2_ne hcLam hρ_pos hβ0 hγ le_rfl
    hθ_lt s ε hk
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  have hlam_fun : lamN N species = lam := funext hlam_eq
  have hlb : ∀ t, cLam ≤ lamN N species t := fun t ↦ by
    rw [hlam_eq t]; exact ht_min t (Finset.mem_univ t)
  have hρ_le : mskSpectralRadius Δ2 (lamN N species) ≤ ρMax := by rw [hlam_fun]
  simpa only [hlam_fun] using hC hN hlb hρ_le hg hprobe h

end Corollary22

end Papers.arxiv_2308_09099
