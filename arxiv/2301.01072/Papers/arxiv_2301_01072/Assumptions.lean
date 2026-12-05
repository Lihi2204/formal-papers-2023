module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Splitting-Type Variational Problems: Energy Class, Hypotheses, and Exponent Gaps

Canonical Sobolev-space formulation of splitting-type variational problems on bounded Lipschitz
domains $\Omega \subset \mathbb{R}^n$, together with the asymmetrical model hypotheses, general
regularity/ellipticity assumptions, and admissible exponent gap conditions.

## Main declarations

* `Papers.arxiv_2301_01072.gammaWeight`, `Papers.arxiv_2301_01072.splittingIntegrand`,
  `Papers.arxiv_2301_01072.splittingEnergy`: the quadratic weight $\Gamma(t) = 1 + t^2$, the
  splitting integrand $f(Z) = \sum_{i=1}^n f_i(Z_i)$, and its Lebesgue integral on `Ω`.
* `Papers.arxiv_2301_01072.IsInEnergyClass`, `Papers.arxiv_2301_01072.IsLocalMinimizer`: the
  energy class $E_f(\Omega) = \{w \in W^{1,1}(\Omega) : \int_\Omega f(\nabla w) < \infty\}$ and
  local minimizers against compactly supported perturbations in `Ω`.
* `Papers.arxiv_2301_01072.qLower`, `Papers.arxiv_2301_01072.qUpper`,
  `Papers.arxiv_2301_01072.gammaAsymPow`, `Papers.arxiv_2301_01072.IsAsymmetricModelComponent`,
  `Papers.arxiv_2301_01072.IsRegularGrowthComponent`: asymmetrical exponents $\underline{q}_i$,
  $\overline{q}_i$, $\Gamma^{q_i^\pm/2}(t)$, model second-derivative bounds, and general growth
  hypotheses.
* `Papers.arxiv_2301_01072.IsModelExponentGap`,
  `Papers.arxiv_2301_01072.IsAdmissibleExponentGap`,
  `Papers.arxiv_2301_01072.IsAdmissibleExponentGap.of_isModelExponentGap`,
  `Papers.arxiv_2301_01072.isAdmissibleExponentGap_of_small_params`: exponent gap hypotheses and
  their relation under small parameters.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 1 (`\label{in}`, `\ref{in 1}`–`\ref{in 15}`): `splittingIntegrand`,
    `splittingEnergy`, `IsInEnergyClass`, `IsLocalMinimizer`, `qLower`, `qUpper`, `gammaWeight`,
    `IsAsymmetricModelComponent`, `IsModelExponentGap`.
  - Section 2 (`\label{pre}`, Assumption `\label{pre ass 1}`, `\ref{pre 4}`–`\ref{pre 5}`,
    Remark `\label{pre rem 2}`): `gammaAsymPow`, `IsRegularGrowthComponent`,
    `IsAdmissibleExponentGap`, `isAdmissibleExponentGap_of_small_params`.

## Formalization notes

* Equations `(\ref{pre 4})`–`(\ref{pre 5})` (lines 433–441) write $\delta_i$ in place of
  $\delta_j$ (from component $j$'s structure condition `(\ref{pre 1})`), omit the
  $-2\theta_i\overline{q}_j$ numerator term in `(\ref{pre 4})` arising from `(\ref{iter 1})` at
  $\tau = 0$, and leave implicit $\theta_i < \underline{q}_i / 2$; see `IsAdmissibleExponentGap`
  and `asymmetrical_splitting_eq_pre4_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2301_01072

/-! ### Weight function and splitting variational integrals -/

section WeightAndEnergy

/-- The smooth quadratic weight $\Gamma(t) = 1 + t^2$. -/
def gammaWeight (t : ℝ) : ℝ :=
  1 + t ^ 2

/-- Definitional formula for `gammaWeight`. -/
theorem gammaWeight_def (t : ℝ) : gammaWeight t = 1 + t ^ 2 := by
  rfl

@[simp, grind =]
theorem gammaWeight_apply (t : ℝ) : gammaWeight t = 1 + t ^ 2 := by
  rfl

/-- `gammaWeight t` is bounded below by `1` for every `t : ℝ`. -/
theorem one_le_gammaWeight (t : ℝ) : 1 ≤ gammaWeight t := by
  rw [gammaWeight_def]
  linarith [sq_nonneg t]

/-- `gammaWeight t` is strictly positive for every `t : ℝ`. -/
theorem gammaWeight_pos (t : ℝ) : 0 < gammaWeight t :=
  zero_lt_one.trans_le (one_le_gammaWeight t)

/-- `gammaWeight` is even: `gammaWeight (-t) = gammaWeight t`. -/
theorem gammaWeight_neg (t : ℝ) : gammaWeight (-t) = gammaWeight t := by
  simp

/-- `gammaWeight |t| = gammaWeight t`. -/
theorem gammaWeight_abs (t : ℝ) : gammaWeight |t| = gammaWeight t := by
  simp

/-- `t^2 ≤ gammaWeight t` for all `t : ℝ`. -/
theorem sq_le_gammaWeight (t : ℝ) : t ^ 2 ≤ gammaWeight t := by
  rw [gammaWeight_def]
  linarith

/-- `|t| ≤ (gammaWeight t) ^ (1 / 2 : ℝ)` for all `t : ℝ`. -/
theorem abs_le_rpow_half_gammaWeight (t : ℝ) : |t| ≤ gammaWeight t ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  refine Real.abs_le_sqrt ?_
  rw [gammaWeight_def]
  linarith

/-- `gammaWeight` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_gammaWeight {m : ℕ∞} : ContDiff ℝ m gammaWeight := by
  change ContDiff ℝ m fun t : ℝ ↦ 1 + t ^ 2
  fun_prop

/-- Derivative of `gammaWeight`. -/
theorem hasDerivAt_gammaWeight (t : ℝ) : HasDerivAt gammaWeight (2 * t) t := by
  change HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t
  convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t) using 1
  simp

/-- Derivative formula for `gammaWeight`. -/
@[simp]
theorem deriv_gammaWeight (t : ℝ) : deriv gammaWeight t = 2 * t :=
  (hasDerivAt_gammaWeight t).deriv

/-- Derivative of `(gammaWeight t) ^ p` for any real exponent `p`. -/
theorem hasDerivAt_gammaWeight_rpow (p t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gammaWeight s ^ p) (2 * p * t * gammaWeight t ^ (p - 1)) t := by
  have hd := (hasDerivAt_gammaWeight t).rpow_const (p := p) (Or.inl (gammaWeight_pos t).ne')
  convert hd using 1
  ring

/-- `0 < (gammaWeight t) ^ p` for any `p t : ℝ`. -/
theorem gammaWeight_rpow_pos (p t : ℝ) : 0 < gammaWeight t ^ p :=
  Real.rpow_pos_of_pos (gammaWeight_pos t) p

/-- `1 ≤ (gammaWeight t) ^ p` whenever `0 ≤ p`. -/
theorem one_le_gammaWeight_rpow {p : ℝ} (hp : 0 ≤ p) (t : ℝ) : 1 ≤ gammaWeight t ^ p :=
  Real.one_le_rpow (one_le_gammaWeight t) hp

/-- Monotonicity of `(gammaWeight t) ^ p` in the exponent `p`. -/
theorem gammaWeight_rpow_le_gammaWeight_rpow {p q : ℝ} (hpq : p ≤ q) (t : ℝ) :
    gammaWeight t ^ p ≤ gammaWeight t ^ q :=
  Real.rpow_le_rpow_of_exponent_le (one_le_gammaWeight t) hpq

/-- The splitting-type energy density $f(Z) = \sum_{i=1}^n f_i(Z_i)$ on $\mathbb{R}^n$. -/
def splittingIntegrand {n : ℕ} (f : Fin n → ℝ → ℝ) (Z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, f i (Z i)

/-- Definitional formula for `splittingIntegrand`. -/
theorem splittingIntegrand_def {n : ℕ} (f : Fin n → ℝ → ℝ) (Z : EuclideanSpace ℝ (Fin n)) :
    splittingIntegrand f Z = ∑ i : Fin n, f i (Z i) := by
  rfl

@[simp, grind =]
theorem splittingIntegrand_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (Z : EuclideanSpace ℝ (Fin n)) :
    splittingIntegrand f Z = ∑ i : Fin n, f i (Z i) := by
  rfl

/-- If each component `f i` is nonnegative, `splittingIntegrand f Z` is nonnegative. -/
theorem splittingIntegrand_nonneg {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i t, 0 ≤ f i t) (Z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ splittingIntegrand f Z := by
  rw [splittingIntegrand_def]
  exact Finset.sum_nonneg fun i _ ↦ hf i (Z i)

/-- If each `f i` is `C^m`, `splittingIntegrand f` is `C^m` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_splittingIntegrand {n : ℕ} {m : ℕ∞} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ m (f i)) : ContDiff ℝ m (splittingIntegrand f) := by
  change ContDiff ℝ m fun Z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, f i (Z i)
  refine ContDiff.sum fun i _ ↦ (hf i).comp ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff

/-- If each `f i` is convex on `ℝ`, `splittingIntegrand f` is convex on `ℝ^n`. -/
theorem convexOn_splittingIntegrand {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, ConvexOn ℝ univ (f i)) : ConvexOn ℝ univ (splittingIntegrand f) := by
  refine ⟨convex_univ, fun Z _ W _ a b ha hb hab ↦ ?_⟩
  simp only [splittingIntegrand_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  calc
    ∑ i : Fin n, f i (a * Z i + b * W i)
      ≤ ∑ i : Fin n, (a * f i (Z i) + b * f i (W i)) :=
          Finset.sum_le_sum fun i _ ↦ (hf i).2 trivial trivial ha hb hab
    _ = a * ∑ i : Fin n, f i (Z i) + b * ∑ i : Fin n, f i (W i) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- If each `f i` is strictly convex on `ℝ`, `splittingIntegrand f` is strictly convex on `ℝ^n`. -/
theorem strictConvexOn_splittingIntegrand {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, StrictConvexOn ℝ univ (f i)) : StrictConvexOn ℝ univ (splittingIntegrand f) := by
  refine ⟨convex_univ, fun Z _ W _ hZW a b ha hb hab ↦ ?_⟩
  have hne : ∃ i₀ : Fin n, Z i₀ ≠ W i₀ := by
    by_contra h
    push Not at h
    exact hZW (PiLp.ext h)
  obtain ⟨i₀, hi₀⟩ := hne
  simp only [splittingIntegrand_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hle : ∀ i : Fin n, f i (a * Z i + b * W i) ≤ a * f i (Z i) + b * f i (W i) := fun i ↦
    (hf i).convexOn.2 trivial trivial ha.le hb.le hab
  have hlt : f i₀ (a * Z i₀ + b * W i₀) < a * f i₀ (Z i₀) + b * f i₀ (W i₀) :=
    (hf i₀).2 trivial trivial hi₀ ha hb hab
  calc
    ∑ i : Fin n, f i (a * Z i + b * W i)
      < ∑ i : Fin n, (a * f i (Z i) + b * f i (W i)) :=
          Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
    _ = a * ∑ i : Fin n, f i (Z i) + b * ∑ i : Fin n, f i (W i) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- The splitting-type variational integral $J[w, \Omega] = \int_\Omega f(\nabla w)\,dx$
for $w \in W^{1,1}(\Omega)$. -/
def splittingEnergy {n : ℕ} (f : Fin n → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (w : W1p volume Ω 1) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), splittingIntegrand f (W1p.gradient w x)

/-- Definitional formula for `splittingEnergy`. -/
theorem splittingEnergy_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (w : W1p volume Ω 1) :
    splittingEnergy f Ω w =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), splittingIntegrand f (W1p.gradient w x) := by
  rfl

/-- Membership in the energy class
$E_f(\Omega) = \{w \in W^{1,1}(\Omega) : f(\nabla w) \in L^1(\Omega)\}$. -/
def IsInEnergyClass {n : ℕ} (f : Fin n → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (w : W1p volume Ω 1) : Prop :=
  IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient w x))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) volume

/-- Definitional formula for `IsInEnergyClass`. -/
theorem isInEnergyClass_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (w : W1p volume Ω 1) :
    IsInEnergyClass f Ω w ↔
      IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient w x))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  rfl

/-- Simp characterization of `IsInEnergyClass`. -/
@[simp, grind =]
theorem isInEnergyClass_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {w : W1p volume Ω 1} :
    IsInEnergyClass f Ω w ↔
      IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient w x))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  rfl

/-- Local minimality of $u \in E_f(\Omega)$ for $J[\cdot, \Omega]$ against all competitors
$w \in E_f(\Omega)$ agreeing with $u$ outside a compact subset of $\Omega$. -/
def IsLocalMinimizer {n : ℕ} (f : Fin n → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume Ω 1) : Prop :=
  IsInEnergyClass f Ω u ∧
    ∀ w : W1p volume Ω 1, IsInEnergyClass f Ω w →
      (∃ K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))), IsCompact K ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ∉ K → W1p.value u x = W1p.value w x) →
      splittingEnergy f Ω u ≤ splittingEnergy f Ω w

/-- Definitional formula for `IsLocalMinimizer`. -/
theorem isLocalMinimizer_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume Ω 1) :
    IsLocalMinimizer f Ω u ↔
      IsInEnergyClass f Ω u ∧
        ∀ w : W1p volume Ω 1, IsInEnergyClass f Ω w →
          (∃ K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))), IsCompact K ∧
            ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
              x ∉ K → W1p.value u x = W1p.value w x) →
          splittingEnergy f Ω u ≤ splittingEnergy f Ω w := by
  rfl

/-- Simp characterization of `IsLocalMinimizer`. -/
@[simp, grind =]
theorem isLocalMinimizer_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume Ω 1} :
    IsLocalMinimizer f Ω u ↔
      IsInEnergyClass f Ω u ∧
        ∀ w : W1p volume Ω 1, IsInEnergyClass f Ω w →
          (∃ K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))), IsCompact K ∧
            ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
              x ∉ K → W1p.value u x = W1p.value w x) →
          splittingEnergy f Ω u ≤ splittingEnergy f Ω w := by
  rfl

/-- A local minimizer belongs to the energy class $E_f(\Omega)$. -/
theorem IsLocalMinimizer.isInEnergyClass {n : ℕ} {f : Fin n → ℝ → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume Ω 1}
    (hu : IsLocalMinimizer f Ω u) : IsInEnergyClass f Ω u :=
  hu.1

end WeightAndEnergy

/-! ### Asymmetrical exponents, model hypotheses, and general assumptions -/

section ExponentAndAssumptions

/-- Lower asymmetrical exponent $\underline{q}_i = \min\{q_i^+, q_i^-\}$. -/
def qLower (qPos qNeg : ℝ) : ℝ :=
  min qPos qNeg

/-- Upper asymmetrical exponent $\overline{q}_i = \max\{q_i^+, q_i^-\}$. -/
def qUpper (qPos qNeg : ℝ) : ℝ :=
  max qPos qNeg

/-- Definitional formula for `qLower`. -/
theorem qLower_def (qPos qNeg : ℝ) : qLower qPos qNeg = min qPos qNeg := by
  rfl

/-- Definitional formula for `qUpper`. -/
theorem qUpper_def (qPos qNeg : ℝ) : qUpper qPos qNeg = max qPos qNeg := by
  rfl

@[simp, grind =]
theorem qLower_eq_min (qPos qNeg : ℝ) : qLower qPos qNeg = min qPos qNeg := by
  rfl

@[simp, grind =]
theorem qUpper_eq_max (qPos qNeg : ℝ) : qUpper qPos qNeg = max qPos qNeg := by
  rfl

/-- `qLower qPos qNeg ≤ qPos`. -/
theorem qLower_le_pos (qPos qNeg : ℝ) : qLower qPos qNeg ≤ qPos :=
  min_le_left qPos qNeg

/-- `qLower qPos qNeg ≤ qNeg`. -/
theorem qLower_le_neg (qPos qNeg : ℝ) : qLower qPos qNeg ≤ qNeg :=
  min_le_right qPos qNeg

/-- `qPos ≤ qUpper qPos qNeg`. -/
theorem pos_le_qUpper (qPos qNeg : ℝ) : qPos ≤ qUpper qPos qNeg :=
  le_max_left qPos qNeg

/-- `qNeg ≤ qUpper qPos qNeg`. -/
theorem neg_le_qUpper (qPos qNeg : ℝ) : qNeg ≤ qUpper qPos qNeg :=
  le_max_right qPos qNeg

/-- The asymmetrical power weight $\Gamma^{q^\pm / 2}(t)$, equal to $\Gamma^{q^- / 2}(|t|)$
for $t < 0$ and $\Gamma^{q^+ / 2}(|t|)$ for $t \ge 0$. -/
def gammaAsymPow (qPos qNeg t : ℝ) : ℝ :=
  if t < 0 then gammaWeight |t| ^ (qNeg / 2) else gammaWeight |t| ^ (qPos / 2)

/-- Definitional formula for `gammaAsymPow`. -/
theorem gammaAsymPow_def (qPos qNeg t : ℝ) :
    gammaAsymPow qPos qNeg t =
      if t < 0 then gammaWeight |t| ^ (qNeg / 2) else gammaWeight |t| ^ (qPos / 2) := by
  rfl

@[simp]
theorem gammaAsymPow_of_neg {t : ℝ} (ht : t < 0) (qPos qNeg : ℝ) :
    gammaAsymPow qPos qNeg t = gammaWeight |t| ^ (qNeg / 2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp]
theorem gammaAsymPow_of_nonneg {t : ℝ} (ht : 0 ≤ t) (qPos qNeg : ℝ) :
    gammaAsymPow qPos qNeg t = gammaWeight |t| ^ (qPos / 2) :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le_of_gt h)

/-- `0 < gammaAsymPow qPos qNeg t`. -/
theorem gammaAsymPow_pos (qPos qNeg t : ℝ) : 0 < gammaAsymPow qPos qNeg t := by
  rw [gammaAsymPow_def]
  split_ifs <;> exact gammaWeight_rpow_pos _ _

/-- `gammaWeight |t| ^ (qLower qPos qNeg / 2) ≤ gammaAsymPow qPos qNeg t`. -/
theorem gammaWeight_qLower_le_gammaAsymPow (qPos qNeg t : ℝ) :
    gammaWeight |t| ^ (qLower qPos qNeg / 2) ≤ gammaAsymPow qPos qNeg t := by
  by_cases ht : t < 0
  · simp only [gammaAsymPow_of_neg ht]
    exact gammaWeight_rpow_le_gammaWeight_rpow (div_le_div_of_nonneg_right (qLower_le_neg _ _)
      zero_le_two) _
  · simp only [gammaAsymPow_of_nonneg (not_lt.mp ht)]
    exact gammaWeight_rpow_le_gammaWeight_rpow (div_le_div_of_nonneg_right (qLower_le_pos _ _)
      zero_le_two) _

/-- `gammaAsymPow qPos qNeg t ≤ gammaWeight |t| ^ (qUpper qPos qNeg / 2)`. -/
theorem gammaAsymPow_le_gammaWeight_qUpper (qPos qNeg t : ℝ) :
    gammaAsymPow qPos qNeg t ≤ gammaWeight |t| ^ (qUpper qPos qNeg / 2) := by
  by_cases ht : t < 0
  · simp only [gammaAsymPow_of_neg ht]
    exact gammaWeight_rpow_le_gammaWeight_rpow (div_le_div_of_nonneg_right (neg_le_qUpper _ _)
      zero_le_two) _
  · simp only [gammaAsymPow_of_nonneg (not_lt.mp ht)]
    exact gammaWeight_rpow_le_gammaWeight_rpow (div_le_div_of_nonneg_right (pos_le_qUpper _ _)
      zero_le_two) _

/-- Component-wise asymmetrical model hypotheses: $f : \mathbb{R} \to [0, \infty)$ is $C^2$,
$h, H : \mathbb{R} \to (0, \infty)$ satisfy the asymmetrical power bounds for $|t| > 1$ with
exponents $q^+, q^- > 1$ and constants $\underline{a}, \overline{a} > 0$, and
$h(t) \le f''(t) \le H(t)$ everywhere. -/
def IsAsymmetricModelComponent (f h H : ℝ → ℝ) (qPos qNeg aLow aHigh : ℝ) : Prop :=
  1 < qPos ∧ 1 < qNeg ∧ 0 < aLow ∧ 0 < aHigh ∧
    (∀ t, 0 ≤ f t) ∧ ContDiff ℝ 2 f ∧
    (∀ t, 0 < h t) ∧ (∀ t, 0 < H t) ∧
    (∀ t < (-1 : ℝ), aLow * gammaWeight |t| ^ ((qNeg - 2) / 2) ≤ h t) ∧
    (∀ t > (1 : ℝ), aLow * gammaWeight |t| ^ ((qPos - 2) / 2) ≤ h t) ∧
    (∀ t < (-1 : ℝ), H t ≤ aHigh * gammaWeight |t| ^ ((qNeg - 2) / 2)) ∧
    (∀ t > (1 : ℝ), H t ≤ aHigh * gammaWeight |t| ^ ((qPos - 2) / 2)) ∧
    (∀ t, h t ≤ deriv (deriv f) t ∧ deriv (deriv f) t ≤ H t)

/-- Definitional formula for `IsAsymmetricModelComponent`. -/
theorem isAsymmetricModelComponent_def (f h H : ℝ → ℝ) (qPos qNeg aLow aHigh : ℝ) :
    IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh ↔
      1 < qPos ∧ 1 < qNeg ∧ 0 < aLow ∧ 0 < aHigh ∧
        (∀ t, 0 ≤ f t) ∧ ContDiff ℝ 2 f ∧
        (∀ t, 0 < h t) ∧ (∀ t, 0 < H t) ∧
        (∀ t < (-1 : ℝ), aLow * gammaWeight |t| ^ ((qNeg - 2) / 2) ≤ h t) ∧
        (∀ t > (1 : ℝ), aLow * gammaWeight |t| ^ ((qPos - 2) / 2) ≤ h t) ∧
        (∀ t < (-1 : ℝ), H t ≤ aHigh * gammaWeight |t| ^ ((qNeg - 2) / 2)) ∧
        (∀ t > (1 : ℝ), H t ≤ aHigh * gammaWeight |t| ^ ((qPos - 2) / 2)) ∧
        (∀ t, h t ≤ deriv (deriv f) t ∧ deriv (deriv f) t ≤ H t) := by
  rfl

/-- General component-wise growth, ellipticity, and structure hypotheses: $f \ge 0$ of class $C^2$,
$f'' > 0$, superlinear and at most polynomial growth, exponents $q^+, q^- > 1$ and
$\delta, \theta \ge 0$ with $\theta < 1 - \delta$, and asymptotic structural inequalities for $|t|$
sufficiently large. -/
def IsRegularGrowthComponent (f : ℝ → ℝ) (delta theta qPos qNeg : ℝ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ ContDiff ℝ 2 f ∧ (∀ t, 0 < deriv (deriv f) t) ∧
    Tendsto (fun t ↦ |deriv f t|) atTop atTop ∧
    Tendsto (fun t ↦ |deriv f t|) atBot atTop ∧
    (∃ s : ℝ, 0 < s ∧ ∃ c > 0, ∃ T > 0, ∀ t, T ≤ |t| → f t ≤ c * |t| ^ s) ∧
    1 < qPos ∧ 1 < qNeg ∧ 0 ≤ delta ∧ 0 ≤ theta ∧ theta < 1 - delta ∧
    (∃ c1 > 0, ∃ c2 > 0, ∃ c3 > 0, ∃ T ≥ 1, ∀ t, T ≤ |t| →
      c1 * gammaWeight |t| ^ (1 - delta) * deriv (deriv f) t ≤ f t ∧
      f t ≤ c2 * deriv (deriv f) t * gammaWeight |t| ^ (1 + theta) ∧
      deriv f t ^ 2 ≤ c3 * deriv (deriv f) t * f t * gammaWeight |t| ^ theta) ∧
    (∃ c4 > 0, ∃ c5 > 0, ∃ T ≥ 1, ∀ t, T ≤ |t| →
      c4 * gammaAsymPow qPos qNeg t ≤ f t ∧ f t ≤ c5 * gammaAsymPow qPos qNeg t)

/-- Definitional formula for `IsRegularGrowthComponent`. -/
theorem isRegularGrowthComponent_def (f : ℝ → ℝ) (delta theta qPos qNeg : ℝ) :
    IsRegularGrowthComponent f delta theta qPos qNeg ↔
      (∀ t, 0 ≤ f t) ∧ ContDiff ℝ 2 f ∧ (∀ t, 0 < deriv (deriv f) t) ∧
        Tendsto (fun t ↦ |deriv f t|) atTop atTop ∧
        Tendsto (fun t ↦ |deriv f t|) atBot atTop ∧
        (∃ s : ℝ, 0 < s ∧ ∃ c > 0, ∃ T > 0, ∀ t, T ≤ |t| → f t ≤ c * |t| ^ s) ∧
        1 < qPos ∧ 1 < qNeg ∧ 0 ≤ delta ∧ 0 ≤ theta ∧ theta < 1 - delta ∧
        (∃ c1 > 0, ∃ c2 > 0, ∃ c3 > 0, ∃ T ≥ 1, ∀ t, T ≤ |t| →
          c1 * gammaWeight |t| ^ (1 - delta) * deriv (deriv f) t ≤ f t ∧
          f t ≤ c2 * deriv (deriv f) t * gammaWeight |t| ^ (1 + theta) ∧
          deriv f t ^ 2 ≤ c3 * deriv (deriv f) t * f t * gammaWeight |t| ^ theta) ∧
        (∃ c4 > 0, ∃ c5 > 0, ∃ T ≥ 1, ∀ t, T ≤ |t| →
          c4 * gammaAsymPow qPos qNeg t ≤ f t ∧ f t ≤ c5 * gammaAsymPow qPos qNeg t) := by
  rfl

/-- Nonnegativity of `f` under `IsRegularGrowthComponent`. -/
theorem IsRegularGrowthComponent.nonneg {f : ℝ → ℝ} {delta theta qPos qNeg : ℝ}
    (hf : IsRegularGrowthComponent f delta theta qPos qNeg) (t : ℝ) : 0 ≤ f t :=
  (isRegularGrowthComponent_def _ _ _ _ _).mp hf |>.1 t

/-- `C^2` regularity of `f` under `IsRegularGrowthComponent`. -/
theorem IsRegularGrowthComponent.contDiff {f : ℝ → ℝ} {delta theta qPos qNeg : ℝ}
    (hf : IsRegularGrowthComponent f delta theta qPos qNeg) : ContDiff ℝ 2 f :=
  (isRegularGrowthComponent_def _ _ _ _ _).mp hf |>.2.1

/-- Strict positivity of `f''` under `IsRegularGrowthComponent`. -/
theorem IsRegularGrowthComponent.secondDeriv_pos {f : ℝ → ℝ} {delta theta qPos qNeg : ℝ}
    (hf : IsRegularGrowthComponent f delta theta qPos qNeg) (t : ℝ) :
    0 < deriv (deriv f) t :=
  (isRegularGrowthComponent_def _ _ _ _ _).mp hf |>.2.2.1 t

/-- Asymmetrical model exponent gap conditions: $\overline{q}_j < 2\underline{q}_i + 2$ for
$i < j$ and $\overline{q}_j < 3\underline{q}_i + 2$ for $j < i$. -/
def IsModelExponentGap {n : ℕ} (qPos qNeg : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n,
    (i < j → qUpper (qPos j) (qNeg j) < 2 * qLower (qPos i) (qNeg i) + 2) ∧
    (j < i → qUpper (qPos j) (qNeg j) < 3 * qLower (qPos i) (qNeg i) + 2)

/-- Definitional formula for `IsModelExponentGap`. -/
theorem isModelExponentGap_def {n : ℕ} (qPos qNeg : Fin n → ℝ) :
    IsModelExponentGap qPos qNeg ↔
      ∀ i j : Fin n,
        (i < j → qUpper (qPos j) (qNeg j) < 2 * qLower (qPos i) (qNeg i) + 2) ∧
        (j < i → qUpper (qPos j) (qNeg j) < 3 * qLower (qPos i) (qNeg i) + 2) := by
  rfl

@[simp, grind =]
theorem isModelExponentGap_iff {n : ℕ} {qPos qNeg : Fin n → ℝ} :
    IsModelExponentGap qPos qNeg ↔
      ∀ i j : Fin n,
        (i < j → qUpper (qPos j) (qNeg j) < 2 * qLower (qPos i) (qNeg i) + 2) ∧
        (j < i → qUpper (qPos j) (qNeg j) < 3 * qLower (qPos i) (qNeg i) + 2) := by
  rfl

/-- Repaired admissible exponent gap conditions for general asymmetrical growth:
$\theta_i < \underline{q}_i / 2$, repaired forward bound with $\delta_j$ and
$-\theta_i \overline{q}_j$ for $i < j$, and repaired backward bound with $\delta_j$ for $j < i$. -/
def IsAdmissibleExponentGap {n : ℕ} (qPos qNeg delta theta : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, theta i < qLower (qPos i) (qNeg i) / 2) ∧
    (∀ i j : Fin n, i < j →
      qUpper (qPos j) (qNeg j) <
        (2 * qLower (qPos i) (qNeg i) * (1 - delta j) -
          2 * theta i * qUpper (qPos j) (qNeg j)) / (1 + 2 * theta i) +
          2 * (1 - delta j)) ∧
    (∀ i j : Fin n, j < i →
      qUpper (qPos j) (qNeg j) <
        2 / (1 + 2 * theta i) *
          (qLower (qPos i) (qNeg i) / 2 * (1 - delta j) * (2 + 1 / (1 - delta j)) -
            theta i * (1 + qUpper (qPos j) (qNeg j))) +
          2 * (1 - delta j))

/-- Definitional formula for `IsAdmissibleExponentGap`. -/
theorem isAdmissibleExponentGap_def {n : ℕ} (qPos qNeg delta theta : Fin n → ℝ) :
    IsAdmissibleExponentGap qPos qNeg delta theta ↔
      (∀ i : Fin n, theta i < qLower (qPos i) (qNeg i) / 2) ∧
        (∀ i j : Fin n, i < j →
          qUpper (qPos j) (qNeg j) <
            (2 * qLower (qPos i) (qNeg i) * (1 - delta j) -
              2 * theta i * qUpper (qPos j) (qNeg j)) / (1 + 2 * theta i) +
              2 * (1 - delta j)) ∧
        (∀ i j : Fin n, j < i →
          qUpper (qPos j) (qNeg j) <
            2 / (1 + 2 * theta i) *
              (qLower (qPos i) (qNeg i) / 2 * (1 - delta j) * (2 + 1 / (1 - delta j)) -
                theta i * (1 + qUpper (qPos j) (qNeg j))) +
              2 * (1 - delta j)) := by
  rfl

@[simp, grind =]
theorem isAdmissibleExponentGap_iff {n : ℕ} {qPos qNeg delta theta : Fin n → ℝ} :
    IsAdmissibleExponentGap qPos qNeg delta theta ↔
      (∀ i : Fin n, theta i < qLower (qPos i) (qNeg i) / 2) ∧
        (∀ i j : Fin n, i < j →
          qUpper (qPos j) (qNeg j) <
            (2 * qLower (qPos i) (qNeg i) * (1 - delta j) -
              2 * theta i * qUpper (qPos j) (qNeg j)) / (1 + 2 * theta i) +
              2 * (1 - delta j)) ∧
        (∀ i j : Fin n, j < i →
          qUpper (qPos j) (qNeg j) <
            2 / (1 + 2 * theta i) *
              (qLower (qPos i) (qNeg i) / 2 * (1 - delta j) * (2 + 1 / (1 - delta j)) -
                theta i * (1 + qUpper (qPos j) (qNeg j))) +
              2 * (1 - delta j)) := by
  rfl

/-- In the model case $\delta_i = \theta_i = 0$ with $q_i^\pm > 1$, `IsModelExponentGap`
implies the general `IsAdmissibleExponentGap`. -/
theorem IsAdmissibleExponentGap.of_isModelExponentGap {n : ℕ} {qPos qNeg : Fin n → ℝ}
    (hqPos : ∀ i, 1 < qPos i) (hqNeg : ∀ i, 1 < qNeg i)
    (hgap : IsModelExponentGap qPos qNeg) :
    IsAdmissibleExponentGap qPos qNeg 0 0 := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
  · have hql : 1 < qLower (qPos i) (qNeg i) := lt_min (hqPos i) (hqNeg i)
    simp only [Pi.zero_apply]
    linarith
  · simpa [Pi.zero_apply] using (hgap i j).1 hij
  · have h3 := (hgap i j).2 hji
    simpa [Pi.zero_apply] using (show qUpper (qPos j) (qNeg j) <
      2 / (1 + 2 * 0) * (qLower (qPos i) (qNeg i) / 2 * (1 - 0) * (2 + 1 / (1 - 0)) -
        0 * (1 + qUpper (qPos j) (qNeg j))) + 2 * (1 - 0) by linarith)

/-- For fixed exponents satisfying `IsModelExponentGap`, the repaired general gap conditions
`IsAdmissibleExponentGap` hold for all sufficiently small $\delta_j, \theta_i \ge 0$. -/
theorem isAdmissibleExponentGap_of_small_params {n : ℕ} {qPos qNeg : Fin n → ℝ}
    (hqPos : ∀ i, 1 < qPos i) (hqNeg : ∀ i, 1 < qNeg i)
    (hgap : IsModelExponentGap qPos qNeg) :
    ∃ η > 0, ∀ delta theta : Fin n → ℝ,
      (∀ i, 0 ≤ delta i ∧ delta i < η) →
      (∀ i, 0 ≤ theta i ∧ theta i < η) →
      IsAdmissibleExponentGap qPos qNeg delta theta := by
  have hbase : IsAdmissibleExponentGap qPos qNeg 0 0 :=
    IsAdmissibleExponentGap.of_isModelExponentGap hqPos hqNeg hgap
  let P1 : Fin n → Prop := fun i ↦ (0 : ℝ) < qLower (qPos i) (qNeg i) / 2
  have h1 : ∃ η1 > 0, ∀ i : Fin n, ∀ t, 0 ≤ t → t < η1 → t < qLower (qPos i) (qNeg i) / 2 := by
    have hall : ∀ i : Fin n, P1 i := fun i ↦ hbase.1 i
    rcases n with _ | m
    · exact ⟨1, zero_lt_one, fun i ↦ i.elim0⟩
    · have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (m + 1) ↦ qLower (qPos i) (qNeg i) / 2) :=
        (Finset.lt_inf'_iff _).2 fun i _ ↦ hall i
      exact ⟨_, hmin, fun i t _ ht ↦ lt_of_lt_of_le ht (Finset.inf'_le _ (Finset.mem_univ i))⟩
  obtain ⟨η1, hη1, hη1_spec⟩ := h1
  let checkPair : Fin n → Fin n → ℝ → ℝ → Prop := fun i j d t ↦
    d < 1 / 2 ∧ 0 ≤ t ∧
      (i < j → qUpper (qPos j) (qNeg j) <
        (2 * qLower (qPos i) (qNeg i) * (1 - d) -
          2 * t * qUpper (qPos j) (qNeg j)) / (1 + 2 * t) + 2 * (1 - d)) ∧
      (j < i → qUpper (qPos j) (qNeg j) <
        2 / (1 + 2 * t) *
          (qLower (qPos i) (qNeg i) / 2 * (1 - d) * (2 + 1 / (1 - d)) -
            t * (1 + qUpper (qPos j) (qNeg j))) + 2 * (1 - d))
  have hpair : ∀ i j : Fin n, ∃ ηp > 0, ∀ d t,
      0 ≤ d → d < ηp → 0 ≤ t → t < ηp → checkPair i j d t := fun i j ↦ by
    let F1 : ℝ × ℝ → ℝ := fun p ↦
      (2 * qLower (qPos i) (qNeg i) * (1 - p.1) -
        2 * p.2 * qUpper (qPos j) (qNeg j)) / (1 + 2 * p.2) + 2 * (1 - p.1)
    let F2 : ℝ × ℝ → ℝ := fun p ↦
      2 / (1 + 2 * p.2) *
        (qLower (qPos i) (qNeg i) / 2 * (1 - p.1) * (2 + 1 / (1 - p.1)) -
          p.2 * (1 + qUpper (qPos j) (qNeg j))) + 2 * (1 - p.1)
    have hF1_cont : ContinuousAt F1 (0, 0) := by
      dsimp [F1]
      fun_prop (disch := norm_num)
    have hF2_cont : ContinuousAt F2 (0, 0) := by
      dsimp [F2]
      fun_prop (disch := norm_num)
    have hopen1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        i < j → qUpper (qPos j) (qNeg j) < F1 p := by
      by_cases hij : i < j
      · have h0 : qUpper (qPos j) (qNeg j) < F1 (0, 0) := by
          simpa [F1] using (hgap i j).1 hij
        exact (hF1_cont.tendsto.eventually (lt_mem_nhds h0)).mono fun p hp _ ↦ hp
      · exact Eventually.of_forall fun _ h ↦ absurd h hij
    have hopen2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        j < i → qUpper (qPos j) (qNeg j) < F2 p := by
      by_cases hji : j < i
      · have h0 : qUpper (qPos j) (qNeg j) < F2 (0, 0) := by
          simpa [F2] using show qUpper (qPos j) (qNeg j) <
            2 / (1 + 2 * (0 : ℝ)) *
              (qLower (qPos i) (qNeg i) / 2 * (1 - 0) * (2 + 1 / (1 - 0)) -
                0 * (1 + qUpper (qPos j) (qNeg j))) + 2 * (1 - 0) by
            linarith [(hgap i j).2 hji]
        exact (hF2_cont.tendsto.eventually (lt_mem_nhds h0)).mono fun p hp _ ↦ hp
      · exact Eventually.of_forall fun _ h ↦ absurd h hji
    have hfst : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), p.1 < 1 / 2 :=
      continuous_fst.continuousAt.tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hball : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        p.1 < 1 / 2 ∧ (i < j → qUpper (qPos j) (qNeg j) < F1 p) ∧
          (j < i → qUpper (qPos j) (qNeg j) < F2 p) :=
      hfst.and (hopen1.and hopen2)
    rw [Metric.eventually_nhds_iff] at hball
    obtain ⟨ε, hε, hε_spec⟩ := hball
    refine ⟨ε / 2, half_pos hε, fun d t hd hdε ht htε ↦ ?_⟩
    have hdist : dist (d, t) (0, 0) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero]
      exact ⟨by rw [abs_of_nonneg hd]; linarith, by rw [abs_of_nonneg ht]; linarith⟩
    obtain ⟨h1', h2', h3'⟩ := hε_spec hdist
    exact ⟨h1', ht, h2', h3'⟩
  choose ηp hηp hηp_spec using hpair
  rcases n with _ | m
  · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  · let η : ℝ := min η1 (Finset.univ.inf' (Finset.univ_nonempty (α := Fin (m + 1) × Fin (m + 1)))
      fun p ↦ ηp p.1 p.2)
    have hη_pos : 0 < η := lt_min hη1
      ((Finset.lt_inf'_iff _).2 fun p _ ↦ hηp p.1 p.2)
    refine ⟨η, hη_pos, fun delta theta hdelta htheta ↦ ⟨?_, ?_, ?_⟩⟩
    · intro i
      exact hη1_spec i (theta i) (htheta i).1 ((htheta i).2.trans_le (min_le_left _ _))
    · intro i j hij
      have hle : η ≤ ηp i j :=
        (min_le_right _ _).trans (Finset.inf'_le (fun p : Fin (m + 1) × Fin (m + 1) ↦ ηp p.1 p.2)
          (Finset.mem_univ (i, j)))
      exact (hηp_spec i j (delta j) (theta i) (hdelta j).1 ((hdelta j).2.trans_le hle)
        (htheta i).1 ((htheta i).2.trans_le hle)).2.2.1 hij
    · intro i j hji
      have hle : η ≤ ηp i j :=
        (min_le_right _ _).trans (Finset.inf'_le (fun p : Fin (m + 1) × Fin (m + 1) ↦ ηp p.1 p.2)
          (Finset.mem_univ (i, j)))
      exact (hηp_spec i j (delta j) (theta i) (hdelta j).1 ((hdelta j).2.trans_le hle)
        (htheta i).1 ((htheta i).2.trans_le hle)).2.2.2 hji

/-- Counterexample showing that the literal forward gap inequality and parameter range are
insufficient without the `-2 * θ_i * q̄_j` numerator term, component-`j` exponent `δ_j`, and
`θ_i < q̲_i / 2`:
1. For `n = 2`, `(θ_0, δ_0, δ_1, q_0, q_1) = (3/4, 0, 0, 2, 3)` satisfies all standing
   parameter bounds and the literal forward gap inequality, yet violates both
   `IsAdmissibleExponentGap` and the iteration inequality at `τ = 0` for all admissible
   `ε_0, γ_0`.
2. For `n = 2`, `(θ_0, δ_0, δ_1, q_0, q_1) = (0, 0, 1/2, 3, 7)` satisfies all standing
   parameter bounds and the literal forward gap inequality (with `δ_0`), yet violates both
   `IsAdmissibleExponentGap` and the iteration inequality at `τ = 0` with `ϑ_1 = 1 - δ_1` for
   all admissible `ε_0, γ_0`.
3. `(q_0, δ_0, θ_0) = (3/2, 0, 4/5)` satisfies `0 ≤ δ_0`, `0 ≤ θ_0 < 1 - δ_0`, and `1 < q_0`,
   yet `q_0 / 2 - ε_0 < 0` for every `ε_0 > θ_0`, making the conjugate exponent denominator
   negative. -/
theorem asymmetrical_splitting_eq_pre4_counterexample :
    (let qPos : Fin 2 → ℝ := ![2, 3]
     let delta : Fin 2 → ℝ := ![0, 0]
     let theta : Fin 2 → ℝ := ![3 / 4, 0]
     (∀ k : Fin 2, 0 ≤ delta k ∧ 0 ≤ theta k ∧ theta k < 1 - delta k ∧ 1 < qPos k) ∧
       qUpper (qPos 1) (qPos 1) <
         2 * qLower (qPos 0) (qPos 0) * (1 - delta 0) / (1 + 2 * theta 0) + 2 * (1 - delta 0) ∧
       ¬ IsAdmissibleExponentGap qPos qPos delta theta ∧
       ∀ eps_0 gamma_0 : ℝ, theta 0 < eps_0 → eps_0 < 1 - delta 0 →
         -(1 / 2 : ℝ) + theta 0 < gamma_0 →
         ¬ (qPos 1 * ((1 + (gamma_0 + eps_0)) / (qPos 0 / 2 - eps_0)) <
           2 * (1 - delta 1) * ((1 + qPos 0 / 2 + gamma_0) / (qPos 0 / 2 - eps_0)))) ∧
    (let qPos : Fin 2 → ℝ := ![3, 7]
     let delta : Fin 2 → ℝ := ![0, 1 / 2]
     let theta : Fin 2 → ℝ := ![0, 0]
     (∀ k : Fin 2, 0 ≤ delta k ∧ 0 ≤ theta k ∧ theta k < 1 - delta k ∧ 1 < qPos k) ∧
       qUpper (qPos 1) (qPos 1) <
         2 * qLower (qPos 0) (qPos 0) * (1 - delta 0) / (1 + 2 * theta 0) + 2 * (1 - delta 0) ∧
       ¬ IsAdmissibleExponentGap qPos qPos delta theta ∧
       ∀ eps_0 gamma_0 : ℝ, theta 0 < eps_0 → eps_0 < 1 - delta 0 →
         -(1 / 2 : ℝ) + theta 0 < gamma_0 →
         ¬ (qPos 1 * ((1 + (gamma_0 + eps_0)) / (qPos 0 / 2 - eps_0)) <
           2 * (1 - delta 1) * ((1 + qPos 0 / 2 + gamma_0) / (qPos 0 / 2 - eps_0)))) ∧
    (let q0 : ℝ := 3 / 2
     let delta0 : ℝ := 0
     let theta0 : ℝ := 4 / 5
     (0 ≤ delta0 ∧ 0 ≤ theta0 ∧ theta0 < 1 - delta0 ∧ 1 < q0) ∧
       ∀ eps_0 : ℝ, theta0 < eps_0 → q0 / 2 - eps_0 < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro qPos delta theta
    refine ⟨fun k ↦ ?_, ?_, fun hadm ↦ ?_, fun eps_0 gamma_0 hε_lo hε_hi hγ hlt ↦ ?_⟩
    · fin_cases k
      · simp [qPos, delta, theta]; norm_num
      · simp [qPos, delta, theta]
    · simp [qPos, delta, theta]; norm_num
    · have h01 := hadm.2.1 0 1 (by decide)
      simp [qPos, delta, theta] at h01
      norm_num at h01
    · have hq0 : qPos 0 = 2 := rfl
      have hq1 : qPos 1 = 3 := rfl
      have hd0 : delta 0 = 0 := rfl
      have hd1 : delta 1 = 0 := rfl
      have ht0 : theta 0 = 3 / 4 := rfl
      simp only [hq0, hq1, hd0, hd1, ht0] at hε_lo hε_hi hγ hlt
      have hden : 0 < (2 : ℝ) / 2 - eps_0 := by linarith
      have h1 := mul_lt_mul_of_pos_right hlt hden
      rw [mul_assoc, div_mul_cancel₀ _ hden.ne', mul_assoc, div_mul_cancel₀ _ hden.ne'] at h1
      linarith
  · intro qPos delta theta
    refine ⟨fun k ↦ ?_, ?_, fun hadm ↦ ?_, fun eps_0 gamma_0 hε_lo hε_hi hγ hlt ↦ ?_⟩
    · fin_cases k
      · simp [qPos, delta, theta]
      · simp [qPos, delta, theta]; norm_num
    · simp [qPos, delta, theta]; norm_num
    · have h01 := hadm.2.1 0 1 (by decide)
      simp [qPos, delta, theta] at h01
      norm_num at h01
    · have hq0 : qPos 0 = 3 := rfl
      have hq1 : qPos 1 = 7 := rfl
      have hd0 : delta 0 = 0 := rfl
      have hd1 : delta 1 = 1 / 2 := rfl
      have ht0 : theta 0 = 0 := rfl
      simp only [hq0, hq1, hd0, hd1, ht0] at hε_lo hε_hi hγ hlt
      have hden : 0 < (3 : ℝ) / 2 - eps_0 := by linarith
      have h1 := mul_lt_mul_of_pos_right hlt hden
      rw [mul_assoc, div_mul_cancel₀ _ hden.ne', mul_assoc, div_mul_cancel₀ _ hden.ne'] at h1
      linarith
  · intro q0 delta0 theta0
    refine ⟨by norm_num [q0, delta0, theta0], fun eps_0 hε ↦ ?_⟩
    dsimp [q0, theta0] at hε ⊢
    linarith

end ExponentAndAssumptions

end Papers.arxiv_2301_01072
