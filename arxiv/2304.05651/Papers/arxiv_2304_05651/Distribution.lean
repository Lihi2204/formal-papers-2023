module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hye Kyung Kim,
   "Study on discrete degenerate Bell distributions with two parameters", arXiv:2304.05651,
   https://arxiv.org/abs/2304.05651. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05651.Defs
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Discrete Degenerate Bell Distributions: Generating Functions, Sums, and Moments

This file formalizes Theorems 1, 2, 3, and 4 (and Equations (14)–(19), labeled `eq13`–`eq15` and
`eq26`–`eq28` in `main.tex:218-344`) of Taekyun Kim, Dae San Kim, and Hye Kyung Kim,
*"Study on discrete degenerate Bell distributions with two parameters"* (`arXiv:2304.05651v1`).

All results are stated on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
`TauCeti.Probability.pgf`, `ProbabilityTheory.mgf`, `MeasureTheory.integral`,
`ProbabilityTheory.variance`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.iIndepFun`, and
`Papers.«arxiv-2304.05651».HasDegenerateBellLaw`.

## Main declarations

* `Papers.«arxiv-2304.05651».hasSum_degenerateBellWeight_mul_pow`,
  `Papers.«arxiv-2304.05651».pgf_degenerateBellMeasure`, and
  `Papers.«arxiv-2304.05651».HasDegenerateBellLaw.pgf_eq` — Equation (14) (`eq13`) and Theorem 1:
  probability generating function $G_X(t) = e^{\alpha(e_\lambda(\theta t) - e_\lambda(\theta))}$.
* `Papers.«arxiv-2304.05651».sum_range_degenerateBellWeight_mul`,
  `Papers.«arxiv-2304.05651».degenerateBellMeasure_conv`,
  `Papers.«arxiv-2304.05651».HasDegenerateBellLaw.pgf_sum_eq`,
  `Papers.«arxiv-2304.05651».HasDegenerateBellLaw.add`, and
  `Papers.«arxiv-2304.05651».HasDegenerateBellLaw.sum` — Equation (15) (`eq14`) and Theorem 2:
  additivity of the $\alpha$ parameter under sums of independent degenerate Bell random variables.
* `Papers.«arxiv-2304.05651».hasSum_exp_mul_degenerateBellWeight`,
  `Papers.«arxiv-2304.05651».mgf_degenerateBellMeasure`, and
  `Papers.«arxiv-2304.05651».HasDegenerateBellLaw.mgf_eq` — Equation (16) (`eq15`) and Theorem 3:
  the moment generating function $F_X(t) = e^{\alpha(e_\lambda(e^t \theta) - e_\lambda(\theta))}$.
* `Papers.«arxiv-2304.05651».theta_mul_deriv_exp_degenerateExpOne`,
  `Papers.«arxiv-2304.05651».theta_mul_deriv_sq_exp_degenerateExpOne`,
  `Papers.«arxiv-2304.05651».HasDegenerateBellLaw.expectation_eq`,
  `Papers.«arxiv-2304.05651».HasDegenerateBellLaw.second_moment_eq`,
  `Papers.«arxiv-2304.05651».HasDegenerateBellLaw.variance_eq`, and
  `Papers.«arxiv-2304.05651».HasDegenerateBellLaw.expectation_and_variance_eq` — Equations (17)–(19)
  (`eq26`–`eq28`) and Theorem 4: the expectation
  $E[X] = \theta \alpha e_\lambda^{1-\lambda}(\theta)$, second raw moment $E[X^2]$, and variance
  $\mathrm{Var}(X) = \theta \alpha (1 + \theta(1-\lambda)e_\lambda^{-\lambda}(\theta))
  e_\lambda^{1-\lambda}(\theta)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_05651

open Filter MeasureTheory ProbabilityTheory Real Combinatorics TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### Integration against `degenerateBellMeasure` -/

/-- Integrability of a real observable $f : \mathbb{N} \to \mathbb{R}$ against
`degenerateBellMeasure lam α θ` when the weights $p(k)$ are nonnegative. -/
theorem integrable_degenerateBellMeasure_iff {lam α θ : ℝ}
    (hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k) {f : ℕ → ℝ} :
    Integrable f (degenerateBellMeasure lam α θ) ↔
      Summable (fun k : ℕ ↦ degenerateBellWeight lam α θ k * ‖f k‖) := by
  rw [degenerateBellMeasure_def, integrable_sum_dirac_iff (by simp)]
  congrm Summable (fun k : ℕ ↦ ?_ * _)
  rw [ENNReal.toReal_ofReal (hnonneg k)]

/-- Series representation of the Bochner integral against `degenerateBellMeasure lam α θ` in
`HasSum` form. -/
theorem hasSum_integral_degenerateBellMeasure {lam α θ : ℝ}
    (hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k) {f : ℕ → ℝ}
    (hf : Integrable f (degenerateBellMeasure lam α θ)) :
    HasSum (fun k : ℕ ↦ degenerateBellWeight lam α θ k * f k)
      (∫ k : ℕ, f k ∂degenerateBellMeasure lam α θ) := by
  have heq : (fun k : ℕ ↦ degenerateBellWeight lam α θ k * f k) =
      fun k : ℕ ↦ (ENNReal.ofReal (degenerateBellWeight lam α θ k)).toReal • f k := by
    ext k
    rw [ENNReal.toReal_ofReal (hnonneg k), smul_eq_mul]
  rw [heq, degenerateBellMeasure_def]
  apply hasSum_integral_sum_dirac (by simp)
  convert (integrable_degenerateBellMeasure_iff hnonneg).mp hf with k
  rw [ENNReal.toReal_ofReal (hnonneg k)]

/-- Bochner integral against `degenerateBellMeasure lam α θ` as an infinite series
$\sum_{k=0}^\infty p(k) f(k)$. -/
theorem integral_degenerateBellMeasure {lam α θ : ℝ}
    (hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂degenerateBellMeasure lam α θ =
      ∑' k : ℕ, degenerateBellWeight lam α θ k * f k := by
  rw [degenerateBellMeasure_def, integral_sum_dirac (by simp)]
  congr with k
  rw [ENNReal.toReal_ofReal (hnonneg k), smul_eq_mul]

/-! ### Equation (14) (`eq13`) and Theorem 1: Probability generating function -/

/-- Equation (14) (`eq13`, `main.tex:219-225`): convergent probability-generating power series
$\sum_{n=0}^\infty p(n) t^n = e^{\alpha(e_\lambda(\theta t) - e_\lambda(\theta))}$
whenever $|\lambda (\theta t)| < 1$. -/
theorem hasSum_degenerateBellWeight_mul_pow {lam : ℝ} (α θ : ℝ) {t : ℝ}
    (ht : |lam * (θ * t)| < 1) :
    HasSum (fun n : ℕ ↦ degenerateBellWeight lam α θ n * t ^ n)
      (Real.exp (α * (degenerateExpOne lam (θ * t) - degenerateExpOne lam θ))) := by
  have hbell := (hasSum_degenerateBellPoly_eq07 α ht).mul_left
    (Real.exp (-α * (degenerateExpOne lam θ - 1)))
  have hexp :
      Real.exp (-α * (degenerateExpOne lam θ - 1)) *
          Real.exp (α * (degenerateExpOne lam (θ * t) - 1)) =
        Real.exp (α * (degenerateExpOne lam (θ * t) - degenerateExpOne lam θ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hbell
  refine hbell.congr_fun fun n ↦ ?_
  rw [degenerateBellWeight_def, mul_pow]
  ring

/-- `tsum` form of Equation (14) (`eq13`, `main.tex:219-225`):
$\sum_{n=0}^\infty p(n) t^n = e^{\alpha(e_\lambda(\theta t) - e_\lambda(\theta))}$
whenever $|\lambda (\theta t)| < 1$. -/
theorem tsum_degenerateBellWeight_mul_pow {lam : ℝ} (α θ : ℝ) {t : ℝ}
    (ht : |lam * (θ * t)| < 1) :
    ∑' n : ℕ, degenerateBellWeight lam α θ n * t ^ n =
      Real.exp (α * (degenerateExpOne lam (θ * t) - degenerateExpOne lam θ)) :=
  (hasSum_degenerateBellWeight_mul_pow α θ ht).tsum_eq

/-- Under nonnegative weights and $|\lambda (\theta t)| < 1$, the monomial $n \mapsto t^n$ is
integrable against `degenerateBellMeasure lam α θ`. -/
theorem integrable_pow_degenerateBellMeasure {lam α θ : ℝ}
    (hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k) {t : ℝ}
    (ht : |lam * (θ * t)| < 1) :
    Integrable (fun n : ℕ ↦ t ^ n) (degenerateBellMeasure lam α θ) := by
  rw [integrable_degenerateBellMeasure_iff hnonneg]
  have habs : |lam * (θ * |t|)| < 1 := by
    simpa only [abs_mul, abs_abs] using ht
  refine (hasSum_degenerateBellWeight_mul_pow α θ habs).summable.congr fun n ↦ ?_
  simp [Real.norm_eq_abs]

/-- Probability generating function of `degenerateBellMeasure lam α θ`
(Theorem 1, `main.tex:230-237`):
$G(t) = e^{\alpha(e_\lambda(\theta t) - e_\lambda(\theta))}$ for $|\lambda (\theta t)| < 1$. -/
theorem pgf_degenerateBellMeasure {lam α θ : ℝ}
    (hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k) {t : ℝ}
    (ht : |lam * (θ * t)| < 1) :
    pgf id (degenerateBellMeasure lam α θ) t =
      Real.exp (α * (degenerateExpOne lam (θ * t) - degenerateExpOne lam θ)) := by
  rw [pgf_def, integral_degenerateBellMeasure hnonneg]
  simp only [id_eq]
  exact tsum_degenerateBellWeight_mul_pow α θ ht

/-- For $X \sim DB_\lambda(\alpha, \theta)$ and $|\lambda (\theta t)| < 1$,
$\omega \mapsto t^{X(\omega)}$ is integrable under $P$. -/
theorem HasDegenerateBellLaw.integrable_pow {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P)
    {t : ℝ} (ht : |lam * (θ * t)| < 1) :
    Integrable (fun ω ↦ t ^ X ω) P := by
  have hint := integrable_pow_degenerateBellMeasure hX.weight_nonneg ht
  rw [← hX.hasLaw.map_eq, integrable_map_measure (by fun_prop) hX.hasLaw.aemeasurable] at hint
  exact hint

/-- Theorem 1 (`main.tex:230-237`): if $X \sim DB_\lambda(\alpha, \theta)$, then the probability
generating function $G_X(t) = E[t^X]$ of $X$ is given by
$G_X(t) = e^{\alpha(e_\lambda(\theta t) - e_\lambda(\theta))}$ whenever $|\lambda (\theta t)| < 1$.
-/
theorem HasDegenerateBellLaw.pgf_eq {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P)
    {t : ℝ} (ht : |lam * (θ * t)| < 1) :
    pgf X P t = Real.exp (α * (degenerateExpOne lam (θ * t) - degenerateExpOne lam θ)) := by
  rw [TauCeti.Probability.HasLaw.pgf_eq hX.hasLaw,
    pgf_degenerateBellMeasure hX.weight_nonneg ht]

/-! ### Equation (15) (`eq14`) and Theorem 2: Sums of independent random variables -/

/-- Discrete convolution identity for the degenerate Bell probability mass weights
(Equations (30) and (33), `eq30`, `eq32`, `main.tex:482-509`):
$\sum_{i=0}^k p_{\alpha_1,\theta}(i)\, p_{\alpha_2,\theta}(k - i) =
p_{\alpha_1 + \alpha_2,\theta}(k)$. -/
theorem sum_range_degenerateBellWeight_mul (lam α₁ α₂ θ : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        degenerateBellWeight lam α₁ θ i * degenerateBellWeight lam α₂ θ (k - i) =
      degenerateBellWeight lam (α₁ + α₂) θ k := by
  rw [degenerateBellWeight_def lam (α₁ + α₂) θ k, degenerateBellPoly_add lam α₁ α₂ k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [degenerateBellWeight_def, degenerateBellWeight_def]
  have hexp :
      Real.exp (-α₁ * (degenerateExpOne lam θ - 1)) *
          Real.exp (-α₂ * (degenerateExpOne lam θ - 1)) =
        Real.exp (-(α₁ + α₂) * (degenerateExpOne lam θ - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpow : θ ^ i * θ ^ (k - i) = θ ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hik]
  have hchoose : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hki0 : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
  have hch0 : (k.choose i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
  have hfac : (θ ^ i / (i.factorial : ℝ)) * (θ ^ (k - i) / ((k - i).factorial : ℝ)) =
      (θ ^ k / (k.factorial : ℝ)) * (k.choose i : ℝ) := by
    rw [div_mul_div_comm, hpow, ← hchoose]
    field_simp [hi0, hki0, hch0]
  calc
    Real.exp (-α₁ * (degenerateExpOne lam θ - 1)) * (θ ^ i / (i.factorial : ℝ)) *
        degenerateBellPoly lam α₁ i *
      (Real.exp (-α₂ * (degenerateExpOne lam θ - 1)) * (θ ^ (k - i) / ((k - i).factorial : ℝ)) *
        degenerateBellPoly lam α₂ (k - i))
      = (Real.exp (-α₁ * (degenerateExpOne lam θ - 1)) *
          Real.exp (-α₂ * (degenerateExpOne lam θ - 1))) *
        ((θ ^ i / (i.factorial : ℝ)) * (θ ^ (k - i) / ((k - i).factorial : ℝ))) *
        (degenerateBellPoly lam α₁ i * degenerateBellPoly lam α₂ (k - i)) := by ring
    _ = Real.exp (-(α₁ + α₂) * (degenerateExpOne lam θ - 1)) *
          ((θ ^ k / (k.factorial : ℝ)) * (k.choose i : ℝ)) *
          (degenerateBellPoly lam α₁ i * degenerateBellPoly lam α₂ (k - i)) := by
        rw [hexp, hfac]
    _ = Real.exp (-(α₁ + α₂) * (degenerateExpOne lam θ - 1)) * (θ ^ k / (k.factorial : ℝ)) *
          ((k.choose i : ℝ) * degenerateBellPoly lam α₁ i *
            degenerateBellPoly lam α₂ (k - i)) := by ring

/-- Nonnegativity of `degenerateBellWeight` is preserved under addition of the $\alpha$ parameters.
-/
theorem degenerateBellWeight_add_nonneg {lam α₁ α₂ θ : ℝ}
    (h₁ : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α₁ θ k)
    (h₂ : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α₂ θ k) (k : ℕ) :
    0 ≤ degenerateBellWeight lam (α₁ + α₂) θ k := by
  rw [← sum_range_degenerateBellWeight_mul]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (h₁ i) (h₂ (k - i))

/-- Nonnegativity of `degenerateBellWeight` is preserved under finite sums of $\alpha$ parameters.
-/
theorem degenerateBellWeight_sum_nonneg {ι : Type*} {lam θ : ℝ} {α : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, ∀ k : ℕ, 0 ≤ degenerateBellWeight lam (α i) θ k) (k : ℕ) :
    0 ≤ degenerateBellWeight lam (∑ i ∈ s, α i) θ k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    cases k <;> simp [degenerateBellWeight_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact degenerateBellWeight_add_nonneg (h a (Finset.mem_insert_self a s))
      (fun m ↦ ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) m) k

/-- Convolution identity for degenerate Bell probability measures on `ℕ`:
$DB_\lambda(\alpha_1, \theta) \mathbin{∗} DB_\lambda(\alpha_2, \theta) =
DB_\lambda(\alpha_1 + \alpha_2, \theta)$. -/
theorem degenerateBellMeasure_conv {lam α₁ α₂ θ : ℝ} (hθ : |lam * θ| < 1)
    (h₁ : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α₁ θ k)
    (h₂ : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α₂ θ k) :
    degenerateBellMeasure lam α₁ θ ∗ degenerateBellMeasure lam α₂ θ =
      degenerateBellMeasure lam (α₁ + α₂) θ := by
  have hP₁ : IsProbabilityMeasure (degenerateBellMeasure lam α₁ θ) :=
    isProbabilityMeasure_degenerateBellMeasure hθ h₁
  have hP₂ : IsProbabilityMeasure (degenerateBellMeasure lam α₂ θ) :=
    isProbabilityMeasure_degenerateBellMeasure hθ h₂
  have h₁₂ : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam (α₁ + α₂) θ k :=
    degenerateBellWeight_add_nonneg h₁ h₂
  have hP₁₂ : IsProbabilityMeasure (degenerateBellMeasure lam (α₁ + α₂) θ) :=
    isProbabilityMeasure_degenerateBellMeasure hθ h₁₂
  apply measure_eq_of_pgf_eqOn
  intro t ht
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hθt : |lam * (θ * t)| < 1 := by
    calc
      |lam * (θ * t)| = |lam * θ| * |t| := by rw [← mul_assoc, abs_mul]
      _ ≤ |lam * θ| * 1 := mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
      _ = |lam * θ| := mul_one _
      _ < 1 := hθ
  rw [Measure.pgf_conv_of_abs_le_one _ _ ht_abs, pgf_degenerateBellMeasure h₁ hθt,
    pgf_degenerateBellMeasure h₂ hθt, pgf_degenerateBellMeasure h₁₂ hθt, ← Real.exp_add]
  congr 1
  ring

/-- Binary case of Theorem 2 (`main.tex:253-261`): if $X_1 \sim DB_\lambda(\alpha_1, \theta)$ and
$X_2 \sim DB_\lambda(\alpha_2, \theta)$ are independent, then
$X_1 + X_2 \sim DB_\lambda(\alpha_1 + \alpha_2, \theta)$. -/
theorem HasDegenerateBellLaw.add {Ω : Type*} [MeasurableSpace Ω]
    {lam α₁ α₂ θ : ℝ} {X₁ X₂ : Ω → ℕ} {P : Measure Ω}
    (hIndep : IndepFun X₁ X₂ P)
    (hX₁ : HasDegenerateBellLaw lam α₁ θ X₁ P)
    (hX₂ : HasDegenerateBellLaw lam α₂ θ X₂ P) :
    HasDegenerateBellLaw lam (α₁ + α₂) θ (X₁ + X₂) P := by
  have hP₁ : IsProbabilityMeasure (degenerateBellMeasure lam α₁ θ) := hX₁.isProbabilityMeasure_law
  have hP₂ : IsProbabilityMeasure (degenerateBellMeasure lam α₂ θ) := hX₂.isProbabilityMeasure_law
  refine ⟨hX₁.isProbabilityMeasure, ?_, hX₁.abs_mul_lt_one,
    degenerateBellWeight_add_nonneg hX₁.weight_nonneg hX₂.weight_nonneg⟩
  rw [← degenerateBellMeasure_conv hX₁.abs_mul_lt_one hX₁.weight_nonneg hX₂.weight_nonneg]
  exact hIndep.hasLaw_add hX₁.hasLaw hX₂.hasLaw

/-- Pointwise form of `HasDegenerateBellLaw.add`: if $X_1 \sim DB_\lambda(\alpha_1, \theta)$ and
$X_2 \sim DB_\lambda(\alpha_2, \theta)$ are independent, then
$(\omega \mapsto X_1(\omega) + X_2(\omega)) \sim DB_\lambda(\alpha_1 + \alpha_2, \theta)$. -/
theorem HasDegenerateBellLaw.fun_add {Ω : Type*} [MeasurableSpace Ω]
    {lam α₁ α₂ θ : ℝ} {X₁ X₂ : Ω → ℕ} {P : Measure Ω}
    (hIndep : IndepFun X₁ X₂ P)
    (hX₁ : HasDegenerateBellLaw lam α₁ θ X₁ P)
    (hX₂ : HasDegenerateBellLaw lam α₂ θ X₂ P) :
    HasDegenerateBellLaw lam (α₁ + α₂) θ (fun ω ↦ X₁ ω + X₂ ω) P :=
  hX₁.add hIndep hX₂

/-- Equation (15) (`eq14`, `main.tex:243-249`): for a finite family of independent random variables
$X_i \sim DB_\lambda(\alpha_i, \theta)$ ($i \in s$) and $Y = \sum_{i \in s} X_i$, the probability
generating function satisfies
$G_Y(t) = \prod_{i \in s} G_{X_i}(t) =
e^{\sum_{i \in s} \alpha_i (e_\lambda(\theta t) - e_\lambda(\theta))}$
whenever $|\lambda (\theta t)| < 1$. -/
theorem HasDegenerateBellLaw.pgf_sum_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {lam θ : ℝ} {α : ι → ℝ} {X : ι → Ω → ℕ} {P : Measure Ω} {s : Finset ι}
    (hIndep : iIndepFun X P)
    (hX : ∀ i ∈ s, HasDegenerateBellLaw lam (α i) θ (X i) P)
    {t : ℝ} (ht : |lam * (θ * t)| < 1) :
    pgf (∑ i ∈ s, X i) P t =
      ∏ i ∈ s, pgf (X i) P t ∧
      ∏ i ∈ s, pgf (X i) P t =
        Real.exp ((∑ i ∈ s, α i) * (degenerateExpOne lam (θ * t) - degenerateExpOne lam θ)) := by
  refine ⟨iIndepFun.pgf_sum hIndep s t fun i hi ↦ (hX i hi).integrable_pow ht, ?_⟩
  have hprod : ∏ i ∈ s, pgf (X i) P t =
      ∏ i ∈ s, Real.exp (α i * (degenerateExpOne lam (θ * t) - degenerateExpOne lam θ)) :=
    Finset.prod_congr rfl fun i hi ↦ (hX i hi).pgf_eq ht
  rw [hprod, ← Real.exp_sum, ← Finset.sum_mul]

/-- Theorem 2 (`main.tex:253-261`) for any finite index set $s$: if $\{X_i\}_{i \in s}$ are
independent random variables with $X_i \sim DB_\lambda(\alpha_i, \theta)$, then
$\sum_{i \in s} X_i \sim DB_\lambda(\sum_{i \in s} \alpha_i, \theta)$. -/
theorem HasDegenerateBellLaw.sum {Ω ι : Type*} [MeasurableSpace Ω]
    {lam θ : ℝ} {α : ι → ℝ} {X : ι → Ω → ℕ} {P : Measure Ω}
    [hP : IsProbabilityMeasure P] (hθ : |lam * θ| < 1) (s : Finset ι)
    (hIndep : iIndepFun X P)
    (hX : ∀ i ∈ s, HasDegenerateBellLaw lam (α i) θ (X i) P) :
    HasDegenerateBellLaw lam (∑ i ∈ s, α i) θ (∑ i ∈ s, X i) P := by
  have hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam (∑ i ∈ s, α i) θ k :=
    degenerateBellWeight_sum_nonneg s (fun i hi ↦ (hX i hi).weight_nonneg)
  have hPlaw : IsProbabilityMeasure (degenerateBellMeasure lam (∑ i ∈ s, α i) θ) :=
    isProbabilityMeasure_degenerateBellMeasure hθ hnonneg
  have hmeas_sum : AEMeasurable (∑ i ∈ s, X i) P :=
    s.aemeasurable_sum fun i hi ↦ (hX i hi).hasLaw.aemeasurable
  have hident : IdentDistrib (∑ i ∈ s, X i) id P
      (degenerateBellMeasure lam (∑ i ∈ s, α i) θ) := by
    apply identDistrib_of_pgf_eqOn hmeas_sum aemeasurable_id
    intro t ht
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hθt : |lam * (θ * t)| < 1 := by
      calc
        |lam * (θ * t)| = |lam * θ| * |t| := by rw [← mul_assoc, abs_mul]
        _ ≤ |lam * θ| * 1 := mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
        _ = |lam * θ| := mul_one _
        _ < 1 := hθ
    obtain ⟨h1, h2⟩ := HasDegenerateBellLaw.pgf_sum_eq hIndep hX hθt
    rw [h1, h2, pgf_degenerateBellMeasure hnonneg hθt]
  exact ⟨hP, ⟨hmeas_sum, hident.map_eq.trans Measure.map_id⟩, hθ, hnonneg⟩

/-! ### Equation (16) (`eq15`) and Theorem 3: Moment generating function -/

/-- Equation (16) (`eq15`, `main.tex:282-288`): convergent moment-generating series
$\sum_{n=0}^\infty e^{nt} P\{X = n\} = e^{\alpha(e_\lambda(e^t \theta) - e_\lambda(\theta))}$
whenever $|\lambda (e^t \theta)| < 1$. -/
theorem hasSum_exp_mul_degenerateBellWeight {lam : ℝ} (α θ : ℝ) {t : ℝ}
    (ht : |lam * (Real.exp t * θ)| < 1) :
    HasSum (fun n : ℕ ↦ Real.exp ((n : ℝ) * t) * degenerateBellWeight lam α θ n)
      (Real.exp (α * (degenerateExpOne lam (Real.exp t * θ) - degenerateExpOne lam θ))) := by
  have ht' : |lam * (θ * Real.exp t)| < 1 := by
    simpa only [mul_comm θ (Real.exp t)] using ht
  have h := hasSum_degenerateBellWeight_mul_pow α θ ht'
  rw [mul_comm θ (Real.exp t)] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Real.exp_nat_mul, mul_comm]

/-- `tsum` form of Equation (16) (`eq15`, `main.tex:282-288`):
$\sum_{n=0}^\infty e^{nt} P\{X = n\} = e^{\alpha(e_\lambda(e^t \theta) - e_\lambda(\theta))}$
whenever $|\lambda (e^t \theta)| < 1$. -/
theorem tsum_exp_mul_degenerateBellWeight {lam : ℝ} (α θ : ℝ) {t : ℝ}
    (ht : |lam * (Real.exp t * θ)| < 1) :
    ∑' n : ℕ, Real.exp ((n : ℝ) * t) * degenerateBellWeight lam α θ n =
      Real.exp (α * (degenerateExpOne lam (Real.exp t * θ) - degenerateExpOne lam θ)) :=
  (hasSum_exp_mul_degenerateBellWeight α θ ht).tsum_eq

/-- Moment generating function of the real cast of `degenerateBellMeasure lam α θ`
(Theorem 3, `main.tex:292-299`):
$F(t) = e^{\alpha(e_\lambda(e^t \theta) - e_\lambda(\theta))}$ whenever
$|\lambda (e^t \theta)| < 1$. -/
theorem mgf_degenerateBellMeasure {lam α θ : ℝ}
    (hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k) {t : ℝ}
    (ht : |lam * (Real.exp t * θ)| < 1) :
    mgf (fun k : ℕ ↦ (k : ℝ)) (degenerateBellMeasure lam α θ) t =
      Real.exp (α * (degenerateExpOne lam (Real.exp t * θ) - degenerateExpOne lam θ)) := by
  have ht' : |lam * (θ * Real.exp t)| < 1 := by
    simpa only [mul_comm θ (Real.exp t)] using ht
  rw [← pgf_exp]
  change pgf id (degenerateBellMeasure lam α θ) (Real.exp t) = _
  rw [pgf_degenerateBellMeasure hnonneg ht', mul_comm θ (Real.exp t)]

/-- Theorem 3 (`main.tex:292-299`): for $X \sim DB_\lambda(\alpha, \theta)$, the moment generating
function $F_X(t) = E[e^{t X}]$ is given by
$F_X(t) = e^{\alpha(e_\lambda(e^t \theta) - e_\lambda(\theta))}$ whenever
$|\lambda (e^t \theta)| < 1$. -/
theorem HasDegenerateBellLaw.mgf_eq {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P)
    {t : ℝ} (ht : |lam * (Real.exp t * θ)| < 1) :
    mgf (fun ω ↦ (X ω : ℝ)) P t =
      Real.exp (α * (degenerateExpOne lam (Real.exp t * θ) - degenerateExpOne lam θ)) := by
  have ht' : |lam * (θ * Real.exp t)| < 1 := by
    simpa only [mul_comm θ (Real.exp t)] using ht
  rw [← pgf_exp, hX.pgf_eq ht', mul_comm θ (Real.exp t)]

/-- Every $t \in \mathbb{R}$ satisfying $|\lambda (e^t \theta)| < 1$ lies in the interior of the
exponential-integrability domain `integrableExpSet (fun ω ↦ (X ω : ℝ)) P` of
$X \sim DB_\lambda(\alpha, \theta)$. -/
theorem HasDegenerateBellLaw.mem_interior_integrableExpSet {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P)
    {t : ℝ} (ht : |lam * (Real.exp t * θ)| < 1) :
    t ∈ interior (integrableExpSet (fun ω ↦ (X ω : ℝ)) P) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let U : Set ℝ := {u : ℝ | |lam * (Real.exp u * θ)| < 1}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have hU_sub : U ⊆ integrableExpSet (fun ω ↦ (X ω : ℝ)) P := by
    intro u hu
    rw [integrableExpSet, Set.mem_ofPred_eq, ← mgf_pos_iff, hX.mgf_eq hu]
    exact Real.exp_pos _
  exact interior_maximal hU_sub hU_open ht

/-- For $X \sim DB_\lambda(\alpha, \theta)$, $0$ lies in the interior of
`integrableExpSet (fun ω ↦ (X ω : ℝ)) P`. -/
theorem HasDegenerateBellLaw.zero_mem_interior_integrableExpSet {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ (X ω : ℝ)) P) := by
  apply hX.mem_interior_integrableExpSet
  simpa using hX.abs_mul_lt_one

/-- Power-series expansion of the moment generating function
$F_X(t) = \sum_{n=0}^\infty E[X^n] \frac{t^n}{n!}$ near $t = 0$
(`main.tex:276, 293`) for $X \sim DB_\lambda(\alpha, \theta)$. -/
theorem HasDegenerateBellLaw.hasFPowerSeriesAt_mgf_zero {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    HasFPowerSeriesAt (mgf (fun ω ↦ (X ω : ℝ)) P)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n : ℕ ↦ (∫ ω, (X ω : ℝ) ^ n ∂P) / (n.factorial : ℝ))) 0 := by
  simpa using hasFPowerSeriesAt_mgf hX.zero_mem_interior_integrableExpSet

/-- On a neighborhood of $t = 0$, the moment series $\sum_{n=0}^\infty E[X^n] \frac{t^n}{n!}$
converges to $F_X(t) = e^{\alpha(e_\lambda(e^t \theta) - e_\lambda(\theta))}$
(Theorem 3, `main.tex:292-299`). -/
theorem HasDegenerateBellLaw.eventually_hasSum_moment_div_factorial
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasSum (fun n : ℕ ↦ (∫ ω, (X ω : ℝ) ^ n ∂P) * (t ^ n / (n.factorial : ℝ)))
        (Real.exp (α * (degenerateExpOne lam (Real.exp t * θ) - degenerateExpOne lam θ))) := by
  let U : Set ℝ := {u : ℝ | |lam * (Real.exp u * θ)| < 1}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have h0U : (0 : ℝ) ∈ U := by simpa [U] using hX.abs_mul_lt_one
  filter_upwards [hX.hasFPowerSeriesAt_mgf_zero.eventually_hasSum,
    hU_open.mem_nhds h0U] with t hsum ht
  rw [zero_add, hX.mgf_eq ht] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  ring

/-- A random variable $X \sim DB_\lambda(\alpha, \theta)$ belongs to $L^p(P)$ for every
$p \in \mathbb{R}_{\ge 0}$. -/
theorem HasDegenerateBellLaw.memLp {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P)
    (p : ℝ≥0) :
    MemLp (fun ω ↦ (X ω : ℝ)) p P :=
  memLp_of_mem_interior_integrableExpSet hX.zero_mem_interior_integrableExpSet p

/-- Moment series formula (`main.tex:268-270`): for $X \sim DB_\lambda(\alpha, \theta)$ and every
$n \in \mathbb{N}$, $E[X^n] = \sum_{k=0}^\infty k^n P\{X = k\}$. -/
theorem HasDegenerateBellLaw.hasSum_moment {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P)
    (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ n * P.real {ω | X ω = k})
      (∫ ω, (X ω : ℝ) ^ n ∂P) := by
  have hint_P : Integrable (fun ω ↦ (X ω : ℝ) ^ n) P :=
    integrable_pow_of_mem_interior_integrableExpSet hX.zero_mem_interior_integrableExpSet n
  have hint_law : Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) (degenerateBellMeasure lam α θ) := by
    rw [← hX.hasLaw.map_eq, integrable_map_measure (by fun_prop) hX.hasLaw.aemeasurable]
    exact hint_P
  have hsum := hasSum_integral_degenerateBellMeasure hX.weight_nonneg hint_law
  have hint_eq : ∫ k : ℕ, (k : ℝ) ^ n ∂degenerateBellMeasure lam α θ =
      ∫ ω, (X ω : ℝ) ^ n ∂P := by
    rw [← hX.hasLaw.map_eq, integral_map hX.hasLaw.aemeasurable (by fun_prop)]
  rw [hint_eq] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [hX.measureReal_eq k, mul_comm]

/-! ### Equations (17)–(19) (`eq26`–`eq28`) and Theorem 4: Expectation and Variance -/

/-- Derivative of the real degenerate exponential $e_\lambda^x(\theta)$ with respect to $\theta$
for $1 + \lambda \theta > 0$:
$\frac{d}{d\theta} e_\lambda^x(\theta) = x e_\lambda^{x - \lambda}(\theta)$. -/
theorem hasDerivAt_degenerateExp (lam x : ℝ) {θ : ℝ} (hθ : 0 < 1 + lam * θ) :
    HasDerivAt (fun u : ℝ ↦ Real.degenerateExp lam x u)
      (x * Real.degenerateExp lam (x - lam) θ) θ := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [Real.degenerateExp_zero_left, sub_zero]
    have h1 : HasDerivAt (fun u : ℝ ↦ x * u) x θ := by
      simpa using (hasDerivAt_id θ).const_mul x
    simpa [mul_comm] using h1.exp
  · simp_rw [Real.degenerateExp_of_ne_zero hlam]
    have hinner : HasDerivAt (fun u : ℝ ↦ 1 + lam * u) lam θ := by
      simpa using ((hasDerivAt_id θ).const_mul lam).const_add 1
    have hrpow := hinner.rpow_const (p := x / lam) (Or.inl hθ.ne')
    convert hrpow using 1
    have hsub : x / lam - 1 = (x - lam) / lam := by
      rw [sub_div, div_self hlam]
    rw [hsub]
    field_simp [hlam]

/-- Derivative of the unit-exponent degenerate exponential $e_\lambda(\theta)$ for
$1 + \lambda \theta > 0$:
$\frac{d}{d\theta} e_\lambda(\theta) = e_\lambda^{1 - \lambda}(\theta)$. -/
theorem hasDerivAt_degenerateExpOne (lam : ℝ) {θ : ℝ} (hθ : 0 < 1 + lam * θ) :
    HasDerivAt (degenerateExpOne lam) (Real.degenerateExp lam (1 - lam) θ) θ := by
  have hfn : degenerateExpOne lam = fun u : ℝ ↦ Real.degenerateExp lam 1 u := by
    funext u
    exact degenerateExpOne_def lam u
  rw [hfn]
  simpa using hasDerivAt_degenerateExp lam 1 hθ

/-- Equation (17) differential step (`eq26`, `main.tex:308-309`): for $1 + \lambda \theta > 0$,
$\frac{d}{d\theta} \bigl(e^{\alpha(e_\lambda(\theta) - 1)}\bigr) =
\alpha e_\lambda^{1-\lambda}(\theta) e^{\alpha(e_\lambda(\theta) - 1)}$. -/
theorem hasDerivAt_exp_degenerateExpOne (lam α : ℝ) {θ : ℝ} (hθ : 0 < 1 + lam * θ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (α * (degenerateExpOne lam u - 1)))
      (α * Real.degenerateExp lam (1 - lam) θ *
        Real.exp (α * (degenerateExpOne lam θ - 1))) θ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ α * (degenerateExpOne lam u - 1))
      (α * Real.degenerateExp lam (1 - lam) θ) θ :=
    ((hasDerivAt_degenerateExpOne lam hθ).sub_const 1).const_mul α
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.exp

/-- Equation (17) Euler-operator identity (`eq26`, `main.tex:308-310`):
for $1 + \lambda \theta > 0$,
$\theta \frac{\partial}{\partial \theta} \bigl(e^{\alpha(e_\lambda(\theta) - 1)}\bigr) =
\theta \alpha e_\lambda^{1-\lambda}(\theta) e^{\alpha(e_\lambda(\theta) - 1)}$. -/
theorem theta_mul_deriv_exp_degenerateExpOne (lam α : ℝ) {θ : ℝ} (hθ : 0 < 1 + lam * θ) :
    θ * deriv (fun u : ℝ ↦ Real.exp (α * (degenerateExpOne lam u - 1))) θ =
      θ * α * Real.degenerateExp lam (1 - lam) θ *
        Real.exp (α * (degenerateExpOne lam θ - 1)) := by
  rw [(hasDerivAt_exp_degenerateExpOne lam α hθ).deriv]
  ring

/-- Equation (18) second-derivative step (`eq27`, `main.tex:319-322`): for $1 + \lambda \theta > 0$,
the derivative of $u \mapsto u \alpha e_\lambda^{1-\lambda}(u) e^{\alpha(e_\lambda(u) - 1)}$ at
$\theta$ equals
$\alpha \bigl((e_\lambda^{1-\lambda}(\theta) + \theta(1-\lambda)e_\lambda^{1-2\lambda}(\theta))
e^{\alpha(e_\lambda(\theta)-1)} + \theta e_\lambda^{1-\lambda}(\theta) \alpha
e_\lambda^{1-\lambda}(\theta) e^{\alpha(e_\lambda(\theta)-1)}\bigr)$. -/
theorem hasDerivAt_theta_mul_deriv_exp_degenerateExpOne (lam α : ℝ) {θ : ℝ}
    (hθ : 0 < 1 + lam * θ) :
    HasDerivAt
      (fun u : ℝ ↦ u * α * Real.degenerateExp lam (1 - lam) u *
        Real.exp (α * (degenerateExpOne lam u - 1)))
      (α * ((Real.degenerateExp lam (1 - lam) θ +
          θ * (1 - lam) * Real.degenerateExp lam (1 - 2 * lam) θ) *
            Real.exp (α * (degenerateExpOne lam θ - 1)) +
        θ * Real.degenerateExp lam (1 - lam) θ * α *
          Real.degenerateExp lam (1 - lam) θ *
            Real.exp (α * (degenerateExpOne lam θ - 1)))) θ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.degenerateExp lam (1 - lam) u)
      (1 * Real.degenerateExp lam (1 - lam) θ +
        θ * ((1 - lam) * Real.degenerateExp lam (1 - lam - lam) θ)) θ :=
    (hasDerivAt_id θ).mul (hasDerivAt_degenerateExp lam (1 - lam) hθ)
  have h2 := (h1.const_mul α).mul (hasDerivAt_exp_degenerateExpOne lam α hθ)
  convert h2 using 1
  · funext u
    dsimp only [Pi.mul_apply]
    ring
  · rw [show 1 - lam - lam = 1 - 2 * lam by ring]
    ring

/-- Exponent factorization $e_\lambda^{1-2\lambda}(\theta) =
e_\lambda^{-\lambda}(\theta) e_\lambda^{1-\lambda}(\theta)$ and
$(e_\lambda^{1-\lambda}(\theta))^2 = e_\lambda^{2(1-\lambda)}(\theta)$ for
$1 + \lambda \theta > 0$. -/
theorem degenerateExp_one_sub_two_lam_and_sq (lam : ℝ) {θ : ℝ} (hθ : 0 < 1 + lam * θ) :
    Real.degenerateExp lam (1 - 2 * lam) θ =
      Real.degenerateExp lam (-lam) θ * Real.degenerateExp lam (1 - lam) θ ∧
    Real.degenerateExp lam (1 - lam) θ * Real.degenerateExp lam (1 - lam) θ =
      Real.degenerateExp lam (2 * (1 - lam)) θ := by
  constructor
  · rw [← Real.degenerateExp_add (-lam) (1 - lam) θ hθ]
    congr 1
    ring
  · rw [← Real.degenerateExp_add (1 - lam) (1 - lam) θ hθ]
    congr 1
    ring

/-- Equation (18) iterated Euler-operator identity (`eq27`, `main.tex:317-323`): for
$1 + \lambda \theta > 0$,
$e^{-\alpha(e_\lambda(\theta)-1)} \theta \frac{\partial}{\partial \theta}
\bigl(\theta \alpha e_\lambda^{1-\lambda}(\theta) e^{\alpha(e_\lambda(\theta)-1)}\bigr) =
\theta \alpha (1 + \theta(1-\lambda)e_\lambda^{-\lambda}(\theta)) e_\lambda^{1-\lambda}(\theta) +
\theta^2 \alpha^2 e_\lambda^{2(1-\lambda)}(\theta)$. -/
theorem theta_mul_deriv_sq_exp_degenerateExpOne (lam α : ℝ) {θ : ℝ} (hθ : 0 < 1 + lam * θ) :
    Real.exp (-α * (degenerateExpOne lam θ - 1)) *
      (θ * deriv (fun u : ℝ ↦ u * α * Real.degenerateExp lam (1 - lam) u *
        Real.exp (α * (degenerateExpOne lam u - 1))) θ) =
      θ * α * (1 + θ * (1 - lam) * Real.degenerateExp lam (-lam) θ) *
        Real.degenerateExp lam (1 - lam) θ +
      θ ^ 2 * α ^ 2 * Real.degenerateExp lam (2 * (1 - lam)) θ := by
  rw [(hasDerivAt_theta_mul_deriv_exp_degenerateExpOne lam α hθ).deriv]
  obtain ⟨h12, hsq⟩ := degenerateExp_one_sub_two_lam_and_sq lam hθ
  have hcancel :
      Real.exp (-α * (degenerateExpOne lam θ - 1)) *
        Real.exp (α * (degenerateExpOne lam θ - 1)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    Real.exp (-α * (degenerateExpOne lam θ - 1)) *
        (θ * (α * ((Real.degenerateExp lam (1 - lam) θ +
            θ * (1 - lam) * Real.degenerateExp lam (1 - 2 * lam) θ) *
              Real.exp (α * (degenerateExpOne lam θ - 1)) +
          θ * Real.degenerateExp lam (1 - lam) θ * α *
            Real.degenerateExp lam (1 - lam) θ *
              Real.exp (α * (degenerateExpOne lam θ - 1)))))
      = (Real.exp (-α * (degenerateExpOne lam θ - 1)) *
          Real.exp (α * (degenerateExpOne lam θ - 1))) *
        (θ * α * (Real.degenerateExp lam (1 - lam) θ +
            θ * (1 - lam) * Real.degenerateExp lam (1 - 2 * lam) θ) +
          θ ^ 2 * α ^ 2 *
            (Real.degenerateExp lam (1 - lam) θ * Real.degenerateExp lam (1 - lam) θ)) := by ring
    _ = θ * α * (1 + θ * (1 - lam) * Real.degenerateExp lam (-lam) θ) *
          Real.degenerateExp lam (1 - lam) θ +
        θ ^ 2 * α ^ 2 * Real.degenerateExp lam (2 * (1 - lam)) θ := by
      rw [hcancel, one_mul, h12, hsq]
      ring

private lemma hasDerivAt_mgf_formula (lam α θ : ℝ) {t : ℝ}
    (ht : |lam * (Real.exp t * θ)| < 1) :
    HasDerivAt
      (fun u : ℝ ↦ Real.exp (α * (degenerateExpOne lam (Real.exp u * θ) - degenerateExpOne lam θ)))
      ((Real.exp t * θ) * α * Real.degenerateExp lam (1 - lam) (Real.exp t * θ) *
        Real.exp (α * (degenerateExpOne lam (Real.exp t * θ) - degenerateExpOne lam θ))) t := by
  have hpos : 0 < 1 + lam * (Real.exp t * θ) := by linarith [(abs_lt.mp ht).1]
  have hmul : HasDerivAt (fun u : ℝ ↦ Real.exp u * θ) (Real.exp t * θ) t :=
    (Real.hasDerivAt_exp t).mul_const θ
  have hdeg : HasDerivAt (fun u : ℝ ↦ degenerateExpOne lam (Real.exp u * θ))
      (Real.degenerateExp lam (1 - lam) (Real.exp t * θ) * (Real.exp t * θ)) t :=
    (hasDerivAt_degenerateExpOne lam hpos).comp t hmul
  have hlin : HasDerivAt
      (fun u : ℝ ↦ α * (degenerateExpOne lam (Real.exp u * θ) - degenerateExpOne lam θ))
      (α * (Real.degenerateExp lam (1 - lam) (Real.exp t * θ) * (Real.exp t * θ))) t :=
    (hdeg.sub_const (degenerateExpOne lam θ)).const_mul α
  convert hlin.exp using 1
  ring

/-- Equation (17) and first part of Theorem 4 (`eq26`, `main.tex:304-311, 336-344`):
for $X \sim DB_\lambda(\alpha, \theta)$,
$E[X] = \theta \alpha e_\lambda^{1-\lambda}(\theta)$. -/
theorem HasDegenerateBellLaw.expectation_eq {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    ∫ ω, (X ω : ℝ) ∂P = θ * α * Real.degenerateExp lam (1 - lam) θ := by
  rw [← deriv_mgf_zero hX.zero_mem_interior_integrableExpSet]
  let U : Set ℝ := {u : ℝ | |lam * (Real.exp u * θ)| < 1}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have h0U : (0 : ℝ) ∈ U := by simpa [U] using hX.abs_mul_lt_one
  have hev : mgf (fun ω ↦ (X ω : ℝ)) P =ᶠ[𝓝 0]
      fun u : ℝ ↦ Real.exp (α * (degenerateExpOne lam (Real.exp u * θ) - degenerateExpOne lam θ)) :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds h0U) fun u hu ↦ hX.mgf_eq hu
  rw [hev.deriv_eq, (hasDerivAt_mgf_formula lam α θ h0U).deriv]
  simp

/-- Equation (17) (`eq26`, `main.tex:304-311`) in series form:
for $X \sim DB_\lambda(\alpha, \theta)$,
$\sum_{k=0}^\infty k P\{X = k\} = \theta \alpha e_\lambda^{1-\lambda}(\theta)$. -/
theorem HasDegenerateBellLaw.hasSum_expectation {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * P.real {ω | X ω = k})
      (θ * α * Real.degenerateExp lam (1 - lam) θ) := by
  simpa [hX.expectation_eq] using hX.hasSum_moment 1

/-- Equation (18) (`eq27`, `main.tex:314-324`): for $X \sim DB_\lambda(\alpha, \theta)$, the second
raw moment is given by
$E[X^2] = \theta \alpha (1 + \theta(1-\lambda)e_\lambda^{-\lambda}(\theta))
e_\lambda^{1-\lambda}(\theta) + \theta^2 \alpha^2 e_\lambda^{2(1-\lambda)}(\theta)$. -/
theorem HasDegenerateBellLaw.second_moment_eq {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    ∫ ω, (X ω : ℝ) ^ 2 ∂P =
      θ * α * (1 + θ * (1 - lam) * Real.degenerateExp lam (-lam) θ) *
        Real.degenerateExp lam (1 - lam) θ +
      θ ^ 2 * α ^ 2 * Real.degenerateExp lam (2 * (1 - lam)) θ := by
  have h2 := iteratedDeriv_mgf_zero hX.zero_mem_interior_integrableExpSet 2
  simp only [Pi.pow_apply] at h2
  rw [← h2]
  let U : Set ℝ := {u : ℝ | |lam * (Real.exp u * θ)| < 1}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have h0U : (0 : ℝ) ∈ U := by simpa [U] using hX.abs_mul_lt_one
  let M : ℝ → ℝ := fun u ↦
    Real.exp (α * (degenerateExpOne lam (Real.exp u * θ) - degenerateExpOne lam θ))
  let D : ℝ → ℝ := fun v ↦
    v * α * Real.degenerateExp lam (1 - lam) v *
      Real.exp (α * (degenerateExpOne lam v - 1))
  have hev : mgf (fun ω ↦ (X ω : ℝ)) P =ᶠ[𝓝 0] M :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds h0U) fun u hu ↦ hX.mgf_eq hu
  rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv_ev : deriv M =ᶠ[𝓝 0]
      fun u : ℝ ↦ Real.exp (-α * (degenerateExpOne lam θ - 1)) * D (Real.exp u * θ) := by
    filter_upwards [hU_open.mem_nhds h0U] with u hu
    rw [(hasDerivAt_mgf_formula lam α θ hu).deriv]
    dsimp only [D]
    have hexp :
        Real.exp (α * (degenerateExpOne lam (Real.exp u * θ) - degenerateExpOne lam θ)) =
          Real.exp (-α * (degenerateExpOne lam θ - 1)) *
            Real.exp (α * (degenerateExpOne lam (Real.exp u * θ) - 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hderiv_ev.deriv_eq]
  have hpos : 0 < 1 + lam * θ := by linarith [(abs_lt.mp hX.abs_mul_lt_one).1]
  have hD : HasDerivAt D (deriv D θ) θ :=
    (hasDerivAt_theta_mul_deriv_exp_degenerateExpOne lam α hpos).differentiableAt.hasDerivAt
  have hmul0 : HasDerivAt (fun u : ℝ ↦ Real.exp u * θ) θ 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const θ
  have hcomp : HasDerivAt (fun u : ℝ ↦ D (Real.exp u * θ)) (deriv D θ * θ) 0 := by
    have hD' : HasDerivAt D (deriv D θ) (Real.exp 0 * θ) := by simpa using hD
    exact hD'.comp 0 hmul0
  have hconst := hcomp.const_mul (Real.exp (-α * (degenerateExpOne lam θ - 1)))
  rw [hconst.deriv, mul_comm (deriv D θ) θ, ← theta_mul_deriv_sq_exp_degenerateExpOne lam α hpos]

/-- Equation (18) (`eq27`, `main.tex:314-324`) in series form:
for $X \sim DB_\lambda(\alpha, \theta)$,
$\sum_{k=0}^\infty k^2 P\{X = k\} =
\theta \alpha (1 + \theta(1-\lambda)e_\lambda^{-\lambda}(\theta)) e_\lambda^{1-\lambda}(\theta) +
\theta^2 \alpha^2 e_\lambda^{2(1-\lambda)}(\theta)$. -/
theorem HasDegenerateBellLaw.hasSum_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * P.real {ω | X ω = k})
      (θ * α * (1 + θ * (1 - lam) * Real.degenerateExp lam (-lam) θ) *
          Real.degenerateExp lam (1 - lam) θ +
        θ ^ 2 * α ^ 2 * Real.degenerateExp lam (2 * (1 - lam)) θ) := by
  simpa [hX.second_moment_eq] using hX.hasSum_moment 2

/-- Equation (19) and second part of Theorem 4 (`eq28`, `main.tex:327-344`):
for $X \sim DB_\lambda(\alpha, \theta)$,
$\mathrm{Var}(X) = E[X^2] - (E[X])^2 =
\theta \alpha (1 + \theta(1-\lambda)e_\lambda^{-\lambda}(\theta)) e_\lambda^{1-\lambda}(\theta)$. -/
theorem HasDegenerateBellLaw.variance_eq {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    variance (fun ω ↦ (X ω : ℝ)) P =
      θ * α * (1 + θ * (1 - lam) * Real.degenerateExp lam (-lam) θ) *
        Real.degenerateExp lam (1 - lam) θ := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hpos : 0 < 1 + lam * θ := by linarith [(abs_lt.mp hX.abs_mul_lt_one).1]
  have hsq := (degenerateExp_one_sub_two_lam_and_sq lam hpos).2
  rw [variance_eq_sub (hX.memLp 2)]
  simp only [Pi.pow_apply]
  rw [hX.second_moment_eq, hX.expectation_eq]
  have hpow : (θ * α * Real.degenerateExp lam (1 - lam) θ) ^ 2 =
      θ ^ 2 * α ^ 2 * Real.degenerateExp lam (2 * (1 - lam)) θ := by
    calc
      (θ * α * Real.degenerateExp lam (1 - lam) θ) ^ 2
        = θ ^ 2 * α ^ 2 *
            (Real.degenerateExp lam (1 - lam) θ * Real.degenerateExp lam (1 - lam) θ) := by ring
      _ = θ ^ 2 * α ^ 2 * Real.degenerateExp lam (2 * (1 - lam)) θ := by rw [hsq]
  rw [hpow, add_sub_cancel_right]

/-- Theorem 4 (`main.tex:336-344`): joint statement of expectation and variance for
$X \sim DB_\lambda(\alpha, \theta)$,
$E[X] = \theta \alpha e_\lambda^{1-\lambda}(\theta)$ and
$\mathrm{Var}(X) = \theta \alpha (1 + \theta(1-\lambda)e_\lambda^{-\lambda}(\theta))
e_\lambda^{1-\lambda}(\theta)$. -/
theorem HasDegenerateBellLaw.expectation_and_variance_eq {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    ∫ ω, (X ω : ℝ) ∂P = θ * α * Real.degenerateExp lam (1 - lam) θ ∧
      variance (fun ω ↦ (X ω : ℝ)) P =
        θ * α * (1 + θ * (1 - lam) * Real.degenerateExp lam (-lam) θ) *
          Real.degenerateExp lam (1 - lam) θ :=
  ⟨hX.expectation_eq, hX.variance_eq⟩

end Papers.arxiv_2304_05651
