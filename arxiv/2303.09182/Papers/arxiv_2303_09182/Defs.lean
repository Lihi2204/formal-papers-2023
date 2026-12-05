module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Lazzaretti, Zeljko Kereta, Luca
   Calatroni, Claudio Estatico, "Stochastic gradient descent for linear inverse problems in
   variable exponent Lebesgue spaces", arXiv:2303.09182, https://arxiv.org/abs/2303.09182.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.GeneralizedProjection.DualityInverse
public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.Delta2
public import PaperLib.Analysis.NormedSpace.BregmanDistance
public import PaperLib.Analysis.NormedSpace.DualityMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Foundational Definitions: Inverse Problems and Variable Exponent Sequence Spaces

This module formalizes the foundational objects from Section 1 (`Introduction`), Section 2
(`Optimisation in Banach spaces`), and Subsection 2.1 (`Variable exponent Lebesgue spaces
\ell^{(p_n)}(\mathbb{R})`) of Lazzaretti, Kereta, Estatico, and Calatroni (`arXiv:2303.09182v1`):

* Linear inverse problems `y = A x + η` (`\label{eq:inv_prob}`), discrepancy minimization problems
  `\argmin_{x \in \mathcal{X}} \tilde{f}(A x - y)` (`\label{eq:min_prob_general}`), the Hilbert
  Landweber iteration (`\label{eq:landweber}`), the semi-Banach gradient step
  (`\label{eq:prob_banach}`), and the dual Landweber iteration in Banach spaces
  (`\label{eq:gd_banach}`).
* Conjugate exponents `p^* = p / (p - 1)` satisfying `1 / p + 1 / p^* = 1`, the real sign map
  `realSign`, and the signed power map `signedRpow r t = \mathrm{sign}(t) |t|^r`.
* The variable exponent sequence family
  `\mathcal{P} = \{ (p_n)_{n \in \mathbb{N}} \subset \mathbb{R} : 1 < p_- \le p_+ < +\infty \}`.
* **Definition 2.2 (`\label{def:modular}`, `\label{eq:modular_rho_bar}`)**: The modular functionals
  `\rho_{(p_n)}(x) = \sum_{n \in \mathbb{N}} |x_n|^{p_n}` and
  `\bar{\rho}_{(p_n)}(x) = \sum_{n \in \mathbb{N}} \frac{1}{p_n} |x_n|^{p_n}`.
* **Definition 2.3 (`\label{def:lux_norm_lp_discr}`, `\label{eq:lux_norm}`)**: The Banach space
  `\ell^{(p_n)}(\mathbb{R})` endowed with the Luxemburg norm
  `\|x\|_{\ell^{(p_n)}} = \inf \{ \lambda > 0 : \rho_{(p_n)}(x / \lambda) \le 1 \}`, realized on
  the canonical Musielak-Orlicz sequence carrier `MusielakOrliczSeq.LargeModularSeq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09182

open Set Filter Topology BigOperators PaperLib PaperLib.MusielakOrliczSeq
open PaperLib.NormedSpace NormedSpace

/-! ### Section 1: Linear Inverse Problems and Iterative Regularization Schemes -/

/-- The noisy linear inverse problem `y = A x + η` with `‖η‖ ≤ δ` and `δ > 0`
(Section 1, Equation (1), `\label{eq:inv_prob}`). -/
structure LinearInverseProblem (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The bounded linear forward operator `A ∈ ℒ(X; Y)`. -/
  forwardOp : X →L[ℝ] Y
  /-- The observed noisy data `y ∈ Y`. -/
  observation : Y
  /-- The additive noise perturbation `η ∈ Y`. -/
  noise : Y
  /-- The noise magnitude bound `δ > 0`. -/
  noiseLevel : ℝ
  /-- Strict positivity `δ > 0`. -/
  noiseLevel_pos : 0 < noiseLevel
  /-- Bounded noise perturbation `‖η‖_Y ≤ δ`. -/
  norm_noise_le : ‖noise‖ ≤ noiseLevel

/-- A vector `x ∈ X` is an exact reconstruction of `prob` if `y = A x + η`
(Section 1, Equation (1), `\label{eq:inv_prob}`). -/
def LinearInverseProblem.IsSolution {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (prob : LinearInverseProblem X Y) (x : X) :
    Prop :=
  prob.observation = prob.forwardOp x + prob.noise

theorem LinearInverseProblem.isSolution_def {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (prob : LinearInverseProblem X Y) (x : X) :
    prob.IsSolution x = (prob.observation = prob.forwardOp x + prob.noise) := by rfl

@[simp]
theorem LinearInverseProblem.isSolution_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (prob : LinearInverseProblem X Y) (x : X) :
    prob.IsSolution x ↔ prob.observation = prob.forwardOp x + prob.noise := by rfl

/-- Any solution `x` to the noisy inverse problem `y = A x + η` satisfies the discrepancy bound
`‖A x - y‖_Y ≤ δ` (Section 1, line 190). -/
theorem LinearInverseProblem.norm_sub_le_noiseLevel {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (prob : LinearInverseProblem X Y) {x : X} (hx : prob.IsSolution x) :
    ‖prob.forwardOp x - prob.observation‖ ≤ prob.noiseLevel := by
  have hsub : prob.forwardOp x - prob.observation = -prob.noise := by
    rw [(prob.isSolution_iff x).1 hx, sub_add_cancel_left]
  rw [hsub, norm_neg]
  exact prob.norm_noise_le

/-- The general discrepancy objective `f(x) = f̃(A x - y)` for problem (P)
(Section 1, Equation (P), `\label{eq:min_prob_general}`). -/
def discrepancyObjective {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace X] [TopologicalSpace Y]
    (A : X →L[ℝ] Y) (y : Y) (fTilde : Y → ℝ) (x : X) : ℝ :=
  fTilde (A x - y)

theorem discrepancyObjective_def {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace X] [TopologicalSpace Y]
    (A : X →L[ℝ] Y) (y : Y) (fTilde : Y → ℝ) (x : X) :
    discrepancyObjective A y fTilde x = fTilde (A x - y) := by rfl

@[simp]
theorem discrepancyObjective_apply {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace X] [TopologicalSpace Y]
    (A : X →L[ℝ] Y) (y : Y) (fTilde : Y → ℝ) (x : X) :
    discrepancyObjective A y fTilde x = fTilde (A x - y) := by rfl

/-- The `q`-power norm discrepancy objective `f(x) = \frac{1}{q} ‖A x - y‖_Y^q`
(Section 1, Equations (3)-(4), `\label{eq:prob_banach}`). -/
def powerDiscrepancyObjective {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y : Y) (q : ℝ) (x : X) : ℝ :=
  (1 / q) * ‖A x - y‖ ^ q

theorem powerDiscrepancyObjective_def {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y : Y) (q : ℝ) (x : X) :
    powerDiscrepancyObjective A y q x = (1 / q) * ‖A x - y‖ ^ q := by rfl

@[simp]
theorem powerDiscrepancyObjective_apply {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y : Y) (q : ℝ) (x : X) :
    powerDiscrepancyObjective A y q x = (1 / q) * ‖A x - y‖ ^ q := by rfl

/-- One step of the Hilbert-space Landweber scheme `x^{k+1} = x^k - μ_{k+1} A^*(A x^k - y)`
(Section 1, Equation (2), `\label{eq:landweber}`). -/
def landweberStep {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (y : H₂) (μ : ℝ) (x : H₁) : H₁ :=
  x - μ • A.adjoint (A x - y)

theorem landweberStep_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (y : H₂) (μ : ℝ) (x : H₁) :
    landweberStep A y μ x = x - μ • A.adjoint (A x - y) := by rfl

@[simp]
theorem landweberStep_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (y : H₂) (μ : ℝ) (x : H₁) :
    landweberStep A y μ x = x - μ • A.adjoint (A x - y) := by rfl

/-- The sequence of Hilbert-space Landweber iterates `x^{k+1} = x^k - μ_{k+1} A^*(A x^k - y)`
(Section 1, Equation (2), `\label{eq:landweber}`). -/
def landweberIter {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (y : H₂) (μ : ℕ → ℝ) (x₀ : H₁) : ℕ → H₁
  | 0 => x₀
  | k + 1 => landweberStep A y (μ (k + 1)) (landweberIter A y μ x₀ k)

@[simp]
theorem landweberIter_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (y : H₂) (μ : ℕ → ℝ) (x₀ : H₁) :
    landweberIter A y μ x₀ 0 = x₀ := by rfl

@[simp]
theorem landweberIter_succ {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (y : H₂) (μ : ℕ → ℝ) (x₀ : H₁) (k : ℕ) :
    landweberIter A y μ x₀ (k + 1) =
      landweberStep A y (μ (k + 1)) (landweberIter A y μ x₀ k) := by rfl

/-- One step of the dual Landweber method in Banach spaces:
`x^{k+1} = J_{X^*}^{p^*}(J_X^p(x^k) - μ_{k+1} A^* J_Y^q(A x^k - y))`
(Section 1, Equation (4), `\label{eq:gd_banach}`). -/
def dualLandweberStep {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (JpX : X → StrongDual ℝ X) (JpXstar : StrongDual ℝ X → X)
    (JqY : Y → StrongDual ℝ Y) (A : X →L[ℝ] Y) (y : Y) (μ : ℝ) (x : X) : X :=
  JpXstar (JpX x - μ • (JqY (A x - y)).comp A)

theorem dualLandweberStep_def {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (JpX : X → StrongDual ℝ X) (JpXstar : StrongDual ℝ X → X)
    (JqY : Y → StrongDual ℝ Y) (A : X →L[ℝ] Y) (y : Y) (μ : ℝ) (x : X) :
    dualLandweberStep JpX JpXstar JqY A y μ x =
      JpXstar (JpX x - μ • (JqY (A x - y)).comp A) := by rfl

@[simp]
theorem dualLandweberStep_apply {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (JpX : X → StrongDual ℝ X) (JpXstar : StrongDual ℝ X → X)
    (JqY : Y → StrongDual ℝ Y) (A : X →L[ℝ] Y) (y : Y) (μ : ℝ) (x : X) :
    dualLandweberStep JpX JpXstar JqY A y μ x =
      JpXstar (JpX x - μ • (JqY (A x - y)).comp A) := by rfl

/-- The sequence of dual Landweber iterates in Banach spaces
(Section 1, Equation (4), `\label{eq:gd_banach}`). -/
def dualLandweberIter {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (JpX : X → StrongDual ℝ X) (JpXstar : StrongDual ℝ X → X)
    (JqY : Y → StrongDual ℝ Y) (A : X →L[ℝ] Y) (y : Y) (μ : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 =>
      dualLandweberStep JpX JpXstar JqY A y (μ (k + 1))
        (dualLandweberIter JpX JpXstar JqY A y μ x₀ k)

@[simp]
theorem dualLandweberIter_zero {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (JpX : X → StrongDual ℝ X) (JpXstar : StrongDual ℝ X → X)
    (JqY : Y → StrongDual ℝ Y) (A : X →L[ℝ] Y) (y : Y) (μ : ℕ → ℝ) (x₀ : X) :
    dualLandweberIter JpX JpXstar JqY A y μ x₀ 0 = x₀ := by rfl

@[simp]
theorem dualLandweberIter_succ {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (JpX : X → StrongDual ℝ X) (JpXstar : StrongDual ℝ X → X)
    (JqY : Y → StrongDual ℝ Y) (A : X →L[ℝ] Y) (y : Y) (μ : ℕ → ℝ) (x₀ : X) (k : ℕ) :
    dualLandweberIter JpX JpXstar JqY A y μ x₀ (k + 1) =
      dualLandweberStep JpX JpXstar JqY A y (μ (k + 1))
        (dualLandweberIter JpX JpXstar JqY A y μ x₀ k) := by rfl

/-! ### Conjugate Exponents, Real Sign, and Signed Power Map -/

/-- The Hölder conjugate exponent `p^* = p / (p - 1)` satisfying `1 / p + 1 / p^* = 1`
(Section 1, line 233). -/
def conjExponent (p : ℝ) : ℝ := p / (p - 1)

theorem conjExponent_def (p : ℝ) : conjExponent p = p / (p - 1) := by rfl

@[simp] theorem conjExponent_apply (p : ℝ) : conjExponent p = p / (p - 1) := by rfl

theorem one_lt_conjExponent {p : ℝ} (hp : 1 < p) : 1 < conjExponent p := by
  rw [conjExponent_def, one_lt_div (sub_pos.2 hp)]; linarith

theorem conjExponent_pos {p : ℝ} (hp : 1 < p) : 0 < conjExponent p :=
  lt_trans zero_lt_one (one_lt_conjExponent hp)

theorem conjExponent_sub_one {p : ℝ} (hp : 1 < p) : conjExponent p - 1 = 1 / (p - 1) := by
  rw [conjExponent_def, div_sub_one (sub_pos.2 hp).ne']; ring

theorem sub_one_mul_conjExponent_sub_one {p : ℝ} (hp : 1 < p) :
    (p - 1) * (conjExponent p - 1) = 1 := by
  rw [conjExponent_sub_one hp, mul_one_div_cancel (sub_pos.2 hp).ne']

theorem conjExponent_sub_one_mul_sub_one {p : ℝ} (hp : 1 < p) :
    (conjExponent p - 1) * (p - 1) = 1 := by
  rw [mul_comm, sub_one_mul_conjExponent_sub_one hp]

theorem one_div_add_one_div_conjExponent {p : ℝ} (hp : 1 < p) :
    1 / p + 1 / conjExponent p = 1 := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  rw [conjExponent_def, one_div_div]; field_simp [hp0]; ring

theorem conjExponent_conjExponent {p : ℝ} (hp : 1 < p) :
    conjExponent (conjExponent p) = p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  rw [conjExponent_def, conjExponent_sub_one hp, conjExponent_def]; field_simp [hp1]

theorem holderConjugate_conjExponent {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (conjExponent p) := by
  rw [Real.holderConjugate_iff]
  exact ⟨hp, by simpa only [one_div] using one_div_add_one_div_conjExponent hp⟩

/-- The real sign function `\mathrm{sign}(t) ∈ {-1, 0, 1}` (Section 2, line 62). -/
def realSign (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

theorem realSign_def (t : ℝ) :
    realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 := by rfl

@[simp] theorem realSign_zero : realSign 0 = 0 := by simp [realSign]

theorem realSign_of_pos {t : ℝ} (ht : 0 < t) : realSign t = 1 := by simp [realSign, ht]

theorem realSign_of_neg {t : ℝ} (ht : t < 0) : realSign t = -1 := by
  simp [realSign, not_lt.2 ht.le, ht]

@[simp] theorem realSign_neg (t : ℝ) : realSign (-t) = -realSign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, realSign_of_pos (neg_pos.2 ht), neg_neg]
  · simp
  · rw [realSign_of_pos ht, realSign_of_neg (neg_lt_zero.2 ht)]

@[simp] theorem realSign_mul_abs (t : ℝ) : realSign t * |t| = t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [realSign_of_pos ht, abs_of_pos ht]; ring

@[simp] theorem abs_mul_realSign (t : ℝ) : |t| * realSign t = t := by
  rw [mul_comm, realSign_mul_abs]

@[simp] theorem realSign_mul_self (t : ℝ) : realSign t * t = |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [realSign_of_pos ht, abs_of_pos ht]; ring

theorem abs_realSign_le_one (t : ℝ) : |realSign t| ≤ 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht]; norm_num
  · simp
  · rw [realSign_of_pos ht]; norm_num

theorem abs_realSign_of_ne_zero {t : ℝ} (ht : t ≠ 0) : |realSign t| = 1 := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [realSign_of_neg hlt]; norm_num
  · rw [realSign_of_pos hgt]; norm_num

@[simp] theorem realSign_mul_pos {c t : ℝ} (hc : 0 < c) :
    realSign (c * t) = realSign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg (mul_neg_of_pos_of_neg hc ht), realSign_of_neg ht]
  · simp
  · rw [realSign_of_pos (mul_pos hc ht), realSign_of_pos ht]

@[simp] theorem realSign_realSign (t : ℝ) : realSign (realSign t) = realSign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]
  · simp
  · rw [realSign_of_pos ht, realSign_of_pos (by norm_num : (0 : ℝ) < 1)]

/-- The scalar signed power map `\mathrm{sign}(t) |t|^r` appearing in the duality map (Equation (5),
Theorem 2.2), modular derivatives (Proposition 2.2), and modular-based GD/SGD updates (Algorithms 1
and 2, Proposition 3.1). -/
def signedRpow (r t : ℝ) : ℝ := realSign t * |t| ^ r

theorem signedRpow_def (r t : ℝ) : signedRpow r t = realSign t * |t| ^ r := by rfl

@[simp] theorem signedRpow_zero (r : ℝ) : signedRpow r 0 = 0 := by simp [signedRpow]

@[simp] theorem signedRpow_one (t : ℝ) : signedRpow 1 t = t := by simp [signedRpow]

@[simp] theorem signedRpow_neg (r t : ℝ) : signedRpow r (-t) = -signedRpow r t := by
  simp [signedRpow, neg_mul]

theorem signedRpow_eq_abs_rpow_mul_realSign (r t : ℝ) :
    signedRpow r t = |t| ^ r * realSign t := by rw [signedRpow_def, mul_comm]

theorem abs_signedRpow {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |signedRpow r t| = |t| ^ r := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hr.ne']
  · rw [signedRpow_def, abs_mul, abs_realSign_of_ne_zero ht, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r)]

theorem realSign_signedRpow (r t : ℝ) :
    realSign (signedRpow r t) = realSign t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hpos : 0 < |t| ^ r := Real.rpow_pos_of_pos (abs_pos.2 ht) r
    rw [signedRpow_def, mul_comm, realSign_mul_pos hpos, realSign_realSign]

theorem signedRpow_mul_self {p : ℝ} (hp : 1 < p) (t : ℝ) :
    signedRpow (p - 1) t * t = |t| ^ p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (lt_trans zero_lt_one hp).ne']
  · calc
      signedRpow (p - 1) t * t = |t| ^ (p - 1) * (realSign t * t) := by
        rw [signedRpow_def]; ring
      _ = |t| ^ (p - 1) * |t| ^ (1 : ℝ) := by rw [realSign_mul_self, Real.rpow_one]
      _ = |t| ^ p := by rw [← Real.rpow_add (abs_pos.2 ht), sub_add_cancel]

/-- The componentwise inversion identity of Proposition 3.1 (lines 463-469): for `r, s > 0` with
`r * s = 1`, `signedRpow s (signedRpow r t) = t`. -/
theorem signedRpow_comp_signedRpow {r s : ℝ} (hr : 0 < r) (hrs : r * s = 1) (t : ℝ) :
    signedRpow s (signedRpow r t) = t := by
  rw [signedRpow_def s, realSign_signedRpow r, abs_signedRpow hr,
    ← Real.rpow_mul (abs_nonneg t), hrs, Real.rpow_one, realSign_mul_abs]

theorem signedRpow_inv_sub_one_comp {p : ℝ} (hp : 1 < p) (t : ℝ) :
    signedRpow (1 / (p - 1)) (signedRpow (p - 1) t) = t :=
  signedRpow_comp_signedRpow (sub_pos.2 hp) (mul_one_div_cancel (sub_pos.2 hp).ne') t

theorem signedRpow_sub_one_comp_inv {p : ℝ} (hp : 1 < p) (t : ℝ) :
    signedRpow (p - 1) (signedRpow (1 / (p - 1)) t) = t :=
  signedRpow_comp_signedRpow (one_div_pos.2 (sub_pos.2 hp))
    (one_div_mul_cancel (sub_pos.2 hp).ne') t

/-! ### Subsection 2.1: Variable Exponent Sequence Family `\mathcal{P}` -/

/-- A sequence `p : ℕ → ℝ` belongs to the variable exponent family `\mathcal{P}` if
`1 < p_- = \inf_n p_n \le p_+ = \sup_n p_n < +\infty` (Subsection 2.1, line 317). -/
def IsVariableExponentSeq (p : ℕ → ℝ) : Prop :=
  1 < ⨅ n, p n ∧ BddAbove (range p)

theorem isVariableExponentSeq_def (p : ℕ → ℝ) :
    IsVariableExponentSeq p = (1 < ⨅ n, p n ∧ BddAbove (range p)) := by rfl

@[simp]
theorem isVariableExponentSeq_iff (p : ℕ → ℝ) :
    IsVariableExponentSeq p ↔ 1 < ⨅ n, p n ∧ BddAbove (range p) := by rfl

/-- Bundled carrier for a variable exponent sequence `(p_n)_{n ∈ ℕ} ∈ \mathcal{P}` with
`1 < p_- = \inf_n p_n \le p_+ = \sup_n p_n < +\infty` (Subsection 2.1, line 317). -/
structure VariableExponentSeq where
  /-- The coordinate-wise exponent sequence `n ↦ p_n`. -/
  exp : ℕ → ℝ
  /-- Membership in `\mathcal{P}`, i.e., `1 < \inf_n p_n` and `\sup_n p_n < +\infty`. -/
  isVarExp : IsVariableExponentSeq exp

namespace VariableExponentSeq

instance : CoeFun VariableExponentSeq (fun _ ↦ ℕ → ℝ) := ⟨VariableExponentSeq.exp⟩

/-- The lower exponent bound `p_- := \inf_{n ∈ ℕ} p_n` (Subsection 2.1, line 317). -/
def pMin (p : VariableExponentSeq) : ℝ :=
  ⨅ n, p n

/-- The upper exponent bound `p_+ := \sup_{n ∈ ℕ} p_n` (Subsection 2.1, line 317). -/
def pMax (p : VariableExponentSeq) : ℝ :=
  ⨆ n, p n

theorem pMin_def (p : VariableExponentSeq) : p.pMin = ⨅ n, p n := by rfl

theorem pMax_def (p : VariableExponentSeq) : p.pMax = ⨆ n, p n := by rfl

theorem one_lt_pMin (p : VariableExponentSeq) : 1 < p.pMin :=
  p.isVarExp.1

theorem pMin_pos (p : VariableExponentSeq) : 0 < p.pMin :=
  lt_trans zero_lt_one p.one_lt_pMin

theorem bddAbove_range (p : VariableExponentSeq) : BddAbove (range p) :=
  p.isVarExp.2

theorem bddBelow_range (p : VariableExponentSeq) : BddBelow (range p) := by
  by_contra hnot
  have hbot : (⨅ n, p n) = sInf (range p) := rfl
  have hzero : sInf (range p) = 0 := Real.sInf_of_not_bddBelow hnot
  have h1 := p.one_lt_pMin
  rw [pMin_def, hbot, hzero] at h1
  linarith

theorem pMin_le (p : VariableExponentSeq) (n : ℕ) : p.pMin ≤ p n :=
  ciInf_le p.bddBelow_range n

theorem le_pMax (p : VariableExponentSeq) (n : ℕ) : p n ≤ p.pMax :=
  le_ciSup p.bddAbove_range n

theorem pMin_le_pMax (p : VariableExponentSeq) : p.pMin ≤ p.pMax :=
  le_trans (p.pMin_le 0) (p.le_pMax 0)

theorem one_lt (p : VariableExponentSeq) (n : ℕ) : 1 < p n :=
  lt_of_lt_of_le p.one_lt_pMin (p.pMin_le n)

theorem one_le (p : VariableExponentSeq) (n : ℕ) : 1 ≤ p n :=
  (p.one_lt n).le

theorem pos (p : VariableExponentSeq) (n : ℕ) : 0 < p n :=
  lt_trans zero_lt_one (p.one_lt n)

theorem nonneg (p : VariableExponentSeq) (n : ℕ) : 0 ≤ p n :=
  (p.pos n).le

theorem sub_one_pos (p : VariableExponentSeq) (n : ℕ) : 0 < p n - 1 :=
  sub_pos.2 (p.one_lt n)

theorem one_lt_pMax (p : VariableExponentSeq) : 1 < p.pMax :=
  lt_of_lt_of_le p.one_lt_pMin p.pMin_le_pMax

theorem pMax_pos (p : VariableExponentSeq) : 0 < p.pMax :=
  lt_trans zero_lt_one p.one_lt_pMax

/-- Constant exponent sequence `p_n = r` for `r > 1` as an element of `\mathcal{P}`. -/
def const (r : ℝ) (hr : 1 < r) : VariableExponentSeq where
  exp := fun _ ↦ r
  isVarExp := by
    refine ⟨?_, ⟨r, fun _ ⟨_, h⟩ ↦ h.symm.le⟩⟩
    rw [ciInf_const]
    exact hr

@[simp]
theorem const_apply (r : ℝ) (hr : 1 < r) (n : ℕ) : const r hr n = r := by rfl

@[simp]
theorem pMin_const (r : ℝ) (hr : 1 < r) : (const r hr).pMin = r :=
  ciInf_const

@[simp]
theorem pMax_const (r : ℝ) (hr : 1 < r) : (const r hr).pMax = r :=
  ciSup_const

/-- The pointwise conjugate exponent sequence `(p_n^*)_{n ∈ ℕ} ∈ \mathcal{P}` with
`p_n^* = p_n / (p_n - 1)` (Section 3, line 388). -/
def conjugate (p : VariableExponentSeq) : VariableExponentSeq where
  exp := fun n ↦ conjExponent (p n)
  isVarExp := by
    have hlow : ∀ n, conjExponent p.pMax ≤ conjExponent (p n) := by
      intro n
      have h1 : 0 < p n - 1 := p.sub_one_pos n
      have h2 : 0 < p.pMax - 1 := sub_pos.2 p.one_lt_pMax
      have hle : p n ≤ p.pMax := p.le_pMax n
      rw [conjExponent_def, conjExponent_def, div_le_div_iff₀ h2 h1]
      nlinarith
    have hhigh : ∀ n, conjExponent (p n) ≤ conjExponent p.pMin := by
      intro n
      have h1 : 0 < p n - 1 := p.sub_one_pos n
      have h2 : 0 < p.pMin - 1 := sub_pos.2 p.one_lt_pMin
      have hle : p.pMin ≤ p n := p.pMin_le n
      rw [conjExponent_def, conjExponent_def, div_le_div_iff₀ h1 h2]
      nlinarith
    refine ⟨?_, ⟨conjExponent p.pMin, fun _ ⟨n, hn⟩ ↦ hn ▸ hhigh n⟩⟩
    exact lt_of_lt_of_le (one_lt_conjExponent p.one_lt_pMax)
      (le_ciInf hlow)

@[simp]
theorem conjugate_apply (p : VariableExponentSeq) (n : ℕ) :
    p.conjugate n = conjExponent (p n) := by rfl

/-- The canonical Musielak-Orlicz power family `Φ_n(t) = t^{p_n}` associated to
`p ∈ \mathcal{P}`. -/
def orliczFamily (p : VariableExponentSeq) : ℕ → OrliczFun :=
  fun n ↦ OrliczFun.power (p n) (p.one_le n)

@[simp]
theorem orliczFamily_apply (p : VariableExponentSeq) (n : ℕ) (t : ℝ) :
    p.orliczFamily n t = t ^ p n :=
  OrliczFun.power_apply (p n) (p.one_le n) t

theorem isNice_orliczFamily (p : VariableExponentSeq) (n : ℕ) :
    (p.orliczFamily n).IsNice :=
  isNice_power_of_one_lt (p.one_lt n)

theorem uniformGlobalDelta2_orliczFamily (p : VariableExponentSeq) :
    UniformGlobalDelta2 p.orliczFamily :=
  uniformGlobalDelta2_power_of_bdd p.one_le ⟨p.pMax, p.le_pMax⟩

theorem delta2SeqCondition_orliczFamily (p : VariableExponentSeq) :
    Delta2SeqCondition p.orliczFamily :=
  p.uniformGlobalDelta2_orliczFamily.delta2SeqCondition

end VariableExponentSeq

/-! ### Definitions 2.2 & 2.3: Modular Functionals and Variable Exponent Space -/

/-- **Definition 2.2 (`\label{def:modular}`, `\label{eq:modular_rho_bar}`)**:
The unweighted modular functional `\rho_{(p_n)}(x) := \sum_{n \in \mathbb{N}} |x_n|^{p_n}` for a
sequence `x : ℕ → ℝ`. -/
def seqModularRho (p : ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, |x n| ^ p n

theorem seqModularRho_def (p : ℕ → ℝ) (x : ℕ → ℝ) :
    seqModularRho p x = ∑' n : ℕ, |x n| ^ p n := by rfl

@[simp]
theorem seqModularRho_zero (p : VariableExponentSeq) :
    seqModularRho p 0 = 0 := by
  simp [seqModularRho_def, Real.zero_rpow (p.pos _).ne']

@[simp]
theorem seqModularRho_neg (p : ℕ → ℝ) (x : ℕ → ℝ) :
    seqModularRho p (-x) = seqModularRho p x := by
  simp [seqModularRho_def]

theorem seqModularRho_nonneg (p : ℕ → ℝ) (x : ℕ → ℝ) :
    0 ≤ seqModularRho p x :=
  tsum_nonneg fun n ↦ Real.rpow_nonneg (abs_nonneg (x n)) (p n)

/-- **Definition 2.2 (`\label{def:modular}`, `\label{eq:modular_rho_bar}`)**:
The weighted modular functional
`\bar{\rho}_{(p_n)}(x) := \sum_{n \in \mathbb{N}} \frac{1}{p_n} |x_n|^{p_n}` for a sequence
`x : ℕ → ℝ`. -/
def seqModularRhoBar (p : ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, (1 / p n) * |x n| ^ p n

theorem seqModularRhoBar_def (p : ℕ → ℝ) (x : ℕ → ℝ) :
    seqModularRhoBar p x = ∑' n : ℕ, (1 / p n) * |x n| ^ p n := by rfl

@[simp]
theorem seqModularRhoBar_zero (p : VariableExponentSeq) :
    seqModularRhoBar p 0 = 0 := by
  simp [seqModularRhoBar_def, Real.zero_rpow (p.pos _).ne']

@[simp]
theorem seqModularRhoBar_neg (p : ℕ → ℝ) (x : ℕ → ℝ) :
    seqModularRhoBar p (-x) = seqModularRhoBar p x := by
  simp [seqModularRhoBar_def]

theorem seqModularRhoBar_nonneg (p : VariableExponentSeq) (x : ℕ → ℝ) :
    0 ≤ seqModularRhoBar p x :=
  tsum_nonneg fun n ↦ mul_nonneg (one_div_nonneg.2 (p.nonneg n))
    (Real.rpow_nonneg (abs_nonneg (x n)) (p n))

/-- **Definition 2.3 (`\label{def:lux_norm_lp_discr}`, `\label{eq:lux_norm}`)**:
The variable exponent Lebesgue sequence Banach space `\ell^{(p_n)}(\mathbb{R})` for
`p ∈ \mathcal{P}`, realized on the canonical Musielak-Orlicz sequence space carrier
`MusielakOrliczSeq.LargeModularSeq p.orliczFamily ℝ`. -/
abbrev VarExpSeq (p : VariableExponentSeq) : Type :=
  MusielakOrliczSeq.LargeModularSeq p.orliczFamily ℝ

namespace VarExpSeq

variable {p : VariableExponentSeq}

/-- Bridge between the `ℝ≥0∞`-valued `MusielakOrliczSeq.seqModular` and `\rho_{(p_n)}`. -/
theorem seqModular_eq_tsum_ennreal (x : ℕ → ℝ) :
    MusielakOrliczSeq.seqModular p.orliczFamily x =
      ∑' n : ℕ, ENNReal.ofReal (|x n| ^ p n) := by
  simp [MusielakOrliczSeq.seqModular_def, Real.norm_eq_abs]

/-- For `(p_n) ∈ \mathcal{P}`, membership in `\ell^{(p_n)}(\mathbb{R})` is equivalent to
summability of `n ↦ |x_n|^{p_n}` (because `(p_n) ∈ \mathcal{P}` satisfies the uniform global `Δ₂`
condition). -/
theorem memLargeModularSeq_iff_summable_rpow (x : ℕ → ℝ) :
    MemLargeModularSeq p.orliczFamily x ↔ Summable (fun n : ℕ ↦ |x n| ^ p n) := by
  have hEq : modularSeqClass p.orliczFamily ℝ =
      (largeModularSeqSubmodule p.orliczFamily ℝ : Set (ℕ → ℝ)) :=
    (modularSeqClass_eq_large_iff_delta2SeqCondition (𝕜 := ℝ) p.orliczFamily).2
      p.delta2SeqCondition_orliczFamily
  have hmem : x ∈ modularSeqClass p.orliczFamily ℝ ↔ MemLargeModularSeq p.orliczFamily x := by
    rw [hEq]
    rfl
  rw [← hmem, mem_modularSeqClass_iff_summable]
  simp [Real.norm_eq_abs]

/-- **Definition 2.3 (`\label{def:lux_norm_lp_discr}`, line 338)**:
A real sequence `x : ℕ → ℝ` belongs to `\ell^{(p_n)}(\mathbb{R})` if and only if there exists
`λ > 0` such that `\rho_{(p_n)}(x / λ) < 1` (with convergent series). -/
theorem memLargeModularSeq_iff_exists_seqModularRho_lt_one (x : ℕ → ℝ) :
    MemLargeModularSeq p.orliczFamily x ↔
      ∃ lam > 0, Summable (fun n : ℕ ↦ |x n / lam| ^ p n) ∧
        seqModularRho p (fun n ↦ x n / lam) < 1 := by
  constructor
  · intro hx
    have hsum : Summable (fun n : ℕ ↦ |x n| ^ p n) :=
      (memLargeModularSeq_iff_summable_rpow x).1 hx
    set S : ℝ := seqModularRho p x
    have hS_nonneg : 0 ≤ S := seqModularRho_nonneg p x
    set lam : ℝ := (S + 2) ^ (1 / p.pMin)
    have hS2_gt_one : 1 < S + 2 := by linarith
    have hlam_gt_one : 1 < lam :=
      Real.one_lt_rpow hS2_gt_one (one_div_pos.2 p.pMin_pos)
    have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt_one
    have hsum_lam : Summable (fun n : ℕ ↦ |x n / lam| ^ p n) := by
      have hsmul := (memLargeModularSeq_iff_summable_rpow ((lam⁻¹ : ℝ) • x)).1 (hx.smul lam⁻¹)
      simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using hsmul
    refine ⟨lam, hlam_pos, hsum_lam, ?_⟩
    have hpoint : ∀ n : ℕ, |x n / lam| ^ p n ≤ (1 / (S + 2)) * |x n| ^ p n := by
      intro n
      rw [abs_div, abs_of_pos hlam_pos, Real.div_rpow (abs_nonneg _) hlam_pos.le,
        div_eq_inv_mul, one_div]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      have hpow_ge : S + 2 ≤ lam ^ p n := by
        calc
          S + 2 = lam ^ p.pMin := by
            dsimp [lam]
            rw [← Real.rpow_mul (by linarith), one_div_mul_cancel p.pMin_pos.ne', Real.rpow_one]
          _ ≤ lam ^ p n := Real.rpow_le_rpow_of_exponent_le hlam_gt_one.le (p.pMin_le n)
      exact inv_anti₀ (by linarith) hpow_ge
    have hle : seqModularRho p (fun n ↦ x n / lam) ≤ (1 / (S + 2)) * S := by
      rw [seqModularRho_def]
      calc
        (∑' n : ℕ, |x n / lam| ^ p n)
            ≤ ∑' n : ℕ, (1 / (S + 2)) * |x n| ^ p n :=
          Summable.tsum_le_tsum hpoint hsum_lam (hsum.mul_left _)
        _ = (1 / (S + 2)) * S := by rw [tsum_mul_left, ← seqModularRho_def]
    have hlt : (1 / (S + 2)) * S < 1 := by
      rw [one_div_mul_eq_div, div_lt_one (by linarith)]
      linarith
    exact lt_of_le_of_lt hle hlt
  · rintro ⟨lam, hlam, hsum_lam, _⟩
    have hsmul : MemLargeModularSeq p.orliczFamily ((lam⁻¹ : ℝ) • x) := by
      rw [memLargeModularSeq_iff_summable_rpow]
      simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using hsum_lam
    have hx_eq : lam • ((lam⁻¹ : ℝ) • x) = x := by
      ext n
      simp [hlam.ne']
    rw [← hx_eq]
    exact hsmul.smul lam

/-- Every `x ∈ \ell^{(p_n)}(\mathbb{R})` has summable `p_n`-powers `∑ |x_n|^{p_n} < ∞`. -/
theorem summable_rpow (x : VarExpSeq p) :
    Summable (fun n : ℕ ↦ |x n| ^ p n) :=
  (memLargeModularSeq_iff_summable_rpow x).1 x.memLargeModularSeq

/-- Every `x ∈ \ell^{(p_n)}(\mathbb{R})` has summable weighted `p_n`-powers
`∑ \frac{1}{p_n} |x_n|^{p_n} < ∞`. -/
theorem summable_div_rpow (x : VarExpSeq p) :
    Summable (fun n : ℕ ↦ (1 / p n) * |x n| ^ p n) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (one_div_nonneg.2 (p.nonneg n)) (Real.rpow_nonneg (abs_nonneg (x n)) _))
    (fun n ↦ ?_) (summable_rpow x)
  have h1 : 1 / p n ≤ 1 := div_le_one_of_le₀ (p.one_le n) (p.nonneg n)
  exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg (x n)) _) h1

/-- Two-sided sandwich inequality between `\bar{\rho}_{(p_n)}(x)` and `\rho_{(p_n)}(x)`:
`\frac{1}{p_+} \rho_{(p_n)}(x) ≤ \bar{\rho}_{(p_n)}(x) ≤ \frac{1}{p_-} \rho_{(p_n)}(x)`. -/
theorem seqModularRhoBar_bounds (x : VarExpSeq p) :
    (1 / p.pMax) * seqModularRho p x ≤ seqModularRhoBar p x ∧
      seqModularRhoBar p x ≤ (1 / p.pMin) * seqModularRho p x := by
  constructor
  · rw [seqModularRho_def, seqModularRhoBar_def, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_rpow x).mul_left _) (summable_div_rpow x)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg (x n)) _)
    exact one_div_le_one_div_of_le (p.pos n) (p.le_pMax n)
  · rw [seqModularRho_def, seqModularRhoBar_def, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_div_rpow x) ((summable_rpow x).mul_left _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg (x n)) _)
    exact one_div_le_one_div_of_le p.pMin_pos (p.pMin_le n)

/-- Construct an element of `\ell^{(p_n)}(\mathbb{R})` from a sequence `x : ℕ → ℝ` with
`Summable (fun n ↦ |x n| ^ p n)`. -/
def ofSummable (x : ℕ → ℝ) (hx : Summable (fun n : ℕ ↦ |x n| ^ p n)) : VarExpSeq p :=
  ⟨x, (memLargeModularSeq_iff_summable_rpow x).2 hx⟩

@[simp]
theorem ofSummable_apply (x : ℕ → ℝ) (hx : Summable (fun n : ℕ ↦ |x n| ^ p n)) (n : ℕ) :
    ofSummable x hx n = x n := by rfl

/-- The `n`-th standard unit basis vector `e_n ∈ \ell^{(p_n)}(\mathbb{R})`. -/
def single (n : ℕ) (c : ℝ) : VarExpSeq p :=
  ofSummable (Pi.single n c) <| by
    refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
    have hne : m ≠ n := by simpa using hm
    simp [Pi.single_eq_of_ne hne, Real.zero_rpow (p.pos m).ne']

@[simp]
theorem single_apply (n : ℕ) (c : ℝ) (m : ℕ) :
    (single n c : VarExpSeq p) m = (Pi.single n c : ℕ → ℝ) m := by rfl

theorem single_apply_self (n : ℕ) (c : ℝ) :
    (single n c : VarExpSeq p) n = c := by
  simp

theorem single_apply_of_ne {n m : ℕ} (c : ℝ) (h : m ≠ n) :
    (single n c : VarExpSeq p) m = 0 := by
  simp [single, Pi.single_eq_of_ne h]

/-- **Definition 2.3 (`\label{def:lux_norm_lp_discr}`, `\label{eq:lux_norm}`)**:
The Luxemburg norm on `\ell^{(p_n)}(\mathbb{R})` equals
`\inf \{ \lambda > 0 : \rho_{(p_n)}(x / \lambda) \le 1 \}`. -/
theorem norm_eq_sInf_seqModularRho (x : VarExpSeq p) :
    ‖x‖ = sInf {lam : ℝ | 0 < lam ∧ seqModularRho p (fun n ↦ x n / lam) ≤ 1} := by
  rw [LargeModularSeq.norm_def, luxemburgNorm_def]
  congr 1
  ext lam
  simp only [mem_ofPred_eq, seqModular_le_one_iff]
  refine and_congr_right fun hlam ↦ ?_
  have hsum : Summable (fun m : ℕ ↦ p.orliczFamily m ‖(lam⁻¹ : ℝ) • x m‖) := by
    have hsmul : MemLargeModularSeq p.orliczFamily ((lam⁻¹ : ℝ) • (x : ℕ → ℝ)) :=
      x.memLargeModularSeq.smul lam⁻¹
    have hsr := (memLargeModularSeq_iff_summable_rpow ((lam⁻¹ : ℝ) • (x : ℕ → ℝ))).1 hsmul
    simpa [Real.norm_eq_abs] using hsr
  have hfun : (fun m : ℕ ↦ p.orliczFamily m ‖(lam⁻¹ : ℝ) • x m‖) =
      fun m : ℕ ↦ |x m / lam| ^ p m := by
    ext m
    simp [Real.norm_eq_abs, div_eq_inv_mul, abs_mul, abs_of_pos hlam]
  rw [and_iff_right hsum, hfun, seqModularRho_def]

/-- Norm-modular equivalence in `\ell^{(p_n)}(\mathbb{R})`: for `λ > 0`,
`‖x‖ ≤ λ ↔ \rho_{(p_n)}(x / λ) ≤ 1`. -/
theorem norm_le_iff_seqModularRho_le_one {lam : ℝ} (hlam : 0 < lam) (x : VarExpSeq p) :
    ‖x‖ ≤ lam ↔ seqModularRho p (fun n ↦ x n / lam) ≤ 1 := by
  rw [LargeModularSeq.norm_le_iff_seqModular_le_one hlam, seqModular_le_one_iff]
  have hsum : Summable (fun m : ℕ ↦ p.orliczFamily m ‖(lam⁻¹ : ℝ) • x m‖) := by
    have hsmul : MemLargeModularSeq p.orliczFamily ((lam⁻¹ : ℝ) • (x : ℕ → ℝ)) :=
      x.memLargeModularSeq.smul lam⁻¹
    simpa [Real.norm_eq_abs] using
      (memLargeModularSeq_iff_summable_rpow ((lam⁻¹ : ℝ) • (x : ℕ → ℝ))).1 hsmul
  have hfun : (fun m : ℕ ↦ p.orliczFamily m ‖(lam⁻¹ : ℝ) • x m‖) =
      fun m : ℕ ↦ |x m / lam| ^ p m := by
    ext m
    simp [Real.norm_eq_abs, div_eq_inv_mul, abs_mul, abs_of_pos hlam]
  rw [and_iff_right hsum, hfun, seqModularRho_def]

/-- For any `x ∈ \ell^{(p_n)}(\mathbb{R})` with `x ≠ 0`, `\rho_{(p_n)}(x / ‖x‖) ≤ 1`. -/
theorem seqModularRho_div_norm_le_one {x : VarExpSeq p} (hx : x ≠ 0) :
    seqModularRho p (fun n ↦ x n / ‖x‖) ≤ 1 :=
  (norm_le_iff_seqModularRho_le_one (norm_pos_iff.2 hx) x).1 le_rfl

/-- Coordinate bound in `\ell^{(p_n)}(\mathbb{R})`: `|x_n| ≤ ‖x‖` for all `n ∈ ℕ`. -/
theorem abs_apply_le_norm (x : VarExpSeq p) (n : ℕ) :
    |x n| ≤ ‖x‖ := by
  have h := LargeModularSeq.norm_apply_le_inv_one_mul_norm x n
  simpa [VariableExponentSeq.orliczFamily, OrliczFun.inv_power_one (p n) (p.one_le n),
    Real.norm_eq_abs] using h

/-- Unit-sphere modular identity on `\ell^{(p_n)}(\mathbb{R})`: for any `x ≠ 0`,
`\rho_{(p_n)}(x / ‖x‖) = \sum_{n ∈ ℕ} (|x_n| / ‖x‖)^{p_n} = 1`. -/
theorem seqModularRho_div_norm_eq_one {x : VarExpSeq p} (hx : x ≠ 0) :
    seqModularRho p (fun n ↦ x n / ‖x‖) = 1 := by
  have hle : seqModularRho p (fun n ↦ x n / ‖x‖) ≤ 1 := seqModularRho_div_norm_le_one hx
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hpos_norm : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hrho_pos : 0 < seqModularRho p (fun n ↦ x n / ‖x‖) := by
    obtain ⟨m, hm⟩ : ∃ m, x m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (DFunLike.ext x 0 hall)
    have hterm_pos : 0 < |x m / ‖x‖| ^ p m :=
      Real.rpow_pos_of_pos (abs_pos.2 (div_ne_zero hm hpos_norm.ne')) (p m)
    have hsum : Summable (fun n : ℕ ↦ |x n / ‖x‖| ^ p n) := by
      have hsmul := (memLargeModularSeq_iff_summable_rpow ((‖x‖⁻¹ : ℝ) • (x : ℕ → ℝ))).1
        (x.memLargeModularSeq.smul ‖x‖⁻¹)
      simpa [div_eq_inv_mul] using hsmul
    exact lt_of_lt_of_le hterm_pos
      (Summable.le_tsum hsum m fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  set θ : ℝ := (seqModularRho p (fun n ↦ x n / ‖x‖)) ^ (1 / p.pMax)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hrho_pos (1 / p.pMax)
  have hθ_lt_one : θ < 1 := Real.rpow_lt_one hrho_pos.le hlt (one_div_pos.2 p.pMax_pos)
  set lam : ℝ := θ * ‖x‖
  have hlam_pos : 0 < lam := mul_pos hθ_pos hpos_norm
  have hlam_lt : lam < ‖x‖ := mul_lt_of_lt_one_left hpos_norm hθ_lt_one
  have hsum_norm : Summable (fun n : ℕ ↦ |x n / ‖x‖| ^ p n) := by
    have hsmul := (memLargeModularSeq_iff_summable_rpow ((‖x‖⁻¹ : ℝ) • (x : ℕ → ℝ))).1
      (x.memLargeModularSeq.smul ‖x‖⁻¹)
    simpa [div_eq_inv_mul] using hsmul
  have hsum_lam : Summable (fun n : ℕ ↦ |x n / lam| ^ p n) := by
    have hsmul := (memLargeModularSeq_iff_summable_rpow ((lam⁻¹ : ℝ) • (x : ℕ → ℝ))).1
      (x.memLargeModularSeq.smul lam⁻¹)
    simpa [div_eq_inv_mul] using hsmul
  have hmod_le : seqModularRho p (fun n ↦ x n / lam) ≤ 1 := by
    have hpoint : ∀ n : ℕ, |x n / lam| ^ p n ≤ (θ ^ (-p.pMax)) * |x n / ‖x‖| ^ p n := by
      intro n
      have hdiv : |x n / lam| = θ⁻¹ * |x n / ‖x‖| := by
        have h1 : x n / lam = θ⁻¹ * (x n / ‖x‖) := by
          dsimp [lam]
          ring
        rw [h1, abs_mul, abs_of_pos (inv_pos.2 hθ_pos)]
      rw [hdiv, Real.mul_rpow (inv_nonneg.2 hθ_pos.le) (abs_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      rw [Real.inv_rpow hθ_pos.le, ← Real.rpow_neg hθ_pos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt_one.le (neg_le_neg (p.le_pMax n))
    have htsum_le : seqModularRho p (fun n ↦ x n / lam) ≤
        (θ ^ (-p.pMax)) * seqModularRho p (fun n ↦ x n / ‖x‖) := by
      rw [seqModularRho_def, seqModularRho_def, ← tsum_mul_left]
      exact Summable.tsum_le_tsum hpoint hsum_lam (hsum_norm.mul_left _)
    have hcancel : (θ ^ (-p.pMax)) * seqModularRho p (fun n ↦ x n / ‖x‖) = 1 := by
      have hexp : (1 / p.pMax) * (-p.pMax) = -1 := by
        field_simp [p.pMax_pos.ne']
      dsimp [θ]
      rw [← Real.rpow_mul hrho_pos.le, hexp, Real.rpow_neg_one, inv_mul_cancel₀ hrho_pos.ne']
    linarith
  have hnorm_le : ‖x‖ ≤ lam := (norm_le_iff_seqModularRho_le_one hlam_pos x).2 hmod_le
  linarith

end VarExpSeq

/-- **Algorithm 2 & Section 5 Step-Size Schedule (`\label{alg_modular_sgd}`, line 563; Section 5,
lines 17 & 122)**:
The decaying step-size rule `\mu_k = \frac{\mu_0}{1 + \eta (k / N_s)^\gamma}` with initial
step-size `\mu_0 > 0`, decay coefficient `\eta > 0`, number of data subsets `N_s ≥ 1`, and decay
exponent `\gamma > 0`. -/
def alg2StepSize (μ₀ η : ℝ) (N_s : ℕ) (γ : ℝ) (k : ℕ) : ℝ :=
  μ₀ / (1 + η * ((k : ℝ) / (N_s : ℝ)) ^ γ)

theorem alg2StepSize_def (μ₀ η : ℝ) (N_s : ℕ) (γ : ℝ) (k : ℕ) :
    alg2StepSize μ₀ η N_s γ k = μ₀ / (1 + η * ((k : ℝ) / (N_s : ℝ)) ^ γ) := by rfl

@[simp]
theorem alg2StepSize_apply (μ₀ η : ℝ) (N_s : ℕ) (γ : ℝ) (k : ℕ) :
    alg2StepSize μ₀ η N_s γ k = μ₀ / (1 + η * ((k : ℝ) / (N_s : ℝ)) ^ γ) := by rfl

end Papers.arxiv_2303_09182

end
