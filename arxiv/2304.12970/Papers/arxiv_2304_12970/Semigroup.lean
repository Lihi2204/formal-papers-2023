module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "On plurisubharmonic Gaussian
   correlation of Barthe and Cordero-Erausquin", arXiv:2304.12970,
   https://arxiv.org/abs/2304.12970v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12970.SubgaussianIBP

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Complex Ornstein–Uhlenbeck Semigroup on $\mathbb{C}^n$

This module defines the complex Ornstein–Uhlenbeck / Mehler semigroup $P_t^{\mathbb{L}}$ from
Section 3 of Yi C. Huang, *On plurisubharmonic Gaussian correlation of Barthe and Cordero-Erausquin*
(`arXiv:2304.12970`), and proves its analytical properties: preservation of circular symmetry,
$C^\infty$ smoothness, sub-Gaussian derivative bounds, plurisubharmonicity, and the generator PDE
$\frac{d}{dt} P_t^{\mathbb{L}} f = \mathbb{L}(P_t^{\mathbb{L}} f)$.

## Main declarations

* `Papers.arxiv_2304_12970.complexOUSemigroup`: Mehler formula
  $P_t^{\mathbb{L}} f(z) = \int f(e^{-t/2} z + \sqrt{1 - e^{-t}} w)\,d\gamma(w)$.
* `Papers.arxiv_2304_12970.IsCircularSymmetric.complexOUSemigroup`,
  `Papers.arxiv_2304_12970.isPlurisubharmonicOn_complexOUSemigroup`: symmetry and PSH
  preservation.
* `Papers.arxiv_2304_12970.contDiff_complexOUSemigroup`,
  `Papers.arxiv_2304_12970.hasSubgaussianBound_iteratedFDeriv_complexOUSemigroup`,
  `Papers.arxiv_2304_12970.hasSubgaussianBound_iteratedFDeriv_uniform_complexOUSemigroup`:
  $C^\infty$ regularity and uniform sub-Gaussian bounds.
* `Papers.arxiv_2304_12970.hasDerivAt_complexOUSemigroup_pos`: generator PDE for $t > 0$.

## Source correspondence

In `Hua-ComplexGaussCorr.ltx` (`arXiv:2304.12970v1`):
* Section 3 (lines 402–423): `complexOUSemigroup` and its time derivative / invariance properties.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Laplacian Matrix NNReal Topology

namespace Papers.arxiv_2304_12970

/-! ### 1. Semigroup Coefficients and Helper Estimates -/

section Coefficients

/-- Exponential drift factor $a(t) = e^{-t/2}$ of the Ornstein–Uhlenbeck Mehler semigroup. -/
def ouA (t : ℝ) : ℝ := Real.exp (-t / 2)

/-- Gaussian noise scale $b(t) = \sqrt{1 - e^{-t}}$ of the Ornstein–Uhlenbeck Mehler semigroup. -/
def ouB (t : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-t))

lemma ouA_pos (t : ℝ) : 0 < ouA t := Real.exp_pos (-t / 2)

lemma one_sub_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) := by
  have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma ouB_nonneg (t : ℝ) : 0 ≤ ouB t := Real.sqrt_nonneg _

lemma ouB_sq {t : ℝ} (ht : 0 ≤ t) : ouB t ^ 2 = 1 - Real.exp (-t) :=
  Real.sq_sqrt (one_sub_exp_neg_nonneg ht)

lemma ouA_sq_add_ouB_sq {t : ℝ} (ht : 0 ≤ t) : ouA t ^ 2 + ouB t ^ 2 = 1 := by
  have ha2 : ouA t ^ 2 = Real.exp (-t) := by
    rw [ouA, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [ha2, ouB_sq ht]
  ring

lemma ouA_le_one {t : ℝ} (ht : 0 ≤ t) : ouA t ≤ 1 :=
  Real.exp_le_one_iff.2 (by linarith)

lemma ouB_le_one (t : ℝ) : ouB t ≤ 1 := by
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  linarith [Real.exp_pos (-t)]

lemma hasDerivAt_ouA (t : ℝ) : HasDerivAt ouA (-(2 : ℝ)⁻¹ * ouA t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(2 : ℝ)⁻¹) t := by
    simpa [div_eq_mul_inv, neg_mul] using ((hasDerivAt_id t).neg.mul_const (2 : ℝ)⁻¹)
  change HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (-(2 : ℝ)⁻¹ * Real.exp (-t / 2)) t
  simpa [mul_comm] using hlin.exp

lemma hasDerivAt_ouB {t : ℝ} (ht : 0 < t) :
    HasDerivAt ouB (Real.exp (-t) / (2 * ouB t)) t := by
  have hpos : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    simpa using h1.const_sub (1 : ℝ)
  change HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - Real.exp (-s)))
    (Real.exp (-t) / (2 * Real.sqrt (1 - Real.exp (-t)))) t
  simpa [mul_comm, mul_assoc, div_eq_mul_inv] using hinner.sqrt hpos.ne'

lemma ouB_pos {t : ℝ} (ht : 0 < t) : 0 < ouB t := by
  have hpos : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  exact Real.sqrt_pos.2 hpos

lemma continuous_ouA : Continuous ouA := by
  unfold ouA; fun_prop

lemma continuous_ouB : Continuous ouB := by
  unfold ouB; fun_prop

lemma tendsto_ouA_atTop : Tendsto ouA atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -(t / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))
  refine (Real.tendsto_exp_atBot.comp h1).congr fun t ↦ ?_
  dsimp [ouA, Function.comp_def]; congr 1; ring

lemma tendsto_ouB_atTop : Tendsto ouB atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have h2 : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - Real.exp (-t))) atTop (𝓝 (Real.sqrt 1)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp h1
  rwa [Real.sqrt_one] at h2

end Coefficients

/-! ### 2. Complex Ornstein–Uhlenbeck Semigroup `complexOUSemigroup` -/

section SemigroupDef

variable {n : ℕ}

/-- The complex Ornstein–Uhlenbeck / Mehler semigroup $P_t^{\mathbb{L}}$ on $\mathbb{C}^n$:
for $t \ge 0$ and $f : \mathbb{C}^n \to E$,
$$P_t^{\mathbb{L}} f(z) = \int f(e^{-t/2} z + \sqrt{1 - e^{-t}} w)\,d\gamma(w).$$ -/
def complexOUSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) : E :=
  ∫ w : Fin n → ℂ, f (Real.exp (-t / 2) • z + Real.sqrt (1 - Real.exp (-t)) • w)
    ∂(stdComplexGaussian n)

theorem complexOUSemigroup_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) :
    complexOUSemigroup t f z =
      ∫ w : Fin n → ℂ, f (Real.exp (-t / 2) • z + Real.sqrt (1 - Real.exp (-t)) • w)
        ∂(stdComplexGaussian n) :=
  rfl

lemma complexOUSemigroup_eq_ou {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) :
    complexOUSemigroup t f z = ∫ w : Fin n → ℂ, f (ouA t • z + ouB t • w) ∂(stdComplexGaussian n) :=
  rfl

@[simp]
theorem complexOUSemigroup_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) :
    complexOUSemigroup 0 f z = f z := by
  simp only [complexOUSemigroup_def, neg_zero, zero_div, Real.exp_zero, one_smul, sub_self,
    Real.sqrt_zero, zero_smul, add_zero, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]

@[simp]
theorem complexOUSemigroup_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (t : ℝ) (c : E) (z : Fin n → ℂ) :
    complexOUSemigroup t (fun _ ↦ c) z = c := by
  simp only [complexOUSemigroup_def, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]

theorem complexOUSemigroup_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) {f g : (Fin n → ℂ) → E} (z : Fin n → ℂ)
    (hf : Integrable (fun w ↦ f (Real.exp (-t / 2) • z + Real.sqrt (1 - Real.exp (-t)) • w))
      (stdComplexGaussian n))
    (hg : Integrable (fun w ↦ g (Real.exp (-t / 2) • z + Real.sqrt (1 - Real.exp (-t)) • w))
      (stdComplexGaussian n)) :
    complexOUSemigroup t (fun w ↦ f w + g w) z =
      complexOUSemigroup t f z + complexOUSemigroup t g z :=
  integral_add hf hg

theorem complexOUSemigroup_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t r : ℝ) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) :
    complexOUSemigroup t (fun w ↦ r • f w) z = r • complexOUSemigroup t f z :=
  integral_smul r _

theorem complexOUSemigroup_ofReal (t : ℝ) (f : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) :
    ((complexOUSemigroup t f z : ℝ) : ℂ) = complexOUSemigroup t (fun w ↦ (f w : ℂ)) z := by
  rw [complexOUSemigroup_def, complexOUSemigroup_def]
  exact (integral_complex_ofReal (μ := stdComplexGaussian n)
    (f := fun w ↦ f (Real.exp (-t / 2) • z + Real.sqrt (1 - Real.exp (-t)) • w))).symm

/-- Circular symmetry is preserved by $P_t^{\mathbb{L}}$. -/
theorem IsCircularSymmetric.complexOUSemigroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) {f : (Fin n → ℂ) → E}
    (hf : IsCircularSymmetric f) :
    IsCircularSymmetric (Papers.arxiv_2304_12970.complexOUSemigroup t f) := by
  intro θ hθ z
  let u : ℂ := Complex.exp (θ * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu0 : u ≠ 0 := by intro h0; simp [h0] at hu
  let e : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ) :=
    { toFun := fun w : Fin n → ℂ ↦ u • w
      map_add' := fun a b ↦ smul_add u a b
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply]
        exact smul_comm u r a
      invFun := fun w : Fin n → ℂ ↦ u⁻¹ • w
      left_inv := fun w ↦ by simp [smul_smul, inv_mul_cancel₀ hu0]
      right_inv := fun w ↦ by simp [smul_smul, mul_inv_cancel₀ hu0]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hmp : MeasurePreserving e (stdComplexGaussian n) (stdComplexGaussian n) :=
    ⟨e.continuous.measurable, stdComplexGaussian_map_unit_smul n hu⟩
  rw [Papers.arxiv_2304_12970.complexOUSemigroup_eq_ou,
    Papers.arxiv_2304_12970.complexOUSemigroup_eq_ou]
  have h1 : (fun w : Fin n → ℂ ↦ f (ouA t • (u • z) + ouB t • w)) =
      fun w ↦ f (u • (ouA t • z + ouB t • (u⁻¹ • w))) := funext fun w ↦ by
    congr 1; ext k
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    calc (ouA t : ℂ) * (u * z k) + (ouB t : ℂ) * w k
        = (ouA t : ℂ) * (u * z k) + (ouB t : ℂ) * ((u * u⁻¹) * w k) := by
            rw [mul_inv_cancel₀ hu0, one_mul]
      _ = u * ((ouA t : ℂ) * z k + (ouB t : ℂ) * (u⁻¹ * w k)) := by ring
  have h2 : (fun w : Fin n → ℂ ↦ f (u • (ouA t • z + ouB t • (u⁻¹ • w)))) =
      fun w ↦ f (ouA t • z + ouB t • (u⁻¹ • w)) := funext fun w ↦ hf θ hθ _
  have heq : (fun w : Fin n → ℂ ↦ f (ouA t • (u • z) + ouB t • w)) =
      (fun w : Fin n → ℂ ↦ f (ouA t • z + ouB t • w)) ∘ (e.symm : (Fin n → ℂ) → (Fin n → ℂ)) :=
    h1.trans h2
  have hmp_symm : MeasurePreserving e.symm (stdComplexGaussian n) (stdComplexGaussian n) :=
    hmp.symm e.toHomeomorph.toMeasurableEquiv
  rw [heq]
  exact hmp_symm.integral_comp e.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
    (fun w ↦ f (ouA t • z + ouB t • w))

end SemigroupDef

/-! ### 3. Sub-Gaussian Semigroup Bounds, Higher Spatial Derivatives, and Time Generator -/

section SemigroupAnalysis

variable {n : ℕ}

lemma sum_norm_sq_linear_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z w : Fin n → ℂ) :
    ∑ j : Fin n, ‖a • z j + b • w j‖ ^ 2 ≤
      2 * (a ^ 2 * ∑ j : Fin n, ‖z j‖ ^ 2 + b ^ 2 * ∑ j : Fin n, ‖w j‖ ^ 2) := by
  have hterm (j : Fin n) : ‖a • z j + b • w j‖ ^ 2 ≤
      2 * (a ^ 2 * ‖z j‖ ^ 2 + b ^ 2 * ‖w j‖ ^ 2) := by
    have htri : ‖a • z j + b • w j‖ ≤ a * ‖z j‖ + b * ‖w j‖ := by
      calc ‖a • z j + b • w j‖
          ≤ ‖a • z j‖ + ‖b • w j‖ := norm_add_le _ _
        _ = a * ‖z j‖ + b * ‖w j‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • z j + b • w j‖ ^ 2 ≤ (a * ‖z j‖ + b * ‖w j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (a * ‖z j‖ - b * ‖w j‖)]
  calc ∑ j : Fin n, ‖a • z j + b • w j‖ ^ 2
      ≤ ∑ j : Fin n, (2 * (a ^ 2 * ‖z j‖ ^ 2 + b ^ 2 * ‖w j‖ ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 2 * (a ^ 2 * ∑ j : Fin n, ‖z j‖ ^ 2 + b ^ 2 * ∑ j : Fin n, ‖w j‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma sum_norm_sq_linear_comb_sharp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z w : Fin n → ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ∑ j : Fin n, ‖a • z j + b • w j‖ ^ 2 ≤
      (1 + δ) * a ^ 2 * ∑ j : Fin n, ‖z j‖ ^ 2 +
        (1 + δ⁻¹) * b ^ 2 * ∑ j : Fin n, ‖w j‖ ^ 2 := by
  have hterm (j : Fin n) : ‖a • z j + b • w j‖ ^ 2 ≤
      (1 + δ) * a ^ 2 * ‖z j‖ ^ 2 + (1 + δ⁻¹) * b ^ 2 * ‖w j‖ ^ 2 := by
    have htri : ‖a • z j + b • w j‖ ≤ a * ‖z j‖ + b * ‖w j‖ := by
      calc ‖a • z j + b • w j‖
          ≤ ‖a • z j‖ + ‖b • w j‖ := norm_add_le _ _
        _ = a * ‖z j‖ + b * ‖w j‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • z j + b • w j‖ ^ 2 ≤ (a * ‖z j‖ + b * ‖w j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcross : 2 * (a * ‖z j‖) * (b * ‖w j‖) ≤
        δ * (a * ‖z j‖) ^ 2 + δ⁻¹ * (b * ‖w j‖) ^ 2 := by
      have hsq' : 0 ≤ (Real.sqrt δ * (a * ‖z j‖) - (Real.sqrt δ)⁻¹ * (b * ‖w j‖)) ^ 2 :=
        sq_nonneg _
      have hsq_r : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have hinv_r : (Real.sqrt δ)⁻¹ ^ 2 = δ⁻¹ := by
        rw [inv_pow, hsq_r]
      have hcan : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.2 hδ).ne'
      nlinarith
    nlinarith
  calc ∑ j : Fin n, ‖a • z j + b • w j‖ ^ 2
      ≤ ∑ j : Fin n, ((1 + δ) * a ^ 2 * ‖z j‖ ^ 2 + (1 + δ⁻¹) * b ^ 2 * ‖w j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (1 + δ) * a ^ 2 * ∑ j : Fin n, ‖z j‖ ^ 2 +
          (1 + δ⁻¹) * b ^ 2 * ∑ j : Fin n, ‖w j‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma exp_subgaussian_uniform_bound_on_compact {E : Type*} [NormedAddCommGroup E]
    {g : (Fin n → ℂ) → E} (hg : HasSubgaussianBound g)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∃ r : ℝ, 0 < r ∧ ∃ cw : ℝ, 0 ≤ cw ∧ cw < 1 ∧
      ∃ C₁ c₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ c₁ ∧ c₁ < 1 / 2 ∧
        ∀ t ∈ Icc (max 0 (t₀ - r)) (t₀ + r), ∀ z w : Fin n → ℂ,
          ‖g (ouA t • z + ouB t • w)‖ ≤
            C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) *
              Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2) := by
  obtain ⟨C, c, hC, hc0, hc, hgb⟩ := hg
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · refine ⟨1, zero_lt_one, 0, le_rfl, zero_lt_one,
      C, 0, hC, le_rfl, by norm_num, fun t _ z w ↦ ?_⟩
    simpa using hgb (ouA t • z + ouB t • w)
  · rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
    · let δ : ℝ := (1 / 2 - c) / (2 * c)
      have hδ : 0 < δ := div_pos (by linarith) (by positivity)
      let c₁ : ℝ := (1 + δ) * c
      have hc₁0 : 0 ≤ c₁ := by positivity
      have hc₁ : c₁ < 1 / 2 := by
        have : c₁ = c + (1 / 2 - c) / 2 := by dsimp [c₁, δ]; field_simp [hc_pos.ne']
        linarith
      let cw : ℝ := 1 / 2
      have hcw0 : 0 ≤ cw := by norm_num
      have hcw_lt : cw < 1 := by norm_num
      let r : ℝ := (2 * ((1 + δ⁻¹) * c))⁻¹
      have hr : 0 < r := inv_pos.2 (by positivity)
      refine ⟨r, hr, cw, hcw0, hcw_lt, C, c₁, hC, hc₁0, hc₁, fun t ht z w ↦ ?_⟩
      have ht0 : 0 ≤ t := (le_max_left (0 : ℝ) (0 - r)).trans ht.1
      have htr : t ≤ r := ht.2.trans (by linarith)
      have hB2 : ouB t ^ 2 ≤ t := by
        rw [ouB_sq ht0]
        linarith [Real.add_one_le_exp (-t)]
      have hcw_le : (1 + δ⁻¹) * c * ouB t ^ 2 ≤ cw := by
        calc (1 + δ⁻¹) * c * ouB t ^ 2
            ≤ (1 + δ⁻¹) * c * t := mul_le_mul_of_nonneg_left hB2 (by positivity)
          _ ≤ (1 + δ⁻¹) * c * r := mul_le_mul_of_nonneg_left htr (by positivity)
          _ = 1 / 2 := by dsimp [r]; field_simp [(by positivity : (1 + δ⁻¹) * c ≠ 0)]
      have hca_le : (1 + δ) * c * ouA t ^ 2 ≤ c₁ := by
        have ha2 : ouA t ^ 2 ≤ 1 := by
          have h1 := ouA_le_one ht0
          nlinarith [ouA_pos t]
        exact mul_le_of_le_one_right (by positivity) ha2
      have hsum := sum_norm_sq_linear_comb_sharp (ouA_pos t).le (ouB_nonneg t) z w δ hδ
      have hpow : c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2 ≤
          c₁ * ∑ j : Fin n, ‖z j‖ ^ 2 + cw * ∑ j : Fin n, ‖w j‖ ^ 2 := by
        have hsum_z : 0 ≤ ∑ j : Fin n, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsum_w : 0 ≤ ∑ j : Fin n, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        calc c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2
            ≤ c * ((1 + δ) * ouA t ^ 2 * ∑ j, ‖z j‖ ^ 2 +
                (1 + δ⁻¹) * ouB t ^ 2 * ∑ j, ‖w j‖ ^ 2) := mul_le_mul_of_nonneg_left hsum hc0
          _ = ((1 + δ) * c * ouA t ^ 2) * ∑ j, ‖z j‖ ^ 2 +
                ((1 + δ⁻¹) * c * ouB t ^ 2) * ∑ j, ‖w j‖ ^ 2 := by ring
          _ ≤ c₁ * ∑ j, ‖z j‖ ^ 2 + cw * ∑ j, ‖w j‖ ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_right hca_le hsum_z)
                  (mul_le_mul_of_nonneg_right hcw_le hsum_w)
      calc ‖g (ouA t • z + ouB t • w)‖
          ≤ C * Real.exp (c * ∑ j : Fin n, ‖(ouA t • z + ouB t • w) j‖ ^ 2) :=
            hgb (ouA t • z + ouB t • w)
        _ = C * Real.exp (c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2) := rfl
        _ ≤ C * Real.exp (c₁ * ∑ j, ‖z j‖ ^ 2 + cw * ∑ j, ‖w j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hpow) hC
        _ = C * Real.exp (c₁ * ∑ j, ‖z j‖ ^ 2) * Real.exp (cw * ∑ j, ‖w j‖ ^ 2) := by
            rw [Real.exp_add]; ring
    · let δ : ℝ := ouB t₀ ^ 2 / ouA t₀ ^ 2
      have hA0 : 0 < ouA t₀ ^ 2 := sq_pos_of_pos (ouA_pos t₀)
      have hB0 : 0 < ouB t₀ ^ 2 := sq_pos_of_pos (ouB_pos ht₀_pos)
      have hδ : 0 < δ := div_pos hB0 hA0
      let mid : ℝ := (c + 1 / 2) / 2
      have hcmid : c < mid := by dsimp [mid]; linarith
      have hmid_lt : mid < 1 / 2 := by dsimp [mid]; linarith
      have hmid_pos : 0 < mid := lt_trans hc_pos hcmid
      have hcont_z : Continuous (fun t : ℝ ↦ (1 + δ) * c * ouA t ^ 2) :=
        continuous_const.mul (continuous_ouA.pow 2)
      have hval_z : (1 + δ) * c * ouA t₀ ^ 2 = c := by
        dsimp [δ]
        have heq : (1 + ouB t₀ ^ 2 / ouA t₀ ^ 2) * ouA t₀ ^ 2 = ouA t₀ ^ 2 + ouB t₀ ^ 2 := by
          field_simp [(ouA_pos t₀).ne']
        calc (1 + ouB t₀ ^ 2 / ouA t₀ ^ 2) * c * ouA t₀ ^ 2
            = c * ((1 + ouB t₀ ^ 2 / ouA t₀ ^ 2) * ouA t₀ ^ 2) := by ring
          _ = c * (ouA t₀ ^ 2 + ouB t₀ ^ 2) := by rw [heq]
          _ = c := by rw [ouA_sq_add_ouB_sq ht₀_pos.le, mul_one]
      have hcont_w : Continuous (fun t : ℝ ↦ (1 + δ⁻¹) * c * ouB t ^ 2) :=
        continuous_const.mul (continuous_ouB.pow 2)
      have hval_w : (1 + δ⁻¹) * c * ouB t₀ ^ 2 = c := by
        dsimp [δ]
        have heq : (1 + (ouB t₀ ^ 2 / ouA t₀ ^ 2)⁻¹) * ouB t₀ ^ 2 = ouB t₀ ^ 2 + ouA t₀ ^ 2 := by
          field_simp [(ouA_pos t₀).ne', (ouB_pos ht₀_pos).ne']
        calc (1 + (ouB t₀ ^ 2 / ouA t₀ ^ 2)⁻¹) * c * ouB t₀ ^ 2
            = c * ((1 + (ouB t₀ ^ 2 / ouA t₀ ^ 2)⁻¹) * ouB t₀ ^ 2) := by ring
          _ = c * (ouB t₀ ^ 2 + ouA t₀ ^ 2) := by rw [heq]
          _ = c := by rw [add_comm, ouA_sq_add_ouB_sq ht₀_pos.le, mul_one]
      have hnhds : ∀ᶠ t in 𝓝 t₀,
          (1 + δ) * c * ouA t ^ 2 < mid ∧ (1 + δ⁻¹) * c * ouB t ^ 2 < mid := by
        have hz_ev : ∀ᶠ t in 𝓝 t₀, (1 + δ) * c * ouA t ^ 2 < mid :=
          (hcont_z.continuousAt.tendsto (x := t₀)).eventually
            (Iio_mem_nhds (by simpa [hval_z] using hcmid))
        have hw_ev : ∀ᶠ t in 𝓝 t₀, (1 + δ⁻¹) * c * ouB t ^ 2 < mid :=
          (hcont_w.continuousAt.tendsto (x := t₀)).eventually
            (Iio_mem_nhds (by simpa [hval_w] using hcmid))
        exact hz_ev.and hw_ev
      obtain ⟨r, hr, hr_mem⟩ := Metric.eventually_nhds_iff.1 hnhds
      let r₁ : ℝ := min (r / 2) t₀
      have hr₁ : 0 < r₁ := lt_min (half_pos hr) ht₀_pos
      refine ⟨r₁, hr₁, mid, hmid_pos.le, by linarith,
        C, mid, hC, hmid_pos.le, hmid_lt, fun t ht z w ↦ ?_⟩
      have hdist : dist t t₀ < r := by
        rw [Real.dist_eq, abs_lt]
        have hlo : t₀ - r₁ ≤ t := (le_max_right (0 : ℝ) (t₀ - r₁)).trans ht.1
        have hr1_le : r₁ ≤ r / 2 := min_le_left _ _
        constructor <;> linarith [ht.2]
      have hbd := hr_mem hdist
      have hsum := sum_norm_sq_linear_comb_sharp (ouA_pos t).le (ouB_nonneg t) z w δ hδ
      have hpow : c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2 ≤
          mid * ∑ j : Fin n, ‖z j‖ ^ 2 + mid * ∑ j : Fin n, ‖w j‖ ^ 2 := by
        have hsum_z : 0 ≤ ∑ j : Fin n, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsum_w : 0 ≤ ∑ j : Fin n, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        calc c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2
            ≤ c * ((1 + δ) * ouA t ^ 2 * ∑ j, ‖z j‖ ^ 2 +
                (1 + δ⁻¹) * ouB t ^ 2 * ∑ j, ‖w j‖ ^ 2) := mul_le_mul_of_nonneg_left hsum hc0
          _ = ((1 + δ) * c * ouA t ^ 2) * ∑ j, ‖z j‖ ^ 2 +
                ((1 + δ⁻¹) * c * ouB t ^ 2) * ∑ j, ‖w j‖ ^ 2 := by ring
          _ ≤ mid * ∑ j, ‖z j‖ ^ 2 + mid * ∑ j, ‖w j‖ ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_right hbd.1.le hsum_z)
                  (mul_le_mul_of_nonneg_right hbd.2.le hsum_w)
      calc ‖g (ouA t • z + ouB t • w)‖
          ≤ C * Real.exp (c * ∑ j : Fin n, ‖(ouA t • z + ouB t • w) j‖ ^ 2) :=
            hgb (ouA t • z + ouB t • w)
        _ = C * Real.exp (c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2) := rfl
        _ ≤ C * Real.exp (mid * ∑ j, ‖z j‖ ^ 2 + mid * ∑ j, ‖w j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hpow) hC
        _ = C * Real.exp (mid * ∑ j, ‖z j‖ ^ 2) * Real.exp (mid * ∑ j, ‖w j‖ ^ 2) := by
            rw [Real.exp_add]; ring

lemma integrable_section_of_hasSubgaussianBound {E : Type*} [NormedAddCommGroup E]
    {g : (Fin n → ℂ) → E} (hg_meas : Continuous g) (hg : HasSubgaussianBound g)
    {t : ℝ} (ht : 0 ≤ t) (z : Fin n → ℂ) :
    Integrable (fun w : Fin n → ℂ ↦ g (ouA t • z + ouB t • w)) (stdComplexGaussian n) := by
  obtain ⟨r, _, cw, _, hcw_lt, C₁, c₁, _, _, _, hdom⟩ :=
    exp_subgaussian_uniform_bound_on_compact hg ht
  have ht_mem : t ∈ Icc (max (0 : ℝ) (t - r)) (t + r) :=
    ⟨max_le ht (by linarith), by linarith⟩
  have hM_int : Integrable (fun w : Fin n → ℂ ↦ Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2))
      (stdComplexGaussian n) := integrable_exp_mul_sum_norm_sq_std hcw_lt
  refine (hM_int.const_mul (C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2))).mono'
    (hg_meas.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  exact hdom t ht_mem z w

private lemma hasSubgaussianBound_complexOUSemigroup_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : (Fin n → ℂ) → E} (hg : HasSubgaussianBound g)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∃ r : ℝ, 0 < r ∧ ∃ C₁ c₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ c₁ ∧ c₁ < 1 / 2 ∧
      ∀ t ∈ Icc (max 0 (t₀ - r)) (t₀ + r), ∀ z : Fin n → ℂ,
        ‖complexOUSemigroup t g z‖ ≤ C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
  obtain ⟨r, hr, cw, _, hcw_lt, C₁, c₁, hC₁, hc₁0, hc₁, hdom⟩ :=
    exp_subgaussian_uniform_bound_on_compact hg ht₀
  let M_w : (Fin n → ℂ) → ℝ := fun w ↦ Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2)
  have hM_int : Integrable M_w (stdComplexGaussian n) := integrable_exp_mul_sum_norm_sq_std hcw_lt
  let I_w : ℝ := ∫ w : Fin n → ℂ, M_w w ∂(stdComplexGaussian n)
  have hI_nn : 0 ≤ I_w := integral_nonneg fun w ↦ Real.exp_nonneg _
  refine ⟨r, hr, C₁ * I_w, c₁, mul_nonneg hC₁ hI_nn, hc₁0, hc₁, fun t ht z ↦ ?_⟩
  have hM_norm_int : Integrable (fun w : Fin n → ℂ ↦
      C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) * M_w w) (stdComplexGaussian n) :=
    hM_int.const_mul _
  rw [complexOUSemigroup_eq_ou]
  calc ‖∫ w : Fin n → ℂ, g (ouA t • z + ouB t • w) ∂(stdComplexGaussian n)‖
      ≤ ∫ w : Fin n → ℂ, ‖g (ouA t • z + ouB t • w)‖ ∂(stdComplexGaussian n) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : Fin n → ℂ, C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) * M_w w
          ∂(stdComplexGaussian n) := by
        by_cases hint : Integrable (fun w : Fin n → ℂ ↦ ‖g (ouA t • z + ouB t • w)‖)
            (stdComplexGaussian n)
        · exact integral_mono hint hM_norm_int fun w ↦ hdom t ht z w
        · rw [integral_undef hint]
          exact integral_nonneg fun w ↦ mul_nonneg (mul_nonneg hC₁ (Real.exp_nonneg _))
            (Real.exp_nonneg _)
    _ = (C₁ * I_w) * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
        rw [integral_const_mul]
        dsimp [I_w]
        ring

theorem hasSubgaussianBound_complexOUSemigroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : (Fin n → ℂ) → E} (hg : HasSubgaussianBound g)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSubgaussianBound (complexOUSemigroup t g) := by
  obtain ⟨r, _, C₁, c₁, hC₁, hc₁0, hc₁, hbd⟩ := hasSubgaussianBound_complexOUSemigroup_aux hg ht
  exact ⟨C₁, c₁, hC₁, hc₁0, hc₁, hbd t ⟨max_le ht (by linarith), by linarith⟩⟩

private lemma hasFDerivAt_complexOUSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → ℂ) → E}
    (hg_diff : ContDiff ℝ 1 g)
    (hg_sub : HasSubgaussianBound g) (hg'_sub : HasSubgaussianBound (fderiv ℝ g))
    {t : ℝ} (ht : 0 ≤ t) (z : Fin n → ℂ) :
    HasFDerivAt (complexOUSemigroup t g)
      ((ouA t : ℝ) • complexOUSemigroup t (fderiv ℝ g) z) z := by
  let a : ℝ := ouA t
  let b : ℝ := ouB t
  let F : (Fin n → ℂ) → (Fin n → ℂ) → E := fun x w ↦ g (a • x + b • w)
  let F' : (Fin n → ℂ) → (Fin n → ℂ) → ((Fin n → ℂ) →L[ℝ] E) :=
    fun x w ↦ a • fderiv ℝ g (a • x + b • w)
  obtain ⟨r, hr, cw, _, hcw_lt, C₁, c₁, hC₁, hc₁0, hc₁, hdom⟩ :=
    exp_subgaussian_uniform_bound_on_compact hg'_sub ht
  let M_w : (Fin n → ℂ) → ℝ := fun w ↦ Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2)
  have hM_int : Integrable M_w (stdComplexGaussian n) := integrable_exp_mul_sum_norm_sq_std hcw_lt
  have ht_mem : t ∈ Icc (max (0 : ℝ) (t - r)) (t + r) :=
    ⟨max_le ht (by linarith), by linarith⟩
  let R : ℝ := ‖z‖ + 1
  let bound : (Fin n → ℂ) → ℝ :=
    fun w ↦ |a| * (C₁ * Real.exp (c₁ * (n : ℝ) * R ^ 2)) * M_w w
  have hbound_int : Integrable bound (stdComplexGaussian n) :=
    hM_int.const_mul _
  have hF_meas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) (stdComplexGaussian n) :=
    Eventually.of_forall fun x ↦ (hg_diff.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F z) (stdComplexGaussian n) :=
    integrable_section_of_hasSubgaussianBound hg_diff.continuous hg_sub ht z
  have hf'_cont : Continuous (fderiv ℝ g) := hg_diff.continuous_fderiv one_ne_zero
  have hF'_meas : AEStronglyMeasurable (F' z) (stdComplexGaussian n) :=
    (hf'_cont.comp (by fun_prop)).const_smul a |>.aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂(stdComplexGaussian n), ∀ x ∈ ball z 1, ‖F' x w‖ ≤ bound w := by
    refine ae_of_all _ fun w x hx ↦ ?_
    have hxR : ‖x‖ ≤ R := by
      have h1 : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
      have h2 : ‖x - z‖ < 1 := mem_ball_iff_norm.1 hx
      dsimp [R]; linarith
    have hsum_le : ∑ j : Fin n, ‖x j‖ ^ 2 ≤ (n : ℝ) * R ^ 2 := by
      calc ∑ j : Fin n, ‖x j‖ ^ 2
          ≤ ∑ _ : Fin n, R ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hj : ‖x j‖ ≤ R := (norm_le_pi_norm x j).trans hxR
            exact pow_le_pow_left₀ (norm_nonneg _) hj 2
        _ = (n : ℝ) * R ^ 2 := by simp
    have hexp_le : Real.exp (c₁ * ∑ j : Fin n, ‖x j‖ ^ 2) ≤
        Real.exp (c₁ * (n : ℝ) * R ^ 2) := by
      rw [mul_assoc]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum_le hc₁0)
    have hmw := hdom t ht_mem x w
    dsimp [F', bound, M_w]
    rw [norm_smul, Real.norm_eq_abs]
    calc |a| * ‖fderiv ℝ g (a • x + b • w)‖
        ≤ |a| * (C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖x j‖ ^ 2) *
            Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hmw (abs_nonneg a)
      _ ≤ |a| * (C₁ * Real.exp (c₁ * (n : ℝ) * R ^ 2) *
            Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC₁)
              (Real.exp_nonneg _))
            (abs_nonneg a)
      _ = |a| * (C₁ * Real.exp (c₁ * (n : ℝ) * R ^ 2)) *
            Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2) := by ring
  have h_diff : ∀ᵐ w ∂(stdComplexGaussian n), ∀ x ∈ ball z 1, HasFDerivAt (F · w) (F' x w) x := by
    refine ae_of_all _ fun w x _ ↦ ?_
    have hg_at : HasFDerivAt g (fderiv ℝ g (a • x + b • w)) (a • x + b • w) :=
      (hg_diff.differentiable one_ne_zero _).hasFDerivAt
    have haff : HasFDerivAt (fun y : Fin n → ℂ ↦ a • y + b • w)
        (a • (1 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))) x := by
      have h1 : HasFDerivAt (fun y : Fin n → ℂ ↦ a • y)
          (a • (1 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))) x :=
        (hasFDerivAt_id x).const_smul a
      simpa using h1.add_const (b • w)
    have hcomp := hg_at.comp x haff
    refine hcomp.congr_fderiv ?_
    ext v; dsimp [F']; simp
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hcomm : ∫ w : Fin n → ℂ, F' z w ∂(stdComplexGaussian n) =
      a • ∫ w : Fin n → ℂ, fderiv ℝ g (a • z + b • w) ∂(stdComplexGaussian n) := by
    dsimp [F']
    exact integral_smul a (fun w ↦ fderiv ℝ g (a • z + b • w))
  rwa [hcomm] at hres

private lemma contDiff_and_iteratedFDeriv_complexOUSemigroup_aux :
    ∀ k : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {t : ℝ} (_ht : 0 ≤ t) (g : (Fin n → ℂ) → E),
      ContDiff ℝ ∞ g → (∀ m : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ m g)) →
      ContDiff ℝ k (complexOUSemigroup t g) ∧
        iteratedFDeriv ℝ k (complexOUSemigroup t g) =
          fun z ↦ (ouA t ^ k : ℝ) • complexOUSemigroup t (iteratedFDeriv ℝ k g) z
  | 0, E, _, _, _, t, ht, g, hg_smooth, hg_sub => by
    have h0 : iteratedFDeriv ℝ 0 (complexOUSemigroup t g) =
        fun z ↦ (ouA t ^ 0 : ℝ) • complexOUSemigroup t (iteratedFDeriv ℝ 0 g) z := by
      ext z v
      have hcurry : (continuousMultilinearCurryFin0 ℝ (Fin n → ℂ) E).symm
          (complexOUSemigroup t g z) =
          complexOUSemigroup t (iteratedFDeriv ℝ 0 g) z := by
        let L : E →L[ℝ] ((Fin n → ℂ) [×0]→L[ℝ] E) :=
          (continuousMultilinearCurryFin0 ℝ (Fin n → ℂ) E).symm.toContinuousLinearEquiv
        have hg_int : Integrable (fun w ↦ g (ouA t • z + ouB t • w)) (stdComplexGaussian n) :=
          integrable_section_of_hasSubgaussianBound hg_smooth.continuous
            (HasSubgaussianBound.mono (hg_sub 0) fun y ↦ by rw [norm_iteratedFDeriv_zero]) ht z
        rw [complexOUSemigroup_eq_ou, complexOUSemigroup_eq_ou]
        calc L (∫ w : Fin n → ℂ, g (ouA t • z + ouB t • w) ∂(stdComplexGaussian n))
            = ∫ w, L (g (ouA t • z + ouB t • w)) ∂(stdComplexGaussian n) :=
              (L.integral_comp_comm hg_int).symm
          _ = ∫ w, iteratedFDeriv ℝ 0 g (ouA t • z + ouB t • w) ∂(stdComplexGaussian n) := by
              refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
              ext v'; simp [L]
      simp only [pow_zero, one_smul]
      rw [← hcurry]
      simp
    have hcont : Continuous (complexOUSemigroup t g) := by
      refine continuous_iff_continuousAt.2 fun z ↦ ?_
      have hg1 := hasFDerivAt_complexOUSemigroup (hg_smooth.of_le (by simp))
        (HasSubgaussianBound.mono (hg_sub 0) fun y ↦ by rw [norm_iteratedFDeriv_zero])
        (HasSubgaussianBound.mono (hg_sub 1) fun y ↦ by rw [norm_iteratedFDeriv_one]) ht z
      exact hg1.continuousAt
    exact ⟨contDiff_zero.2 hcont, h0⟩
  | k + 1, E, _, _, _, t, ht, g, hg_smooth, hg_sub => by
    have hg_sub0 : HasSubgaussianBound g :=
      HasSubgaussianBound.mono (hg_sub 0) fun y ↦ by rw [norm_iteratedFDeriv_zero]
    have hg_sub1 : HasSubgaussianBound (fderiv ℝ g) :=
      HasSubgaussianBound.mono (hg_sub 1) fun y ↦ by rw [norm_iteratedFDeriv_one]
    have hfderiv_eq : fderiv ℝ (complexOUSemigroup t g) =
        fun z ↦ ouA t • complexOUSemigroup t (fderiv ℝ g) z :=
      funext fun z ↦ (hasFDerivAt_complexOUSemigroup (hg_smooth.of_le (by simp))
        hg_sub0 hg_sub1 ht z).fderiv
    have hg'_smooth : ContDiff ℝ ∞ (fderiv ℝ g) := hg_smooth.fderiv_right (by simp)
    have hg'_sub : ∀ m : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ m (fderiv ℝ g)) := fun m ↦
      HasSubgaussianBound.mono (hg_sub (m + 1)) fun y ↦ norm_iteratedFDeriv_fderiv.le
    obtain ⟨ih_cd, ih_it⟩ := contDiff_and_iteratedFDeriv_complexOUSemigroup_aux k ht (fderiv ℝ g)
      hg'_smooth hg'_sub
    have hcd_succ : ContDiff ℝ (k + 1 : ℕ) (complexOUSemigroup t g) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun z ↦ (hasFDerivAt_complexOUSemigroup (hg_smooth.of_le (by simp))
        hg_sub0 hg_sub1 ht z).differentiableAt, by simp, ?_⟩
      rw [hfderiv_eq]
      exact ih_cd.const_smul (ouA t)
    refine ⟨hcd_succ, ?_⟩
    ext z v
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfderiv_eq]
    have h_smul_it : iteratedFDeriv ℝ k (fun y ↦ ouA t • complexOUSemigroup t (fderiv ℝ g) y) z =
        ouA t • iteratedFDeriv ℝ k (complexOUSemigroup t (fderiv ℝ g)) z := by
      change iteratedFDeriv ℝ k (ouA t • complexOUSemigroup t (fderiv ℝ g)) z = _
      exact iteratedFDeriv_const_smul_apply (ih_cd.contDiffAt (x := z))
    rw [h_smul_it, ih_it]
    let Cequiv : ((Fin n → ℂ) [×k]→L[ℝ] ((Fin n → ℂ) →L[ℝ] E)) →L[ℝ]
        ((Fin n → ℂ) [×(k + 1)]→L[ℝ] E) :=
      (continuousMultilinearCurryRightEquiv' ℝ k (Fin n → ℂ) E).symm.toContinuousLinearEquiv
    have hC_int : Integrable (fun w ↦ iteratedFDeriv ℝ k (fderiv ℝ g) (ouA t • z + ouB t • w))
        (stdComplexGaussian n) := by
      have hg'k_cont : Continuous (iteratedFDeriv ℝ k (fderiv ℝ g)) :=
        hg'_smooth.continuous_iteratedFDeriv (by simp)
      exact integrable_section_of_hasSubgaussianBound hg'k_cont (hg'_sub k) ht z
    have hC_comm : Cequiv (complexOUSemigroup t (iteratedFDeriv ℝ k (fderiv ℝ g)) z) =
        complexOUSemigroup t (fun y ↦ Cequiv (iteratedFDeriv ℝ k (fderiv ℝ g) y)) z :=
      (Cequiv.integral_comp_comm hC_int).symm
    have hC_eq : (fun y ↦ Cequiv (iteratedFDeriv ℝ k (fderiv ℝ g) y)) =
        iteratedFDeriv ℝ (k + 1) g := by
      ext y w
      simp [Cequiv, iteratedFDeriv_succ_apply_right]
    have hL_eval : (continuousMultilinearCurryRightEquiv' ℝ k (Fin n → ℂ) E).symm
        (ouA t • ((ouA t ^ k : ℝ) •
          complexOUSemigroup t (iteratedFDeriv ℝ k (fderiv ℝ g)) z)) v =
        Cequiv (ouA t • ((ouA t ^ k : ℝ) •
          complexOUSemigroup t (iteratedFDeriv ℝ k (fderiv ℝ g)) z)) v := rfl
    dsimp only
    rw [hL_eval, map_smul, map_smul, hC_comm, hC_eq]
    rw [smul_smul, ← pow_succ']

theorem contDiff_and_iteratedFDeriv_complexOUSemigroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (complexOUSemigroup t f) ∧
      ∀ k : ℕ, iteratedFDeriv ℝ k (complexOUSemigroup t f) =
        fun z ↦ (Real.exp (-t / 2) ^ k : ℝ) • complexOUSemigroup t (iteratedFDeriv ℝ k f) z := by
  have h1 : ∀ k : ℕ, ContDiff ℝ k (complexOUSemigroup t f) ∧
      iteratedFDeriv ℝ k (complexOUSemigroup t f) =
        fun z ↦ (ouA t ^ k : ℝ) • complexOUSemigroup t (iteratedFDeriv ℝ k f) z :=
    fun k ↦ contDiff_and_iteratedFDeriv_complexOUSemigroup_aux k ht f hf_smooth hf_sub
  refine ⟨contDiff_infty.2 fun k ↦ (h1 k).1, fun k ↦ (h1 k).2⟩

/-- Spatial $C^\infty$ smoothness of $P_t^{\mathbb{L}} f$ for $t \ge 0$ when $f$ is smooth with
sub-Gaussian derivatives of all orders. -/
theorem contDiff_complexOUSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (complexOUSemigroup t f) :=
  (contDiff_and_iteratedFDeriv_complexOUSemigroup hf_smooth hf_sub ht).1

/-- Preservation of `HasSubgaussianBound` for all iterated spatial Fréchet derivatives under
$P_t^{\mathbb{L}}$ ($t \ge 0$). -/
theorem hasSubgaussianBound_iteratedFDeriv_complexOUSemigroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    HasSubgaussianBound (iteratedFDeriv ℝ k (complexOUSemigroup t f)) := by
  rw [(contDiff_and_iteratedFDeriv_complexOUSemigroup hf_smooth hf_sub ht).2 k]
  exact (hasSubgaussianBound_complexOUSemigroup (hf_sub k) ht).const_smul (ouA t ^ k)

/-- Locally uniform-in-time sub-Gaussian bound for `iteratedFDeriv ℝ k (complexOUSemigroup t f)`
around any $t_0 \ge 0$. -/
theorem hasSubgaussianBound_iteratedFDeriv_uniform_complexOUSemigroup {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ C₁ c₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ c₁ ∧ c₁ < 1 / 2 ∧
      ∀ t ∈ Icc (max 0 (t₀ - r)) (t₀ + r), ∀ z : Fin n → ℂ,
        ‖iteratedFDeriv ℝ k (complexOUSemigroup t f) z‖ ≤
          C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
  obtain ⟨r, hr, C₁, c₁, hC₁, hc₁0, hc₁, hbd⟩ :=
    hasSubgaussianBound_complexOUSemigroup_aux (hf_sub k) ht₀
  refine ⟨r, hr, C₁, c₁, hC₁, hc₁0, hc₁, fun t ht z ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left (0 : ℝ) (t₀ - r)).trans ht.1
  rw [(contDiff_and_iteratedFDeriv_complexOUSemigroup hf_smooth hf_sub ht0).2 k]
  dsimp only
  change ‖ouA t ^ k • complexOUSemigroup t (iteratedFDeriv ℝ k f) z‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (ouA_pos t).le k)]
  have ha_le : ouA t ^ k ≤ 1 := pow_le_one₀ (ouA_pos t).le (ouA_le_one ht0)
  calc ouA t ^ k * ‖complexOUSemigroup t (iteratedFDeriv ℝ k f) z‖
      ≤ 1 * ‖complexOUSemigroup t (iteratedFDeriv ℝ k f) z‖ :=
        mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)
    _ ≤ C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
        simpa [one_mul] using hbd t ht z

/-- Plurisubharmonicity is preserved by $P_t^{\mathbb{L}}$ for smooth real-valued potentials with
sub-Gaussian derivatives of all orders. -/
theorem isPlurisubharmonicOn_complexOUSemigroup {f : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Set.univ)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    {t : ℝ} (ht : 0 ≤ t) :
    Complex.IsPlurisubharmonicOn (fun z ↦ ((complexOUSemigroup t f z : ℝ) : EReal)) Set.univ := by
  have hsmooth_t : ContDiff ℝ ∞ (complexOUSemigroup t f) :=
    contDiff_complexOUSemigroup hf_smooth hf_sub ht
  rw [Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
    (hsmooth_t.of_le (by simp)).contDiffOn]
  intro z _ v
  have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by simp)
  have hlevi_f : ∀ y : Fin n → ℂ, 0 ≤ (TauCeti.leviForm f y v v).re := by
    have hiff := (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg
      isOpen_univ hf_c2.contDiffOn).1 hf_psh
    exact fun y ↦ hiff y (Set.mem_univ y) v
  have hPt_eq := (contDiff_and_iteratedFDeriv_complexOUSemigroup hf_smooth hf_sub ht).2 2
  have hev1 : iteratedFDeriv ℝ 2 (complexOUSemigroup t f) z ![v, v] =
      ouA t ^ 2 * ∫ w, iteratedFDeriv ℝ 2 f (ouA t • z + ouB t • w) ![v, v]
        ∂(stdComplexGaussian n) := by
    rw [hPt_eq]
    dsimp only
    change (ouA t ^ 2 • complexOUSemigroup t (iteratedFDeriv ℝ 2 f) z) ![v, v] = _
    rw [smul_apply, smul_eq_mul]
    congr 1
    let L : ((Fin n → ℂ) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Fin n → ℂ) ℝ ![v, v]
    have hint : Integrable (fun w ↦ iteratedFDeriv ℝ 2 f (ouA t • z + ouB t • w))
        (stdComplexGaussian n) :=
      integrable_section_of_hasSubgaussianBound
        (hf_smooth.continuous_iteratedFDeriv (by simp)) (hf_sub 2) ht z
    exact (L.integral_comp_comm hint).symm
  have hev2 : iteratedFDeriv ℝ 2 (complexOUSemigroup t f) z ![Complex.I • v, Complex.I • v] =
      ouA t ^ 2 * ∫ w, iteratedFDeriv ℝ 2 f (ouA t • z + ouB t • w)
        ![Complex.I • v, Complex.I • v] ∂(stdComplexGaussian n) := by
    rw [hPt_eq]
    dsimp only
    change (ouA t ^ 2 • complexOUSemigroup t (iteratedFDeriv ℝ 2 f) z)
      ![Complex.I • v, Complex.I • v] = _
    rw [smul_apply, smul_eq_mul]
    congr 1
    let L : ((Fin n → ℂ) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Fin n → ℂ) ℝ
        ![Complex.I • v, Complex.I • v]
    have hint : Integrable (fun w ↦ iteratedFDeriv ℝ 2 f (ouA t • z + ouB t • w))
        (stdComplexGaussian n) :=
      integrable_section_of_hasSubgaussianBound
        (hf_smooth.continuous_iteratedFDeriv (by simp)) (hf_sub 2) ht z
    exact (L.integral_comp_comm hint).symm
  have hint_v : Integrable
      (fun w ↦ fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) v v)
      (stdComplexGaussian n) := by
    have h1 := integrable_section_of_hasSubgaussianBound
      (hf_smooth.continuous_iteratedFDeriv (by simp)) (hf_sub 2) ht z
    have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Fin n → ℂ) ℝ
      ![v, v]).integrable_comp h1
    refine hcomp.congr (ae_of_all _ fun w ↦ ?_)
    simp [iteratedFDeriv_two_apply]
  have hint_iv : Integrable
      (fun w ↦ fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (Complex.I • v) (Complex.I • v))
      (stdComplexGaussian n) := by
    have h1 := integrable_section_of_hasSubgaussianBound
      (hf_smooth.continuous_iteratedFDeriv (by simp)) (hf_sub 2) ht z
    have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Fin n → ℂ) ℝ
      ![Complex.I • v, Complex.I • v]).integrable_comp h1
    refine hcomp.congr (ae_of_all _ fun w ↦ ?_)
    simp [iteratedFDeriv_two_apply]
  have hlevi_pt : (TauCeti.leviForm (complexOUSemigroup t f) z v v).re =
      (ouA t ^ 2 / 4) * ∫ w,
        (fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) v v +
         fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (Complex.I • v) (Complex.I • v))
        ∂(stdComplexGaussian n) := by
    rw [TauCeti.leviForm_def, LinearMap.BilinForm.re_leviForm_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply]
    have h1' : fderiv ℝ (fderiv ℝ (complexOUSemigroup t f)) z v v =
        iteratedFDeriv ℝ 2 (complexOUSemigroup t f) z ![v, v] :=
      (iteratedFDeriv_two_apply (complexOUSemigroup t f) z ![v, v]).symm
    have h2' : fderiv ℝ (fderiv ℝ (complexOUSemigroup t f)) z (Complex.I • v) (Complex.I • v) =
        iteratedFDeriv ℝ 2 (complexOUSemigroup t f) z ![Complex.I • v, Complex.I • v] :=
      (iteratedFDeriv_two_apply (complexOUSemigroup t f) z
        ![Complex.I • v, Complex.I • v]).symm
    rw [h1', h2', hev1, hev2]
    have heq1 : (fun w ↦ iteratedFDeriv ℝ 2 f (ouA t • z + ouB t • w) ![v, v]) =
        fun w ↦ fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) v v :=
      funext fun w ↦ iteratedFDeriv_two_apply f _ ![v, v]
    have heq2 : (fun w ↦ iteratedFDeriv ℝ 2 f (ouA t • z + ouB t • w)
        ![Complex.I • v, Complex.I • v]) =
        fun w ↦ fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (Complex.I • v) (Complex.I • v) :=
      funext fun w ↦ iteratedFDeriv_two_apply f _ ![Complex.I • v, Complex.I • v]
    rw [heq1, heq2, integral_add hint_v hint_iv]
    ring
  rw [hlevi_pt]
  refine mul_nonneg (by positivity) (integral_nonneg fun w ↦ ?_)
  simp only [Pi.zero_apply]
  have hpos := hlevi_f (ouA t • z + ouB t • w)
  rw [TauCeti.leviForm_def, LinearMap.BilinForm.re_leviForm_apply,
    ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply] at hpos
  linarith

lemma integrable_norm_mul_exp_sub_one {cw : ℝ} (hcw : cw < 1) (c₀ c₁ : ℝ) :
    Integrable (fun w : Fin n → ℂ ↦
      (c₀ + c₁ * ‖w‖) * Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2)) (stdComplexGaussian n) := by
  let η : ℝ := (1 - cw) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let K : ℝ := (n + 1 : ℝ) * max 1 (η⁻¹)
  have hK : 0 < K := by positivity
  have hpow : ∀ w : Fin n → ℂ, (1 + ∑ j : Fin n, ‖w j‖) ≤
      K * Real.exp (η * ∑ j : Fin n, ‖w j‖ ^ 2) := fun w ↦ by
    let T : ℝ := ∑ j : Fin n, ‖w j‖ ^ 2
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_le : 1 + ∑ j : Fin n, ‖w j‖ ≤ (n + 1 : ℝ) * (1 + T) := by
      have hcoord : ∑ j : Fin n, ‖w j‖ ≤ ∑ j : Fin n, (1 + ‖w j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (‖w j‖ - 1)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        at hcoord
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h1T : 1 + T ≤ max 1 (η⁻¹) * (1 + η * T) := by
      have h1 : (1 : ℝ) ≤ max 1 (η⁻¹) := le_max_left _ _
      have h2 : η⁻¹ ≤ max 1 (η⁻¹) := le_max_right _ _
      have hge1 : 1 ≤ max 1 (η⁻¹) * η := by
        have : η⁻¹ * η = 1 := inv_mul_cancel₀ hη.ne'
        nlinarith [hη]
      nlinarith
    calc 1 + ∑ j : Fin n, ‖w j‖ ≤ (n + 1 : ℝ) * (1 + T) := hsum_le
      _ ≤ (n + 1 : ℝ) * (max 1 (η⁻¹) * (1 + η * T)) :=
          mul_le_mul_of_nonneg_left h1T (by positivity)
      _ = K * (1 + η * T) := by ring
      _ ≤ K * Real.exp (η * T) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (η * T)]) hK.le
  have hdom : Integrable (fun w : Fin n → ℂ ↦
      ((|c₀| + |c₁|) * K) * Real.exp ((cw + η) * ∑ j : Fin n, ‖w j‖ ^ 2))
      (stdComplexGaussian n) :=
    (integrable_exp_mul_sum_norm_sq_std (by dsimp [η]; linarith)).const_mul _
  refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  have hnorm_w : ‖w‖ ≤ 1 + ∑ j : Fin n, ‖w j‖ := by
    have h1 : ‖w‖ ≤ ∑ j : Fin n, ‖w j‖ := by
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      intro j
      exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (w i)) (Finset.mem_univ j)
    linarith
  have hlin : |c₀ + c₁ * ‖w‖| ≤ (|c₀| + |c₁|) * (1 + ∑ j : Fin n, ‖w j‖) := by
    have h1 : |c₀ + c₁ * ‖w‖| ≤ |c₀| + |c₁| * ‖w‖ := by
      calc |c₀ + c₁ * ‖w‖| ≤ |c₀| + |c₁ * ‖w‖| := abs_add_le _ _
        _ = |c₀| + |c₁| * ‖w‖ := by rw [abs_mul, abs_of_nonneg (norm_nonneg w)]
    have h2 : |c₀| ≤ |c₀| * (1 + ∑ j : Fin n, ‖w j‖) :=
      le_mul_of_one_le_right (abs_nonneg _)
        (by linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (w j))])
    have h3 : |c₁| * ‖w‖ ≤ |c₁| * (1 + ∑ j : Fin n, ‖w j‖) :=
      mul_le_mul_of_nonneg_left hnorm_w (abs_nonneg _)
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |c₀ + c₁ * ‖w‖| * Real.exp (cw * ∑ j, ‖w j‖ ^ 2)
      ≤ ((|c₀| + |c₁|) * (K * Real.exp (η * ∑ j, ‖w j‖ ^ 2))) *
          Real.exp (cw * ∑ j, ‖w j‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right
            (hlin.trans (mul_le_mul_of_nonneg_left (hpow w) (by positivity)))
            (Real.exp_nonneg _)
    _ = ((|c₀| + |c₁|) * K) * (Real.exp (cw * ∑ j, ‖w j‖ ^ 2) *
          Real.exp (η * ∑ j, ‖w j‖ ^ 2)) := by ring
    _ = ((|c₀| + |c₁|) * K) * Real.exp ((cw + η) * ∑ j, ‖w j‖ ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring

lemma hasSubgaussianBound_fixed_z_shift {E : Type*} [NormedAddCommGroup E]
    {g : (Fin n → ℂ) → E} (hg : HasSubgaussianBound g) (t : ℝ) (ht : 0 ≤ t) (z : Fin n → ℂ) :
    HasSubgaussianBound (fun w : Fin n → ℂ ↦ g (ouA t • z + ouB t • w)) := by
  obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hg
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · refine ⟨C, 0, hC, le_rfl, by norm_num, fun w ↦ ?_⟩
    simpa using hbd (ouA t • z + ouB t • w)
  · let mid : ℝ := (c + 1 / 2) / 2
    have hcmid : c < mid := by dsimp [mid]; linarith
    have hmid_lt : mid < 1 / 2 := by dsimp [mid]; linarith
    have hmid_pos : 0 < mid := lt_trans hc_pos hcmid
    let δ : ℝ := c / (mid - c)
    have hδ : 0 < δ := div_pos hc_pos (sub_pos.2 hcmid)
    have hrate_w : (1 + δ⁻¹) * c * ouB t ^ 2 ≤ mid := by
      have h1 : (1 + δ⁻¹) * c = mid := by
        dsimp [δ]; field_simp [(sub_pos.2 hcmid).ne', hc_pos.ne']; ring
      have hB2 : ouB t ^ 2 ≤ 1 := by rw [ouB_sq ht]; linarith [Real.exp_pos (-t)]
      rw [h1]
      exact mul_le_of_le_one_right hmid_pos.le hB2
    refine ⟨C * Real.exp ((1 + δ) * c * ouA t ^ 2 * ∑ k, ‖z k‖ ^ 2),
      mid, by positivity, hmid_pos.le, hmid_lt, fun w ↦ ?_⟩
    have hsum := sum_norm_sq_linear_comb_sharp (ouA_pos t).le (ouB_nonneg t) z w δ hδ
    have hpow : c * ∑ k : Fin n, ‖ouA t • z k + ouB t • w k‖ ^ 2 ≤
        (1 + δ) * c * ouA t ^ 2 * ∑ k, ‖z k‖ ^ 2 + mid * ∑ k, ‖w k‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsum hc0
      have hsum_w : 0 ≤ ∑ k : Fin n, ‖w k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : c * ((1 + δ) * ouA t ^ 2 * ∑ k, ‖z k‖ ^ 2 +
          (1 + δ⁻¹) * ouB t ^ 2 * ∑ k, ‖w k‖ ^ 2) =
          (1 + δ) * c * ouA t ^ 2 * ∑ k, ‖z k‖ ^ 2 +
          ((1 + δ⁻¹) * c * ouB t ^ 2) * ∑ k, ‖w k‖ ^ 2 := by ring
      have hwb : ((1 + δ⁻¹) * c * ouB t ^ 2) * ∑ k, ‖w k‖ ^ 2 ≤ mid * ∑ k, ‖w k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hrate_w hsum_w
      linarith
    calc ‖g (ouA t • z + ouB t • w)‖
        ≤ C * Real.exp (c * ∑ k : Fin n, ‖(ouA t • z + ouB t • w) k‖ ^ 2) :=
          hbd (ouA t • z + ouB t • w)
      _ = C * Real.exp (c * ∑ k : Fin n, ‖ouA t • z k + ouB t • w k‖ ^ 2) := rfl
      _ ≤ C * Real.exp ((1 + δ) * c * ouA t ^ 2 * ∑ k, ‖z k‖ ^ 2 + mid * ∑ k, ‖w k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hpow) hC
      _ = C * Real.exp ((1 + δ) * c * ouA t ^ 2 * ∑ k, ‖z k‖ ^ 2) *
            Real.exp (mid * ∑ k, ‖w k‖ ^ 2) := by
          rw [Real.exp_add]; ring

theorem complexOU_ofReal_eq {h : (Fin n → ℂ) → ℝ} (hh : ContDiff ℝ 2 h) (z : Fin n → ℂ) :
    complexOU (fun w ↦ (h w : ℂ)) z =
      (((4 : ℝ)⁻¹ * ∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ h) z (coordBasis n j) (coordBasis n j) +
         fderiv ℝ (fderiv ℝ h) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
        (2 : ℝ)⁻¹ * fderiv ℝ h z z : ℝ) : ℂ) := by
  let hC : (Fin n → ℂ) → ℂ := fun w ↦ (h w : ℂ)
  have hhC : ContDiff ℝ 2 hC := Complex.ofRealCLM.contDiff.comp hh
  have hd1 (x u : Fin n → ℂ) : fderiv ℝ hC x u = (fderiv ℝ h x u : ℂ) := by
    have hd : HasFDerivAt hC (Complex.ofRealCLM.comp (fderiv ℝ h x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hh.differentiable two_ne_zero x).hasFDerivAt
    rw [hd.fderiv]; rfl
  have hd2 (u : Fin n → ℂ) :
      fderiv ℝ (fderiv ℝ hC) z u u = (fderiv ℝ (fderiv ℝ h) z u u : ℂ) := by
    have hit := Complex.ofRealCLM.iteratedFDeriv_comp_left (hh.contDiffAt (x := z))
      (by norm_num : (2 : WithTop ℕ∞) ≤ 2)
    have hev := congrArg (fun M : (Fin n → ℂ) [×2]→L[ℝ] ℂ ↦ M ![u, u]) hit
    change iteratedFDeriv ℝ 2 hC z ![u, u] =
      Complex.ofRealCLM (iteratedFDeriv ℝ 2 h z ![u, u]) at hev
    rwa [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at hev
  rw [complexOU_def, laplacian_symm_complexToRealEuclidean hhC, hd1 z z]
  simp only [hd2, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_add]

/-- Time derivative (generator PDE) of the Ornstein–Uhlenbeck semigroup: for $t > 0$,
$$\frac{d}{dt} P_t^{\mathbb{L}} f(z) = \mathbb{L}(P_t^{\mathbb{L}} f)(z).$$ -/
theorem hasDerivAt_complexOUSemigroup_pos {f : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    {t : ℝ} (ht : 0 < t) (z : Fin n → ℂ) :
    HasDerivAt (fun s : ℝ ↦ complexOUSemigroup s f z)
      ((complexOU (fun w ↦ ((complexOUSemigroup t f w : ℝ) : ℂ)) z).re) t := by
  let a : ℝ → ℝ := ouA
  let b : ℝ → ℝ := ouB
  let F : ℝ → (Fin n → ℂ) → ℝ := fun s w ↦ f (a s • z + b s • w)
  let F' : ℝ → (Fin n → ℂ) → ℝ := fun s w ↦
    fderiv ℝ f (a s • z + b s • w)
      ((-(2 : ℝ)⁻¹ * a s) • z + (Real.exp (-s) / (2 * b s)) • w)
  have hf_sub0 : HasSubgaussianBound f :=
    (hf_sub 0).mono fun y ↦ by rw [norm_iteratedFDeriv_zero]
  have hf_sub1 : HasSubgaussianBound (fderiv ℝ f) :=
    (hf_sub 1).mono fun y ↦ by rw [norm_iteratedFDeriv_one]
  have hf_sub2 : HasSubgaussianBound (fderiv ℝ (fderiv ℝ f)) :=
    (hf_sub 2).mono fun y ↦ by rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  obtain ⟨r, hr, cw, _, hcw_lt, C₁, c₁, hC₁, hc₁0, hc₁, hdom⟩ :=
    exp_subgaussian_uniform_bound_on_compact hf_sub1 ht.le
  let δ : ℝ := min (r / 2) (t / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos ht)
  have hsub_ball : ∀ s ∈ ball t δ, s ∈ Icc (max 0 (t - r)) (t + r) ∧ t / 2 ≤ s := by
    intro s hs
    rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt] at hs
    have hδr : δ ≤ r / 2 := min_le_left _ _
    have hδt : δ ≤ t / 2 := min_le_right _ _
    refine ⟨⟨max_le (by linarith) (by linarith), by linarith⟩, by linarith⟩
  let K_b : ℝ := Real.exp (-(t / 2)) / (2 * ouB (t / 2))
  have hb2_pos : 0 < ouB (t / 2) := ouB_pos (half_pos ht)
  have hKb : ∀ s, t / 2 ≤ s → |Real.exp (-s) / (2 * b s)| ≤ K_b := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos ht) hs
    have hbs_pos : 0 < b s := ouB_pos hs_pos
    have h1 : Real.exp (-s) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.2 (by linarith)
    have h2 : ouB (t / 2) ≤ b s := by
      dsimp [b, ouB]
      apply Real.sqrt_le_sqrt
      linarith [Real.exp_le_exp.2 (show -s ≤ -(t / 2) by linarith)]
    rw [abs_of_pos (div_pos (Real.exp_pos _) (by positivity))]
    exact div_le_div₀ (Real.exp_nonneg _) h1 (by positivity) (by linarith)
  let bound : (Fin n → ℂ) → ℝ := fun w ↦
    (C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2)) *
      ((2⁻¹ * ‖z‖ + K_b * ‖w‖) * Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2))
  have hbound_int : Integrable bound (stdComplexGaussian n) :=
    (integrable_norm_mul_exp_sub_one hcw_lt (2⁻¹ * ‖z‖) K_b).const_mul _
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (stdComplexGaussian n) :=
    Eventually.of_forall fun s ↦ (hf_smooth.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F t) (stdComplexGaussian n) :=
    integrable_section_of_hasSubgaussianBound hf_smooth.continuous hf_sub0 ht.le z
  have hf'_cont : Continuous (fderiv ℝ f) :=
    (hf_smooth.of_le (by simp)).continuous_fderiv one_ne_zero
  have hF'_meas : AEStronglyMeasurable (F' t) (stdComplexGaussian n) :=
    ((hf'_cont.comp (by fun_prop)).clm_apply (by fun_prop)).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂(stdComplexGaussian n), ∀ s ∈ ball t δ, ‖F' s w‖ ≤ bound w := by
    refine ae_of_all _ fun w s hs ↦ ?_
    obtain ⟨hs_mem, hs_half⟩ := hsub_ball s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos ht) hs_half
    have hnorm_v : ‖(-(2 : ℝ)⁻¹ * a s) • z + (Real.exp (-s) / (2 * b s)) • w‖ ≤
        2⁻¹ * ‖z‖ + K_b * ‖w‖ := by
      have ha_le1 : |-(2 : ℝ)⁻¹ * a s| ≤ 2⁻¹ := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
          abs_of_pos (ouA_pos s)]
        nlinarith [ouA_le_one hs_pos.le]
      calc ‖(-(2 : ℝ)⁻¹ * a s) • z + (Real.exp (-s) / (2 * b s)) • w‖
          ≤ ‖(-(2 : ℝ)⁻¹ * a s) • z‖ + ‖(Real.exp (-s) / (2 * b s)) • w‖ := norm_add_le _ _
        _ = |-(2 : ℝ)⁻¹ * a s| * ‖z‖ + |Real.exp (-s) / (2 * b s)| * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2⁻¹ * ‖z‖ + K_b * ‖w‖ :=
            add_le_add (mul_le_mul_of_nonneg_right ha_le1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hKb s hs_half) (norm_nonneg _))
    have hfd_le : ‖F' s w‖ ≤ ‖fderiv ℝ f (a s • z + b s • w)‖ *
        (2⁻¹ * ‖z‖ + K_b * ‖w‖) :=
      ((fderiv ℝ f (a s • z + b s • w)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hnorm_v (norm_nonneg _))
    calc ‖F' s w‖
        ≤ ‖fderiv ℝ f (a s • z + b s • w)‖ * (2⁻¹ * ‖z‖ + K_b * ‖w‖) := hfd_le
      _ ≤ (C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) *
            Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2)) * (2⁻¹ * ‖z‖ + K_b * ‖w‖) :=
          mul_le_mul_of_nonneg_right (hdom s hs_mem z w)
            (by have : 0 ≤ K_b := div_nonneg (Real.exp_pos _).le (by positivity); positivity)
      _ = bound w := by dsimp [bound]; ring
  have h_diff : ∀ᵐ w ∂(stdComplexGaussian n), ∀ s ∈ ball t δ, HasDerivAt (F · w) (F' s w) s := by
    refine ae_of_all _ fun w s hs ↦ ?_
    obtain ⟨_, hs_half⟩ := hsub_ball s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos ht) hs_half
    have hcurve : HasDerivAt (fun u : ℝ ↦ a u • z + b u • w)
        ((-(2 : ℝ)⁻¹ * a s) • z + (Real.exp (-s) / (2 * b s)) • w) s :=
      ((hasDerivAt_ouA s).smul_const z).add ((hasDerivAt_ouB hs_pos).smul_const w)
    have hf_at : HasFDerivAt f (fderiv ℝ f (a s • z + b s • w)) (a s • z + b s • w) :=
      ((hf_smooth.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt
    exact hf_at.comp_hasDerivAt s hcurve
  have hparam : HasDerivAt (fun s : ℝ ↦ complexOUSemigroup s f z)
      (∫ w : Fin n → ℂ, F' t w ∂(stdComplexGaussian n)) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t hδ)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hPt_deriv : (complexOU (fun w ↦ ((complexOUSemigroup t f w : ℝ) : ℂ)) z).re =
      ∫ w : Fin n → ℂ, F' t w ∂(stdComplexGaussian n) := by
    let Pt : (Fin n → ℂ) → ℝ := complexOUSemigroup t f
    have hPt_smooth : ContDiff ℝ ∞ Pt := contDiff_complexOUSemigroup hf_smooth hf_sub ht.le
    have hPt_it := (contDiff_and_iteratedFDeriv_complexOUSemigroup hf_smooth hf_sub ht.le).2
    have hOU_re : (complexOU (fun w ↦ (Pt w : ℂ)) z).re =
        (4 : ℝ)⁻¹ * ∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ Pt) z (coordBasis n j) (coordBasis n j) +
           fderiv ℝ (fderiv ℝ Pt) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
        (2 : ℝ)⁻¹ * fderiv ℝ Pt z z := by
      rw [complexOU_ofReal_eq (hPt_smooth.of_le (by simp)) z, Complex.ofReal_re]
    have hPt_d1 (v : Fin n → ℂ) : fderiv ℝ Pt z v =
        ouA t * ∫ w : Fin n → ℂ, fderiv ℝ f (ouA t • z + ouB t • w) v ∂(stdComplexGaussian n) := by
      have hd1 := hasFDerivAt_complexOUSemigroup (hf_smooth.of_le (by simp))
        hf_sub0 hf_sub1 ht.le z
      change fderiv ℝ (complexOUSemigroup t f) z v = _
      rw [hd1.fderiv, smul_apply, smul_eq_mul]
      congr 1
      let L : ((Fin n → ℂ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hint : Integrable (fun w ↦ fderiv ℝ f (ouA t • z + ouB t • w)) (stdComplexGaussian n) :=
        integrable_section_of_hasSubgaussianBound hf'_cont hf_sub1 ht.le z
      exact (L.integral_comp_comm hint).symm
    have hPt_d2 (v : Fin n → ℂ) : fderiv ℝ (fderiv ℝ Pt) z v v =
        ouA t ^ 2 * ∫ w : Fin n → ℂ, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) v v
          ∂(stdComplexGaussian n) := by
      have h2 := hPt_it 2
      have hev := congrArg (fun M : (Fin n → ℂ) → ((Fin n → ℂ) [×2]→L[ℝ] ℝ) ↦
        (M z) ![v, v]) h2
      change iteratedFDeriv ℝ 2 Pt z ![v, v] =
        ((ouA t ^ 2 : ℝ) • complexOUSemigroup t (iteratedFDeriv ℝ 2 f) z) ![v, v] at hev
      rw [iteratedFDeriv_two_apply, smul_apply, smul_eq_mul] at hev
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hev
      rw [hev]
      congr 1
      let L : ((Fin n → ℂ) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Fin n → ℂ) ℝ ![v, v]
      have hint : Integrable (fun w ↦ iteratedFDeriv ℝ 2 f (ouA t • z + ouB t • w))
          (stdComplexGaussian n) :=
        integrable_section_of_hasSubgaussianBound
          (hf_smooth.continuous_iteratedFDeriv (by simp)) (hf_sub 2) ht.le z
      have hcomm := (L.integral_comp_comm hint).symm
      refine hcomm.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
      exact iteratedFDeriv_two_apply f _ ![v, v]
    have hf_d2_cd : ContDiff ℝ 1 (fderiv ℝ f) :=
      (hf_smooth.of_le (by simp) : ContDiff ℝ 2 f).fderiv_right (by norm_num)
    have hstein_dir (v : Fin n → ℂ) :
        let Φ : (Fin n → ℂ) → ℝ := fun w ↦ fderiv ℝ f (ouA t • z + ouB t • w) v
        ContDiff ℝ 1 Φ ∧ HasSubgaussianBound Φ ∧ HasSubgaussianBound (fderiv ℝ Φ) ∧
          ∀ w : Fin n → ℂ, fderiv ℝ Φ w v =
            ouB t * fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) v v := by
      intro Φ
      have haff_cd : ContDiff ℝ 1 (fun x : Fin n → ℂ ↦ ouA t • z + ouB t • x) :=
        contDiff_const.add (contDiff_id.const_smul (ouB t))
      have hΦ_cd : ContDiff ℝ 1 Φ := (hf_d2_cd.comp haff_cd).clm_apply contDiff_const
      have hΦ_fderiv (w : Fin n → ℂ) : fderiv ℝ Φ w =
          (ouB t : ℝ) • ((fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)).flip v) := by
        have haff_d : HasFDerivAt (fun x : Fin n → ℂ ↦ ouA t • z + ouB t • x)
            ((ouB t : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℂ)) w := by
          have h1 : HasFDerivAt (fun x : Fin n → ℂ ↦ ouB t • x)
              ((ouB t : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℂ)) w :=
            (hasFDerivAt_id w).const_smul (ouB t)
          exact h1.const_add (ouA t • z)
        have hf'_d : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w))
            (ouA t • z + ouB t • w) :=
          (hf_d2_cd.differentiable one_ne_zero _).hasFDerivAt
        have hcomp := (hf'_d.comp w haff_d).clm_apply (hasFDerivAt_const v w)
        refine hcomp.fderiv.trans ?_
        ext u; simp [ContinuousLinearMap.flip_apply]
      have hΦ_sub : HasSubgaussianBound Φ := by
        obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hasSubgaussianBound_fixed_z_shift hf_sub1 t ht.le z
        refine ⟨C * ‖v‖, c, by positivity, hc0, hc, fun w ↦ ?_⟩
        rw [Real.norm_eq_abs]
        exact ((fderiv ℝ f _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hbd w) (norm_nonneg _)) |>.trans_eq (by ring)
      have hΦ'_sub : HasSubgaussianBound (fderiv ℝ Φ) := by
        obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hasSubgaussianBound_fixed_z_shift hf_sub2 t ht.le z
        refine ⟨|ouB t| * C * ‖v‖, c, by positivity, hc0, hc, fun w ↦ ?_⟩
        rw [hΦ_fderiv w, norm_smul, Real.norm_eq_abs]
        have hflip : ‖(fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)).flip v‖ ≤
            ‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)‖ * ‖v‖ := by
          rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
          intro u
          calc ‖(fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)).flip v u‖
              = ‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) u v‖ := rfl
            _ ≤ ‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) u‖ * ‖v‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)‖ * ‖u‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = ‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)‖ * ‖v‖ * ‖u‖ := by ring
        calc |ouB t| * ‖(fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)).flip v‖
            ≤ |ouB t| * (‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left hflip (abs_nonneg _)
          _ ≤ |ouB t| * ((C * Real.exp (c * ∑ k, ‖w k‖ ^ 2)) * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbd w) (norm_nonneg _))
                (abs_nonneg _)
          _ = _ := by ring
      refine ⟨hΦ_cd, hΦ_sub, hΦ'_sub, fun w ↦ ?_⟩
      rw [hΦ_fderiv w, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    have hstein_re (j : Fin n) :
        ∫ w : Fin n → ℂ, (w j).re * fderiv ℝ f (ouA t • z + ouB t • w) (coordBasis n j)
          ∂(stdComplexGaussian n) =
        2⁻¹ * ouB t * ∫ w : Fin n → ℂ,
          fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (coordBasis n j) (coordBasis n j)
          ∂(stdComplexGaussian n) := by
      obtain ⟨hcd, hsub0, hsub1, hfd⟩ := hstein_dir (coordBasis n j)
      have hres := integral_re_coord_mul_eq_subgaussian hcd hsub0 hsub1 j
      rw [hres, integral_congr_ae (ae_of_all _ hfd), integral_const_mul]
      ring
    have hstein_im (j : Fin n) :
        ∫ w : Fin n → ℂ, (w j).im * fderiv ℝ f (ouA t • z + ouB t • w)
            (Complex.I • coordBasis n j) ∂(stdComplexGaussian n) =
        2⁻¹ * ouB t * ∫ w : Fin n → ℂ,
          fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
            (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)
          ∂(stdComplexGaussian n) := by
      obtain ⟨hcd, hsub0, hsub1, hfd⟩ := hstein_dir (Complex.I • coordBasis n j)
      have hres := integral_im_coord_mul_eq_subgaussian hcd hsub0 hsub1 j
      rw [hres, integral_congr_ae (ae_of_all _ hfd), integral_const_mul]
      ring
    have hw_decomp (w : Fin n → ℂ) : w = ∑ j : Fin n,
        ((w j).re • coordBasis n j + (w j).im • (Complex.I • coordBasis n j)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply, Complex.real_smul]
      rw [Finset.sum_eq_single k]
      · simp [Complex.re_add_im]
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hint_d1_z :
        Integrable (fun w : Fin n → ℂ ↦ fderiv ℝ f (ouA t • z + ouB t • w) z)
          (stdComplexGaussian n) :=
      (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp
        (integrable_section_of_hasSubgaussianBound hf'_cont hf_sub1 ht.le z)
    have hint_re_w (j : Fin n) :
        Integrable (fun w : Fin n → ℂ ↦ (w j).re * fderiv ℝ f (ouA t • z + ouB t • w)
            (coordBasis n j)) (stdComplexGaussian n) := by
      obtain ⟨_, hΦ_sub, _, _⟩ := hstein_dir (coordBasis n j)
      have hc1 : Continuous (fun w : Fin n → ℂ ↦ (w j).re) :=
        Complex.continuous_re.comp (continuous_apply j)
      have hc2 : Continuous (fun w : Fin n → ℂ ↦ fderiv ℝ f (ouA t • z + ouB t • w)
          (coordBasis n j)) :=
        (hf'_cont.comp (by fun_prop)).clm_apply continuous_const
      have hcoord_sub : HasSubgaussianBound (fun w : Fin n → ℂ ↦ (w j).re) := by
        refine hasSubgaussianBound_of_polyGrowth ⟨1, 1, zero_le_one, fun w ↦ ?_⟩
        rw [one_mul, pow_one, Real.norm_eq_abs]
        calc |(w j).re| ≤ ‖w j‖ := Complex.abs_re_le_norm (w j)
          _ ≤ ∑ k, ‖w k‖ := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
          _ ≤ 1 + ∑ k, ‖w k‖ := by linarith
      exact integrable_mul_subgaussian_pair hc1 hc2 hcoord_sub hΦ_sub
    have hint_im_w (j : Fin n) :
        Integrable (fun w : Fin n → ℂ ↦ (w j).im * fderiv ℝ f (ouA t • z + ouB t • w)
            (Complex.I • coordBasis n j)) (stdComplexGaussian n) := by
      obtain ⟨_, hΦ_sub, _, _⟩ := hstein_dir (Complex.I • coordBasis n j)
      have hc1 : Continuous (fun w : Fin n → ℂ ↦ (w j).im) :=
        Complex.continuous_im.comp (continuous_apply j)
      have hc2 : Continuous (fun w : Fin n → ℂ ↦ fderiv ℝ f (ouA t • z + ouB t • w)
          (Complex.I • coordBasis n j)) :=
        (hf'_cont.comp (by fun_prop)).clm_apply continuous_const
      have hcoord_sub : HasSubgaussianBound (fun w : Fin n → ℂ ↦ (w j).im) := by
        refine hasSubgaussianBound_of_polyGrowth ⟨1, 1, zero_le_one, fun w ↦ ?_⟩
        rw [one_mul, pow_one, Real.norm_eq_abs]
        calc |(w j).im| ≤ ‖w j‖ := Complex.abs_im_le_norm (w j)
          _ ≤ ∑ k, ‖w k‖ := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
          _ ≤ 1 + ∑ k, ‖w k‖ := by linarith
      exact integrable_mul_subgaussian_pair hc1 hc2 hcoord_sub hΦ_sub
    have hF't_eq (w : Fin n → ℂ) : F' t w =
        -(2 : ℝ)⁻¹ * a t * fderiv ℝ f (ouA t • z + ouB t • w) z +
        ∑ j : Fin n, (Real.exp (-t) / (2 * b t)) *
          ((w j).re * fderiv ℝ f (ouA t • z + ouB t • w) (coordBasis n j) +
           (w j).im * fderiv ℝ f (ouA t • z + ouB t • w) (Complex.I • coordBasis n j)) := by
      dsimp [F', a, b]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      congr 1
      have hw_app : fderiv ℝ f (ouA t • z + ouB t • w) w =
          ∑ j : Fin n, ((w j).re * fderiv ℝ f (ouA t • z + ouB t • w) (coordBasis n j) +
            (w j).im * fderiv ℝ f (ouA t • z + ouB t • w) (Complex.I • coordBasis n j)) := by
        conv_lhs => arg 2; rw [hw_decomp w]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hw_app, Finset.mul_sum]
    have hint_w_term (j : Fin n) : Integrable
        (fun w : Fin n → ℂ ↦ (Real.exp (-t) / (2 * b t)) *
          ((w j).re * fderiv ℝ f (ouA t • z + ouB t • w) (coordBasis n j) +
           (w j).im * fderiv ℝ f (ouA t • z + ouB t • w) (Complex.I • coordBasis n j)))
        (stdComplexGaussian n) :=
      ((hint_re_w j).add (hint_im_w j)).const_mul _
    simp_rw [hF't_eq]
    rw [integral_add (hint_d1_z.const_mul _)
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_w_term j),
      integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_w_term j]
    simp_rw [integral_const_mul, integral_add (hint_re_w _) (hint_im_w _), hstein_re, hstein_im]
    rw [hOU_re, hPt_d1]
    simp_rw [hPt_d2]
    have hcoeff : (Real.exp (-t) / (2 * b t)) * (2⁻¹ * ouB t) = 4⁻¹ * ouA t ^ 2 := by
      have hb_ne : ouB t ≠ 0 := (ouB_pos ht).ne'
      have ha2 : ouA t ^ 2 = Real.exp (-t) := by rw [ouA, ← Real.exp_nat_mul]; congr 1; ring
      dsimp [b]
      rw [← ha2, div_eq_mul_inv]
      calc ouA t ^ 2 * (2 * ouB t)⁻¹ * (2⁻¹ * ouB t)
          = 4⁻¹ * ouA t ^ 2 * (ouB t * (ouB t)⁻¹) := by
              rw [mul_inv_rev]; ring
        _ = 4⁻¹ * ouA t ^ 2 := by rw [mul_inv_cancel₀ hb_ne, mul_one]
    let S := ∑ j : Fin n,
      (∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (coordBasis n j) (coordBasis n j)
          ∂(stdComplexGaussian n) +
        ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
            (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)
          ∂(stdComplexGaussian n))
    have h1 : ∑ j : Fin n,
        (ouA t ^ 2 * ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
            (coordBasis n j) (coordBasis n j) ∂(stdComplexGaussian n) +
          ouA t ^ 2 * ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
            (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)
            ∂(stdComplexGaussian n)) = ouA t ^ 2 * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j : Fin n, (Real.exp (-t) / (2 * b t)) *
        (2⁻¹ * ouB t * ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
            (coordBasis n j) (coordBasis n j) ∂(stdComplexGaussian n) +
          2⁻¹ * ouB t * ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
            (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)
            ∂(stdComplexGaussian n)) = (4⁻¹ * ouA t ^ 2) * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let Ij := ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
          (coordBasis n j) (coordBasis n j) ∂(stdComplexGaussian n) +
        ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
          (Complex.I • coordBasis n j) (Complex.I • coordBasis n j) ∂(stdComplexGaussian n)
      change (Real.exp (-t) / (2 * b t)) *
        (2⁻¹ * ouB t * _ + 2⁻¹ * ouB t * _) = 4⁻¹ * ouA t ^ 2 * Ij
      linear_combination Ij * hcoeff
    rw [h1, h2]
    dsimp [a]
    ring
  rwa [hPt_deriv]

/-- On circular-symmetric smooth sub-Gaussian potentials, $P_t^{\mathbb{L}} f$ also solves the
complex $L$-evolution equation $\frac{d}{dt} (P_t^{\mathbb{L}} f)(z) = (L P_t^{\mathbb{L}} f)(z)$
for $t > 0$ (matching $P_t^L f = P_t^{\mathbb{L}} f$ on circular-symmetric functions). -/
theorem hasDerivAt_complexOUSemigroup_complexL_pos {f : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_circ : IsCircularSymmetric f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    {t : ℝ} (ht : 0 < t) (z : Fin n → ℂ) :
    HasDerivAt (fun s : ℝ ↦ ((complexOUSemigroup s f z : ℝ) : ℂ))
      (complexL (fun w ↦ ((complexOUSemigroup t f w : ℝ) : ℂ)) z) t := by
  let PtC : (Fin n → ℂ) → ℂ := fun w ↦ ((complexOUSemigroup t f w : ℝ) : ℂ)
  have hPt_smooth : ContDiff ℝ ∞ (complexOUSemigroup t f) :=
    contDiff_complexOUSemigroup hf_smooth hf_sub ht.le
  have hPtC_c2 : ContDiff ℝ 2 PtC :=
    Complex.ofRealCLM.contDiff.comp (hPt_smooth.of_le (by simp))
  have hPtC_circ : IsCircularSymmetric PtC :=
    fun θ hθ w ↦ congrArg Complex.ofReal ((hf_circ.complexOUSemigroup t) θ hθ w)
  have hd_re := hasDerivAt_complexOUSemigroup_pos hf_smooth hf_sub ht z
  have hd_C : HasDerivAt (fun s : ℝ ↦ ((complexOUSemigroup s f z : ℝ) : ℂ))
      (((complexOU PtC z).re : ℝ) : ℂ) t := by
    simpa [PtC, Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt (x := complexOUSemigroup t f z)).comp_hasDerivAt t hd_re
  have hOU_real : (((complexOU PtC z).re : ℝ) : ℂ) = complexOU PtC z := by
    rw [complexOU_ofReal_eq (hPt_smooth.of_le (by simp)) z, Complex.ofReal_re]
  rwa [hOU_real, ← complexL_eq_complexOU_of_isCircularSymmetric hPtC_c2 hPtC_circ] at hd_C

end SemigroupAnalysis

end Papers.arxiv_2304_12970

end
