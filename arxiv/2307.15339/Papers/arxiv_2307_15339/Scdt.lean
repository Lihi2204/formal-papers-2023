module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Gong, Shiying Li, Naqib Sad Pathan,
   Mohammad Shifat-E-Rabbi, Gustavo K. Rohde, Abu Hasnat Mohammad Rubaiyat, Sumati Thareja, "The
   Radon Signed Cumulative Distribution Transform and its applications in classification of
   Signed Images", arXiv:2307.15339 (v1), https://arxiv.org/abs/2307.15339. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15339.Cdt1D

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# One-Dimensional Signed Cumulative Distribution Transform (SCDT)

This module formalizes Section 2.5 (eqs. (2.10)–(2.11), Lemma `\label{Composition_Signed}`) of
`arXiv:2307.15339v1` under standard Lean axioms:

1. **Jordan decomposition and SCDT**: `posPart`, `negPart`, `ScdtTransform` (with componentwise
   real vector space structure), and `scdtTransform` (eq. `\label{signed}`).
2. **$L^1(\mathbb{R})$ injectivity, non-surjectivity, and inverse formula**: `scdtTransform_inj_ae`,
   `IsInScdtCodomain`, `scdtTransform_not_surjective_N_prod_N` (Erratum 5), oracle-free
   `scdtInverse` (eq. `\label{SCDT_inv}`), `scdtInverse_scdtTransform`, and signed non-vacuity
   witness `scdtInverse_scdtTransform_signed_witness`.
3. **Composition property and Erratum 1**: `erratum1_composition_counterexample` (disproving
   the unguarded composition identity when one Jordan part vanishes and `g 0 ≠ 0`),
   `scdtTransform_comp_diffeo_piecewise`, and `scdtTransform_comp_diffeo`.

## Main declarations

- `Papers.«arxiv-2307.15339».posPart`, `Papers.«arxiv-2307.15339».negPart`
- `Papers.«arxiv-2307.15339».ScdtTransform`, `Papers.«arxiv-2307.15339».scdtTransform`,
  `Papers.«arxiv-2307.15339».IsInScdtCodomain`,
  `Papers.«arxiv-2307.15339».scdtTransform_inj_ae`,
  `Papers.«arxiv-2307.15339».scdtTransform_not_surjective_N_prod_N`,
  `Papers.«arxiv-2307.15339».scdtInverse`,
  `Papers.«arxiv-2307.15339».scdtInverse_scdtTransform`,
  `Papers.«arxiv-2307.15339».scdtInverse_scdtTransform_signed_witness`
- `Papers.«arxiv-2307.15339».scdtTransform_comp_diffeo_piecewise`,
  `Papers.«arxiv-2307.15339».scdtTransform_comp_diffeo`,
  `Papers.«arxiv-2307.15339».erratum1_composition_counterexample`

## Source correspondence

- `arXiv:2307.15339v1`, Section 2.5 (`main.tex:493–543`): Jordan decomposition
  `\label{JordanDeco}`, SCDT `\label{signed}`–`\label{Normalized_CDT}`, codomain `\mathcal{N} \times
  \mathcal{N}`, inverse `\label{SCDT_inv}`, and Lemma `\label{Composition_Signed}`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_15339

section JordanParts

/-- Positive Jordan part `s⁺(t) = max 0 (s t)` of a real-valued function `s : ℝ → ℝ`. -/
def posPart (s : ℝ → ℝ) (t : ℝ) : ℝ := max 0 (s t)

/-- Function-level unfolding of `posPart`. -/
theorem posPart_def (s : ℝ → ℝ) : posPart s = fun t : ℝ ↦ max 0 (s t) := rfl

/-- Pointwise evaluation of `posPart`. -/
@[simp, grind =]
theorem posPart_apply (s : ℝ → ℝ) (t : ℝ) : posPart s t = max 0 (s t) := rfl

/-- Negative Jordan part `s⁻(t) = max 0 (-s t)` of a real-valued function `s : ℝ → ℝ`. -/
def negPart (s : ℝ → ℝ) (t : ℝ) : ℝ := max 0 (-s t)

/-- Function-level unfolding of `negPart`. -/
theorem negPart_def (s : ℝ → ℝ) : negPart s = fun t : ℝ ↦ max 0 (-s t) := rfl

/-- Pointwise evaluation of `negPart`. -/
@[simp, grind =]
theorem negPart_apply (s : ℝ → ℝ) (t : ℝ) : negPart s t = max 0 (-s t) := rfl

/-- Nonnegativity of `posPart s t`. -/
theorem posPart_nonneg (s : ℝ → ℝ) (t : ℝ) : 0 ≤ posPart s t := le_max_left 0 (s t)

/-- Nonnegativity of `negPart s t`. -/
theorem negPart_nonneg (s : ℝ → ℝ) (t : ℝ) : 0 ≤ negPart s t := le_max_left 0 (-s t)

/-- Jordan decomposition identity `posPart s t - negPart s t = s t`. -/
theorem posPart_sub_negPart (s : ℝ → ℝ) (t : ℝ) : posPart s t - negPart s t = s t := by
  rw [posPart_apply, negPart_apply]
  rcases le_total 0 (s t) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- Absolute-value identity `posPart s t + negPart s t = |s t|`. -/
theorem posPart_add_negPart (s : ℝ → ℝ) (t : ℝ) : posPart s t + negPart s t = |s t| := by
  rw [posPart_apply, negPart_apply]
  rcases le_total 0 (s t) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

/-- Pointwise bound `posPart s t ≤ |s t|`. -/
theorem posPart_le_abs (s : ℝ → ℝ) (t : ℝ) : posPart s t ≤ |s t| := by
  linarith [posPart_add_negPart s t, negPart_nonneg s t]

/-- Pointwise bound `negPart s t ≤ |s t|`. -/
theorem negPart_le_abs (s : ℝ → ℝ) (t : ℝ) : negPart s t ≤ |s t| := by
  linarith [posPart_add_negPart s t, posPart_nonneg s t]

/-- Zero function has zero positive part. -/
@[simp]
theorem posPart_zero : posPart (0 : ℝ → ℝ) = 0 := by
  ext t
  simp [posPart_apply]

/-- Zero function has zero negative part. -/
@[simp]
theorem negPart_zero : negPart (0 : ℝ → ℝ) = 0 := by
  ext t
  simp [negPart_apply]

/-- Positive part of `-s` equals `negPart s`. -/
@[simp]
theorem posPart_neg (s : ℝ → ℝ) : posPart (fun t ↦ -s t) = negPart s := rfl

/-- Negative part of `-s` equals `posPart s`. -/
@[simp]
theorem negPart_neg (s : ℝ → ℝ) : negPart (fun t ↦ -s t) = posPart s := by
  ext t
  simp [posPart_apply, negPart_apply]

/-- Positive part of a nonnegative function equals the function itself. -/
theorem posPart_eq_self {s : ℝ → ℝ} (hs : ∀ t, 0 ≤ s t) : posPart s = s := by
  ext t
  exact max_eq_right (hs t)

/-- Negative part of a nonnegative function is zero. -/
theorem negPart_eq_zero {s : ℝ → ℝ} (hs : ∀ t, 0 ≤ s t) : negPart s = 0 := by
  ext t
  exact max_eq_left (neg_nonpos.mpr (hs t))

/-- Integrability of `posPart s` for `s ∈ L^1(ℝ)`. -/
theorem integrable_posPart {s : ℝ → ℝ} (hs : Integrable s volume) :
    Integrable (posPart s) volume :=
  hs.pos_part.congr (Eventually.of_forall fun t ↦ max_comm (s t) 0)

/-- Integrability of `negPart s` for `s ∈ L^1(ℝ)`. -/
theorem integrable_negPart {s : ℝ → ℝ} (hs : Integrable s volume) :
    Integrable (negPart s) volume :=
  hs.neg_part.congr (Eventually.of_forall fun t ↦ max_comm (-s t) 0)

/-- Nonnegativity of `∫ u, posPart s u`. -/
theorem integral_posPart_nonneg (s : ℝ → ℝ) : 0 ≤ ∫ u : ℝ, posPart s u :=
  integral_nonneg (posPart_nonneg s)

/-- Nonnegativity of `∫ u, negPart s u`. -/
theorem integral_negPart_nonneg (s : ℝ → ℝ) : 0 ≤ ∫ u : ℝ, negPart s u :=
  integral_nonneg (negPart_nonneg s)

/-- Second-moment integrability of `posPart s` for `s ∈ L^1(ℝ)` with `∫ |s t| * t^2 < ∞`. -/
theorem integrable_mul_sq_posPart {s : ℝ → ℝ} (hs : Integrable s volume)
    (hmom : Integrable (fun t : ℝ ↦ |s t| * t ^ 2) volume) :
    Integrable (fun t : ℝ ↦ posPart s t * t ^ 2) volume := by
  refine hmom.mono
    ((integrable_posPart hs).1.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_sq,
    abs_of_nonneg (posPart_nonneg s t), abs_abs]
  exact mul_le_mul_of_nonneg_right (posPart_le_abs s t) (sq_nonneg t)

/-- Second-moment integrability of `negPart s` for `s ∈ L^1(ℝ)` with `∫ |s t| * t^2 < ∞`. -/
theorem integrable_mul_sq_negPart {s : ℝ → ℝ} (hs : Integrable s volume)
    (hmom : Integrable (fun t : ℝ ↦ |s t| * t ^ 2) volume) :
    Integrable (fun t : ℝ ↦ negPart s t * t ^ 2) volume := by
  refine hmom.mono
    ((integrable_negPart hs).1.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_sq,
    abs_of_nonneg (negPart_nonneg s t), abs_abs]
  exact mul_le_mul_of_nonneg_right (negPart_le_abs s t) (sq_nonneg t)

/-- `posPart` commutes with `g' * (s ∘ g)` for `g : IncreasingDiffeo1D`. -/
theorem posPart_deriv_mul (g : IncreasingDiffeo1D) (s : ℝ → ℝ) (t : ℝ) :
    posPart (fun u ↦ deriv g u * s (g u)) t = deriv g t * posPart s (g t) := by
  rw [posPart_apply, posPart_apply, mul_max_of_nonneg 0 (s (g t)) (g.deriv_pos t).le, mul_zero]

/-- `negPart` commutes with `g' * (s ∘ g)` for `g : IncreasingDiffeo1D`. -/
theorem negPart_deriv_mul (g : IncreasingDiffeo1D) (s : ℝ → ℝ) (t : ℝ) :
    negPart (fun u ↦ deriv g u * s (g u)) t = deriv g t * negPart s (g t) := by
  rw [negPart_apply, negPart_apply, mul_max_of_nonneg 0 (-s (g t)) (g.deriv_pos t).le, mul_zero,
    mul_neg]

end JordanParts

section ScdtStructure

/-- Four-tuple representation `((s⁺)⋆, ‖s⁺‖₁, (s⁻)⋆, ‖s⁻‖₁)` in SCDT space. -/
structure ScdtTransform where
  /-- Normalized CDT of the positive part `(s⁺)⋆`. -/
  posCdt : ℝ → ℝ
  /-- `L¹` mass `‖s⁺‖₁` of the positive part. -/
  posNorm : ℝ
  /-- Normalized CDT of the negative part `(s⁻)⋆`. -/
  negCdt : ℝ → ℝ
  /-- `L¹` mass `‖s⁻‖₁` of the negative part. -/
  negNorm : ℝ

/-- Extensionality for `ScdtTransform`. -/
@[ext]
theorem ScdtTransform.ext {T₁ T₂ : ScdtTransform}
    (h1 : ∀ x, T₁.posCdt x = T₂.posCdt x) (h2 : T₁.posNorm = T₂.posNorm)
    (h3 : ∀ x, T₁.negCdt x = T₂.negCdt x) (h4 : T₁.negNorm = T₂.negNorm) :
    T₁ = T₂ := by
  rcases T₁ with ⟨p₁, u₁, n₁, v₁⟩
  rcases T₂ with ⟨p₂, u₂, n₂, v₂⟩
  dsimp at h1 h2 h3 h4
  rw [funext h1, h2, funext h3, h4]

namespace ScdtTransform

instance : Zero ScdtTransform where
  zero := ⟨0, 0, 0, 0⟩

instance : Add ScdtTransform where
  add T₁ T₂ :=
    ⟨fun x ↦ T₁.posCdt x + T₂.posCdt x, T₁.posNorm + T₂.posNorm,
     fun x ↦ T₁.negCdt x + T₂.negCdt x, T₁.negNorm + T₂.negNorm⟩

instance : Neg ScdtTransform where
  neg T := ⟨fun x ↦ -T.posCdt x, -T.posNorm, fun x ↦ -T.negCdt x, -T.negNorm⟩

instance : Sub ScdtTransform where
  sub T₁ T₂ :=
    ⟨fun x ↦ T₁.posCdt x - T₂.posCdt x, T₁.posNorm - T₂.posNorm,
     fun x ↦ T₁.negCdt x - T₂.negCdt x, T₁.negNorm - T₂.negNorm⟩

instance : SMul ℝ ScdtTransform where
  smul c T := ⟨fun x ↦ c * T.posCdt x, c * T.posNorm, fun x ↦ c * T.negCdt x, c * T.negNorm⟩

/-- `posCdt` coordinate of `0 : ScdtTransform`. -/
@[simp] theorem zero_posCdt (x : ℝ) : (0 : ScdtTransform).posCdt x = 0 := rfl

/-- `posNorm` coordinate of `0 : ScdtTransform`. -/
@[simp] theorem zero_posNorm : (0 : ScdtTransform).posNorm = 0 := rfl

/-- `negCdt` coordinate of `0 : ScdtTransform`. -/
@[simp] theorem zero_negCdt (x : ℝ) : (0 : ScdtTransform).negCdt x = 0 := rfl

/-- `negNorm` coordinate of `0 : ScdtTransform`. -/
@[simp] theorem zero_negNorm : (0 : ScdtTransform).negNorm = 0 := rfl

/-- `posCdt` coordinate of `T₁ + T₂`. -/
@[simp] theorem add_posCdt (T₁ T₂ : ScdtTransform) (x : ℝ) :
    (T₁ + T₂).posCdt x = T₁.posCdt x + T₂.posCdt x := rfl

/-- `posNorm` coordinate of `T₁ + T₂`. -/
@[simp] theorem add_posNorm (T₁ T₂ : ScdtTransform) :
    (T₁ + T₂).posNorm = T₁.posNorm + T₂.posNorm := rfl

/-- `negCdt` coordinate of `T₁ + T₂`. -/
@[simp] theorem add_negCdt (T₁ T₂ : ScdtTransform) (x : ℝ) :
    (T₁ + T₂).negCdt x = T₁.negCdt x + T₂.negCdt x := rfl

/-- `negNorm` coordinate of `T₁ + T₂`. -/
@[simp] theorem add_negNorm (T₁ T₂ : ScdtTransform) :
    (T₁ + T₂).negNorm = T₁.negNorm + T₂.negNorm := rfl

/-- `posCdt` coordinate of `-T`. -/
@[simp] theorem neg_posCdt (T : ScdtTransform) (x : ℝ) : (-T).posCdt x = -T.posCdt x := rfl

/-- `posNorm` coordinate of `-T`. -/
@[simp] theorem neg_posNorm (T : ScdtTransform) : (-T).posNorm = -T.posNorm := rfl

/-- `negCdt` coordinate of `-T`. -/
@[simp] theorem neg_negCdt (T : ScdtTransform) (x : ℝ) : (-T).negCdt x = -T.negCdt x := rfl

/-- `negNorm` coordinate of `-T`. -/
@[simp] theorem neg_negNorm (T : ScdtTransform) : (-T).negNorm = -T.negNorm := rfl

/-- `posCdt` coordinate of `T₁ - T₂`. -/
@[simp] theorem sub_posCdt (T₁ T₂ : ScdtTransform) (x : ℝ) :
    (T₁ - T₂).posCdt x = T₁.posCdt x - T₂.posCdt x := rfl

/-- `posNorm` coordinate of `T₁ - T₂`. -/
@[simp] theorem sub_posNorm (T₁ T₂ : ScdtTransform) :
    (T₁ - T₂).posNorm = T₁.posNorm - T₂.posNorm := rfl

/-- `negCdt` coordinate of `T₁ - T₂`. -/
@[simp] theorem sub_negCdt (T₁ T₂ : ScdtTransform) (x : ℝ) :
    (T₁ - T₂).negCdt x = T₁.negCdt x - T₂.negCdt x := rfl

/-- `negNorm` coordinate of `T₁ - T₂`. -/
@[simp] theorem sub_negNorm (T₁ T₂ : ScdtTransform) :
    (T₁ - T₂).negNorm = T₁.negNorm - T₂.negNorm := rfl

/-- `posCdt` coordinate of `c • T`. -/
@[simp] theorem smul_posCdt (c : ℝ) (T : ScdtTransform) (x : ℝ) :
    (c • T).posCdt x = c * T.posCdt x := rfl

/-- `posNorm` coordinate of `c • T`. -/
@[simp] theorem smul_posNorm (c : ℝ) (T : ScdtTransform) :
    (c • T).posNorm = c * T.posNorm := rfl

/-- `negCdt` coordinate of `c • T`. -/
@[simp] theorem smul_negCdt (c : ℝ) (T : ScdtTransform) (x : ℝ) :
    (c • T).negCdt x = c * T.negCdt x := rfl

/-- `negNorm` coordinate of `c • T`. -/
@[simp] theorem smul_negNorm (c : ℝ) (T : ScdtTransform) :
    (c • T).negNorm = c * T.negNorm := rfl

instance : AddCommGroup ScdtTransform where
  add_assoc a b c := by ext x <;> simp [add_assoc]
  zero_add a := by ext x <;> simp
  add_zero a := by ext x <;> simp
  neg_add_cancel a := by ext x <;> simp
  add_comm a b := by ext x <;> simp [add_comm]
  sub_eq_add_neg a b := by ext x <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ ScdtTransform where
  one_smul a := by ext x <;> simp
  mul_smul c d a := by ext x <;> simp [mul_assoc]
  smul_zero c := by ext x <;> simp
  smul_add c a b := by ext x <;> simp [mul_add]
  add_smul c d a := by ext x <;> simp [add_mul]
  zero_smul a := by ext x <;> simp

end ScdtTransform

/-- One-dimensional Signed Cumulative Distribution Transform (SCDT) of `s` with respect to
positive reference density `r`: `((s⁺)⋆, ‖s⁺‖₁, (s⁻)⋆, ‖s⁻‖₁)` (eq. `\label{signed}`). -/
noncomputable def scdtTransform (r s : ℝ → ℝ) : ScdtTransform where
  posCdt := cdt1D (posPart s) r
  posNorm := ∫ u : ℝ, posPart s u
  negCdt := cdt1D (negPart s) r
  negNorm := ∫ u : ℝ, negPart s u

/-- Definitional unfolding of `scdtTransform`. -/
theorem scdtTransform_def (r s : ℝ → ℝ) :
    scdtTransform r s =
      ⟨cdt1D (posPart s) r, ∫ u : ℝ, posPart s u, cdt1D (negPart s) r, ∫ u : ℝ, negPart s u⟩ :=
  rfl

/-- `posCdt` coordinate of `scdtTransform r s`. -/
@[simp, grind =]
theorem scdtTransform_posCdt (r s : ℝ → ℝ) :
    (scdtTransform r s).posCdt = cdt1D (posPart s) r := rfl

/-- `posNorm` coordinate of `scdtTransform r s`. -/
@[simp, grind =]
theorem scdtTransform_posNorm (r s : ℝ → ℝ) :
    (scdtTransform r s).posNorm = ∫ u : ℝ, posPart s u := rfl

/-- `negCdt` coordinate of `scdtTransform r s`. -/
@[simp, grind =]
theorem scdtTransform_negCdt (r s : ℝ → ℝ) :
    (scdtTransform r s).negCdt = cdt1D (negPart s) r := rfl

/-- `negNorm` coordinate of `scdtTransform r s`. -/
@[simp, grind =]
theorem scdtTransform_negNorm (r s : ℝ → ℝ) :
    (scdtTransform r s).negNorm = ∫ u : ℝ, negPart s u := rfl

/-- Nonnegativity of `(scdtTransform r s).posNorm`. -/
theorem scdtTransform_posNorm_nonneg (r s : ℝ → ℝ) : 0 ≤ (scdtTransform r s).posNorm :=
  integral_posPart_nonneg s

/-- Nonnegativity of `(scdtTransform r s).negNorm`. -/
theorem scdtTransform_negNorm_nonneg (r s : ℝ → ℝ) : 0 ≤ (scdtTransform r s).negNorm :=
  integral_negPart_nonneg s

/-- SCDT of the zero signal with respect to any positive integrable reference `r` is `0`. -/
theorem scdtTransform_zero {r : ℝ → ℝ} (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) :
    scdtTransform r 0 = 0 := by
  ext x
  · rw [scdtTransform_posCdt, posPart_zero, cdt1D_zero_left hr_pos hr_int,
      ScdtTransform.zero_posCdt]
  · simp
  · rw [scdtTransform_negCdt, negPart_zero, cdt1D_zero_left hr_pos hr_int,
      ScdtTransform.zero_negCdt]
  · simp

/-- SCDT of a positive normalized reference `r` with respect to itself is `(id, 1, 0, 0)`. -/
theorem scdtTransform_self {r : ℝ → ℝ} (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r)
    (hr_one : ∫ u : ℝ, r u = 1) :
    scdtTransform r r = ⟨id, 1, 0, 0⟩ := by
  have hr_nonneg : ∀ t, 0 ≤ r t := fun t ↦ (hr_pos t).le
  ext x
  · rw [scdtTransform_posCdt, posPart_eq_self hr_nonneg, cdt1D_self hr_pos hr_int]
    rfl
  · rw [scdtTransform_posNorm, posPart_eq_self hr_nonneg, hr_one]
  · rw [scdtTransform_negCdt, negPart_eq_zero hr_nonneg, cdt1D_zero_left hr_pos hr_int]
    rfl
  · rw [scdtTransform_negNorm, negPart_eq_zero hr_nonneg, Pi.zero_def, integral_zero]

end ScdtStructure

section InjectivityAndInverse

/-- `L^1(ℝ)` injectivity of `scdtTransform r` for any nonnegative integrable reference `r` with
`0 < ∫ u, r u`: if `scdtTransform r s₁` and `scdtTransform r s₂` have equal Jordan masses and
`μ_r`-a.e. equal Jordan CDTs, then `s₁ =ᵐ[volume] s₂`. -/
theorem scdtTransform_inj_ae_of_ae_eq {r s₁ s₂ : ℝ → ℝ} (hr_nonneg : ∀ t, 0 ≤ r t)
    (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u)
    (hs₁ : Integrable s₁ volume) (hs₂ : Integrable s₂ volume)
    (hpos_norm : (scdtTransform r s₁).posNorm = (scdtTransform r s₂).posNorm)
    (hneg_norm : (scdtTransform r s₁).negNorm = (scdtTransform r s₂).negNorm)
    (hpos_cdt : (scdtTransform r s₁).posCdt =ᵐ[normDensityMeasure r] (scdtTransform r s₂).posCdt)
    (hneg_cdt : (scdtTransform r s₁).negCdt =ᵐ[normDensityMeasure r] (scdtTransform r s₂).negCdt) :
    s₁ =ᵐ[volume] s₂ := by
  have hpos := ae_eq_of_cdt1D_ae_eq (posPart_nonneg s₁) (integrable_posPart hs₁)
    (posPart_nonneg s₂) (integrable_posPart hs₂) hr_nonneg hr_int hr_pos hpos_norm hpos_cdt
  have hneg := ae_eq_of_cdt1D_ae_eq (negPart_nonneg s₁) (integrable_negPart hs₁)
    (negPart_nonneg s₂) (integrable_negPart hs₂) hr_nonneg hr_int hr_pos hneg_norm hneg_cdt
  filter_upwards [hpos, hneg] with t hpt hnt
  rw [← posPart_sub_negPart s₁ t, ← posPart_sub_negPart s₂ t, hpt, hnt]

/-- `L^1(ℝ)` injectivity of `scdtTransform r`: if `scdtTransform r s₁ = scdtTransform r s₂`, then
`s₁ =ᵐ[volume] s₂`. -/
theorem scdtTransform_inj_ae {r s₁ s₂ : ℝ → ℝ} (hr_nonneg : ∀ t, 0 ≤ r t)
    (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u)
    (hs₁ : Integrable s₁ volume) (hs₂ : Integrable s₂ volume)
    (heq : scdtTransform r s₁ = scdtTransform r s₂) :
    s₁ =ᵐ[volume] s₂ :=
  scdtTransform_inj_ae_of_ae_eq hr_nonneg hr_int hr_pos hs₁ hs₂
    (congrArg ScdtTransform.posNorm heq) (congrArg ScdtTransform.negNorm heq)
    (EventuallyEq.of_eq (congrArg ScdtTransform.posCdt heq))
    (EventuallyEq.of_eq (congrArg ScdtTransform.negCdt heq))

/-- Predicate defining the target product space `𝒩 × 𝒩` of `main.tex:515–519`:
`𝒩 := {f : ℝ → ℝ non-decreasing} × ℝ⁺`, so `T ∈ 𝒩 × 𝒩` iff `T.posCdt, T.negCdt` are monotone and
`0 ≤ T.posNorm, 0 ≤ T.negNorm`. -/
def IsInScdtCodomain (T : ScdtTransform) : Prop :=
  Monotone T.posCdt ∧ 0 ≤ T.posNorm ∧ Monotone T.negCdt ∧ 0 ≤ T.negNorm

/-- Definitional unfolding of `IsInScdtCodomain`. -/
theorem isInScdtCodomain_iff (T : ScdtTransform) :
    IsInScdtCodomain T ↔
      Monotone T.posCdt ∧ 0 ≤ T.posNorm ∧ Monotone T.negCdt ∧ 0 ≤ T.negNorm :=
  Iff.rfl

/-- **Non-surjectivity onto `𝒩 × 𝒩` (`arXiv:2307.15339v1`, Section 2.5, `main.tex:515–520`)**:
contradicts the claim that `scdtTransform r : L¹(ℝ) → 𝒩 × 𝒩` is a bijection:
1. `T₁ = ⟨fun _ ↦ 1, 0, 0, 0⟩ ∈ 𝒩 × 𝒩` has no preimage under `scdtTransform r` for any positive
   integrable `r`.
2. `T₂ = ⟨id, 1, id, 1⟩ ∈ 𝒩 × 𝒩` (with strictly increasing maps and strictly positive norms) has
   no `L¹(ℝ)` preimage under `scdtTransform r` for any nonnegative `r` with `0 < ∫ r`.
3. Consequently, for any admissible `r`, `scdtTransform r` is not surjective from `L¹(ℝ)` onto
   `𝒩 × 𝒩`. -/
theorem scdtTransform_not_surjective_N_prod_N :
    (let T₁ : ScdtTransform := ⟨fun _ ↦ 1, 0, 0, 0⟩
     IsInScdtCodomain T₁ ∧
       ∀ (r s : ℝ → ℝ), (∀ t, 0 < r t) → Integrable r volume → scdtTransform r s ≠ T₁) ∧
    (let T₂ : ScdtTransform := ⟨id, 1, id, 1⟩
     IsInScdtCodomain T₂ ∧ StrictMono T₂.posCdt ∧ 0 < T₂.posNorm ∧
       StrictMono T₂.negCdt ∧ 0 < T₂.negNorm ∧
       ∀ (r s : ℝ → ℝ), (∀ t, 0 ≤ r t) → Integrable r volume → 0 < ∫ u : ℝ, r u →
         Integrable s volume → scdtTransform r s ≠ T₂) ∧
    (∀ (r : ℝ → ℝ), (∀ t, 0 ≤ r t) → Integrable r volume → 0 < ∫ u : ℝ, r u →
      ¬ ∀ T : ScdtTransform, IsInScdtCodomain T → ∃ s : ℝ → ℝ, Integrable s volume ∧
        scdtTransform r s = T) := by
  let T₁ : ScdtTransform := ⟨fun _ ↦ 1, 0, 0, 0⟩
  let T₂ : ScdtTransform := ⟨id, 1, id, 1⟩
  have hT₁_in : IsInScdtCodomain T₁ :=
    ⟨monotone_const, le_rfl, monotone_const, le_rfl⟩
  have hT₁_no : ∀ (r s : ℝ → ℝ), (∀ t, 0 < r t) → Integrable r volume →
      scdtTransform r s ≠ T₁ := by
    intro r s hr_pos hr_int heq
    have hpn : (∫ u : ℝ, posPart s u) = 0 := congrArg ScdtTransform.posNorm heq
    have hpc0 : (scdtTransform r s).posCdt 0 = 1 :=
      congrFun (congrArg ScdtTransform.posCdt heq) 0
    rw [scdtTransform_posCdt, cdt1D_apply, normDensityMeasure_of_nonpos hpn.le] at hpc0
    obtain ⟨hu0, hu1⟩ := cdf_normDensityMeasure_mem_Ioo hr_pos hr_int 0
    rw [upperQuantile_dirac_zero hu0 hu1] at hpc0
    norm_num at hpc0
  have hT₂_in : IsInScdtCodomain T₂ :=
    ⟨strictMono_id.monotone, by norm_num, strictMono_id.monotone, by norm_num⟩
  have hT₂_no : ∀ (r s : ℝ → ℝ), (∀ t, 0 ≤ r t) → Integrable r volume → 0 < ∫ u : ℝ, r u →
      Integrable s volume → scdtTransform r s ≠ T₂ := by
    intro r s hr_nonneg hr_int hr_pos hs_int heq
    have hpn : (∫ u : ℝ, posPart s u) = 1 := congrArg ScdtTransform.posNorm heq
    have hnn : (∫ u : ℝ, negPart s u) = 1 := congrArg ScdtTransform.negNorm heq
    have hpc : cdt1D (posPart s) r = id := congrArg ScdtTransform.posCdt heq
    have hnc : cdt1D (negPart s) r = id := congrArg ScdtTransform.negCdt heq
    have hae : posPart s =ᵐ[volume] negPart s :=
      ae_eq_of_cdt1D_ae_eq (posPart_nonneg s) (integrable_posPart hs_int)
        (negPart_nonneg s) (integrable_negPart hs_int) hr_nonneg hr_int hr_pos
        (hpn.trans hnn.symm) (EventuallyEq.of_eq (hpc.trans hnc.symm))
    have hzero : posPart s =ᵐ[volume] 0 := by
      filter_upwards [hae] with t ht
      rw [posPart_apply] at ht ⊢
      rw [negPart_apply] at ht
      rcases le_total 0 (s t) with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)] at ht
        rw [ht, max_self]; rfl
      · simp [max_eq_left h]
    have hint0 : (∫ u : ℝ, posPart s u) = 0 := by
      rw [integral_congr_ae hzero, Pi.zero_def, integral_zero]
    linarith
  refine ⟨⟨hT₁_in, hT₁_no⟩,
    ⟨hT₂_in, strictMono_id, by norm_num, strictMono_id, by norm_num, hT₂_no⟩, ?_⟩
  intro r hr_nonneg hr_int hr_pos hsurj
  obtain ⟨s, hs_int, heq⟩ := hsurj T₂ hT₂_in
  exact hT₂_no r s hr_nonneg hr_int hr_pos hs_int heq

/-- Inverse SCDT formula (eq. `\label{SCDT_inv}`, `main.tex:522`): given `T = (f, u, g, v)`,
reconstructs `(u / ‖r‖₁) * r(f† t) * (f†)'(t) - (v / ‖r‖₁) * r(g† t) * (g†)'(t)`
where `f† = genInv T.posCdt` and `g† = genInv T.negCdt` (`main.tex:490`). -/
noncomputable def scdtInverse (r : ℝ → ℝ) (T : ScdtTransform) (t : ℝ) : ℝ :=
  let fDag := genInv T.posCdt
  let gDag := genInv T.negCdt
  (T.posNorm / ∫ u : ℝ, r u) * r (fDag t) * deriv fDag t -
    (T.negNorm / ∫ u : ℝ, r u) * r (gDag t) * deriv gDag t

/-- Definitional unfolding of `scdtInverse`. -/
theorem scdtInverse_def (r : ℝ → ℝ) (T : ScdtTransform) :
    scdtInverse r T = fun t : ℝ ↦
      let fDag := genInv T.posCdt
      let gDag := genInv T.negCdt
      (T.posNorm / ∫ u : ℝ, r u) * r (fDag t) * deriv fDag t -
        (T.negNorm / ∫ u : ℝ, r u) * r (gDag t) * deriv gDag t :=
  rfl

/-- Pointwise evaluation of `scdtInverse`. -/
@[simp, grind =]
theorem scdtInverse_apply (r : ℝ → ℝ) (T : ScdtTransform) (t : ℝ) :
    scdtInverse r T t =
      let fDag := genInv T.posCdt
      let gDag := genInv T.negCdt
      (T.posNorm / ∫ u : ℝ, r u) * r (fDag t) * deriv fDag t -
        (T.negNorm / ∫ u : ℝ, r u) * r (gDag t) * deriv gDag t :=
  rfl

/-- Local inverse reconstruction for `scdtTransform` (eq. `\label{SCDT_inv}`, `main.tex:521–524`)
assuming continuity of `s` at `t` and continuity of the generalized inverses `f†, g†` at `t`. -/
theorem scdtInverse_scdtTransform_of_continuousAt {r s : ℝ → ℝ}
    (hr_pos : ∀ u, 0 < r u) (hr_int : Integrable r volume) (hr_cont : Continuous r)
    (hs_int : Integrable s volume) {t : ℝ} (hs_cont : ContinuousAt s t)
    (hpos_cont : ContinuousAt (genInv (scdtTransform r s).posCdt) t)
    (hneg_cont : ContinuousAt (genInv (scdtTransform r s).negCdt) t) :
    scdtInverse r (scdtTransform r s) t = s t := by
  rw [scdtInverse_apply, scdtTransform_posNorm, scdtTransform_negNorm, scdtTransform_posCdt,
    scdtTransform_negCdt]
  have hp_cont : ContinuousAt (posPart s) t :=
    (continuous_const.max continuous_id).continuousAt.comp hs_cont
  have hn_cont : ContinuousAt (negPart s) t :=
    (continuous_const.max continuous_neg).continuousAt.comp hs_cont
  have hp := genInv_cdt1D_mul_deriv_eq_of_continuousAt hr_pos hr_int (posPart_nonneg s)
    (integrable_posPart hs_int) hp_cont hr_cont.continuousAt hpos_cont
  have hn := genInv_cdt1D_mul_deriv_eq_of_continuousAt hr_pos hr_int (negPart_nonneg s)
    (integrable_negPart hs_int) hn_cont hr_cont.continuousAt hneg_cont
  dsimp only
  rw [hp, hn, posPart_sub_negPart s t]

/-- Exact inverse reconstruction for `scdtTransform` (eq. `\label{SCDT_inv}`, `main.tex:521–524`):
recovers `s t` pointwise whenever `r` is positive, continuous, and integrable, `s ∈ L¹(ℝ)` is
continuous at `t`, and `genInv (scdtTransform r s).posCdt`, `genInv (scdtTransform r s).negCdt`
are differentiable at `t`. -/
theorem scdtInverse_scdtTransform {r s : ℝ → ℝ}
    (hr_pos : ∀ u, 0 < r u) (hr_int : Integrable r volume) (hr_cont : Continuous r)
    (hs_int : Integrable s volume) {t : ℝ} (hs_cont : ContinuousAt s t)
    (hpos_diff : DifferentiableAt ℝ (genInv (scdtTransform r s).posCdt) t)
    (hneg_diff : DifferentiableAt ℝ (genInv (scdtTransform r s).negCdt) t) :
    scdtInverse r (scdtTransform r s) t = s t :=
  scdtInverse_scdtTransform_of_continuousAt hr_pos hr_int hr_cont hs_int hs_cont
    hpos_diff.continuousAt hneg_diff.continuousAt

private lemma setIntegral_Ioo_pos_of_continuous_pos {p : ℝ → ℝ} (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) {a b : ℝ} (hab : a < b)
    (hp_pos : ∀ u ∈ Set.Ioo a b, 0 < p u) :
    0 < ∫ u in Set.Ioo a b, p u := by
  have hp_ion : Integrable p (volume.restrict (Set.Ioo a b)) := hp_int.integrableOn
  rw [integral_pos_iff_support_of_nonneg hp_nonneg hp_ion]
  have hsub : Set.Ioo a b ⊆ Function.support p := fun u hu ↦ (hp_pos u hu).ne'
  have hmeas_eq : volume.restrict (Set.Ioo a b) (Function.support p) = volume (Set.Ioo a b) := by
    rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  rw [hmeas_eq, Real.volume_Ioo]
  simp [hab]

private lemma differentiableAt_genInv_posHermite {a : ℝ} (ha : 0 < a)
    {r : ℝ → ℝ} (hr_pos : ∀ u, 0 < r u) (hr_int : Integrable r volume) (hr_cont : Continuous r)
    {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℝ (genInv (cdt1D (fun u : ℝ ↦ a * max 0 (u * Real.exp (-u ^ 2))) r)) t := by
  let p : ℝ → ℝ := fun u ↦ a * max 0 (u * Real.exp (-u ^ 2))
  have hp_nonneg : ∀ u, 0 ≤ p u := fun u ↦ mul_nonneg ha.le (le_max_left 0 _)
  have hp_cont : Continuous p := by unfold p; fun_prop
  have hp_int : Integrable p volume := by
    have h1 : Integrable (fun u : ℝ ↦ |u| * Real.exp (-u ^ 2)) volume := by
      have hr := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (-1 : ℝ) < 1)
      refine hr.norm.congr (Eventually.of_forall fun u ↦ ?_)
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (h1.const_mul a).mono hp_cont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    dsimp only [p]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha,
      abs_of_nonneg (le_max_left 0 _),
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (max_le (mul_nonneg (abs_nonneg u) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right (le_abs_self u) (Real.exp_pos _).le)) ha.le
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · refine differentiableAt_genInv_cdt1D_of_eventually_eq_zero hp_nonneg hp_int hr_pos hr_int ?_
    change ∀ᶠ u in 𝓝 t, p u = 0
    rw [Metric.eventually_nhds_iff]
    refine ⟨-t / 2, by linarith, fun u hu ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hu
    have hu_neg : u < 0 := by linarith
    have hmul_nonpos : u * Real.exp (-u ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hu_neg.le (Real.exp_pos _).le
    simp [p, max_eq_left hmul_nonpos]
  · have hpos_0t : 0 < ∫ u in Set.Ioo 0 t, p u := by
      refine setIntegral_Ioo_pos_of_continuous_pos hp_nonneg hp_int ht_pos fun u hu ↦ ?_
      have hu_pos : 0 < u * Real.exp (-u ^ 2) := mul_pos hu.1 (Real.exp_pos _)
      exact mul_pos ha (lt_of_lt_of_le hu_pos (le_max_right _ _))
    have hpos_t1 : 0 < ∫ u in Set.Ioo t (t + 1), p u := by
      refine setIntegral_Ioo_pos_of_continuous_pos hp_nonneg hp_int (lt_add_one t)
        fun u hu ↦ ?_
      have hu_pos : 0 < u * Real.exp (-u ^ 2) := mul_pos (ht_pos.trans hu.1) (Real.exp_pos _)
      exact mul_pos ha (lt_of_lt_of_le hu_pos (le_max_right _ _))
    have hp_Iic_pos : 0 < ∫ u in Set.Iic t, p u :=
      hpos_0t.trans_le (setIntegral_mono_set hp_int.integrableOn
        (ae_of_all _ hp_nonneg) (Eventually.of_forall fun u hu ↦ hu.2.le))
    have hp_Ioi_pos : 0 < ∫ u in Set.Ioi t, p u :=
      hpos_t1.trans_le (setIntegral_mono_set hp_int.integrableOn
        (ae_of_all _ hp_nonneg) (Eventually.of_forall fun u hu ↦ hu.1))
    have hp_split : (∫ u in Set.Iic t, p u) + (∫ u in Set.Ioi t, p u) = ∫ u : ℝ, p u := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hp_int.integrableOn hp_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hp_pos : 0 < ∫ u : ℝ, p u := by linarith
    have ht_mem : cdf (normDensityMeasure p) t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_normDensityMeasure_eq hp_nonneg hp_int hp_pos t]
      exact ⟨div_pos hp_Iic_pos hp_pos, (div_lt_one hp_pos).mpr (by linarith)⟩
    exact differentiableAt_genInv_cdt1D_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int
      ht_mem hp_cont.continuousAt hr_cont.continuousAt

private lemma differentiableAt_genInv_negHermite {a : ℝ} (ha : 0 < a)
    {r : ℝ → ℝ} (hr_pos : ∀ u, 0 < r u) (hr_int : Integrable r volume) (hr_cont : Continuous r)
    {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℝ
      (genInv (cdt1D (fun u : ℝ ↦ a * max 0 (-(u * Real.exp (-u ^ 2)))) r)) t := by
  let q : ℝ → ℝ := fun u ↦ a * max 0 (-(u * Real.exp (-u ^ 2)))
  have hq_nonneg : ∀ u, 0 ≤ q u := fun u ↦ mul_nonneg ha.le (le_max_left 0 _)
  have hq_cont : Continuous q := by unfold q; fun_prop
  have hq_int : Integrable q volume := by
    have h1 : Integrable (fun u : ℝ ↦ |u| * Real.exp (-u ^ 2)) volume := by
      have hr := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (-1 : ℝ) < 1)
      refine hr.norm.congr (Eventually.of_forall fun u ↦ ?_)
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (h1.const_mul a).mono hq_cont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    dsimp only [q]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha,
      abs_of_nonneg (le_max_left 0 _),
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (max_le (mul_nonneg (abs_nonneg u) (Real.exp_pos _).le)
        (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs u) (Real.exp_pos _).le))
      ha.le
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have hpos_t1 : 0 < ∫ u in Set.Ioo (t - 1) t, q u := by
      refine setIntegral_Ioo_pos_of_continuous_pos hq_nonneg hq_int (by linarith)
        fun u hu ↦ ?_
      have hu_neg : u < 0 := hu.2.trans ht_neg
      have hmul_pos : 0 < -(u * Real.exp (-u ^ 2)) :=
        neg_pos.mpr (mul_neg_of_neg_of_pos hu_neg (Real.exp_pos _))
      exact mul_pos ha (lt_of_lt_of_le hmul_pos (le_max_right _ _))
    have hpos_t0 : 0 < ∫ u in Set.Ioo t 0, q u := by
      refine setIntegral_Ioo_pos_of_continuous_pos hq_nonneg hq_int ht_neg fun u hu ↦ ?_
      have hmul_pos : 0 < -(u * Real.exp (-u ^ 2)) :=
        neg_pos.mpr (mul_neg_of_neg_of_pos hu.2 (Real.exp_pos _))
      exact mul_pos ha (lt_of_lt_of_le hmul_pos (le_max_right _ _))
    have hq_Iic_pos : 0 < ∫ u in Set.Iic t, q u :=
      hpos_t1.trans_le (setIntegral_mono_set hq_int.integrableOn
        (ae_of_all _ hq_nonneg) (Eventually.of_forall fun u hu ↦ hu.2.le))
    have hq_Ioi_pos : 0 < ∫ u in Set.Ioi t, q u :=
      hpos_t0.trans_le (setIntegral_mono_set hq_int.integrableOn
        (ae_of_all _ hq_nonneg) (Eventually.of_forall fun u hu ↦ hu.1))
    have hq_split : (∫ u in Set.Iic t, q u) + (∫ u in Set.Ioi t, q u) = ∫ u : ℝ, q u := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hq_int.integrableOn hq_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hq_pos : 0 < ∫ u : ℝ, q u := by linarith
    have ht_mem : cdf (normDensityMeasure q) t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [cdf_normDensityMeasure_eq hq_nonneg hq_int hq_pos t]
      exact ⟨div_pos hq_Iic_pos hq_pos, (div_lt_one hq_pos).mpr (by linarith)⟩
    exact differentiableAt_genInv_cdt1D_of_cdf_mem_Ioo hq_nonneg hq_int hq_pos hr_pos hr_int
      ht_mem hq_cont.continuousAt hr_cont.continuousAt
  · refine differentiableAt_genInv_cdt1D_of_eventually_eq_zero hq_nonneg hq_int hr_pos hr_int ?_
    change ∀ᶠ u in 𝓝 t, q u = 0
    rw [Metric.eventually_nhds_iff]
    refine ⟨t / 2, by linarith, fun u hu ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hu
    have hu_pos : 0 < u := by linarith
    have hneg_nonpos : -(u * Real.exp (-u ^ 2)) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg hu_pos.le (Real.exp_pos _).le)
    simp [q, max_eq_left hneg_nonpos]

/-- Differentiability of both generalized inverse channels of
`scdtTransform r (fun u ↦ c * (u * Real.exp (-u ^ 2)))` at every `t ≠ 0` for any `c : ℝ` and
positive continuous integrable `r`. -/
theorem differentiableAt_genInv_scdtTransform_hermite (c : ℝ)
    {r : ℝ → ℝ} (hr_pos : ∀ u, 0 < r u) (hr_int : Integrable r volume) (hr_cont : Continuous r)
    {t : ℝ} (ht : t ≠ 0) :
    let s : ℝ → ℝ := fun u ↦ c * (u * Real.exp (-u ^ 2))
    DifferentiableAt ℝ (genInv (scdtTransform r s).posCdt) t ∧
      DifferentiableAt ℝ (genInv (scdtTransform r s).negCdt) t := by
  intro s
  rw [scdtTransform_posCdt, scdtTransform_negCdt]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have ha : 0 < -c := neg_pos.mpr hc
    have hpos_eq : posPart s = fun u : ℝ ↦ (-c) * max 0 (-(u * Real.exp (-u ^ 2))) := by
      ext u
      rw [posPart_apply]
      dsimp only [s]
      rw [show c * (u * Real.exp (-u ^ 2)) = (-c) * (-(u * Real.exp (-u ^ 2))) by ring,
        mul_max_of_nonneg _ _ ha.le, mul_zero]
    have hneg_eq : negPart s = fun u : ℝ ↦ (-c) * max 0 (u * Real.exp (-u ^ 2)) := by
      ext u
      rw [negPart_apply]
      dsimp only [s]
      rw [show -(c * (u * Real.exp (-u ^ 2))) = (-c) * (u * Real.exp (-u ^ 2)) by ring,
        mul_max_of_nonneg _ _ ha.le, mul_zero]
    rw [hpos_eq, hneg_eq]
    exact ⟨differentiableAt_genInv_negHermite ha hr_pos hr_int hr_cont ht,
      differentiableAt_genInv_posHermite ha hr_pos hr_int hr_cont ht⟩
  · have hs0 : s = 0 := by ext u; simp [s]
    have hcdt0 : cdt1D 0 r = 0 := funext fun x ↦ cdt1D_zero_left hr_pos hr_int x
    rw [hs0, posPart_zero, negPart_zero, hcdt0, genInv_zero]
    exact ⟨differentiableAt_const 0, differentiableAt_const 0⟩
  · have hpos_eq : posPart s = fun u : ℝ ↦ c * max 0 (u * Real.exp (-u ^ 2)) := by
      ext u
      rw [posPart_apply]
      dsimp only [s]
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
    have hneg_eq : negPart s = fun u : ℝ ↦ c * max 0 (-(u * Real.exp (-u ^ 2))) := by
      ext u
      rw [negPart_apply]
      dsimp only [s]
      rw [← mul_neg, mul_max_of_nonneg _ _ hc.le, mul_zero]
    rw [hpos_eq, hneg_eq]
    exact ⟨differentiableAt_genInv_posHermite hc hr_pos hr_int hr_cont ht,
      differentiableAt_genInv_negHermite hc hr_pos hr_int hr_cont ht⟩

/-- **Non-vacuity witness on a genuinely signed signal**: for the normalized Gaussian reference
`r(t) = (√π)⁻¹ exp(-t²)` and signed Hermite-Gaussian `s(t) = t exp(-t²)` (`s(-1) < 0 < s(1)`),
every standing assumption (`∫ r = 1`, `r ∈ L¹ ∩ L²`, `s ∈ L¹ ∩ L²`) and differentiability of
`f†, g†` hold jointly at every `t ≠ 0`, yielding exact pointwise recovery
`scdtInverse r (scdtTransform r s) t = s t`. -/
theorem scdtInverse_scdtTransform_signed_witness :
    let r : ℝ → ℝ := fun t ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2)
    let s : ℝ → ℝ := fun t ↦ t * Real.exp (-t ^ 2)
    (∀ t, 0 < r t) ∧ Integrable r volume ∧ (∫ u : ℝ, r u = 1) ∧ MemLp r 2 volume ∧
      Continuous r ∧ Integrable s volume ∧ MemLp s 2 volume ∧ Continuous s ∧
      s (-1) < 0 ∧ 0 < s 1 ∧
      ∀ t : ℝ, t ≠ 0 →
        DifferentiableAt ℝ (genInv (scdtTransform r s).posCdt) t ∧
        DifferentiableAt ℝ (genInv (scdtTransform r s).negCdt) t ∧
        scdtInverse r (scdtTransform r s) t = s t := by
  let r : ℝ → ℝ := fun t ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2)
  let s : ℝ → ℝ := fun t ↦ t * Real.exp (-t ^ 2)
  have hr_pos : ∀ t, 0 < r t := fun t ↦
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)
  have hg_int : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hr_int : Integrable r volume := hg_int.const_mul _
  have hr_one : (∫ u : ℝ, r u) = 1 := by
    have hg : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [integral_const_mul, hg, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hr_cont : Continuous r := by unfold r; fun_prop
  have hr_l2 : MemLp r 2 volume := by
    refine (memLp_two_iff_integrable_sq hr_cont.aestronglyMeasurable).mpr ?_
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul
      ((Real.sqrt Real.pi)⁻¹ ^ 2)).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [r]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hs_int : Integrable s volume := by
    have hu : Integrable (fun t : ℝ ↦ t * Real.exp (-1 * t ^ 2)) volume := by
      simpa using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    exact hu.congr (Eventually.of_forall fun t ↦ by simp [s])
  have hs_cont : Continuous s := by unfold s; fun_prop
  have hs_l2 : MemLp s 2 volume := by
    refine (memLp_two_iff_integrable_sq hs_cont.aestronglyMeasurable).mpr ?_
    have hr2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2)) volume := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (-1 : ℝ) < 2)
    refine hr2.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [s]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hs_neg1 : s (-1) < 0 := by
    dsimp only [s]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
  have hs_pos1 : 0 < s 1 := by
    dsimp only [s]
    exact mul_pos one_pos (Real.exp_pos _)
  refine ⟨hr_pos, hr_int, hr_one, hr_l2, hr_cont, hs_int, hs_l2, hs_cont, hs_neg1, hs_pos1, ?_⟩
  intro t ht
  have hs_eq : s = fun u : ℝ ↦ (1 : ℝ) * (u * Real.exp (-u ^ 2)) := by
    ext u; simp [s]
  have hd := differentiableAt_genInv_scdtTransform_hermite 1 hr_pos hr_int hr_cont ht
  rw [← hs_eq] at hd
  exact ⟨hd.1, hd.2, scdtInverse_scdtTransform hr_pos hr_int hr_cont hs_int
    hs_cont.continuousAt hd.1 hd.2⟩

end InjectivityAndInverse

section CompositionAndErratum1

/-- Unconditional piecewise SCDT composition property: for `s ∈ L¹(ℝ)`, positive `r ∈ L¹(ℝ)`,
and `g : IncreasingDiffeo1D`, let `sg t = deriv g t * s (g t)`. Then:
- `(scdtTransform r sg).posNorm = (scdtTransform r s).posNorm`,
- `(scdtTransform r sg).negNorm = (scdtTransform r s).negNorm`,
- `(scdtTransform r sg).posCdt x =
    if 0 < (scdtTransform r s).posNorm then g.symm ((scdtTransform r s).posCdt x) else 0`,
- `(scdtTransform r sg).negCdt x =
    if 0 < (scdtTransform r s).negNorm then g.symm ((scdtTransform r s).negCdt x) else 0`. -/
theorem scdtTransform_comp_diffeo_piecewise (g : IncreasingDiffeo1D) {r s : ℝ → ℝ}
    (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) (hs_int : Integrable s volume) :
    let sg : ℝ → ℝ := fun t ↦ deriv g t * s (g t)
    (scdtTransform r sg).posNorm = (scdtTransform r s).posNorm ∧
    (scdtTransform r sg).negNorm = (scdtTransform r s).negNorm ∧
    (∀ x, (scdtTransform r sg).posCdt x =
      if 0 < (scdtTransform r s).posNorm then g.symm ((scdtTransform r s).posCdt x) else 0) ∧
    (∀ x, (scdtTransform r sg).negCdt x =
      if 0 < (scdtTransform r s).negNorm then g.symm ((scdtTransform r s).negCdt x) else 0) := by
  intro sg
  have hpos_eq : posPart sg = fun t ↦ deriv g t * posPart s (g t) :=
    funext (posPart_deriv_mul g s)
  have hneg_eq : negPart sg = fun t ↦ deriv g t * negPart s (g t) :=
    funext (negPart_deriv_mul g s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scdtTransform_posNorm, hpos_eq, g.integral_deriv_mul (posPart s), scdtTransform_posNorm]
  · rw [scdtTransform_negNorm, hneg_eq, g.integral_deriv_mul (negPart s), scdtTransform_negNorm]
  · intro x
    rw [scdtTransform_posCdt, hpos_eq, scdtTransform_posNorm, scdtTransform_posCdt]
    exact cdt1D_comp_diffeo_ite g (posPart_nonneg s) (integrable_posPart hs_int) hr_pos hr_int x
  · intro x
    rw [scdtTransform_negCdt, hneg_eq, scdtTransform_negNorm, scdtTransform_negCdt]
    exact cdt1D_comp_diffeo_ite g (negPart_nonneg s) (integrable_negPart hs_int) hr_pos hr_int x

/-- `normDensityMeasure r`-a.e. piecewise SCDT composition property for any nonnegative
integrable reference density `r` with `0 < ∫ u, r u` (including compactly supported uniform
densities such as `uniformRef1D 0 1`). -/
theorem scdtTransform_comp_diffeo_piecewise_ae (g : IncreasingDiffeo1D) {r s : ℝ → ℝ}
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u)
    (hs_int : Integrable s volume) :
    let sg : ℝ → ℝ := fun t ↦ deriv g t * s (g t)
    (scdtTransform r sg).posNorm = (scdtTransform r s).posNorm ∧
    (scdtTransform r sg).negNorm = (scdtTransform r s).negNorm ∧
    (∀ᵐ x ∂(normDensityMeasure r), (scdtTransform r sg).posCdt x =
      if 0 < (scdtTransform r s).posNorm then g.symm ((scdtTransform r s).posCdt x) else 0) ∧
    (∀ᵐ x ∂(normDensityMeasure r), (scdtTransform r sg).negCdt x =
      if 0 < (scdtTransform r s).negNorm then g.symm ((scdtTransform r s).negCdt x) else 0) := by
  intro sg
  have hpos_eq : posPart sg = fun t ↦ deriv g t * posPart s (g t) :=
    funext (posPart_deriv_mul g s)
  have hneg_eq : negPart sg = fun t ↦ deriv g t * negPart s (g t) :=
    funext (negPart_deriv_mul g s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scdtTransform_posNorm, hpos_eq, g.integral_deriv_mul (posPart s), scdtTransform_posNorm]
  · rw [scdtTransform_negNorm, hneg_eq, g.integral_deriv_mul (negPart s), scdtTransform_negNorm]
  · rw [scdtTransform_posCdt, hpos_eq, scdtTransform_posNorm, scdtTransform_posCdt]
    exact cdt1D_comp_diffeo_ite_ae g (posPart_nonneg s) (integrable_posPart hs_int)
      hr_nonneg hr_int hr_pos
  · rw [scdtTransform_negCdt, hneg_eq, scdtTransform_negNorm, scdtTransform_negCdt]
    exact cdt1D_comp_diffeo_ite_ae g (negPart_nonneg s) (integrable_negPart hs_int)
      hr_nonneg hr_int hr_pos

/-- Repaired Lemma `Composition_Signed`: the verbatim 4-tuple composition identity
`(scdtTransform r sg) = ⟨g.symm ∘ (scdtTransform r s).posCdt, (scdtTransform r s).posNorm,
g.symm ∘ (scdtTransform r s).negCdt, (scdtTransform r s).negNorm⟩`
holds whenever each Jordan part `s±` either has strictly positive mass or `g 0 = 0` (in
particular whenever `s` changes sign with `0 < ∫ s⁺` and `0 < ∫ s⁻`, or when `g 0 = 0`). -/
theorem scdtTransform_comp_diffeo (g : IncreasingDiffeo1D) {r s : ℝ → ℝ}
    (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) (hs_int : Integrable s volume)
    (hpos : 0 < ∫ u : ℝ, posPart s u ∨ g 0 = 0)
    (hneg : 0 < ∫ u : ℝ, negPart s u ∨ g 0 = 0) :
    let sg : ℝ → ℝ := fun t ↦ deriv g t * s (g t)
    scdtTransform r sg =
      ⟨fun x ↦ g.symm ((scdtTransform r s).posCdt x), (scdtTransform r s).posNorm,
       fun x ↦ g.symm ((scdtTransform r s).negCdt x), (scdtTransform r s).negNorm⟩ := by
  intro sg
  have hpos_eq : posPart sg = fun t ↦ deriv g t * posPart s (g t) :=
    funext (posPart_deriv_mul g s)
  have hneg_eq : negPart sg = fun t ↦ deriv g t * negPart s (g t) :=
    funext (negPart_deriv_mul g s)
  ext x
  · rw [scdtTransform_posCdt, hpos_eq, scdtTransform_posCdt]
    rcases hpos with hp | hg0
    · exact cdt1D_comp_diffeo g (posPart_nonneg s) (integrable_posPart hs_int) hp hr_pos hr_int x
    · by_cases hp : 0 < ∫ u : ℝ, posPart s u
      · exact cdt1D_comp_diffeo g (posPart_nonneg s) (integrable_posPart hs_int) hp hr_pos hr_int x
      · exact cdt1D_comp_diffeo_of_nonpos g hg0 (le_of_not_gt hp) hr_pos hr_int x
  · rw [scdtTransform_posNorm, hpos_eq, g.integral_deriv_mul (posPart s), scdtTransform_posNorm]
  · rw [scdtTransform_negCdt, hneg_eq, scdtTransform_negCdt]
    rcases hneg with hn | hg0
    · exact cdt1D_comp_diffeo g (negPart_nonneg s) (integrable_negPart hs_int) hn hr_pos hr_int x
    · by_cases hn : 0 < ∫ u : ℝ, negPart s u
      · exact cdt1D_comp_diffeo g (negPart_nonneg s) (integrable_negPart hs_int) hn hr_pos hr_int x
      · exact cdt1D_comp_diffeo_of_nonpos g hg0 (le_of_not_gt hn) hr_pos hr_int x
  · rw [scdtTransform_negNorm, hneg_eq, g.integral_deriv_mul (negPart s), scdtTransform_negNorm]

/-- **Erratum 1 counterexample (`arXiv:2307.15339v1`, Lemma `Composition_Signed`)**:
For the normalized Gaussian density `s(t) = (√π)⁻¹ exp(-t^2) ∈ L¹(ℝ) ∩ L²(ℝ)` (which satisfies
`s > 0`, `∫ s = 1`, hence `s⁻ = 0` and `(s⁻)⋆ = 0`), normalized Gaussian reference
`r(t) = (√π)⁻¹ exp(-t^2)`, and strictly increasing diffeomorphism `g(t) = t - 1` (`g⁻¹(y) = y + 1`),
the transported signal `s_g(t) = g'(t) s(g(t)) = (√π)⁻¹ exp(-(t-1)^2)` also satisfies `s_g > 0`
and hence `((s_g)⁻)⋆(0) = 0`, whereas `g⁻¹((s⁻)⋆(0)) = g⁻¹(0) = 1 ≠ 0`. -/
theorem erratum1_composition_counterexample :
    ∃ (r s : ℝ → ℝ) (g : IncreasingDiffeo1D),
      (∀ t, 0 < r t) ∧ Integrable r volume ∧ (∫ u : ℝ, r u = 1) ∧ MemLp r 2 volume ∧
      (∀ t, 0 < s t) ∧ Integrable s volume ∧ (∫ u : ℝ, s u = 1) ∧ MemLp s 2 volume ∧
      (scdtTransform r (fun t ↦ deriv g t * s (g t))).negCdt 0 ≠
        g.symm ((scdtTransform r s).negCdt 0) := by
  let r : ℝ → ℝ := fun t ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2)
  let s : ℝ → ℝ := fun t ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2)
  let g : IncreasingDiffeo1D := affineDiffeo1D 1 (-1) zero_lt_one
  have hr_pos : ∀ t, 0 < r t := fun t ↦
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)
  have hr_int : Integrable r volume := by
    have hg : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    exact hg.const_mul _
  have hr_one : (∫ u : ℝ, r u) = 1 := by
    have hg : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [integral_const_mul, hg, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hr_cont : Continuous r := by unfold r; fun_prop
  have hr_l2 : MemLp r 2 volume := by
    refine (memLp_two_iff_integrable_sq hr_cont.aestronglyMeasurable).mpr ?_
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul
      ((Real.sqrt Real.pi)⁻¹ ^ 2)).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [r]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  refine ⟨r, s, g, hr_pos, hr_int, hr_one, hr_l2, hr_pos, hr_int, hr_one, hr_l2, ?_⟩
  let sg : ℝ → ℝ := fun t ↦ deriv g t * s (g t)
  have hsg_nonneg : ∀ t, 0 ≤ sg t := fun t ↦
    mul_nonneg (g.deriv_pos t).le (hr_pos (g t)).le
  have hs_nonneg : ∀ t, 0 ≤ s t := fun t ↦ (hr_pos t).le
  have h1 : (scdtTransform r sg).negCdt 0 = 0 := by
    rw [scdtTransform_negCdt, negPart_eq_zero hsg_nonneg, cdt1D_zero_left hr_pos hr_int]
  have h2 : (scdtTransform r s).negCdt 0 = 0 := by
    rw [scdtTransform_negCdt, negPart_eq_zero hs_nonneg, cdt1D_zero_left hr_pos hr_int]
  rw [h1, h2]
  change (0 : ℝ) ≠ (affineDiffeo1D 1 (-1) zero_lt_one).symm 0
  rw [affineDiffeo1D_symm_apply]
  norm_num

end CompositionAndErratum1

end Papers.arxiv_2307_15339
