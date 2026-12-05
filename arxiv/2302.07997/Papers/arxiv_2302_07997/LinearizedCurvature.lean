module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Papers.arxiv_2302_07997.Perturbation4D

/-!
# Linearized Curvature Tensors and Quadratic Curvature Invariants

This module defines the first-order linearized Riemann, Ricci, and scalar curvature tensors
together with the quadratic curvature action (`eq01` expanded to quadratic order in `h`) and the
five independent `L²` integration-by-parts invariants used to relate `eq01` and `eq03`.

## Main declarations

- `Papers.arxiv_2302_07997.linearizedRiemann`, `linearizedRicci`, `linearizedScalar`,
  `linearizedCurvatureAction`: first-order linearized curvatures and quadratic `eq01` action.
- `Papers.arxiv_2302_07997.div4`, `divdiv4`, `invBox`, `invDivBox`, `invDivDiv`, `invTrBox`,
  `invTrDiv`: covariant divergence and bilinear `L²` invariants of metric perturbations.
- `Papers.arxiv_2302_07997.linearizedCurvatureAction_eq_invs`: reduction of the quadratic
  curvature action to the five bilinear `L²` invariants by integration by parts.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2:
- `\label{eq01}`, `\label{eq02}`: `linearizedRiemann`, `linearizedRicci`, `linearizedScalar`,
  `linearizedCurvatureAction`, `linearizedCurvatureAction_eq_invs`.

## Formalization Notes

None for the definitions and identities proved in this module.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Linearized Curvature Tensors and Divergence Invariants -/

/-- First-order linearized Riemann tensor
`R^{(1)}_{abcd} = (1/2)(∂_b ∂_c h_{ad} + ∂_a ∂_d h_{bc} - ∂_a ∂_c h_{bd} - ∂_b ∂_d h_{ac})`. -/
def linearizedRiemann (h : MetricPerturbation) (a b c d : Fin 4) : 𝓢(Spacetime, ℝ) :=
  (1 / 2 : ℝ) • (partial4 b (partial4 c (h.entry a d)) + partial4 a (partial4 d (h.entry b c)) -
    partial4 a (partial4 c (h.entry b d)) - partial4 b (partial4 d (h.entry a c)))

lemma linearizedRiemann_def (h : MetricPerturbation) (a b c d : Fin 4) :
    linearizedRiemann h a b c d =
      (1 / 2 : ℝ) • (partial4 b (partial4 c (h.entry a d)) +
        partial4 a (partial4 d (h.entry b c)) -
        partial4 a (partial4 c (h.entry b d)) - partial4 b (partial4 d (h.entry a c))) := by rfl

/-- First-order linearized Ricci tensor `R^{(1)}_{bd} = η^{ac} R^{(1)}_{abcd}`. -/
def linearizedRicci (h : MetricPerturbation) (b d : Fin 4) : 𝓢(Spacetime, ℝ) :=
  ∑ a : Fin 4, minkowskiSign a • linearizedRiemann h a b a d

lemma linearizedRicci_def (h : MetricPerturbation) (b d : Fin 4) :
    linearizedRicci h b d =
      ∑ a : Fin 4, minkowskiSign a • linearizedRiemann h a b a d := by rfl

/-- First-order linearized Ricci scalar `R^{(1)} = η^{bd} R^{(1)}_{bd}`. -/
def linearizedScalar (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ b : Fin 4, minkowskiSign b • linearizedRicci h b b

lemma linearizedScalar_def (h : MetricPerturbation) :
    linearizedScalar h = ∑ b : Fin 4, minkowskiSign b • linearizedRicci h b b := by rfl

/-- Quadratic curvature action corresponding to the `h²` expansion of `eq01`:
`∫ (|R^{(1)}|^2 - 2 |Ric^{(1)}|^2 + (1/3) (R^{(1)})^2) d⁴x`. -/
def linearizedCurvatureAction (h : MetricPerturbation) : ℝ :=
  (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
        l2Inner4 (linearizedRiemann h a b c d) (linearizedRiemann h a b c d)) -
    2 * (∑ b : Fin 4, ∑ d : Fin 4,
      (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (linearizedRicci h b d) (linearizedRicci h b d)) +
    (1 / 3 : ℝ) * l2Inner4 (linearizedScalar h) (linearizedScalar h)

lemma linearizedCurvatureAction_def (h : MetricPerturbation) :
    linearizedCurvatureAction h =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
            l2Inner4 (linearizedRiemann h a b c d) (linearizedRiemann h a b c d)) -
        2 * (∑ b : Fin 4, ∑ d : Fin 4,
          (minkowskiSign b * minkowskiSign d) *
            l2Inner4 (linearizedRicci h b d) (linearizedRicci h b d)) +
        (1 / 3 : ℝ) * l2Inner4 (linearizedScalar h) (linearizedScalar h) := by rfl

/-- Covariant 4-divergence `(∂ · h)_b = ∂^a h_{ab}` of a metric perturbation. -/
def div4 (h : MetricPerturbation) (b : Fin 4) : 𝓢(Spacetime, ℝ) :=
  ∑ a : Fin 4, partial4Up a (h.entry a b)

lemma div4_def (h : MetricPerturbation) (b : Fin 4) :
    div4 h b = ∑ a : Fin 4, partial4Up a (h.entry a b) := by rfl

/-- Double covariant 4-divergence `∂^a ∂^b h_{ab}` of a metric perturbation. -/
def divdiv4 (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b))

lemma divdiv4_def (h : MetricPerturbation) :
    divdiv4 h = ∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b)) := by rfl

@[simp]
theorem div4_add (h k : MetricPerturbation) (b : Fin 4) :
    div4 (h + k) b = div4 h b + div4 k b := by
  simp only [div4_def, add_entry, partial4Up_add, Finset.sum_add_distrib]

@[simp]
theorem div4_smul (c : ℝ) (h : MetricPerturbation) (b : Fin 4) :
    div4 (c • h) b = c • div4 h b := by
  simp only [div4_def, smul_entry, partial4Up_smul, Finset.smul_sum]

@[simp]
theorem divdiv4_add (h k : MetricPerturbation) :
    divdiv4 (h + k) = divdiv4 h + divdiv4 k := by
  simp only [divdiv4_def, add_entry, partial4Up_add, Finset.sum_add_distrib]

@[simp]
theorem divdiv4_smul (c : ℝ) (h : MetricPerturbation) :
    divdiv4 (c • h) = c • divdiv4 h := by
  simp only [divdiv4_def, smul_entry, partial4Up_smul, Finset.smul_sum]

theorem divdiv4_eq_sum_entryUp (h : MetricPerturbation) :
    divdiv4 h = ∑ s : Fin 4, ∑ d : Fin 4, partial4 s (partial4 d (h.entryUp s d)) := by
  simp only [divdiv4_def, MetricPerturbation.entryUp_def, partial4Up_def, partial4_smul, smul_smul]

/-- Bilinear `L²` invariant `∫ h_{bg} □² k^{bg} d⁴x`. -/
def invBox (h k : MetricPerturbation) : ℝ :=
  ∑ b : Fin 4, ∑ g : Fin 4,
    (minkowskiSign b * minkowskiSign g) * l2Inner4 (h.entry b g) (waveBox (waveBox (k.entry b g)))

lemma invBox_def (h k : MetricPerturbation) :
    invBox h k = ∑ b : Fin 4, ∑ g : Fin 4,
      (minkowskiSign b * minkowskiSign g) *
        l2Inner4 (h.entry b g) (waveBox (waveBox (k.entry b g))) := by rfl

/-- Bilinear `L²` invariant `∫ h_{bs} □ ∂^s (∂·k)^b d⁴x`. -/
def invDivBox (h k : MetricPerturbation) : ℝ :=
  ∑ b : Fin 4, ∑ s : Fin 4,
    minkowskiSign b * l2Inner4 (h.entry b s) (waveBox (partial4Up s (div4 k b)))

lemma invDivBox_def (h k : MetricPerturbation) :
    invDivBox h k = ∑ b : Fin 4, ∑ s : Fin 4,
      minkowskiSign b * l2Inner4 (h.entry b s) (waveBox (partial4Up s (div4 k b))) := by rfl

/-- Bilinear `L²` invariant `∫ (∂^a ∂^b h_{ab})(∂^c ∂^d k_{cd}) d⁴x`. -/
def invDivDiv (h k : MetricPerturbation) : ℝ :=
  l2Inner4 (divdiv4 h) (divdiv4 k)

lemma invDivDiv_def (h k : MetricPerturbation) :
    invDivDiv h k = l2Inner4 (divdiv4 h) (divdiv4 k) := by rfl

/-- Bilinear `L²` invariant `∫ tr(h) □² tr(k) d⁴x`. -/
def invTrBox (h k : MetricPerturbation) : ℝ :=
  l2Inner4 h.trace (waveBox (waveBox k.trace))

lemma invTrBox_def (h k : MetricPerturbation) :
    invTrBox h k = l2Inner4 h.trace (waveBox (waveBox k.trace)) := by rfl

/-- Symmetrized trace-divergence `L²` invariant
`∫ tr(h) □ ∂^a ∂^b k_{ab} d⁴x + ∫ (∂^a ∂^b h_{ab}) □ tr(k) d⁴x`. -/
def invTrDiv (h k : MetricPerturbation) : ℝ :=
  l2Inner4 h.trace (waveBox (divdiv4 k)) + l2Inner4 (divdiv4 h) (waveBox k.trace)

lemma invTrDiv_def (h k : MetricPerturbation) :
    invTrDiv h k =
      l2Inner4 h.trace (waveBox (divdiv4 k)) + l2Inner4 (divdiv4 h) (waveBox k.trace) := by rfl

theorem invBox_swap (h k : MetricPerturbation) : invBox h k = invBox k h := by
  simp only [invBox_def]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [l2Inner4_waveBox_right, l2Inner4_waveBox_right, l2Inner4_comm]

theorem invDivBox_swap (h k : MetricPerturbation) : invDivBox h k = invDivBox k h := by
  simp only [invDivBox_def, div4_def, partial4Up_sum, waveBox_sum, l2Inner4_sum_right,
    Finset.mul_sum]
  have step (b s a : Fin 4) :
      minkowskiSign b *
          l2Inner4 (h.entry b s) (waveBox (partial4Up s (partial4Up a (k.entry a b)))) =
        minkowskiSign b *
          l2Inner4 (k.entry b a) (waveBox (partial4Up a (partial4Up s (h.entry s b)))) := by
    rw [← partial4Up_waveBox, ← partial4Up_waveBox, l2Inner4_partial4Up_right,
      l2Inner4_partial4Up_right, neg_neg, l2Inner4_comm, ← l2Inner4_waveBox_right,
      h.symm b s, k.symm a b]
  calc ∑ b : Fin 4, ∑ s : Fin 4, ∑ a : Fin 4,
        minkowskiSign b *
          l2Inner4 (h.entry b s) (waveBox (partial4Up s (partial4Up a (k.entry a b))))
      = ∑ b : Fin 4, ∑ s : Fin 4, ∑ a : Fin 4,
          minkowskiSign b *
            l2Inner4 (k.entry b a) (waveBox (partial4Up a (partial4Up s (h.entry s b)))) := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun a _ ↦ step b s a
    _ = ∑ b : Fin 4, ∑ a : Fin 4, ∑ s : Fin 4,
          minkowskiSign b *
            l2Inner4 (k.entry b a) (waveBox (partial4Up a (partial4Up s (h.entry s b)))) := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

theorem invDivDiv_swap (h k : MetricPerturbation) : invDivDiv h k = invDivDiv k h :=
  l2Inner4_comm (divdiv4 h) (divdiv4 k)

theorem invTrBox_swap (h k : MetricPerturbation) : invTrBox h k = invTrBox k h := by
  simp only [invTrBox_def]
  rw [l2Inner4_waveBox_right, l2Inner4_waveBox_right, l2Inner4_comm]

theorem invBox_add_left (h₁ h₂ k : MetricPerturbation) :
    invBox (h₁ + h₂) k = invBox h₁ k + invBox h₂ k := by
  simp only [invBox_def, add_entry, l2Inner4_add_left, mul_add, Finset.sum_add_distrib]

theorem invBox_add_right (h k₁ k₂ : MetricPerturbation) :
    invBox h (k₁ + k₂) = invBox h k₁ + invBox h k₂ := by
  simp only [invBox_def, add_entry, waveBox_add, l2Inner4_add_right, mul_add,
    Finset.sum_add_distrib]

theorem invBox_smul_left (c : ℝ) (h k : MetricPerturbation) :
    invBox (c • h) k = c * invBox h k := by
  simp only [invBox_def, smul_entry, l2Inner4_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem invBox_smul_right (c : ℝ) (h k : MetricPerturbation) :
    invBox h (c • k) = c * invBox h k := by
  simp only [invBox_def, smul_entry, waveBox_smul, l2Inner4_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem invDivBox_add_left (h₁ h₂ k : MetricPerturbation) :
    invDivBox (h₁ + h₂) k = invDivBox h₁ k + invDivBox h₂ k := by
  simp only [invDivBox_def, add_entry, l2Inner4_add_left, mul_add, Finset.sum_add_distrib]

theorem invDivBox_add_right (h k₁ k₂ : MetricPerturbation) :
    invDivBox h (k₁ + k₂) = invDivBox h k₁ + invDivBox h k₂ := by
  simp only [invDivBox_def, div4_add, partial4Up_add, waveBox_add, l2Inner4_add_right, mul_add,
    Finset.sum_add_distrib]

theorem invDivBox_smul_left (c : ℝ) (h k : MetricPerturbation) :
    invDivBox (c • h) k = c * invDivBox h k := by
  simp only [invDivBox_def, smul_entry, l2Inner4_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem invDivBox_smul_right (c : ℝ) (h k : MetricPerturbation) :
    invDivBox h (c • k) = c * invDivBox h k := by
  simp only [invDivBox_def, div4_smul, partial4Up_smul, waveBox_smul, l2Inner4_smul_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem invDivDiv_add_left (h₁ h₂ k : MetricPerturbation) :
    invDivDiv (h₁ + h₂) k = invDivDiv h₁ k + invDivDiv h₂ k := by
  simp only [invDivDiv_def, divdiv4_add, l2Inner4_add_left]

theorem invDivDiv_add_right (h k₁ k₂ : MetricPerturbation) :
    invDivDiv h (k₁ + k₂) = invDivDiv h k₁ + invDivDiv h k₂ := by
  simp only [invDivDiv_def, divdiv4_add, l2Inner4_add_right]

theorem invDivDiv_smul_left (c : ℝ) (h k : MetricPerturbation) :
    invDivDiv (c • h) k = c * invDivDiv h k := by
  simp only [invDivDiv_def, divdiv4_smul, l2Inner4_smul_left]

theorem invDivDiv_smul_right (c : ℝ) (h k : MetricPerturbation) :
    invDivDiv h (c • k) = c * invDivDiv h k := by
  simp only [invDivDiv_def, divdiv4_smul, l2Inner4_smul_right]

theorem invTrBox_add_left (h₁ h₂ k : MetricPerturbation) :
    invTrBox (h₁ + h₂) k = invTrBox h₁ k + invTrBox h₂ k := by
  simp only [invTrBox_def, MetricPerturbation.trace_add, l2Inner4_add_left]

theorem invTrBox_add_right (h k₁ k₂ : MetricPerturbation) :
    invTrBox h (k₁ + k₂) = invTrBox h k₁ + invTrBox h k₂ := by
  simp only [invTrBox_def, MetricPerturbation.trace_add, waveBox_add, l2Inner4_add_right]

theorem invTrBox_smul_left (c : ℝ) (h k : MetricPerturbation) :
    invTrBox (c • h) k = c * invTrBox h k := by
  simp only [invTrBox_def, MetricPerturbation.trace_smul, l2Inner4_smul_left]

theorem invTrBox_smul_right (c : ℝ) (h k : MetricPerturbation) :
    invTrBox h (c • k) = c * invTrBox h k := by
  simp only [invTrBox_def, MetricPerturbation.trace_smul, waveBox_smul, l2Inner4_smul_right]

theorem invTrDiv_eq_two_mul (h : MetricPerturbation) :
    invTrDiv h h = 2 * l2Inner4 (divdiv4 h) (waveBox h.trace) := by
  simp only [invTrDiv_def]
  rw [l2Inner4_waveBox_right h.trace (divdiv4 h), l2Inner4_comm (waveBox h.trace) (divdiv4 h)]
  ring

/-! ### 2. Sum-Permutation Helpers and Linearized Curvature Expansions -/

private lemma sum4_swap12 (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d) =
      ∑ b : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d :=
  Finset.sum_comm

private lemma sum4_swap34 (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4, F a b c d :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum4_swap12_34 (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d) =
      ∑ b : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4, F a b c d := by
  rw [sum4_swap12, sum4_swap34]

private lemma sum4_swap234 (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d) =
      ∑ a : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, F a b c d := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm

private lemma sum4_rot_adbc (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d) =
      ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, F a b c d := by
  rw [sum4_swap34]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum4_rot_dabc (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d) =
      ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, F a b c d := by
  rw [sum4_swap34, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]

private lemma linearizedRiemann_swap_first (h : MetricPerturbation) (a b c d : Fin 4) :
    linearizedRiemann h a b c d = -linearizedRiemann h b a c d := by
  simp only [linearizedRiemann_def]
  ext x
  simp only [neg_apply, smul_apply, sub_apply, add_apply, smul_eq_mul]
  ring

private lemma linearizedRiemann_swap_second (h : MetricPerturbation) (a b c d : Fin 4) :
    linearizedRiemann h a b c d = -linearizedRiemann h a b d c := by
  simp only [linearizedRiemann_def]
  ext x
  simp only [neg_apply, smul_apply, sub_apply, add_apply, smul_eq_mul]
  ring

private lemma linearizedRicci_eq (h : MetricPerturbation) (b d : Fin 4) :
    linearizedRicci h b d =
      (1 / 2 : ℝ) • (partial4 b (div4 h d) + partial4 d (div4 h b) -
        waveBox (h.entry b d) - partial4 b (partial4 d h.trace)) := by
  have t1 : (∑ a : Fin 4, minkowskiSign a • partial4 b (partial4 a (h.entry a d))) =
      partial4 b (div4 h d) := by
    simp only [div4_def, partial4Up_def, partial4_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [partial4_smul]
  have t2 : (∑ a : Fin 4, minkowskiSign a • partial4 a (partial4 d (h.entry b a))) =
      partial4 d (div4 h b) := by
    simp only [div4_def, partial4Up_def, partial4_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [partial4_comm a d, partial4_smul, h.symm b a]
  have t3 : (∑ a : Fin 4, minkowskiSign a • partial4 a (partial4 a (h.entry b d))) =
      waveBox (h.entry b d) := by
    simp only [waveBox_def, partial4Up_def, partial4_smul]
  have t4 : (∑ a : Fin 4, minkowskiSign a • partial4 b (partial4 d (h.entry a a))) =
      partial4 b (partial4 d h.trace) := by
    simp only [MetricPerturbation.trace_def, partial4_sum, partial4_smul]
  have hhalf (x : 𝓢(Spacetime, ℝ)) (a : Fin 4) :
      (minkowskiSign a * (1 / 2 : ℝ)) • x = (1 / 2 : ℝ) • (minkowskiSign a • x) := by
    rw [mul_comm, smul_smul]
  simp only [linearizedRicci_def, linearizedRiemann_def, smul_sub, smul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_smul]
  simp_rw [hhalf, ← Finset.smul_sum]
  rw [t1, t2, t3, t4]

private lemma linearizedScalar_eq (h : MetricPerturbation) :
    linearizedScalar h = divdiv4 h - waveBox h.trace := by
  have hdiv : (∑ b : Fin 4, minkowskiSign b • partial4 b (div4 h b)) = divdiv4 h := by
    simp only [divdiv4_def, div4_def, partial4Up_def, partial4_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [partial4_smul]
    rw [smul_comm, partial4_comm b a]
  have hbox : (∑ b : Fin 4, minkowskiSign b • waveBox (h.entry b b)) = waveBox h.trace := by
    simp only [MetricPerturbation.trace_def, waveBox_sum, waveBox_smul]
  have htr : (∑ b : Fin 4, minkowskiSign b • partial4 b (partial4 b h.trace)) =
      waveBox h.trace := by
    simp only [waveBox_def, partial4Up_def, partial4_smul]
  have hhalf (x : 𝓢(Spacetime, ℝ)) (b : Fin 4) :
      (minkowskiSign b * (1 / 2 : ℝ)) • x = (1 / 2 : ℝ) • (minkowskiSign b • x) := by
    rw [mul_comm, smul_smul]
  simp only [linearizedScalar_def, linearizedRicci_eq, smul_sub, smul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_smul]
  simp_rw [hhalf, ← Finset.smul_sum]
  rw [hdiv, hbox, htr]
  ext x
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma invDivBox_eq_div4_waveBox (h : MetricPerturbation) :
    (∑ d : Fin 4, minkowskiSign d * l2Inner4 (div4 h d) (waveBox (div4 h d))) = -invDivBox h h := by
  simp only [invDivBox_def]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [div4_def, l2Inner4_sum_left, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [l2Inner4_partial4Up_left, ← partial4Up_waveBox, h.symm a d]
  ring

private lemma l2Inner4_linearizedRiemann_sq (h : MetricPerturbation) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
        l2Inner4 (linearizedRiemann h a b c d) (linearizedRiemann h a b c d)) =
      invBox h h - 2 * invDivBox h h + invDivDiv h h := by
  have hmain : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
        l2Inner4 (linearizedRiemann h a b c d) (linearizedRiemann h a b c d)) =
      2 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
          l2Inner4 (partial4 b (partial4 c (h.entry a d))) (linearizedRiemann h a b c d) := by
    have h12 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
          l2Inner4 (partial4 a (partial4 d (h.entry b c))) (linearizedRiemann h a b c d)) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
            l2Inner4 (partial4 b (partial4 c (h.entry a d))) (linearizedRiemann h a b c d) := by
      rw [sum4_swap12_34]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [linearizedRiemann_swap_first h b a d c, linearizedRiemann_swap_second h a b d c,
        neg_neg]
      ring_nf
    have h13 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
          l2Inner4 (partial4 a (partial4 c (h.entry b d))) (linearizedRiemann h a b c d)) =
        -(∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
            l2Inner4 (partial4 b (partial4 c (h.entry a d))) (linearizedRiemann h a b c d)) := by
      rw [sum4_swap12, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [linearizedRiemann_swap_first h b a c d, l2Inner4_neg_right]; ring
    have h14 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
          l2Inner4 (partial4 b (partial4 d (h.entry a c))) (linearizedRiemann h a b c d)) =
        -(∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
            l2Inner4 (partial4 b (partial4 c (h.entry a d))) (linearizedRiemann h a b c d)) := by
      rw [sum4_swap34, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [linearizedRiemann_swap_second h a b d c, l2Inner4_neg_right]; ring
    have hexp (a b c d : Fin 4) :
        l2Inner4 (linearizedRiemann h a b c d) (linearizedRiemann h a b c d) = (1 / 2 : ℝ) *
        (l2Inner4 (partial4 b (partial4 c (h.entry a d))) (linearizedRiemann h a b c d) +
         l2Inner4 (partial4 a (partial4 d (h.entry b c))) (linearizedRiemann h a b c d) -
         l2Inner4 (partial4 a (partial4 c (h.entry b d))) (linearizedRiemann h a b c d) -
         l2Inner4 (partial4 b (partial4 d (h.entry a c))) (linearizedRiemann h a b c d)) := by
      simp only [linearizedRiemann_def, l2Inner4_smul_left, l2Inner4_sub_left, l2Inner4_add_left]
    simp_rw [hexp, mul_sub, mul_add]
    have hp : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ a, ∑ b, ∑ c, ∑ d,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
            ((1 / 2 : ℝ) * f a b c d)) =
          (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ c, ∑ d,
            (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
              f a b c d := by
      intro f
      simp_rw [← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp]
    rw [h12, h13, h14]
    ring
  rw [hmain]
  have hexpR (a b c d : Fin 4) :
      l2Inner4 (partial4 b (partial4 c (h.entry a d))) (linearizedRiemann h a b c d) =
      (1 / 2 : ℝ) * (
        l2Inner4 (partial4 b (partial4 c (h.entry a d))) (partial4 b (partial4 c (h.entry a d))) +
        l2Inner4 (partial4 b (partial4 c (h.entry a d))) (partial4 a (partial4 d (h.entry b c))) -
        l2Inner4 (partial4 b (partial4 c (h.entry a d))) (partial4 a (partial4 c (h.entry b d))) -
        l2Inner4 (partial4 b (partial4 c (h.entry a d)))
          (partial4 b (partial4 d (h.entry a c)))) := by
    simp only [linearizedRiemann_def, l2Inner4_smul_right, l2Inner4_sub_right,
      l2Inner4_add_right]
  have ht1 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
        l2Inner4 (partial4 b (partial4 c (h.entry a d)))
          (partial4 b (partial4 c (h.entry a d)))) = invBox h h := by
    calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
            l2Inner4 (partial4 b (partial4 c (h.entry a d)))
              (partial4 b (partial4 c (h.entry a d))))
        = ∑ a : Fin 4, ∑ d : Fin 4, (minkowskiSign a * minkowskiSign d) * ∑ c : Fin 4,
            minkowskiSign c * ∑ b : Fin 4, minkowskiSign b *
              l2Inner4 (partial4 b (partial4 c (h.entry a d)))
                (partial4 b (partial4 c (h.entry a d))) := by
          rw [sum4_swap234]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a : Fin 4, ∑ d : Fin 4, (minkowskiSign a * minkowskiSign d) *
            (-(∑ c : Fin 4, minkowskiSign c *
              l2Inner4 (partial4 c (h.entry a d)) (partial4 c (waveBox (h.entry a d))))) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [sum_sign_l2Inner4_partial4_sq, partial4_waveBox]; ring
      _ = invBox h h := by
          simp only [invBox_def]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          rw [sum_sign_l2Inner4_partial4_sq, neg_neg]
  have ht2 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
        l2Inner4 (partial4 b (partial4 c (h.entry a d)))
          (partial4 a (partial4 d (h.entry b c)))) = invDivDiv h h := by
    have step (a b c d : Fin 4) :
        (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
          l2Inner4 (partial4 b (partial4 c (h.entry a d)))
            (partial4 a (partial4 d (h.entry b c))) =
          l2Inner4 (partial4Up a (partial4Up d (h.entry a d)))
            (partial4Up b (partial4Up c (h.entry b c))) := by
      rw [l2Inner4_partial4_partial4_left (h.entry a d) _ b c, l2Inner4_comm (h.entry a d),
        partial4_comm c a, partial4_comm b a, partial4_comm c d, partial4_comm b d,
        l2Inner4_partial4_partial4_left _ (h.entry a d) a d, l2Inner4_comm]
      simp only [partial4Up_def, partial4_smul, l2Inner4_smul_left, l2Inner4_smul_right]
      ring
    simp_rw [step]
    rw [sum4_rot_adbc]
    rw [invDivDiv_def, divdiv4_def, l2Inner4_sum_left]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [l2Inner4_sum_left]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [l2Inner4_sum_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [l2Inner4_sum_right]
  have ht3 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
        l2Inner4 (partial4 b (partial4 c (h.entry a d)))
          (partial4 a (partial4 c (h.entry b d)))) = invDivBox h h := by
    have stepc (a b d : Fin 4) :
        (∑ c : Fin 4, minkowskiSign c * l2Inner4 (partial4 b (partial4 c (h.entry a d)))
            (partial4 a (partial4 c (h.entry b d)))) =
          -l2Inner4 (partial4 b (h.entry a d)) (waveBox (partial4 a (h.entry b d))) := by
      have hrew (c : Fin 4) :
          l2Inner4 (partial4 b (partial4 c (h.entry a d)))
              (partial4 a (partial4 c (h.entry b d))) =
            l2Inner4 (partial4 c (partial4 b (h.entry a d)))
              (partial4 c (partial4 a (h.entry b d))) := by
        rw [partial4_comm b c, partial4_comm a c]
      simp_rw [hrew]
      exact sum_sign_l2Inner4_partial4_sq _ _
    calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
            l2Inner4 (partial4 b (partial4 c (h.entry a d)))
              (partial4 a (partial4 c (h.entry b d))))
        = ∑ d : Fin 4, minkowskiSign d * ∑ a : Fin 4, minkowskiSign a *
            ∑ b : Fin 4, minkowskiSign b * ∑ c : Fin 4, minkowskiSign c *
              l2Inner4 (partial4 b (partial4 c (h.entry a d)))
                (partial4 a (partial4 c (h.entry b d))) := by
          rw [sum4_rot_dabc]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      _ = invDivBox h h := by
          simp_rw [stepc]
          simp only [invDivBox_def, div4_def, partial4Up_sum, waveBox_sum, l2Inner4_sum_right,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun b _ ↦ ?_
          rw [l2Inner4_partial4_left, partial4_waveBox, partial4_comm b a, h.symm a d,
            partial4Up_def, partial4Up_def, partial4_smul, waveBox_smul, l2Inner4_smul_right,
            waveBox_smul, l2Inner4_smul_right]
          ring
  have ht4 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
        l2Inner4 (partial4 b (partial4 c (h.entry a d)))
          (partial4 b (partial4 d (h.entry a c)))) = invDivBox h h := by
    have stepb (a c d : Fin 4) :
        (∑ b : Fin 4, minkowskiSign b * l2Inner4 (partial4 b (partial4 c (h.entry a d)))
            (partial4 b (partial4 d (h.entry a c)))) =
          -l2Inner4 (partial4 c (h.entry a d)) (waveBox (partial4 d (h.entry a c))) :=
      sum_sign_l2Inner4_partial4_sq _ _
    calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
            l2Inner4 (partial4 b (partial4 c (h.entry a d)))
              (partial4 b (partial4 d (h.entry a c))))
        = ∑ a : Fin 4, minkowskiSign a * ∑ d : Fin 4, minkowskiSign d *
            ∑ c : Fin 4, minkowskiSign c * ∑ b : Fin 4, minkowskiSign b *
              l2Inner4 (partial4 b (partial4 c (h.entry a d)))
                (partial4 b (partial4 d (h.entry a c))) := by
          rw [sum4_swap234]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = invDivBox h h := by
          simp_rw [stepb]
          simp only [invDivBox_def, div4_def, partial4Up_sum, waveBox_sum, l2Inner4_sum_right,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦
            Finset.sum_congr rfl fun c _ ↦ ?_
          rw [l2Inner4_partial4_left, partial4_waveBox, partial4_comm c d, h.symm a c,
            partial4Up_def, partial4Up_def, partial4_smul, waveBox_smul, l2Inner4_smul_right,
            waveBox_smul, l2Inner4_smul_right]
          ring
  simp_rw [hexpR, mul_sub, mul_add]
  have hp2 : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∑ a, ∑ b, ∑ c, ∑ d,
        (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
          ((1 / 2 : ℝ) * f a b c d)) =
        (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ c, ∑ d,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) * f a b c d := by
    intro f
    simp_rw [← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp2]
  rw [ht1, ht2, ht3, ht4]
  ring

private lemma l2Inner4_linearizedRicci_sq (h : MetricPerturbation) :
    (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (linearizedRicci h b d) (linearizedRicci h b d)) =
      (1 / 4 : ℝ) * invBox h h - (1 / 2 : ℝ) * invDivBox h h +
        (1 / 2 : ℝ) * invDivDiv h h + (1 / 4 : ℝ) * invTrBox h h -
        (1 / 4 : ℝ) * invTrDiv h h := by
  let S (b d : Fin 4) := partial4 b (div4 h d) + partial4 d (div4 h b)
  let M (b d : Fin 4) := waveBox (h.entry b d) + partial4 b (partial4 d h.trace)
  have hRic (b d : Fin 4) : linearizedRicci h b d = (1 / 2 : ℝ) • (S b d - M b d) := by
    rw [linearizedRicci_eq]
    congr 1; simp only [S, M]; ext x; simp; ring
  have hSS : (∑ b : Fin 4, ∑ d : Fin 4,
      (minkowskiSign b * minkowskiSign d) * l2Inner4 (S b d) (S b d)) =
      2 * invDivBox h h + 2 * invDivDiv h h := by
    have h1 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (partial4 b (div4 h d)) (partial4 b (div4 h d))) = invDivBox h h := by
      calc (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
            l2Inner4 (partial4 b (div4 h d)) (partial4 b (div4 h d)))
          = ∑ d : Fin 4, minkowskiSign d * ∑ b : Fin 4, minkowskiSign b *
              l2Inner4 (partial4 b (div4 h d)) (partial4 b (div4 h d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = -(∑ d : Fin 4, minkowskiSign d * l2Inner4 (div4 h d) (waveBox (div4 h d))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [sum_sign_l2Inner4_partial4_sq]; ring
        _ = invDivBox h h := by rw [invDivBox_eq_div4_waveBox, neg_neg]
    have h2 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (partial4 b (div4 h d)) (partial4 d (div4 h b))) = invDivDiv h h := by
      have step (b d : Fin 4) :
          (minkowskiSign b * minkowskiSign d) *
              l2Inner4 (partial4 b (div4 h d)) (partial4 d (div4 h b)) =
            l2Inner4 (partial4Up d (div4 h d)) (partial4Up b (div4 h b)) := by
        rw [l2Inner4_partial4_left, partial4_comm b d, ← l2Inner4_partial4_left]
        simp only [partial4Up_def, l2Inner4_smul_left, l2Inner4_smul_right]
        ring
      simp_rw [step]
      have hsum : (∑ b : Fin 4, partial4Up b (div4 h b)) = divdiv4 h := by
        simp only [divdiv4_def, div4_def, partial4Up_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [partial4Up_comm, h.symm b a]
      simp only [invDivDiv_def, ← hsum, l2Inner4_sum_left, l2Inner4_sum_right]
    have hexp (b d : Fin 4) : l2Inner4 (S b d) (S b d) =
        l2Inner4 (partial4 b (div4 h d)) (partial4 b (div4 h d)) +
        l2Inner4 (partial4 b (div4 h d)) (partial4 d (div4 h b)) +
        l2Inner4 (partial4 d (div4 h b)) (partial4 b (div4 h d)) +
        l2Inner4 (partial4 d (div4 h b)) (partial4 d (div4 h b)) := by
      simp only [S, l2Inner4_add_left, l2Inner4_add_right]; ring
    simp_rw [hexp, mul_add, Finset.sum_add_distrib]
    have h3 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (partial4 d (div4 h b)) (partial4 d (div4 h b))) = invDivBox h h := by
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    have h4 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (partial4 d (div4 h b)) (partial4 b (div4 h d))) = invDivDiv h h := by
      rw [← h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    rw [h1, h2, h4, h3]; ring
  have hMM : (∑ b : Fin 4, ∑ d : Fin 4,
      (minkowskiSign b * minkowskiSign d) * l2Inner4 (M b d) (M b d)) =
      invBox h h + invTrBox h h + invTrDiv h h := by
    have h1 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (waveBox (h.entry b d)) (waveBox (h.entry b d))) = invBox h h := by
      simp only [invBox_def]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← l2Inner4_waveBox_right]
    have h2 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (partial4 b (partial4 d h.trace)) (partial4 b (partial4 d h.trace))) =
        invTrBox h h := by
      calc (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
            l2Inner4 (partial4 b (partial4 d h.trace)) (partial4 b (partial4 d h.trace)))
          = ∑ d : Fin 4, minkowskiSign d * ∑ b : Fin 4, minkowskiSign b *
              l2Inner4 (partial4 b (partial4 d h.trace)) (partial4 b (partial4 d h.trace)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = -(∑ d : Fin 4, minkowskiSign d *
              l2Inner4 (partial4 d h.trace) (partial4 d (waveBox h.trace))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [sum_sign_l2Inner4_partial4_sq, partial4_waveBox]; ring
        _ = invTrBox h h := by
            rw [sum_sign_l2Inner4_partial4_sq, neg_neg, invTrBox_def]
    have h3 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (waveBox (h.entry b d)) (partial4 b (partial4 d h.trace))) =
        l2Inner4 (divdiv4 h) (waveBox h.trace) := by
      have step (b d : Fin 4) :
          (minkowskiSign b * minkowskiSign d) *
              l2Inner4 (waveBox (h.entry b d)) (partial4 b (partial4 d h.trace)) =
            l2Inner4 (partial4Up b (partial4Up d (h.entry b d))) (waveBox h.trace) := by
        rw [l2Inner4_comm, l2Inner4_partial4_partial4_left, l2Inner4_comm, partial4_waveBox,
          partial4_waveBox, ← l2Inner4_waveBox_right]
        simp only [partial4Up_def, partial4_smul, l2Inner4_smul_left]; ring
      simp_rw [step]
      simp only [divdiv4_def, l2Inner4_sum_left]
    have hexp (b d : Fin 4) : l2Inner4 (M b d) (M b d) =
        l2Inner4 (waveBox (h.entry b d)) (waveBox (h.entry b d)) +
        2 * l2Inner4 (waveBox (h.entry b d)) (partial4 b (partial4 d h.trace)) +
        l2Inner4 (partial4 b (partial4 d h.trace)) (partial4 b (partial4 d h.trace)) := by
      simp only [M, l2Inner4_add_right, l2Inner4_comm]; ring
    simp_rw [hexp, mul_add, Finset.sum_add_distrib]
    have h3' : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        (2 * l2Inner4 (waveBox (h.entry b d)) (partial4 b (partial4 d h.trace)))) =
        2 * l2Inner4 (divdiv4 h) (waveBox h.trace) := by
      rw [← h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [h1, h2, h3']
    simp only [invTrDiv_def]
    rw [l2Inner4_waveBox_right h.trace (divdiv4 h), l2Inner4_comm (waveBox h.trace)]; ring
  have hSM : (∑ b : Fin 4, ∑ d : Fin 4,
      (minkowskiSign b * minkowskiSign d) * l2Inner4 (S b d) (M b d)) =
      2 * invDivBox h h + invTrDiv h h := by
    have h1 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (partial4 b (div4 h d)) (waveBox (h.entry b d))) = invDivBox h h := by
      simp only [div4_def, partial4_sum, l2Inner4_sum_left, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [invDivBox_def, div4_def, partial4Up_sum, waveBox_sum, l2Inner4_sum_right,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [l2Inner4_partial4_left, l2Inner4_partial4Up_left, neg_neg, h.symm a d, h.symm b d]
      simp only [partial4Up_def, partial4_smul, waveBox_smul, l2Inner4_smul_right,
        partial4_waveBox]
      ring
    have h2 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (partial4 b (div4 h d)) (partial4 b (partial4 d h.trace))) =
        l2Inner4 (divdiv4 h) (waveBox h.trace) := by
      calc (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
            l2Inner4 (partial4 b (div4 h d)) (partial4 b (partial4 d h.trace)))
          = ∑ d : Fin 4, minkowskiSign d * ∑ b : Fin 4, minkowskiSign b *
              l2Inner4 (partial4 b (div4 h d)) (partial4 b (partial4 d h.trace)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = -(∑ d : Fin 4, minkowskiSign d *
              l2Inner4 (div4 h d) (partial4 d (waveBox h.trace))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [sum_sign_l2Inner4_partial4_sq, partial4_waveBox]; ring
        _ = l2Inner4 (divdiv4 h) (waveBox h.trace) := by
            simp only [divdiv4_def, div4_def, partial4Up_def, partial4_smul, l2Inner4_sum_left,
              Finset.mul_sum]
            rw [← Finset.sum_neg_distrib, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [l2Inner4_partial4_right, partial4_smul, partial4_comm a d]
            simp_rw [l2Inner4_smul_left]
            ring
    have hexp (b d : Fin 4) : l2Inner4 (S b d) (M b d) =
        l2Inner4 (partial4 b (div4 h d)) (waveBox (h.entry b d)) +
        l2Inner4 (partial4 b (div4 h d)) (partial4 b (partial4 d h.trace)) +
        l2Inner4 (partial4 d (div4 h b)) (waveBox (h.entry b d)) +
        l2Inner4 (partial4 d (div4 h b)) (partial4 b (partial4 d h.trace)) := by
      simp only [S, M, l2Inner4_add_left, l2Inner4_add_right]; ring
    simp_rw [hexp, mul_add, Finset.sum_add_distrib]
    have h3 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (partial4 d (div4 h b)) (waveBox (h.entry b d))) = invDivBox h h := by
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [h.symm d b]; ring
    have h4 : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (partial4 d (div4 h b)) (partial4 b (partial4 d h.trace))) =
        l2Inner4 (divdiv4 h) (waveBox h.trace) := by
      rw [← h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [partial4_comm d b]; ring
    rw [h1, h2, h3, h4]
    simp only [invTrDiv_def]
    rw [l2Inner4_waveBox_right h.trace (divdiv4 h), l2Inner4_comm (waveBox h.trace)]; ring
  have hsq (b d : Fin 4) : l2Inner4 (linearizedRicci h b d) (linearizedRicci h b d) =
      (1 / 4 : ℝ) * (l2Inner4 (S b d) (S b d) - 2 * l2Inner4 (S b d) (M b d) +
        l2Inner4 (M b d) (M b d)) := by
    rw [hRic, l2Inner4_smul_left, l2Inner4_smul_right, l2Inner4_sub_left, l2Inner4_sub_right,
      l2Inner4_sub_right, l2Inner4_comm (M b d) (S b d)]
    ring
  have hf1 : (∑ b : Fin 4, ∑ d : Fin 4,
      (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) * l2Inner4 (S b d) (S b d))) =
      (1 / 4 : ℝ) * (2 * invDivBox h h + 2 * invDivDiv h h) := by
    rw [← hSS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hf2 : (∑ b : Fin 4, ∑ d : Fin 4,
      (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) * (2 * l2Inner4 (S b d) (M b d)))) =
      (1 / 2 : ℝ) * (2 * invDivBox h h + invTrDiv h h) := by
    rw [← hSM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hf3 : (∑ b : Fin 4, ∑ d : Fin 4,
      (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) * l2Inner4 (M b d) (M b d))) =
      (1 / 4 : ℝ) * (invBox h h + invTrBox h h + invTrDiv h h) := by
    rw [← hMM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hmul : ∀ b d : Fin 4, (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) *
      (l2Inner4 (S b d) (S b d) - 2 * l2Inner4 (S b d) (M b d) + l2Inner4 (M b d) (M b d))) =
      (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) * l2Inner4 (S b d) (S b d)) -
      (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) * (2 * l2Inner4 (S b d) (M b d))) +
      (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) * l2Inner4 (M b d) (M b d)) := by
    intro b d; ring
  have hsplit : (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) *
      (l2Inner4 (S b d) (S b d) - 2 * l2Inner4 (S b d) (M b d) + l2Inner4 (M b d) (M b d)))) =
      (∑ b : Fin 4, ∑ d : Fin 4,
        (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) * l2Inner4 (S b d) (S b d))) -
      (∑ b : Fin 4, ∑ d : Fin 4,
        (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) * (2 * l2Inner4 (S b d) (M b d)))) +
      (∑ b : Fin 4, ∑ d : Fin 4,
        (minkowskiSign b * minkowskiSign d) * ((1 / 4 : ℝ) * l2Inner4 (M b d) (M b d))) := by
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [hsq]
  rw [hsplit, hf1, hf2, hf3]
  ring

private lemma l2Inner4_linearizedScalar_sq (h : MetricPerturbation) :
    l2Inner4 (linearizedScalar h) (linearizedScalar h) =
      invDivDiv h h - invTrDiv h h + invTrBox h h := by
  rw [linearizedScalar_eq, l2Inner4_sub_left, l2Inner4_sub_right, l2Inner4_sub_right]
  simp only [invDivDiv_def, invTrDiv_def, invTrBox_def]
  rw [← l2Inner4_waveBox_right h.trace (waveBox h.trace),
    l2Inner4_waveBox_right h.trace (divdiv4 h), l2Inner4_comm (waveBox h.trace) (divdiv4 h)]
  ring

/-- Reduction of the quadratic linearized curvature action (`eq01` expanded to order `h²`) to the
five integration-by-parts `L²` invariants. -/
theorem linearizedCurvatureAction_eq_invs (h : MetricPerturbation) :
    linearizedCurvatureAction h =
      (1 / 2 : ℝ) * invBox h h - invDivBox h h + (1 / 3 : ℝ) * invDivDiv h h -
        (1 / 6 : ℝ) * invTrBox h h + (1 / 3 : ℝ) * l2Inner4 (divdiv4 h) (waveBox h.trace) := by
  rw [linearizedCurvatureAction_def, l2Inner4_linearizedRiemann_sq,
    l2Inner4_linearizedRicci_sq, l2Inner4_linearizedScalar_sq, invTrDiv_eq_two_mul]
  ring

end

end Papers.arxiv_2302_07997

end
