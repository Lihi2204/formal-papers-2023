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

public import Papers.arxiv_2302_07997.LinearizedCurvature

/-!
# Linearized Weyl Gravity Action (`eq03`) and First Variation (`eq61`)

This module defines the linearized Weyl Lagrangian and action (`eq03`), proves that
`S_{03}[h] = (1/2) S_{Weyl}^{(2)}[h]`, and derives the Euler-Lagrange variational tensor (`eq61`)
and exact first variation of `S_{03}` by integration by parts.

## Main declarations

- `Papers.arxiv_2302_07997.linearizedWeylBilinLag`, `linearizedWeylLag`,
  `linearizedWeylAction`, `linearizedWeylBilin`: linearized Weyl Lagrangian and action (`eq03`).
- `Papers.arxiv_2302_07997.linearizedWeylAction_eq_half_linearizedCurvatureAction`: proves
  `S_{03}[h] = (1/2) S_{Weyl}^{(2)}[h]`.
- `Papers.arxiv_2302_07997.eulerLagrangeWeylTensor`, `linearizedWeylBilin_symm_eq_eulerLagrange`,
  `linearizedWeylAction_add_smul`, `hasDerivAt_linearizedWeylAction`: Euler-Lagrange tensor
  (`eq61`) and first variation.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2:
- `\label{eq03}`: `linearizedWeylLag`, `linearizedWeylAction`,
  `linearizedWeylAction_eq_half_linearizedCurvatureAction`.
- `\label{eq61}`: `eulerLagrangeWeylTensor`, `linearizedWeylAction_add_smul`,
  `hasDerivAt_linearizedWeylAction`.

## Formalization Notes

The linearized action `\label{eq03}` carries an overall factor `1/2` relative to the quadratic
expansion of `\label{eq01}` (`linearizedWeylAction_eq_half_linearizedCurvatureAction`).
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Linearized Weyl Action (`eq03`) and Euler-Lagrange Tensor (`eq61`) -/

/-- Polarized bilinear integrand of the linearized Weyl Lagrangian (`eq03`). -/
def linearizedWeylBilinLag (h k : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  (-(1 / 2 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ g : Fin 4,
      schwartzMul (partial4 a (partial4 b (h.entryMixed g a))) (waveBox (k.entryUp b g))) +
    ((1 / 2 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ g : Fin 4,
      schwartzMul (partial4 a (partial4 b (h.entryMixed g a)))
        (∑ d : Fin 4, partial4Up g (partial4 d (k.entryUp b d)))) +
    ((1 / 4 : ℝ) • ∑ b : Fin 4, ∑ g : Fin 4,
      schwartzMul (waveBox (h.entry b g)) (waveBox (k.entryUp b g))) -
    ((1 / 12 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4,
      schwartzMul (partial4 a (partial4 b h.trace)) (partial4Up a (partial4Up b k.trace))) -
    ((1 / 3 : ℝ) •
      schwartzMul (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b)))
        (∑ g : Fin 4, ∑ d : Fin 4, partial4Up g (partial4Up d (k.entry g d)))) +
    ((1 / 6 : ℝ) •
      schwartzMul (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b)))
        (waveBox k.trace))

lemma linearizedWeylBilinLag_def (h k : MetricPerturbation) :
    linearizedWeylBilinLag h k =
      (-(1 / 2 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ g : Fin 4,
          schwartzMul (partial4 a (partial4 b (h.entryMixed g a))) (waveBox (k.entryUp b g))) +
        ((1 / 2 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ g : Fin 4,
          schwartzMul (partial4 a (partial4 b (h.entryMixed g a)))
            (∑ d : Fin 4, partial4Up g (partial4 d (k.entryUp b d)))) +
        ((1 / 4 : ℝ) • ∑ b : Fin 4, ∑ g : Fin 4,
          schwartzMul (waveBox (h.entry b g)) (waveBox (k.entryUp b g))) -
        ((1 / 12 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4,
          schwartzMul (partial4 a (partial4 b h.trace)) (partial4Up a (partial4Up b k.trace))) -
        ((1 / 3 : ℝ) •
          schwartzMul (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b)))
            (∑ g : Fin 4, ∑ d : Fin 4, partial4Up g (partial4Up d (k.entry g d)))) +
        ((1 / 6 : ℝ) •
          schwartzMul (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b)))
            (waveBox k.trace)) := by rfl

/-- Linearized Weyl Lagrangian density (`eq03`). -/
def linearizedWeylLag (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  linearizedWeylBilinLag h h

lemma linearizedWeylLag_def (h : MetricPerturbation) :
    linearizedWeylLag h = linearizedWeylBilinLag h h := by rfl

/-- Linearized Weyl action `S[h] = ∫ ℒ_{03}(h) d⁴x` (`eq03`). -/
def linearizedWeylAction (h : MetricPerturbation) : ℝ :=
  ∫ x : Spacetime, linearizedWeylLag h x

lemma linearizedWeylAction_def' (h : MetricPerturbation) :
    linearizedWeylAction h = ∫ x : Spacetime, linearizedWeylLag h x := by rfl

/-- Polarized linearized Weyl action `B_{03}(h, k) = ∫ ℒ_{03}(h, k) d⁴x`. -/
def linearizedWeylBilin (h k : MetricPerturbation) : ℝ :=
  ∫ x : Spacetime, linearizedWeylBilinLag h k x

lemma linearizedWeylBilin_def (h k : MetricPerturbation) :
    linearizedWeylBilin h k = ∫ x : Spacetime, linearizedWeylBilinLag h k x := by rfl

lemma linearizedWeylAction_def (h : MetricPerturbation) :
    linearizedWeylAction h = linearizedWeylBilin h h := by rfl

/-- Euler-Lagrange tensor multiplying `δh_{μν}` in the first variation of `S_{03}` (`eq61`). -/
def eulerLagrangeWeylTensor (h : MetricPerturbation) (μ ν : Fin 4) : 𝓢(Spacetime, ℝ) :=
  -(∑ s : Fin 4, waveBox (partial4Up μ (partial4 s (h.entryUp s ν)))) +
    ((1 / 3 : ℝ) • partial4Up μ (partial4Up ν
      (∑ s : Fin 4, ∑ d : Fin 4, partial4 s (partial4 d (h.entryUp s d))))) +
    ((1 / 2 : ℝ) • waveBox (waveBox (h.entryUp μ ν))) -
    ((1 / 6 : ℝ) * minkowskiEta μ ν) • waveBox (waveBox h.trace) +
    ((1 / 6 : ℝ) • waveBox (partial4Up μ (partial4Up ν h.trace))) +
    ((1 / 6 : ℝ) * minkowskiEta μ ν) • waveBox
      (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b)))

lemma eulerLagrangeWeylTensor_def (h : MetricPerturbation) (μ ν : Fin 4) :
    eulerLagrangeWeylTensor h μ ν =
      -(∑ s : Fin 4, waveBox (partial4Up μ (partial4 s (h.entryUp s ν)))) +
        ((1 / 3 : ℝ) • partial4Up μ (partial4Up ν
          (∑ s : Fin 4, ∑ d : Fin 4, partial4 s (partial4 d (h.entryUp s d))))) +
        ((1 / 2 : ℝ) • waveBox (waveBox (h.entryUp μ ν))) -
        ((1 / 6 : ℝ) * minkowskiEta μ ν) • waveBox (waveBox h.trace) +
        ((1 / 6 : ℝ) • waveBox (partial4Up μ (partial4Up ν h.trace))) +
        ((1 / 6 : ℝ) * minkowskiEta μ ν) • waveBox
          (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b))) := by rfl

/-! ### 2. Integration-by-Parts Reduction and First Variation -/

private lemma integral_schwartz_add (f g : 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, (f + g) x) = (∫ x : Spacetime, f x) + ∫ x : Spacetime, g x := by
  simp only [add_apply]
  exact integral_add f.integrable g.integrable

private lemma integral_schwartz_sub (f g : 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, (f - g) x) = (∫ x : Spacetime, f x) - ∫ x : Spacetime, g x := by
  simp only [sub_apply]
  exact integral_sub f.integrable g.integrable

private lemma integral_schwartz_smul (c : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, (c • f) x) = c * ∫ x : Spacetime, f x := by
  simp only [smul_apply, smul_eq_mul, integral_const_mul]

private lemma integral_schwartz_sum {ι : Type*} (s : Finset ι) (F : ι → 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, (∑ i ∈ s, F i) x) = ∑ i ∈ s, ∫ x : Spacetime, F i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons, add_apply]
    rw [integral_add (F a).integrable (∑ i ∈ s, F i).integrable, ih]

private lemma integral_schwartzMul (f g : 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, schwartzMul f g x) = l2Inner4 f g := by
  simp only [l2Inner4_def, schwartzMul_apply]

private lemma sum3_rot_gab (F : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ g : Fin 4, F a b g) =
      ∑ g : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F a b g := by
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]

private lemma linearizedWeylBilin_eq_basis (h k : MetricPerturbation) :
    linearizedWeylBilin h k =
      (1 / 4 : ℝ) * invBox h k - (1 / 2 : ℝ) * invDivBox h k + (1 / 6 : ℝ) * invDivDiv h k -
        (1 / 12 : ℝ) * invTrBox h k + (1 / 6 : ℝ) * l2Inner4 (divdiv4 h) (waveBox k.trace) := by
  rw [linearizedWeylBilin_def, linearizedWeylBilinLag_def]
  let A₁ : 𝓢(Spacetime, ℝ) := -(1 / 2 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ g : Fin 4,
      schwartzMul (partial4 a (partial4 b (h.entryMixed g a))) (waveBox (k.entryUp b g))
  let A₂ : 𝓢(Spacetime, ℝ) := (1 / 2 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ g : Fin 4,
      schwartzMul (partial4 a (partial4 b (h.entryMixed g a)))
        (∑ d : Fin 4, partial4Up g (partial4 d (k.entryUp b d)))
  let A₃ : 𝓢(Spacetime, ℝ) := (1 / 4 : ℝ) • ∑ b : Fin 4, ∑ g : Fin 4,
      schwartzMul (waveBox (h.entry b g)) (waveBox (k.entryUp b g))
  let A₄ : 𝓢(Spacetime, ℝ) := (1 / 12 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4,
      schwartzMul (partial4 a (partial4 b h.trace)) (partial4Up a (partial4Up b k.trace))
  let A₅ : 𝓢(Spacetime, ℝ) := (1 / 3 : ℝ) •
      schwartzMul (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b)))
        (∑ g : Fin 4, ∑ d : Fin 4, partial4Up g (partial4Up d (k.entry g d)))
  let A₆ : 𝓢(Spacetime, ℝ) := (1 / 6 : ℝ) •
      schwartzMul (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b)))
        (waveBox k.trace)
  change (∫ x : Spacetime, (A₁ + A₂ + A₃ - A₄ - A₅ + A₆) x) = _
  rw [integral_schwartz_add, integral_schwartz_sub, integral_schwartz_sub,
    integral_schwartz_add, integral_schwartz_add]
  have hA₁ : (∫ x : Spacetime, A₁ x) = -(1 / 2 : ℝ) * invDivBox h k := by
    simp only [A₁, integral_schwartz_smul, integral_schwartz_sum, integral_schwartzMul]
    congr 1
    rw [sum3_rot_gab]
    simp only [invDivBox_def, div4_def, partial4Up_sum, waveBox_sum, l2Inner4_sum_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [l2Inner4_partial4_partial4_left]
    simp only [MetricPerturbation.entryMixed_def, MetricPerturbation.entryUp_def, partial4Up_def,
      partial4_smul, waveBox_smul, l2Inner4_smul_left, l2Inner4_smul_right, partial4_waveBox,
      k.symm b g]
    ring
  have hA₂ : (∫ x : Spacetime, A₂ x) = (1 / 2 : ℝ) * invDivDiv h k := by
    simp only [A₂, integral_schwartz_smul, integral_schwartz_sum, integral_schwartzMul]
    congr 1
    have hrew (a b g d : Fin 4) :
        l2Inner4 (partial4 a (partial4 b (h.entryMixed g a)))
            (partial4Up g (partial4 d (k.entryUp b d))) =
          l2Inner4 (partial4Up g (partial4Up a (h.entry g a)))
            (partial4 b (partial4 d (k.entryUp b d))) := by
      rw [partial4_comm a b, l2Inner4_partial4_left, partial4_partial4Up_comm b g,
        l2Inner4_partial4Up_right, neg_neg]
      simp only [MetricPerturbation.entryMixed_def, partial4Up_def, partial4_smul,
        partial4_comm g a]
    simp only [l2Inner4_sum_right]
    simp_rw [hrew]
    rw [sum3_rot_gab]
    conv_rhs => rw [invDivDiv_def, divdiv4_def, divdiv4_eq_sum_entryUp]
    rw [l2Inner4_sum_left]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [l2Inner4_sum_left]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [l2Inner4_sum_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [l2Inner4_sum_right]
  have hA₃ : (∫ x : Spacetime, A₃ x) = (1 / 4 : ℝ) * invBox h k := by
    simp only [A₃, integral_schwartz_smul, integral_schwartz_sum, integral_schwartzMul]
    congr 1
    simp only [invBox_def, MetricPerturbation.entryUp_def, waveBox_smul, l2Inner4_smul_right]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← l2Inner4_waveBox_right]
  have hA₄ : (∫ x : Spacetime, A₄ x) = (1 / 12 : ℝ) * invTrBox h k := by
    simp only [A₄, integral_schwartz_smul, integral_schwartz_sum, integral_schwartzMul]
    congr 1
    simp only [invTrBox_def, waveBox_def, l2Inner4_sum_right, partial4_sum, partial4Up_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [l2Inner4_partial4_partial4_left, partial4_partial4Up_comm b a]
  have hA₅ : (∫ x : Spacetime, A₅ x) = (1 / 3 : ℝ) * invDivDiv h k := by
    simp only [A₅, integral_schwartz_smul, integral_schwartzMul]
    simp_rw [invDivDiv_def, divdiv4_def]
  have hA₆ : (∫ x : Spacetime, A₆ x) = (1 / 6 : ℝ) * l2Inner4 (divdiv4 h) (waveBox k.trace) := by
    simp only [A₆, integral_schwartz_smul, integral_schwartzMul]
    rw [divdiv4_def]
  rw [hA₁, hA₂, hA₃, hA₄, hA₅, hA₆]
  ring

private lemma eulerLagrangeWeylTensor_l2Inner (h k : MetricPerturbation) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, l2Inner4 (h.entry μ ν) (eulerLagrangeWeylTensor k μ ν)) =
      (1 / 2 : ℝ) * invBox h k - invDivBox h k + (1 / 3 : ℝ) * invDivDiv h k -
        (1 / 6 : ℝ) * invTrBox h k + (1 / 6 : ℝ) * invTrDiv h k := by
  simp only [eulerLagrangeWeylTensor_def, l2Inner4_add_right, l2Inner4_sub_right,
    l2Inner4_neg_right, l2Inner4_smul_right, l2Inner4_sum_right, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have ht1 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ s : Fin 4,
      l2Inner4 (h.entry μ ν) (waveBox (partial4Up μ (partial4 s (k.entryUp s ν))))) =
      invDivBox h k := by
    simp only [invDivBox_def, div4_def, partial4Up_sum, waveBox_sum, l2Inner4_sum_right,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦
      Finset.sum_congr rfl fun s _ ↦ ?_
    rw [h.symm μ ν]
    simp only [MetricPerturbation.entryUp_def, partial4Up_def, partial4_smul, waveBox_smul,
      l2Inner4_smul_right]
    ring
  have ht2 : (∑ μ : Fin 4, ∑ ν : Fin 4, (1 / 3 : ℝ) *
      l2Inner4 (h.entry μ ν) (partial4Up μ (partial4Up ν
        (∑ s : Fin 4, ∑ d : Fin 4, partial4 s (partial4 d (k.entryUp s d)))))) =
      (1 / 3 : ℝ) * invDivDiv h k := by
    rw [← divdiv4_eq_sum_entryUp]
    have step (μ ν : Fin 4) :
        l2Inner4 (h.entry μ ν) (partial4Up μ (partial4Up ν (divdiv4 k))) =
          l2Inner4 (partial4Up μ (partial4Up ν (h.entry μ ν))) (divdiv4 k) := by
      rw [l2Inner4_comm, l2Inner4_partial4Up_partial4Up_left, l2Inner4_comm]
    simp_rw [step, ← Finset.mul_sum]
    simp only [invDivDiv_def, divdiv4_def, l2Inner4_sum_left]
  have ht3 : (∑ μ : Fin 4, ∑ ν : Fin 4, (1 / 2 : ℝ) *
      l2Inner4 (h.entry μ ν) (waveBox (waveBox (k.entryUp μ ν)))) =
      (1 / 2 : ℝ) * invBox h k := by
    simp only [invBox_def, MetricPerturbation.entryUp_def, waveBox_smul, l2Inner4_smul_right,
      ← Finset.mul_sum]
  have htr_sum (g : 𝓢(Spacetime, ℝ)) :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ((1 / 6 : ℝ) * minkowskiEta μ ν) * l2Inner4 (h.entry μ ν) g) =
        (1 / 6 : ℝ) * l2Inner4 h.trace g := by
    simp only [MetricPerturbation.trace_def, l2Inner4_sum_left, l2Inner4_smul_left,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp [minkowskiEta_eq_ite_sign, Finset.sum_ite_eq, Finset.mem_univ, mul_assoc]
  have ht4 := htr_sum (waveBox (waveBox k.trace))
  have ht5 : (∑ μ : Fin 4, ∑ ν : Fin 4, (1 / 6 : ℝ) *
      l2Inner4 (h.entry μ ν) (waveBox (partial4Up μ (partial4Up ν k.trace)))) =
      (1 / 6 : ℝ) * l2Inner4 (divdiv4 h) (waveBox k.trace) := by
    have step (μ ν : Fin 4) :
        l2Inner4 (h.entry μ ν) (waveBox (partial4Up μ (partial4Up ν k.trace))) =
          l2Inner4 (partial4Up μ (partial4Up ν (h.entry μ ν))) (waveBox k.trace) := by
      rw [l2Inner4_waveBox_right, l2Inner4_comm, l2Inner4_partial4Up_partial4Up_left,
        l2Inner4_comm, l2Inner4_waveBox_right, partial4Up_waveBox, partial4Up_waveBox]
    simp_rw [step, ← Finset.mul_sum]
    simp only [divdiv4_def, l2Inner4_sum_left]
  have ht6 :=
    htr_sum (waveBox (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (k.entry a b))))
  rw [ht1, ht2, ht3, ht4, ht5, ht6]
  simp only [invTrBox_def, invTrDiv_def, divdiv4_def]
  ring

/-- **Linearized Weyl action equals half of the quadratic curvature action (`eq01` vs `eq03`)**:
`S_{03}[h] = (1/2) S_{Weyl}^{(2)}[h]`. -/
theorem linearizedWeylAction_eq_half_linearizedCurvatureAction (h : MetricPerturbation) :
    linearizedWeylAction h = (1 / 2 : ℝ) * linearizedCurvatureAction h := by
  rw [linearizedWeylAction_def, linearizedWeylBilin_eq_basis, linearizedCurvatureAction_eq_invs]
  ring

private lemma linearizedWeylBilin_add_left (h₁ h₂ k : MetricPerturbation) :
    linearizedWeylBilin (h₁ + h₂) k = linearizedWeylBilin h₁ k + linearizedWeylBilin h₂ k := by
  simp only [linearizedWeylBilin_eq_basis, invBox_add_left, invDivBox_add_left,
    invDivDiv_add_left, invTrBox_add_left, divdiv4_add, l2Inner4_add_left]
  ring

private lemma linearizedWeylBilin_add_right (h k₁ k₂ : MetricPerturbation) :
    linearizedWeylBilin h (k₁ + k₂) = linearizedWeylBilin h k₁ + linearizedWeylBilin h k₂ := by
  simp only [linearizedWeylBilin_eq_basis, invBox_add_right, invDivBox_add_right,
    invDivDiv_add_right, invTrBox_add_right, MetricPerturbation.trace_add, waveBox_add,
    l2Inner4_add_right]
  ring

private lemma linearizedWeylBilin_smul_left (c : ℝ) (h k : MetricPerturbation) :
    linearizedWeylBilin (c • h) k = c * linearizedWeylBilin h k := by
  simp only [linearizedWeylBilin_eq_basis, invBox_smul_left, invDivBox_smul_left,
    invDivDiv_smul_left, invTrBox_smul_left, divdiv4_smul, l2Inner4_smul_left]
  ring

private lemma linearizedWeylBilin_smul_right (c : ℝ) (h k : MetricPerturbation) :
    linearizedWeylBilin h (c • k) = c * linearizedWeylBilin h k := by
  simp only [linearizedWeylBilin_eq_basis, invBox_smul_right, invDivBox_smul_right,
    invDivDiv_smul_right, invTrBox_smul_right, MetricPerturbation.trace_smul, waveBox_smul,
    l2Inner4_smul_right]
  ring

/-- Symmetrized bilinear form equals the `L²` pairing with the Euler-Lagrange tensor (`eq61`). -/
theorem linearizedWeylBilin_symm_eq_eulerLagrange (h k : MetricPerturbation) :
    linearizedWeylBilin h k + linearizedWeylBilin k h =
      ∑ μ : Fin 4, ∑ ν : Fin 4, l2Inner4 (k.entry μ ν) (eulerLagrangeWeylTensor h μ ν) := by
  rw [eulerLagrangeWeylTensor_l2Inner, linearizedWeylBilin_eq_basis, linearizedWeylBilin_eq_basis,
    invBox_swap k h, invDivBox_swap k h, invDivDiv_swap k h, invTrBox_swap k h]
  simp only [invTrDiv_def]
  rw [l2Inner4_waveBox_right k.trace (divdiv4 h), l2Inner4_comm (waveBox k.trace) (divdiv4 h)]
  ring

/-- Exact quadratic expansion `S_{03}[h + ε δh] = S_{03}[h] + ε δS + ε² S_{03}[δh]`. -/
theorem linearizedWeylAction_add_smul (h dh : MetricPerturbation) (ε : ℝ) :
    linearizedWeylAction (h + ε • dh) =
      linearizedWeylAction h +
        ε * (∑ μ : Fin 4, ∑ ν : Fin 4,
          l2Inner4 (dh.entry μ ν) (eulerLagrangeWeylTensor h μ ν)) +
        ε ^ 2 * linearizedWeylAction dh := by
  rw [linearizedWeylAction_def, linearizedWeylBilin_add_left, linearizedWeylBilin_add_right,
    linearizedWeylBilin_add_right, linearizedWeylBilin_smul_left, linearizedWeylBilin_smul_right,
    linearizedWeylBilin_smul_left, linearizedWeylBilin_smul_right,
    ← linearizedWeylBilin_symm_eq_eulerLagrange h dh, ← linearizedWeylAction_def h,
    ← linearizedWeylAction_def dh]
  ring

/-- **First variation (`eq61`)**: derivative of `t ↦ S_{03}[h + t • δh]` at `t = 0`. -/
theorem hasDerivAt_linearizedWeylAction (h dh : MetricPerturbation) :
    HasDerivAt (fun t : ℝ ↦ linearizedWeylAction (h + t • dh))
      (∑ μ : Fin 4, ∑ ν : Fin 4, l2Inner4 (dh.entry μ ν) (eulerLagrangeWeylTensor h μ ν)) 0 := by
  have heq : (fun t : ℝ ↦ linearizedWeylAction (h + t • dh)) =
      fun t : ℝ ↦ linearizedWeylAction h +
        t * (∑ μ : Fin 4, ∑ ν : Fin 4,
          l2Inner4 (dh.entry μ ν) (eulerLagrangeWeylTensor h μ ν)) +
        (t * t) * linearizedWeylAction dh := by
    ext t
    rw [linearizedWeylAction_add_smul h dh t, sq]
  rw [heq]
  refine HasDerivAt.congr_deriv ?_ (by simp : (1 * (∑ μ : Fin 4, ∑ ν : Fin 4,
    l2Inner4 (dh.entry μ ν) (eulerLagrangeWeylTensor h μ ν)) +
      (1 * 0 + 0 * 1) * linearizedWeylAction dh) = _)
  refine HasDerivAt.add ?_ ?_
  · refine HasDerivAt.const_add (linearizedWeylAction h) ?_
    exact (hasDerivAt_id (0 : ℝ)).mul_const _
  · exact ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const _

end

end Papers.arxiv_2302_07997

end
