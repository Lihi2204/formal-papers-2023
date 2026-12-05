module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.GeneralCriteria
public import Papers.arxiv_2305_04144.Commutators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Laurent Polynomial Example (Example 4)

This module formalizes Example 4 (`\label{ExampleTheoremIntOpRepGenKernLaurenPolynomial}`) from
Section 4 (`\label{SecRepreBothLIExample}`) of Djinja, Silvestrov, and Tumwesigye
(`arXiv:2305.04144v1`) under standard Lean axioms, together with the repaired four-equation
Laurent scalar system, an explicit $L^2(\mathbb{R})$ counterexample to the printed system, and the
special solution family commutator and commutativity characterization.

## Main declarations

* `Papers.«arxiv-2305.04144».ex4LaurentLeftA`, `Papers.«arxiv-2305.04144».ex4LaurentRightA`,
  `Papers.«arxiv-2305.04144».ex4LaurentLeftB`, `Papers.«arxiv-2305.04144».ex4LaurentRightB`,
  `Papers.«arxiv-2305.04144».ex4LaurentOpA`, `Papers.«arxiv-2305.04144».ex4LaurentOpB`:
  Laurent polynomial separable integral operators on $[1, 2]$ and their $L^p$ well-definedness.
* `Papers.«arxiv-2305.04144».setIntegral_Icc12_one`,
  `Papers.«arxiv-2305.04144».setIntegral_Icc12_inv`,
  `Papers.«arxiv-2305.04144».setIntegral_Icc12_inv_mul_inv`,
  `Papers.«arxiv-2305.04144».eq_zero_of_ae_const_add_inv_eq_zero_on_Icc`,
  `Papers.«arxiv-2305.04144».eq_zero_of_ae_laurent_prod_eq_zero_on_Icc`: exact integrals on
  $[1, 2]$ and 1D/2D Laurent basis linear independence.
* `Papers.«arxiv-2305.04144».ex4LaurentSystem`,
  `Papers.«arxiv-2305.04144».ex4LaurentOp_comp_eq_smul_comp_sq_iff_system`,
  `Papers.«arxiv-2305.04144».ex4PrintedSystem`,
  `Papers.«arxiv-2305.04144».ex4PrintedSystem_counterexample_lp`: exact four-equation Laurent
  characterization of $A B = \delta B A^2$ and $L^2(\mathbb{R})$ counterexample to the printed
  display.
* `Papers.«arxiv-2305.04144».ex4LaurentOp_special_comp_eq_zero`,
  `Papers.«arxiv-2305.04144».ex4LaurentOpA_special_sq_eq_zero`,
  `Papers.«arxiv-2305.04144».ex4LaurentOp_special_commutator_ae`,
  `Papers.«arxiv-2305.04144».ex4LaurentOpA_special_eq_zero_iff`,
  `Papers.«arxiv-2305.04144».ex4LaurentOpB_special_eq_zero_iff`,
  `Papers.«arxiv-2305.04144».ex4LaurentOp_special_commute_iff`: special Laurent solution family
  satisfying $A B = \delta B A^2 = 0$, explicit commutator formula, and $A B = B A \iff
  \gamma_{A, 2} = 0 \lor \gamma_{B, 2} = 0$.

## Source correspondence

* Section 4, Example 4 (`\label{ExampleTheoremIntOpRepGenKernLaurenPolynomial}`, `main.tex`
  lines 2659–2729): `ex4LaurentLeftA` through `ex4LaurentOp_special_commute_iff`.

## Formalization notes

* In Example 4 (`main.tex` lines 2700–2716), the printed four-equation scalar system contains
  algebraic transcription slips (LHS of Equation 2 omits $\gamma_{B, 1}$, LHS of Equation 3 writes
  $\gamma_{A, 3} \gamma_{A, 2} \frac{1}{2}$ instead of $\gamma_{A, 3} \gamma_{B, 2} \frac{1}{2}$,
  LHS of Equation 4 multiplies $\gamma_{A, 2} \gamma_{B, 1}$ by $\ln 2$, and several RHS terms
  misplace factors of $\ln 2$ or subscripts). Even the paper's own special solution at line 2718
  ($\gamma_{A, 0} = \gamma_{A, 1} = \gamma_{B, 1} = 0$, $\gamma_{A, 2} = 1$,
  $\gamma_{A, 3} = -2 \ln 2$, $\gamma_{B, 2} = 2$) satisfies $A B = \delta B A^2 = 0$ on
  $L^2(\mathbb{R})$ while violating printed Equation 3 (`ex4PrintedSystem_counterexample_lp`).
  The exact equivalent system is proved in `ex4LaurentSystem` and
  `ex4LaurentOp_comp_eq_smul_comp_sq_iff_system`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2305_04144

/-! ### Section 1: Laurent Polynomial Operators and $L^p$ Well-Definedness -/

section ExampleFourOperators

/-- Left kernel factors `a_1..a_4` for the Laurent operator `A` in Example 4 (`main.tex` line 2675,
0-indexed on `Fin 4` corresponding to `γ_{A,0}, γ_{A,1}, γ_{A,2}, γ_{A,3}`). -/
def ex4LaurentLeftA (α β : ℝ) (γA : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  (Set.Icc α β).indicator (fun _ ↦ 1) t * (γA i * if i.1 < 2 then 1 else t⁻¹)

/-- Definitional unfolding lemma for `ex4LaurentLeftA`. -/
theorem ex4LaurentLeftA_def (α β : ℝ) (γA : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    ex4LaurentLeftA α β γA i t =
      (Set.Icc α β).indicator (fun _ ↦ 1) t * (γA i * if i.1 < 2 then 1 else t⁻¹) := by rfl

@[simp] theorem ex4LaurentLeftA_zero (α β : ℝ) (γA : Fin 4 → ℝ) (t : ℝ) :
    ex4LaurentLeftA α β γA 0 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * γA 0 := by
  simp [ex4LaurentLeftA]
@[simp] theorem ex4LaurentLeftA_one (α β : ℝ) (γA : Fin 4 → ℝ) (t : ℝ) :
    ex4LaurentLeftA α β γA 1 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * γA 1 := by
  simp [ex4LaurentLeftA]
@[simp] theorem ex4LaurentLeftA_two (α β : ℝ) (γA : Fin 4 → ℝ) (t : ℝ) :
    ex4LaurentLeftA α β γA 2 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * (γA 2 * t⁻¹) := by
  simp [ex4LaurentLeftA]
@[simp] theorem ex4LaurentLeftA_three (α β : ℝ) (γA : Fin 4 → ℝ) (t : ℝ) :
    ex4LaurentLeftA α β γA 3 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * (γA 3 * t⁻¹) := by
  simp [ex4LaurentLeftA]

/-- Right kernel factors `c_1 = c_3 = 1`, `c_2 = c_4 = s⁻¹` for the Laurent operator `A` in
Example 4 (`main.tex` line 2676, 0-indexed on `Fin 4`). -/
def ex4LaurentRightA (i : Fin 4) (s : ℝ) : ℝ :=
  if i.1 % 2 = 0 then 1 else s⁻¹

/-- Definitional unfolding lemma for `ex4LaurentRightA`. -/
theorem ex4LaurentRightA_def (i : Fin 4) (s : ℝ) :
    ex4LaurentRightA i s = if i.1 % 2 = 0 then 1 else s⁻¹ := by rfl

@[simp] theorem ex4LaurentRightA_zero (s : ℝ) : ex4LaurentRightA 0 s = 1 := by
  simp [ex4LaurentRightA]
@[simp] theorem ex4LaurentRightA_one (s : ℝ) : ex4LaurentRightA 1 s = s⁻¹ := by
  simp [ex4LaurentRightA]
@[simp] theorem ex4LaurentRightA_two (s : ℝ) : ex4LaurentRightA 2 s = 1 := by
  simp [ex4LaurentRightA]
@[simp] theorem ex4LaurentRightA_three (s : ℝ) : ex4LaurentRightA 3 s = s⁻¹ := by
  simp [ex4LaurentRightA]

/-- Left kernel factors `b_1, b_2` for the Laurent operator `B` in Example 4 (`main.tex` line 2677,
0-indexed on `Fin 2` corresponding to `γ_{B,1}, γ_{B,2}`). -/
def ex4LaurentLeftB (α β : ℝ) (γB : Fin 2 → ℝ) (k : Fin 2) (t : ℝ) : ℝ :=
  (Set.Icc α β).indicator (fun _ ↦ 1) t * (γB k * if k = 0 then 1 else t⁻¹)

/-- Definitional unfolding lemma for `ex4LaurentLeftB`. -/
theorem ex4LaurentLeftB_def (α β : ℝ) (γB : Fin 2 → ℝ) (k : Fin 2) (t : ℝ) :
    ex4LaurentLeftB α β γB k t =
      (Set.Icc α β).indicator (fun _ ↦ 1) t * (γB k * if k = 0 then 1 else t⁻¹) := by rfl

@[simp] theorem ex4LaurentLeftB_zero (α β : ℝ) (γB : Fin 2 → ℝ) (t : ℝ) :
    ex4LaurentLeftB α β γB 0 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * γB 0 := by
  simp [ex4LaurentLeftB]
@[simp] theorem ex4LaurentLeftB_one (α β : ℝ) (γB : Fin 2 → ℝ) (t : ℝ) :
    ex4LaurentLeftB α β γB 1 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * (γB 1 * t⁻¹) := by
  simp [ex4LaurentLeftB]

/-- Right kernel factors `e_1(s) = s⁻¹`, `e_2(s) = 1` for the Laurent operator `B` in Example 4
(`main.tex` line 2678, 0-indexed on `Fin 2`). -/
def ex4LaurentRightB (k : Fin 2) (s : ℝ) : ℝ :=
  if k = 0 then s⁻¹ else 1

/-- Definitional unfolding lemma for `ex4LaurentRightB`. -/
theorem ex4LaurentRightB_def (k : Fin 2) (s : ℝ) :
    ex4LaurentRightB k s = if k = 0 then s⁻¹ else 1 := by rfl

@[simp] theorem ex4LaurentRightB_zero (s : ℝ) : ex4LaurentRightB 0 s = s⁻¹ := by
  simp [ex4LaurentRightB]
@[simp] theorem ex4LaurentRightB_one (s : ℝ) : ex4LaurentRightB 1 s = 1 := by
  simp [ex4LaurentRightB]

private theorem continuousOn_inv_Icc_of_pos {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc α β) :=
  continuousOn_inv₀.mono fun _ ht ↦ (hα.trans_le ht.1).ne'

/-- `ex4LaurentLeftA α β γA i` belongs to `L^p(ℝ, volume)` whenever `0 < α`
(`main.tex` lines 2681–2684). -/
theorem ex4LaurentLeftA_memLp (p : ℝ≥0∞) (α β : ℝ) (hα : 0 < α) (γA : Fin 4 → ℝ) (i : Fin 4) :
    MemLp (ex4LaurentLeftA α β γA i) p volume := by
  rw [funext (ex4LaurentLeftA_def α β γA i)]
  refine memLp_indicator_mul_of_continuousOn_Icc (continuousOn_const.mul ?_) p
  by_cases h : i.1 < 2
  · simp only [h, ite_true]; exact continuousOn_const
  · simp only [h, ite_false]; exact continuousOn_inv_Icc_of_pos hα β

/-- `ex4LaurentRightA i` belongs to `L^q(volume.restrict [1, 2])` (`main.tex` line 2691). -/
theorem ex4LaurentRightA_memLp (q : ℝ≥0∞) (i : Fin 4) :
    MemLp (ex4LaurentRightA i) q (volume.restrict (Set.Icc (1 : ℝ) 2)) := by
  rw [funext (ex4LaurentRightA_def i)]
  refine memLp_of_continuousOn_Icc ?_ q
  by_cases h : i.1 % 2 = 0
  · simp only [h, ite_true]; exact continuousOn_const
  · simp only [h, ite_false]; exact continuousOn_inv_Icc_of_pos zero_lt_one 2

/-- `ex4LaurentLeftB α β γB k` belongs to `L^p(ℝ, volume)` whenever `0 < α`
(`main.tex` lines 2686–2688). -/
theorem ex4LaurentLeftB_memLp (p : ℝ≥0∞) (α β : ℝ) (hα : 0 < α) (γB : Fin 2 → ℝ) (k : Fin 2) :
    MemLp (ex4LaurentLeftB α β γB k) p volume := by
  rw [funext (ex4LaurentLeftB_def α β γB k)]
  refine memLp_indicator_mul_of_continuousOn_Icc (continuousOn_const.mul ?_) p
  by_cases hk : k = 0
  · simp only [hk, ite_true]; exact continuousOn_const
  · simp only [hk, ite_false]; exact continuousOn_inv_Icc_of_pos hα β

/-- `ex4LaurentRightB k` belongs to `L^q(volume.restrict [1, 2])` (`main.tex` line 2691). -/
theorem ex4LaurentRightB_memLp (q : ℝ≥0∞) (k : Fin 2) :
    MemLp (ex4LaurentRightB k) q (volume.restrict (Set.Icc (1 : ℝ) 2)) := by
  rw [funext (ex4LaurentRightB_def k)]
  refine memLp_of_continuousOn_Icc ?_ q
  by_cases hk : k = 0
  · simp only [hk, ite_true]; exact continuousOn_inv_Icc_of_pos zero_lt_one 2
  · simp only [hk, ite_false]; exact continuousOn_const

/-- Laurent polynomial separable integral operator `A` on `Lp ℝ p volume` integrated over `[1, 2]`
(`main.tex` lines 2662–2680). -/
def ex4LaurentOpA (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (hα : 0 < α) (γA : Fin 4 → ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  sepIntOp (Set.Icc (1 : ℝ) 2) (ex4LaurentLeftA_memLp p α β hα γA) (ex4LaurentRightA_memLp q)

/-- Definitional unfolding lemma for `ex4LaurentOpA`. -/
theorem ex4LaurentOpA_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (hα : 0 < α) (γA : Fin 4 → ℝ) :
    ex4LaurentOpA p q α β hα γA =
      sepIntOp (Set.Icc (1 : ℝ) 2)
        (ex4LaurentLeftA_memLp p α β hα γA) (ex4LaurentRightA_memLp q) := by rfl

/-- Laurent polynomial separable integral operator `B` on `Lp ℝ p volume` integrated over `[1, 2]`
(`main.tex` lines 2662–2680). -/
def ex4LaurentOpB (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (hα : 0 < α) (γB : Fin 2 → ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  sepIntOp (Set.Icc (1 : ℝ) 2) (ex4LaurentLeftB_memLp p α β hα γB) (ex4LaurentRightB_memLp q)

/-- Definitional unfolding lemma for `ex4LaurentOpB`. -/
theorem ex4LaurentOpB_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (hα : 0 < α) (γB : Fin 2 → ℝ) :
    ex4LaurentOpB p q α β hα γB =
      sepIntOp (Set.Icc (1 : ℝ) 2)
        (ex4LaurentLeftB_memLp p α β hα γB) (ex4LaurentRightB_memLp q) := by rfl

/-- Explicit integral formula for `ex4LaurentOpA` (`main.tex` lines 2664, 2668). -/
theorem coeFn_ex4LaurentOpA (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (hα : 0 < α) (γA : Fin 4 → ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (ex4LaurentOpA p q α β hα γA x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc (1 : ℝ) 2,
        (Set.Icc α β).indicator (fun _ ↦ 1) t *
          (γA 0 + γA 1 * s⁻¹ + γA 2 * t⁻¹ + γA 3 * (t * s)⁻¹) * x s := by
  rw [ex4LaurentOpA_def]
  filter_upwards [coeFn_sepIntOp (Set.Icc (1 : ℝ) 2)
    (ex4LaurentLeftA_memLp p α β hα γA) (ex4LaurentRightA_memLp q) x] with t ht
  rw [ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Fin.sum_univ_four, ex4LaurentLeftA_zero, ex4LaurentLeftA_one, ex4LaurentLeftA_two,
    ex4LaurentLeftA_three, ex4LaurentRightA_zero, ex4LaurentRightA_one, ex4LaurentRightA_two,
    ex4LaurentRightA_three, mul_inv]
  ring

/-- Explicit integral formula for `ex4LaurentOpB` (`main.tex` lines 2664, 2669). -/
theorem coeFn_ex4LaurentOpB (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (hα : 0 < α) (γB : Fin 2 → ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (ex4LaurentOpB p q α β hα γB x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc (1 : ℝ) 2,
        (Set.Icc α β).indicator (fun _ ↦ 1) t * (γB 0 * s⁻¹ + γB 1 * t⁻¹) * x s := by
  rw [ex4LaurentOpB_def]
  filter_upwards [coeFn_sepIntOp (Set.Icc (1 : ℝ) 2)
    (ex4LaurentLeftB_memLp p α β hα γB) (ex4LaurentRightB_memLp q) x] with t ht
  rw [ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Fin.sum_univ_two, ex4LaurentLeftB_zero, ex4LaurentLeftB_one,
    ex4LaurentRightB_zero, ex4LaurentRightB_one]
  ring

end ExampleFourOperators

/-! ### Section 2: Pairings on `[1, 2]`, Basis Independence, and Repaired 4-Equation System -/

section ExampleFourSystem

/-- `∫ s in [1, 2], 1 = 1`. -/
theorem setIntegral_Icc12_one : ∫ _ in Set.Icc (1 : ℝ) 2, (1 : ℝ) = 1 := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; norm_num

/-- `∫ s in [1, 2], s⁻¹ = Real.log 2`. -/
theorem setIntegral_Icc12_inv : ∫ s in Set.Icc (1 : ℝ) 2, s⁻¹ = Real.log 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    integral_inv_of_pos zero_lt_one (by norm_num : (0 : ℝ) < 2), div_one]

/-- `∫ s in [1, 2], s⁻¹ * s⁻¹ = 1 / 2`. -/
theorem setIntegral_Icc12_inv_mul_inv :
    ∫ s in Set.Icc (1 : ℝ) 2, s⁻¹ * s⁻¹ = 1 / 2 := by
  have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt (fun x : ℝ ↦ -x⁻¹) (s⁻¹ * s⁻¹) s := by
    intro s hs; rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
    convert (hasDerivAt_inv (zero_lt_one.trans_le hs.1).ne').neg using 1; field_simp
  have hint : IntervalIntegrable (fun s : ℝ ↦ s⁻¹ * s⁻¹) volume 1 2 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact (continuousOn_inv_Icc_of_pos zero_lt_one 2).mul
      (continuousOn_inv_Icc_of_pos zero_lt_one 2)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num

/-- One-dimensional Laurent basis linear independence on `[u, v]` (`0 < u < v`): if
`c₀ + c₁ * x⁻¹ = 0` almost everywhere on `[u, v]`, then `c₀ = 0` and `c₁ = 0`. -/
theorem eq_zero_of_ae_const_add_inv_eq_zero_on_Icc {u v : ℝ} (hu : 0 < u) (huv : u < v)
    {c₀ c₁ : ℝ}
    (hae : (fun x : ℝ ↦ c₀ + c₁ * x⁻¹) =ᵐ[volume.restrict (Set.Icc u v)] 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ c₀ + c₁ * x⁻¹) (Set.Icc u v) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_inv_Icc_of_pos hu v))
  have hpt := ae_eq_zero_of_continuousOn_Icc huv hcont hae
  have h1 : c₀ + c₁ * u⁻¹ = 0 := hpt u ⟨le_rfl, huv.le⟩
  have h2 : c₀ + c₁ * v⁻¹ = 0 := hpt v ⟨huv.le, le_rfl⟩
  have hu0 : u ≠ 0 := hu.ne'
  have hv0 : v ≠ 0 := (hu.trans huv).ne'
  have hdiff : c₁ * (v - u) = 0 := by
    have hsub : c₁ * (u⁻¹ - v⁻¹) = 0 := by linarith
    have hid : (u⁻¹ - v⁻¹) * (u * v) = v - u := by field_simp
    calc c₁ * (v - u) = c₁ * ((u⁻¹ - v⁻¹) * (u * v)) := by rw [hid]
      _ = c₁ * (u⁻¹ - v⁻¹) * (u * v) := by ring
      _ = 0 := by rw [hsub, zero_mul]
  have hc₁ : c₁ = 0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr huv.ne')
  exact ⟨by simpa [hc₁] using h1, hc₁⟩

/-- Two-dimensional Laurent basis linear independence on `[u₁, v₁] × [u₂, v₂]`
(`0 < u₁ < v₁`, `0 < u₂ < v₂`) for `{1, s⁻¹, t⁻¹, t⁻¹ s⁻¹}`. -/
theorem eq_zero_of_ae_laurent_prod_eq_zero_on_Icc {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 0 < u₁) (h₁ : u₁ < v₁) (hu₂ : 0 < u₂) (h₂ : u₂ < v₂)
    {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc u₁ v₁),
      ∀ᵐ s ∂volume.restrict (Set.Icc u₂ v₂),
        c₀₀ + c₀₁ * s⁻¹ + c₁₀ * t⁻¹ + c₁₁ * t⁻¹ * s⁻¹ = 0) :
    c₀₀ = 0 ∧ c₀₁ = 0 ∧ c₁₀ = 0 ∧ c₁₁ = 0 := by
  have hslice : ∀ᵐ t ∂volume.restrict (Set.Icc u₁ v₁),
      (c₀₀ + c₁₀ * t⁻¹ = 0) ∧ (c₀₁ + c₁₁ * t⁻¹ = 0) := by
    filter_upwards [hae] with t ht
    refine eq_zero_of_ae_const_add_inv_eq_zero_on_Icc hu₂ h₂ ?_
    filter_upwards [ht] with s hs; simp only [Pi.zero_apply]; linear_combination hs
  have h0 := eq_zero_of_ae_const_add_inv_eq_zero_on_Icc hu₁ h₁ (hslice.mono fun _ ht ↦ ht.1)
  have h1 := eq_zero_of_ae_const_add_inv_eq_zero_on_Icc hu₁ h₁ (hslice.mono fun _ ht ↦ ht.2)
  exact ⟨h0.1, h1.1, h0.2, h1.2⟩

private theorem pairingQ_Icc12_ind_pow {α β : ℝ} (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (c : ℝ) (p₁ p₂ : Prop) [Decidable p₁] [Decidable p₂] :
    pairingQ volume (Set.Icc (1 : ℝ) 2)
      (fun u ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) u * (c * if p₁ then 1 else u⁻¹))
      (fun u ↦ if p₂ then 1 else u⁻¹) =
      c * if p₁ then (if p₂ then 1 else Real.log 2) else (if p₂ then Real.log 2 else 1 / 2) := by
  rw [pairingQ_def]
  have hcongr : Set.EqOn
      (fun u ↦ ((Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) u * (c * if p₁ then 1 else u⁻¹)) *
        (if p₂ then 1 else u⁻¹))
      (fun u ↦ c * ((if p₁ then 1 else u⁻¹) * (if p₂ then 1 else u⁻¹)))
      (Set.Icc (1 : ℝ) 2) := fun u hu ↦ by
    have hu' : u ∈ Set.Icc α β := ⟨hα1.trans hu.1, hu.2.trans h2β⟩
    simp only [Set.indicator_of_mem hu']; ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul]; congr 1
  by_cases hp₁ : p₁ <;> by_cases hp₂ : p₂ <;>
    simp only [hp₁, hp₂, ↓reduceIte, mul_one, one_mul,
      setIntegral_Icc12_one, setIntegral_Icc12_inv, setIntegral_Icc12_inv_mul_inv]

private theorem pairingQ_ex4LeftB_ex4RightA {α β : ℝ} (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (γB : Fin 2 → ℝ) (k : Fin 2) (m : Fin 4) :
    pairingQ volume (Set.Icc (1 : ℝ) 2) (ex4LaurentLeftB α β γB k) (ex4LaurentRightA m) =
      γB k * if k = 0 then (if m.1 % 2 = 0 then 1 else Real.log 2)
        else (if m.1 % 2 = 0 then Real.log 2 else 1 / 2) := by
  rw [funext (ex4LaurentLeftB_def α β γB k), funext (ex4LaurentRightA_def m)]
  exact pairingQ_Icc12_ind_pow hα1 h2β (γB k) (k = 0) (m.1 % 2 = 0)

private theorem pairingQ_ex4RightB_ex4LeftA {α β : ℝ} (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (γA : Fin 4 → ℝ) (k : Fin 2) (i : Fin 4) :
    pairingQ volume (Set.Icc (1 : ℝ) 2) (ex4LaurentRightB k) (ex4LaurentLeftA α β γA i) =
      γA i * if i.1 < 2 then (if k ≠ 0 then 1 else Real.log 2)
        else (if k ≠ 0 then Real.log 2 else 1 / 2) := by
  have hr : ex4LaurentRightB k = fun u ↦ if k ≠ 0 then 1 else u⁻¹ := by
    ext u; by_cases hk : k = 0 <;> simp [ex4LaurentRightB_def, hk]
  rw [pairingQ_comm, funext (ex4LaurentLeftA_def α β γA i), hr]
  exact pairingQ_Icc12_ind_pow hα1 h2β (γA i) (i.1 < 2) (k ≠ 0)

private theorem pairingQ_ex4LeftA_ex4RightA {α β : ℝ} (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (γA : Fin 4 → ℝ) (i j : Fin 4) :
    pairingQ volume (Set.Icc (1 : ℝ) 2) (ex4LaurentLeftA α β γA i) (ex4LaurentRightA j) =
      γA i * if i.1 < 2 then (if j.1 % 2 = 0 then 1 else Real.log 2)
        else (if j.1 % 2 = 0 then Real.log 2 else 1 / 2) := by
  rw [funext (ex4LaurentLeftA_def α β γA i), funext (ex4LaurentRightA_def j)]
  exact pairingQ_Icc12_ind_pow hα1 h2β (γA i) (i.1 < 2) (j.1 % 2 = 0)

/-- Repaired exact 4-equation Laurent scalar system characterizing `A ∘L B = δ • (B ∘L A ^ 2)` in
Example 4 (`main.tex` lines 2700–2716, 0-indexed `γA : Fin 4 → ℝ` for `γ_{A,0}..γ_{A,3}` and
`γB : Fin 2 → ℝ` for `γ_{B,1}, γ_{B,2}`). -/
def ex4LaurentSystem (δ : ℝ) (γA : Fin 4 → ℝ) (γB : Fin 2 → ℝ) : Prop :=
  (γA 0 * γB 1 * Real.log 2 + γA 1 * γB 1 * (1 / 2) =
    δ * γB 0 * (γA 0 ^ 2 * Real.log 2 + γA 0 * γA 2 * Real.log 2 ^ 2 +
      γA 1 * γA 0 * Real.log 2 ^ 2 + γA 1 * γA 2 * (Real.log 2 / 2) +
      γA 2 * γA 0 * (1 / 2) + γA 2 ^ 2 * (Real.log 2 / 2) +
      γA 3 * γA 0 * (Real.log 2 / 2) + γA 3 * γA 2 * (1 / 4))) ∧
  (γA 0 * γB 0 + γA 1 * γB 0 * Real.log 2 =
    δ * γB 0 * (γA 0 * γA 1 * Real.log 2 + γA 1 ^ 2 * Real.log 2 ^ 2 +
      γA 0 * γA 3 * Real.log 2 ^ 2 + γA 1 * γA 3 * Real.log 2 +
      γA 2 * γA 1 * (1 / 2) + γA 2 * γA 3 * (Real.log 2 / 2) +
      γA 3 ^ 2 * (1 / 4))) ∧
  (γA 2 * γB 1 * Real.log 2 + γA 3 * γB 1 * (1 / 2) =
    δ * γB 1 * (γA 0 ^ 2 + γA 1 * γA 0 * Real.log 2 + 2 * γA 0 * γA 2 * Real.log 2 +
      γA 1 * γA 2 * (1 / 2) + γA 2 ^ 2 * Real.log 2 ^ 2 +
      γA 3 * γA 0 * Real.log 2 ^ 2 + γA 3 * γA 2 * (Real.log 2 / 2))) ∧
  (γA 2 * γB 0 + γA 3 * γB 0 * Real.log 2 =
    δ * γB 1 * (γA 0 * γA 1 + γA 1 ^ 2 * Real.log 2 + γA 0 * γA 3 * Real.log 2 +
      γA 1 * γA 3 * (1 / 2) + γA 2 * γA 1 * Real.log 2 +
      γA 3 * γA 1 * Real.log 2 ^ 2 + γA 2 * γA 3 * Real.log 2 ^ 2 +
      γA 3 ^ 2 * (Real.log 2 / 2)))

/-- Definitional unfolding lemma for `ex4LaurentSystem`. -/
theorem ex4LaurentSystem_def (δ : ℝ) (γA : Fin 4 → ℝ) (γB : Fin 2 → ℝ) :
    ex4LaurentSystem δ γA γB ↔
      (γA 0 * γB 1 * Real.log 2 + γA 1 * γB 1 * (1 / 2) =
        δ * γB 0 * (γA 0 ^ 2 * Real.log 2 + γA 0 * γA 2 * Real.log 2 ^ 2 +
          γA 1 * γA 0 * Real.log 2 ^ 2 + γA 1 * γA 2 * (Real.log 2 / 2) +
          γA 2 * γA 0 * (1 / 2) + γA 2 ^ 2 * (Real.log 2 / 2) +
          γA 3 * γA 0 * (Real.log 2 / 2) + γA 3 * γA 2 * (1 / 4))) ∧
      (γA 0 * γB 0 + γA 1 * γB 0 * Real.log 2 =
        δ * γB 0 * (γA 0 * γA 1 * Real.log 2 + γA 1 ^ 2 * Real.log 2 ^ 2 +
          γA 0 * γA 3 * Real.log 2 ^ 2 + γA 1 * γA 3 * Real.log 2 +
          γA 2 * γA 1 * (1 / 2) + γA 2 * γA 3 * (Real.log 2 / 2) +
          γA 3 ^ 2 * (1 / 4))) ∧
      (γA 2 * γB 1 * Real.log 2 + γA 3 * γB 1 * (1 / 2) =
        δ * γB 1 * (γA 0 ^ 2 + γA 1 * γA 0 * Real.log 2 + 2 * γA 0 * γA 2 * Real.log 2 +
          γA 1 * γA 2 * (1 / 2) + γA 2 ^ 2 * Real.log 2 ^ 2 +
          γA 3 * γA 0 * Real.log 2 ^ 2 + γA 3 * γA 2 * (Real.log 2 / 2))) ∧
      (γA 2 * γB 0 + γA 3 * γB 0 * Real.log 2 =
        δ * γB 1 * (γA 0 * γA 1 + γA 1 ^ 2 * Real.log 2 + γA 0 * γA 3 * Real.log 2 +
          γA 1 * γA 3 * (1 / 2) + γA 2 * γA 1 * Real.log 2 +
          γA 3 * γA 1 * Real.log 2 ^ 2 + γA 2 * γA 3 * Real.log 2 ^ 2 +
          γA 3 ^ 2 * (Real.log 2 / 2))) := by rfl

private def ex4EqDiff (δ : ℝ) (γA : Fin 4 → ℝ) (γB : Fin 2 → ℝ) : Fin 4 → ℝ
  | 0 => (γA 0 * γB 1 * Real.log 2 + γA 1 * γB 1 * (1 / 2)) -
      δ * γB 0 * (γA 0 ^ 2 * Real.log 2 + γA 0 * γA 2 * Real.log 2 ^ 2 +
        γA 1 * γA 0 * Real.log 2 ^ 2 + γA 1 * γA 2 * (Real.log 2 / 2) +
        γA 2 * γA 0 * (1 / 2) + γA 2 ^ 2 * (Real.log 2 / 2) +
        γA 3 * γA 0 * (Real.log 2 / 2) + γA 3 * γA 2 * (1 / 4))
  | 1 => (γA 0 * γB 0 + γA 1 * γB 0 * Real.log 2) -
      δ * γB 0 * (γA 0 * γA 1 * Real.log 2 + γA 1 ^ 2 * Real.log 2 ^ 2 +
        γA 0 * γA 3 * Real.log 2 ^ 2 + γA 1 * γA 3 * Real.log 2 +
        γA 2 * γA 1 * (1 / 2) + γA 2 * γA 3 * (Real.log 2 / 2) + γA 3 ^ 2 * (1 / 4))
  | 2 => (γA 2 * γB 1 * Real.log 2 + γA 3 * γB 1 * (1 / 2)) -
      δ * γB 1 * (γA 0 ^ 2 + γA 1 * γA 0 * Real.log 2 + 2 * γA 0 * γA 2 * Real.log 2 +
        γA 1 * γA 2 * (1 / 2) + γA 2 ^ 2 * Real.log 2 ^ 2 +
        γA 3 * γA 0 * Real.log 2 ^ 2 + γA 3 * γA 2 * (Real.log 2 / 2))
  | 3 => (γA 2 * γB 0 + γA 3 * γB 0 * Real.log 2) -
      δ * γB 1 * (γA 0 * γA 1 + γA 1 ^ 2 * Real.log 2 + γA 0 * γA 3 * Real.log 2 +
        γA 1 * γA 3 * (1 / 2) + γA 2 * γA 1 * Real.log 2 +
        γA 3 * γA 1 * Real.log 2 ^ 2 + γA 2 * γA 3 * Real.log 2 ^ 2 +
        γA 3 ^ 2 * (Real.log 2 / 2))

private theorem ex4KernelDiff_eq {α β : ℝ} (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (δ : ℝ) (γA : Fin 4 → ℝ) (γB : Fin 2 → ℝ) (t s : ℝ) :
    (∑ k : Fin 2, ∑ m : Fin 4,
        ex4LaurentLeftA α β γA m t *
          pairingQ volume (Set.Icc (1 : ℝ) 2) (ex4LaurentLeftB α β γB k) (ex4LaurentRightA m) *
          ex4LaurentRightB k s) -
      (∑ k : Fin 2, ∑ idx : Fin 2 → Fin 4,
        δ * ex4LaurentLeftB α β γB k t *
          pairingQ volume (Set.Icc (1 : ℝ) 2)
            (ex4LaurentRightB k) (ex4LaurentLeftA α β γA (idx 0)) *
          iterGamma volume (Set.Icc (1 : ℝ) 2) (ex4LaurentLeftA α β γA) ex4LaurentRightA 1 idx *
          ex4LaurentRightA (idx (Fin.last 1)) s) =
      (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
        (ex4EqDiff δ γA γB 0 + ex4EqDiff δ γA γB 1 * s⁻¹ +
          ex4EqDiff δ γA γB 2 * t⁻¹ + ex4EqDiff δ γA γB 3 * t⁻¹ * s⁻¹) := by
  rw [Finset.sum_congr rfl fun k _ ↦ (Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _
    (fun p : Fin 4 × Fin 4 ↦ δ * ex4LaurentLeftB α β γB k t *
      pairingQ volume (Set.Icc (1 : ℝ) 2) (ex4LaurentRightB k) (ex4LaurentLeftA α β γA p.1) *
      pairingQ volume (Set.Icc (1 : ℝ) 2) (ex4LaurentLeftA α β γA p.2) (ex4LaurentRightA p.1) *
      ex4LaurentRightA p.2 s)
    fun _ ↦ by simp only [finTwoArrowEquiv, iterGamma_succ, iterGamma_zero, one_mul]; rfl).trans
      (Fintype.sum_prod_type _)]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four,
    pairingQ_ex4LeftB_ex4RightA hα1 h2β, pairingQ_ex4RightB_ex4LeftA hα1 h2β,
    pairingQ_ex4LeftA_ex4RightA hα1 h2β, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    ex4LaurentLeftA_zero, ex4LaurentLeftA_one, ex4LaurentLeftA_two, ex4LaurentLeftA_three,
    ex4LaurentRightA_zero, ex4LaurentRightA_one, ex4LaurentRightA_two, ex4LaurentRightA_three,
    ex4LaurentLeftB_zero, ex4LaurentLeftB_one, ex4LaurentRightB_zero, ex4LaurentRightB_one,
    ex4EqDiff]
  norm_num; ring

/-- Full equivalence in Example 4 (`main.tex` lines 2693–2717, repaired): under `0 < α ≤ 1` and
`2 ≤ β`, `A ∘L B = δ • (B ∘L (A ^ 2))` on `Lp ℝ p volume` if and only if the 4-equation scalar
system `ex4LaurentSystem δ γA γB` holds. -/
theorem ex4LaurentOp_comp_eq_smul_comp_sq_iff_system {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (δ : ℝ) (γA : Fin 4 → ℝ) (γB : Fin 2 → ℝ) :
    (ex4LaurentOpA p q α β hα γA ∘L ex4LaurentOpB p q α β hα γB =
      δ • (ex4LaurentOpB p q α β hα γB ∘L (ex4LaurentOpA p q α β hα γA ^ 2))) ↔
      ex4LaurentSystem δ γA γB := by
  rw [ex4LaurentOpA_def, ex4LaurentOpB_def,
    corDiedroRelBothIntOPGenSeptedKernels_sameDomain measurableSet_Icc
      (ex4LaurentLeftA_memLp p α β hα γA) (ex4LaurentRightA_memLp q)
      (ex4LaurentLeftB_memLp p α β hα γB) (ex4LaurentRightB_memLp q) δ 1]
  let d := ex4EqDiff δ γA γB
  let K : ℝ → ℝ → ℝ := fun t s ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
    (d 0 + d 1 * s⁻¹ + d 2 * t⁻¹ + d 3 * t⁻¹ * s⁻¹)
  constructor
  · intro hprod
    have hK_prod : Function.uncurry K =ᵐ[volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))] 0 := by
      filter_upwards [hprod] with r hr
      simpa only [Function.uncurry, K, d, Pi.zero_apply,
        ← ex4KernelDiff_eq hα1 h2β δ γA γB r.1 r.2] using sub_eq_zero.mpr hr
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume : Measure ℝ).prod (volume.restrict (Set.Icc (1 : ℝ) 2))) := by
      refine Measurable.aestronglyMeasurable ?_
      exact ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
        (((measurable_const.add (measurable_const.mul (measurable_inv.comp measurable_snd))).add
          (measurable_const.mul (measurable_inv.comp measurable_fst))).add
          ((measurable_const.mul (measurable_inv.comp measurable_fst)).mul
            (measurable_inv.comp measurable_snd)))
    have hK_ae : ∀ᵐ t ∂(volume : Measure ℝ), K t =ᵐ[volume.restrict (Set.Icc (1 : ℝ) 2)] 0 :=
      (ae_eq_prod_iff_ae_ae hK_meas aestronglyMeasurable_const).mp hK_prod
    have hrect : ∀ᵐ t ∂volume.restrict (Set.Icc α β),
        ∀ᵐ s ∂volume.restrict (Set.Icc (1 : ℝ) 2),
          d 0 + d 1 * s⁻¹ + d 2 * t⁻¹ + d 3 * t⁻¹ * s⁻¹ = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hK_ae] with t ht hts
      filter_upwards [hts] with s hs
      simpa only [K, Set.indicator_of_mem ht, one_mul, Pi.zero_apply] using hs
    obtain ⟨h0, h1, h2, h3⟩ := eq_zero_of_ae_laurent_prod_eq_zero_on_Icc hα (by linarith)
      zero_lt_one (by norm_num : (1 : ℝ) < 2) hrect
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine Filter.Eventually.of_forall fun r ↦ sub_eq_zero.mp ?_
    rw [ex4KernelDiff_eq hα1 h2β δ γA γB r.1 r.2,
      show ex4EqDiff δ γA γB 0 = 0 from sub_eq_zero.mpr h0,
      show ex4EqDiff δ γA γB 1 = 0 from sub_eq_zero.mpr h1,
      show ex4EqDiff δ γA γB 2 = 0 from sub_eq_zero.mpr h2,
      show ex4EqDiff δ γA γB 3 = 0 from sub_eq_zero.mpr h3]
    ring

/-- Verbatim printed 4-equation scalar system in Example 4 (`main.tex` lines 2700–2716, 0-indexed
`γA : Fin 4 → ℝ` for `γ_{A,0}..γ_{A,3}` and `γB : Fin 2 → ℝ` for `γ_{B,1}, γ_{B,2}`). -/
def ex4PrintedSystem (δ : ℝ) (γA : Fin 4 → ℝ) (γB : Fin 2 → ℝ) : Prop :=
  (γA 0 * γB 1 * Real.log 2 + γA 1 * γB 1 * (1 / 2) =
    δ * γB 0 * γA 0 ^ 2 * Real.log 2 + δ * γB 0 * γA 0 * γA 2 * Real.log 2 ^ 2 +
      δ * γB 0 * γA 1 * γA 0 * Real.log 2 ^ 2 + δ * γB 0 * γA 1 * γA 2 * Real.log 2 ^ 2 +
      δ * γB 0 * γA 2 * γA 0 * (1 / 2) + δ * γB 0 * γA 2 ^ 2 * (Real.log 2 / 2) +
      δ * γB 0 * γA 3 * γA 0 * (Real.log 2 / 2) + δ * γB 0 * γA 3 * γA 2 * (1 / 4)) ∧
  (γA 0 + γA 1 * γB 0 * Real.log 2 =
    δ * γB 0 * γA 0 * γA 1 * Real.log 2 + δ * γB 0 * γA 0 * γA 2 ^ 2 * Real.log 2 ^ 2 +
      δ * γB 0 * γA 1 * γA 3 * (Real.log 2 / 2) + δ * γB 0 * γA 1 * γA 3 * (Real.log 2 / 2) +
      δ * γB 0 * γA 2 * γA 1 * (1 / 2) + δ * γB 0 * γA 2 * γA 3 * (Real.log 2 / 2) +
      δ * γB 0 * γA 3 * γA 1 * (Real.log 2 / 2) + δ * γB 0 * γA 3 ^ 2 * (1 / 4)) ∧
  (γA 2 * γB 1 * Real.log 2 + γA 3 * γA 2 * (1 / 2) =
    δ * γB 1 * γA 0 ^ 2 + δ * γB 1 * γA 0 * γA 2 * Real.log 2 +
      δ * γB 1 * γA 1 * γA 0 * Real.log 2 + δ * γB 1 * γA 1 * γA 2 * Real.log 2 +
      δ * γB 1 * γA 2 ^ 2 * Real.log 2 ^ 2 + δ * γB 1 * γA 3 * γA 0 * Real.log 2 ^ 2 +
      δ * γB 1 * γA 3 * γA 2 * (Real.log 2 / 2)) ∧
  (γA 2 * γB 0 * Real.log 2 + γA 3 * γB 0 * Real.log 2 =
    δ * γB 0 * γA 0 * γA 1 * Real.log 2 + δ * γB 1 * γA 0 * γA 3 * Real.log 2 +
      δ * γB 1 * γA 2 * γA 1 * Real.log 2 + δ * γB 1 * γA 2 * γA 3 * Real.log 2 ^ 2 +
      δ * γB 1 * γA 3 * γA 1 * Real.log 2 ^ 2 + δ * γB 1 * γA 3 ^ 2 * (Real.log 2 / 2))

/-- Definitional unfolding lemma for `ex4PrintedSystem`. -/
theorem ex4PrintedSystem_def (δ : ℝ) (γA : Fin 4 → ℝ) (γB : Fin 2 → ℝ) :
    ex4PrintedSystem δ γA γB ↔
      (γA 0 * γB 1 * Real.log 2 + γA 1 * γB 1 * (1 / 2) =
        δ * γB 0 * γA 0 ^ 2 * Real.log 2 + δ * γB 0 * γA 0 * γA 2 * Real.log 2 ^ 2 +
          δ * γB 0 * γA 1 * γA 0 * Real.log 2 ^ 2 + δ * γB 0 * γA 1 * γA 2 * Real.log 2 ^ 2 +
          δ * γB 0 * γA 2 * γA 0 * (1 / 2) + δ * γB 0 * γA 2 ^ 2 * (Real.log 2 / 2) +
          δ * γB 0 * γA 3 * γA 0 * (Real.log 2 / 2) + δ * γB 0 * γA 3 * γA 2 * (1 / 4)) ∧
      (γA 0 + γA 1 * γB 0 * Real.log 2 =
        δ * γB 0 * γA 0 * γA 1 * Real.log 2 + δ * γB 0 * γA 0 * γA 2 ^ 2 * Real.log 2 ^ 2 +
          δ * γB 0 * γA 1 * γA 3 * (Real.log 2 / 2) +
          δ * γB 0 * γA 1 * γA 3 * (Real.log 2 / 2) +
          δ * γB 0 * γA 2 * γA 1 * (1 / 2) + δ * γB 0 * γA 2 * γA 3 * (Real.log 2 / 2) +
          δ * γB 0 * γA 3 * γA 1 * (Real.log 2 / 2) + δ * γB 0 * γA 3 ^ 2 * (1 / 4)) ∧
      (γA 2 * γB 1 * Real.log 2 + γA 3 * γA 2 * (1 / 2) =
        δ * γB 1 * γA 0 ^ 2 + δ * γB 1 * γA 0 * γA 2 * Real.log 2 +
          δ * γB 1 * γA 1 * γA 0 * Real.log 2 + δ * γB 1 * γA 1 * γA 2 * Real.log 2 +
          δ * γB 1 * γA 2 ^ 2 * Real.log 2 ^ 2 + δ * γB 1 * γA 3 * γA 0 * Real.log 2 ^ 2 +
          δ * γB 1 * γA 3 * γA 2 * (Real.log 2 / 2)) ∧
      (γA 2 * γB 0 * Real.log 2 + γA 3 * γB 0 * Real.log 2 =
        δ * γB 0 * γA 0 * γA 1 * Real.log 2 + δ * γB 1 * γA 0 * γA 3 * Real.log 2 +
          δ * γB 1 * γA 2 * γA 1 * Real.log 2 + δ * γB 1 * γA 2 * γA 3 * Real.log 2 ^ 2 +
          δ * γB 1 * γA 3 * γA 1 * Real.log 2 ^ 2 + δ * γB 1 * γA 3 ^ 2 * (Real.log 2 / 2)) := by
  rfl

end ExampleFourSystem

/-! ### Section 3: Special Solution Family, Commutator, and $L^2(\mathbb{R})$ Counterexample -/

section ExampleFourSpecialFamily

/-- Explicit integral formula for `ex4LaurentOpA` on the special parameter family
`γA = ![0, 0, cA, -2 * Real.log 2 * cA]` (`main.tex` line 2720). -/
theorem coeFn_ex4LaurentOpA_special (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (hα : 0 < α) (cA : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc (1 : ℝ) 2,
        (Set.Icc α β).indicator (fun _ ↦ 1) t *
          (cA / t - 2 * Real.log 2 * cA / (t * s)) * x s := by
  filter_upwards [coeFn_ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] x] with t ht
  rw [ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv, mul_inv]; ring

/-- Explicit integral formula for `ex4LaurentOpB` on the special parameter family `γB = ![0, cB]`
(`main.tex` line 2721). -/
theorem coeFn_ex4LaurentOpB_special (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (hα : 0 < α) (cB : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (ex4LaurentOpB p q α β hα ![0, cB] x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc (1 : ℝ) 2,
        (Set.Icc α β).indicator (fun _ ↦ 1) t * (cB / t) * x s := by
  filter_upwards [coeFn_ex4LaurentOpB p q α β hα ![0, cB] x] with t ht
  rw [ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]; ring

/-- `A ∘L B = 0` for the special Laurent family (`main.tex` line 2723). -/
theorem ex4LaurentOp_special_comp_eq_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (cA cB : ℝ) :
    ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] ∘L
      ex4LaurentOpB p q α β hα ![0, cB] = 0 := by
  ext x; rw [ex4LaurentOpA_def, ex4LaurentOpB_def]
  filter_upwards [coeFn_sepIntOp_comp_sum
      (ex4LaurentLeftA_memLp p α β hα ![0, 0, cA, -2 * Real.log 2 * cA])
      (ex4LaurentRightA_memLp q)
      (ex4LaurentLeftB_memLp p α β hα ![0, cB]) (ex4LaurentRightB_memLp q) x,
    Lp.coeFn_zero ℝ p volume] with t hcomp hz
  rw [hcomp, zero_apply, hz, Pi.zero_apply]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two,
    pairingQ_comm volume (Set.Icc (1 : ℝ) 2) (ex4LaurentRightA _) (ex4LaurentLeftB _ _ _ _),
    pairingQ_ex4LeftB_ex4RightA hα1 h2β, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    ex4LaurentLeftA_zero, ex4LaurentLeftA_one, ex4LaurentLeftA_two, ex4LaurentLeftA_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num; ring

/-- `A ^ 2 = 0` for the special Laurent family (`main.tex` line 2723). -/
theorem ex4LaurentOpA_special_sq_eq_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (cA : ℝ) :
    ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] ^ 2 = 0 := by
  rw [pow_two, ContinuousLinearMap.mul_def]; ext x; rw [ex4LaurentOpA_def]
  filter_upwards [coeFn_sepIntOp_comp_sum
      (ex4LaurentLeftA_memLp p α β hα ![0, 0, cA, -2 * Real.log 2 * cA])
      (ex4LaurentRightA_memLp q)
      (ex4LaurentLeftA_memLp p α β hα ![0, 0, cA, -2 * Real.log 2 * cA])
      (ex4LaurentRightA_memLp q) x,
    Lp.coeFn_zero ℝ p volume] with t hcomp hz
  rw [hcomp, zero_apply, hz, Pi.zero_apply]
  simp only [Fin.sum_univ_four,
    pairingQ_comm volume (Set.Icc (1 : ℝ) 2) (ex4LaurentRightA _) (ex4LaurentLeftA _ _ _ _),
    pairingQ_ex4LeftA_ex4RightA hα1 h2β, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    ex4LaurentLeftA_zero, ex4LaurentLeftA_one, ex4LaurentLeftA_two, ex4LaurentLeftA_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num; ring

/-- `δ • (B ∘L (A ^ 2)) = 0` for the special Laurent family (`main.tex` line 2723). -/
theorem ex4LaurentOp_special_smul_comp_sq_eq_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (δ cA cB : ℝ) :
    δ • (ex4LaurentOpB p q α β hα ![0, cB] ∘L
      (ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] ^ 2)) = 0 := by
  rw [ex4LaurentOpA_special_sq_eq_zero hα hα1 h2β cA, ContinuousLinearMap.comp_zero, smul_zero]

/-- `A ∘L B = δ • (B ∘L (A ^ 2))` for the special Laurent family (`main.tex` line 2723). -/
theorem ex4LaurentOp_special_comp_eq_smul_comp_sq {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (δ cA cB : ℝ) :
    ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] ∘L
      ex4LaurentOpB p q α β hα ![0, cB] =
      δ • (ex4LaurentOpB p q α β hα ![0, cB] ∘L
        (ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] ^ 2)) := by
  rw [ex4LaurentOp_special_comp_eq_zero hα hα1 h2β,
    ex4LaurentOp_special_smul_comp_sq_eq_zero hα hα1 h2β]

/-- Explicit commutator formula `(AB - BA)x = -(BA)x = -(cA * cB * log 2) * ∫ ...` in Example 4
(`main.tex` line 2725). -/
theorem ex4LaurentOp_special_commutator_ae {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (cA cB : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    ((((ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] ∘L
          ex4LaurentOpB p q α β hα ![0, cB] -
        ex4LaurentOpB p q α β hα ![0, cB] ∘L
          ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA]) x :
          Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ -(((ex4LaurentOpB p q α β hα ![0, cB] ∘L
        ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA]) x :
          Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) t) ∧
    ((((ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] ∘L
          ex4LaurentOpB p q α β hα ![0, cB] -
        ex4LaurentOpB p q α β hα ![0, cB] ∘L
          ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA]) x :
          Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ -(cA * cB * Real.log 2) * ∫ s in Set.Icc (1 : ℝ) 2,
        (Set.Icc α β).indicator (fun _ ↦ 1) t * t⁻¹ * (1 - 2 * Real.log 2 * s⁻¹) * x s) := by
  set A := ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA]
  set B := ex4LaurentOpB p q α β hα ![0, cB]
  have hsub_eq : (A ∘L B - B ∘L A) x = -((B ∘L A) x) := by
    rw [ex4LaurentOp_special_comp_eq_zero hα hα1 h2β, zero_sub, neg_apply]
  have h1 : (((A ∘L B - B ∘L A) x : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ -(((B ∘L A) x : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) t := by
    rw [hsub_eq]; exact Lp.coeFn_neg ((B ∘L A) x)
  refine ⟨h1, ?_⟩
  have hBA := (prop1_same_domain (Set.Icc (1 : ℝ) 2)
    (ex4LaurentLeftA_memLp p α β hα ![0, 0, cA, -2 * Real.log 2 * cA]) (ex4LaurentRightA_memLp q)
    (ex4LaurentLeftB_memLp p α β hα ![0, cB]) (ex4LaurentRightB_memLp q) x).2.1
  rw [← ex4LaurentOpB_def p q α β hα, ← ex4LaurentOpA_def p q α β hα] at hBA
  filter_upwards [h1, hBA] with t ht1 htBA
  rw [ht1, htBA, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, pairingQ_ex4RightB_ex4LeftA hα1 h2β, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, ex4LaurentLeftB_zero, ex4LaurentLeftB_one,
    ex4LaurentRightA_zero, ex4LaurentRightA_one, ex4LaurentRightA_two, ex4LaurentRightA_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num; ring

private theorem ind_inv_not_ae_zero {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ¬ ((fun t : ℝ ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * t⁻¹) =ᵐ[volume] 0) := by
  intro hae
  have h1 : (fun t : ℝ ↦ (0 : ℝ) + 1 * t⁻¹) =ᵐ[volume.restrict (Set.Icc α β)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae] with t ht ht0
    simpa [Set.indicator_of_mem ht] using ht0
  exact one_ne_zero (eq_zero_of_ae_const_add_inv_eq_zero_on_Icc hα hαβ h1).2

private theorem ex4Special_ne_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β c : ℝ} (hα : 0 < α) (hαβ : α < β) (hc : c ≠ 0)
    {g : ℝ → ℝ} (hg_mem : MemLp g q (volume.restrict (Set.Icc (1 : ℝ) 2)))
    (hg_nz : ¬ (g =ᵐ[volume.restrict (Set.Icc (1 : ℝ) 2)] 0))
    {T : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ)}
    (hT : ∀ x : Lp ℝ p (volume : Measure ℝ),
      (T x : ℝ → ℝ) =ᵐ[volume] fun t ↦ (c * pairingQ volume (Set.Icc (1 : ℝ) 2) g x) *
        ((Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * t⁻¹)) : T ≠ 0 := fun h0 ↦ by
  obtain ⟨x, hx⟩ := not_forall.mp (mt (lemma_allowInfSetsEqLp_zero
    (p := p) measurableSet_Icc hg_mem).mp hg_nz)
  have hTx0 : (T x : ℝ → ℝ) =ᵐ[volume] 0 := by rw [h0, zero_apply]; exact Lp.coeFn_zero ℝ p volume
  refine ind_inv_not_ae_zero hα hαβ ?_
  filter_upwards [(hT x).symm.trans hTx0] with t ht
  exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero hc hx)

/-- `A = 0 ↔ cA = 0` for the special Laurent family (`main.tex` line 2727). -/
theorem ex4LaurentOpA_special_eq_zero_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h2β : 2 ≤ β) (cA : ℝ) :
    ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] = 0 ↔ cA = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hcA ↦ ?_, fun hcA ↦ ?_⟩
  · let g : ℝ → ℝ := fun s ↦ 1 - 2 * Real.log 2 * s⁻¹
    have hg_mem : MemLp g q (volume.restrict (Set.Icc (1 : ℝ) 2)) :=
      memLp_of_continuousOn_Icc (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_inv_Icc_of_pos zero_lt_one 2))) q
    have hg_nz : ¬ (g =ᵐ[volume.restrict (Set.Icc (1 : ℝ) 2)] 0) := fun hg0 ↦
      one_ne_zero (eq_zero_of_ae_const_add_inv_eq_zero_on_Icc zero_lt_one
        (by norm_num : (1 : ℝ) < 2) (c₀ := 1) (c₁ := -2 * Real.log 2)
        (by simpa [g, sub_eq_add_neg, neg_mul] using hg0)).1
    refine ex4Special_ne_zero hα (by linarith) hcA hg_mem hg_nz (fun x ↦ ?_) h0
    filter_upwards [coeFn_ex4LaurentOpA_special p q α β hα cA x] with t ht
    rw [ht, pairingQ_def, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      simp only [g, div_eq_mul_inv, mul_inv]; ring)
  · subst hcA; rw [ex4LaurentOpA_def]
    exact sepIntOp_eq_zero_of_ae_kernel_eq_zero _ _ (Filter.Eventually.of_forall fun _ ↦
      Filter.Eventually.of_forall fun _ ↦ by simp [Fin.sum_univ_four])

/-- `B = 0 ↔ cB = 0` for the special Laurent family (`main.tex` line 2727). -/
theorem ex4LaurentOpB_special_eq_zero_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h2β : 2 ≤ β) (cB : ℝ) :
    ex4LaurentOpB p q α β hα ![0, cB] = 0 ↔ cB = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hcB ↦ ?_, fun hcB ↦ ?_⟩
  · have h1_nz : ¬ ((fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Set.Icc (1 : ℝ) 2)] 0) :=
      fun h10 ↦ one_ne_zero (ae_eq_zero_of_continuousOn_Icc (by norm_num : (1 : ℝ) < 2)
        continuousOn_const h10 1 ⟨le_rfl, by norm_num⟩)
    refine ex4Special_ne_zero hα (by linarith) hcB
      (memLp_of_continuousOn_Icc continuousOn_const q) h1_nz (fun x ↦ ?_) h0
    filter_upwards [coeFn_ex4LaurentOpB_special p q α β hα cB x] with t ht
    rw [ht, pairingQ_def, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      simp only [div_eq_mul_inv]; ring)
  · subst hcB; rw [ex4LaurentOpB_def]
    exact sepIntOp_eq_zero_of_ae_kernel_eq_zero _ _ (Filter.Eventually.of_forall fun _ ↦
      Filter.Eventually.of_forall fun _ ↦ by simp [Fin.sum_univ_two])

/-- Exact commutativity equivalence `A ∘L B = B ∘L A ↔ cA = 0 ∨ cB = 0` for the special Laurent
family (`main.tex` line 2727). -/
theorem ex4LaurentOp_special_commute_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h2β : 2 ≤ β)
    (cA cB : ℝ) :
    (ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA] ∘L
        ex4LaurentOpB p q α β hα ![0, cB] =
      ex4LaurentOpB p q α β hα ![0, cB] ∘L
        ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA]) ↔
      cA = 0 ∨ cB = 0 := by
  set A := ex4LaurentOpA p q α β hα ![0, 0, cA, -2 * Real.log 2 * cA]
  set B := ex4LaurentOpB p q α β hα ![0, cB]
  have hBA_eq_smul : B ∘L A = (cB * Real.log 2) • A := by
    ext x
    obtain ⟨h1, h2⟩ := ex4LaurentOp_special_commutator_ae (p := p) (q := q) hα hα1 h2β cA cB x
    filter_upwards [h1, h2, Lp.coeFn_smul (cB * Real.log 2) (A x),
      coeFn_ex4LaurentOpA_special p q α β hα cA x] with t ht1 ht2 hsmul hAx
    have hneg_BA := ht1.symm.trans ht2
    have hcongr : (∫ s in Set.Icc (1 : ℝ) 2,
          (Set.Icc α β).indicator (fun _ ↦ 1) t *
            (cA / t - 2 * Real.log 2 * cA / (t * s)) * x s) =
        cA * ∫ s in Set.Icc (1 : ℝ) 2,
          (Set.Icc α β).indicator (fun _ ↦ 1) t * t⁻¹ * (1 - 2 * Real.log 2 * s⁻¹) * x s := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hBA_t : (((B ∘L A) x : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) t =
        (cB * Real.log 2) * ∫ s in Set.Icc (1 : ℝ) 2,
          (Set.Icc α β).indicator (fun _ ↦ 1) t *
            (cA / t - 2 * Real.log 2 * cA / (t * s)) * x s := by
      rw [hcongr]; linarith
    change (((B ∘L A) x : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) t =
      (((cB * Real.log 2) • (A x) : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) t
    rw [hBA_t, hsmul, Pi.smul_apply, smul_eq_mul, hAx]
  rw [ex4LaurentOp_special_comp_eq_zero hα hα1 h2β, eq_comm, hBA_eq_smul, smul_eq_zero,
    ex4LaurentOpA_special_eq_zero_iff hα hα1 h2β, mul_eq_zero]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  tauto

/-- Genuine `Lp ℝ 2 volume` counterexample to the printed 4-equation system in Example 4
(`main.tex` lines 2700–2716): with `α = 1`, `β = 2`, `δ = 1`,
`γA = ![0, 0, 1, -2 * Real.log 2]`, and `γB = ![0, 2]`, the standing hypotheses `0 < α ≤ 1` and
`2 ≤ β` hold, `A ≠ 0`, `B ≠ 0`, and `A ∘L B = δ • (B ∘L (A ^ 2))` holds (both sides equal `0`),
yet `ex4PrintedSystem δ γA γB` fails. -/
theorem ex4PrintedSystem_counterexample_lp :
    let α : ℝ := 1; let β : ℝ := 2; let δ : ℝ := 1
    let γA : Fin 4 → ℝ := ![0, 0, 1, -2 * Real.log 2]
    let γB : Fin 2 → ℝ := ![0, 2]
    let hα : 0 < α := zero_lt_one
    let A := ex4LaurentOpA 2 2 α β hα γA
    let B := ex4LaurentOpB 2 2 α β hα γB
    0 < α ∧ α ≤ 1 ∧ 2 ≤ β ∧ A ≠ 0 ∧ B ≠ 0 ∧
      A ∘L B = 0 ∧ δ • (B ∘L (A ^ 2)) = 0 ∧
      A ∘L B = δ • (B ∘L (A ^ 2)) ∧ ¬ ex4PrintedSystem δ γA γB := by
  dsimp only
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hA_ne : ex4LaurentOpA 2 2 1 2 zero_lt_one ![0, 0, 1, -2 * Real.log 2 * 1] ≠ 0 :=
    (ex4LaurentOpA_special_eq_zero_iff zero_lt_one le_rfl le_rfl 1).not.mpr one_ne_zero
  simp only [mul_one] at hA_ne
  have hB_ne : ex4LaurentOpB 2 2 1 2 zero_lt_one ![0, 2] ≠ 0 :=
    (ex4LaurentOpB_special_eq_zero_iff zero_lt_one le_rfl le_rfl 2).not.mpr two_ne_zero
  have hAB0 : ex4LaurentOpA 2 2 1 2 zero_lt_one ![0, 0, 1, -2 * Real.log 2] ∘L
      ex4LaurentOpB 2 2 1 2 zero_lt_one ![0, 2] = 0 := by
    simpa only [mul_one] using
      ex4LaurentOp_special_comp_eq_zero (p := 2) (q := 2) zero_lt_one le_rfl le_rfl 1 2
  have hBA20 : (1 : ℝ) • (ex4LaurentOpB 2 2 1 2 zero_lt_one ![0, 2] ∘L
      (ex4LaurentOpA 2 2 1 2 zero_lt_one ![0, 0, 1, -2 * Real.log 2] ^ 2)) = 0 := by
    simpa only [mul_one] using
      ex4LaurentOp_special_smul_comp_sq_eq_zero (p := 2) (q := 2) zero_lt_one le_rfl le_rfl 1 1 2
  refine ⟨zero_lt_one, le_rfl, le_rfl, hA_ne, hB_ne, hAB0, hBA20, hAB0.trans hBA20.symm, ?_⟩
  rw [ex4PrintedSystem_def]
  rintro ⟨_, _, heq3, _⟩
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at heq3
  exact hlog2 (by linarith)

end ExampleFourSpecialFamily

end Papers.arxiv_2305_04144
