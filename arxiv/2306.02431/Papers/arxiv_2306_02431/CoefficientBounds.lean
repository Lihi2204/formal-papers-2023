module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sercan Kazımoğlu, Erhan Deniz, Hari Mohan
   Srivastava, "Sharp coefficients bounds for Starlike functions associated with Gregory
   coefficients", arXiv:2306.02431, https://arxiv.org/abs/2306.02431. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02431/README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import Papers.arxiv_2306_02431.GregoryKernel

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Papers.arxiv_2306_02431.CaratheodoryLemmas
import Papers.arxiv_2306_02431.GregoryCoeffs

/-!
# Sharp Coefficient Bounds, Fekete–Szegő Estimates, and Hankel Determinants for $\mathcal{S}_G^*$

Formalizes the Taylor coefficient bounds, open coefficient conjectures, Fekete–Szegő theorem,
second Hankel determinant $H_2(2)$ estimate, and third Hankel determinant $H_3(1)$ estimate for the
Gregory-starlike class $\mathcal{S}_G^*$ (`IsGregoryStarlike`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.02431».norm_taylorCoeffZero_two_le`,
  `Papers.«arxiv-2306.02431».norm_taylorCoeffZero_three_le`,
  `Papers.«arxiv-2306.02431».norm_taylorCoeffZero_four_le`,
  `Papers.«arxiv-2306.02431».norm_taylorCoeffZero_five_le`,
  `Papers.«arxiv-2306.02431».norm_taylorCoeffZero_six_le`,
  `Papers.«arxiv-2306.02431».gregoryStarlike_taylorCoeff_bounds`,
  `Papers.«arxiv-2306.02431».exists_isGregoryStarlike_norm_taylorCoeffZero_eq`: Theorem 1, giving
  the sharp bounds `|a_n| ≤ 1 / (2 * (n - 1))` for `2 ≤ n ≤ 5` and `|a_6| ≤ 13 / 48`.
- `Papers.«arxiv-2306.02431».GregorySixthCoeffConjecture`,
  `Papers.«arxiv-2306.02431».GregoryAllCoeffsConjecture`,
  `Papers.«arxiv-2306.02431».gregoryExtremal_five_sixth_coeff`,
  `Papers.«arxiv-2306.02431».gregoryExtremal_coeff_attains`: Conjecture 1 and extremal witnesses
  `gregoryExtremal (n - 1)`.
- `Papers.«arxiv-2306.02431».norm_feketeSzego_le`,
  `Papers.«arxiv-2306.02431».exists_isGregoryStarlike_norm_feketeSzego_eq`,
  `Papers.«arxiv-2306.02431».norm_taylorCoeff_two_mul_three_sub_four_le`,
  `Papers.«arxiv-2306.02431».exists_isGregoryStarlike_norm_two_mul_three_sub_four_eq`,
  `Papers.«arxiv-2306.02431».norm_taylorHankelDet_two_two_le`,
  `Papers.«arxiv-2306.02431».exists_isGregoryStarlike_norm_taylorHankelDet_two_two_eq`: Theorem 2,
  giving the sharp Fekete–Szegő bound, sharp `|a_2 a_3 - a_4| ≤ 1 / 6` bound, and sharp second
  Hankel determinant bound `|a_2 a_4 - a_3^2| ≤ 1 / 16`.
- `Papers.«arxiv-2306.02431».norm_taylorHankelDet_three_one_le`: Remark 2, giving the third
  Hankel determinant bound `|H_3(1)| ≤ 43 / 576`, together with sanity checks on `id`, the Koebe
  map, and `gregoryExtremal 1`.

## Source correspondence

In `Gregory1.tex`:
- Section 3 (`Gregory1.tex:367-489`, `\label{t1}`): `gregoryStarlike_taylorCoeff_bounds` and
  `exists_isGregoryStarlike_norm_taylorCoeffZero_eq`.
- Section 3 (`Gregory1.tex:491-508`, `\label{c1}`): `GregorySixthCoeffConjecture` and
  `GregoryAllCoeffsConjecture`.
- Section 3 (`Gregory1.tex:518-629`, `\label{t2}`): `norm_feketeSzego_le`,
  `norm_taylorCoeff_two_mul_three_sub_four_le`, `norm_taylorHankelDet_two_two_le`, and sharpness.
- Section 3 (`Gregory1.tex:631-639`, `\label{R2}`): `norm_taylorHankelDet_three_one_le`.
-/

public section

namespace Papers.arxiv_2306_02431

open Complex Metric Set

section PrivateHelpers

private lemma ravichandranVermaCond_a5 :
    ravichandranVermaCond (5 / 12) (85 / 216) (71 / 720) (11 / 24) := by
  rw [ravichandranVermaCond_iff]
  norm_num

private lemma ravichandranVermaCond_a6 :
    ravichandranVermaCond (181 / 492) (15677 / 44280) (2267 / 29520) (779 / 984) := by
  rw [ravichandranVermaCond_iff]
  norm_num

private lemma taylorHankelDet_two_two_eq (f : ℂ → ℂ) :
    taylorHankelDet f 2 2 =
      taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2 := by
  rw [taylorHankelDet_def, coeffHankelDet_two]

private lemma norm_taylorHankelDet_two_two_conj_unit {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ‖taylorHankelDet (fun z ↦ u⁻¹ * f (u * z)) 2 2‖ = ‖taylorHankelDet f 2 2‖ := by
  have h2 := hf.taylorCoeffZero_conj_unit hu 1
  have h3 := hf.taylorCoeffZero_conj_unit hu 2
  have h4 := hf.taylorCoeffZero_conj_unit hu 3
  have hdet : taylorHankelDet (fun z ↦ u⁻¹ * f (u * z)) 2 2 =
      u ^ 4 * taylorHankelDet f 2 2 := by
    rw [taylorHankelDet_two_two_eq, taylorHankelDet_two_two_eq, h2, h3, h4]
    ring
  rw [hdet, norm_mul, norm_pow, hu, one_pow, one_mul]

end PrivateHelpers

/-! ### 1. Theorem 1: Sharp bounds on $a_2, \dots, a_5$ and upper bound on $a_6$ -/

section TheoremOne

/-- Sharp second Taylor coefficient bound `‖taylorCoeffZero f 2‖ ≤ 1 / 2` for
`IsGregoryStarlike f`. -/
theorem norm_taylorCoeffZero_two_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 2‖ ≤ 1 / 2 := by
  obtain ⟨p, hp, _, ha2, _, _, _, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hp1 := caratheodory_coeff_norm_le_two hp (by decide : 1 ≤ 1)
  rw [ha2, norm_div, Complex.norm_ofNat]
  linarith

/-- Sharp third Taylor coefficient bound `‖taylorCoeffZero f 3‖ ≤ 1 / 4` for
`IsGregoryStarlike f`. -/
theorem norm_taylorCoeffZero_three_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 3‖ ≤ 1 / 4 := by
  obtain ⟨p, hp, _, _, ha3, _, _, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hcomb : taylorCoeffZero f 3 =
      (1 / 8 : ℂ) * (taylorCoeffZero p 2 - (1 / 3 : ℂ) * taylorCoeffZero p 1 *
        taylorCoeffZero p 1) := by
    rw [ha3]; ring
  have hpom := caratheodory_coeff_add_sub_mul_le hp (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
    (1 / 3 : ℂ)
  have hmax : max (1 : ℝ) ‖2 * (1 / 3 : ℂ) - 1‖ = 1 := by
    have heq : (2 : ℂ) * (1 / 3 : ℂ) - 1 = ((-1 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hcomb, norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]
  rw [show (1 : ℕ) + 1 = 2 by rfl, hmax, mul_one] at hpom
  linarith

/-- Sharp fourth Taylor coefficient bound `‖taylorCoeffZero f 4‖ ≤ 1 / 6` for
`IsGregoryStarlike f`. -/
theorem norm_taylorCoeffZero_four_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 4‖ ≤ 1 / 6 := by
  obtain ⟨p, hp, _, _, _, ha4, _, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hcomb : taylorCoeffZero f 4 =
      (1 / 12 : ℂ) * (taylorCoeffZero p 3 -
        2 * ((19 / 48 : ℝ) : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        ((1 / 6 : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 3) := by
    rw [ha4]; push_cast; ring
  have hlz := caratheodory_third_sub_two_mul_add_le_two hp (Q := 19 / 48) (R := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hcomb, norm_mul, show ‖(1 / 12 : ℂ)‖ = 1 / 12 by norm_num]
  linarith

/-- Sharp fifth Taylor coefficient bound `‖taylorCoeffZero f 5‖ ≤ 1 / 8` for
`IsGregoryStarlike f`. -/
theorem norm_taylorCoeffZero_five_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 5‖ ≤ 1 / 8 := by
  obtain ⟨p, hp, _, _, _, _, ha5, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hcomb : taylorCoeffZero f 5 =
      -(1 / 16 : ℂ) * (((71 / 720 : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 4 +
        ((11 / 24 : ℝ) : ℂ) * taylorCoeffZero p 2 ^ 2 +
        2 * ((5 / 12 : ℝ) : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        (3 / 2 : ℂ) * ((85 / 216 : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
        taylorCoeffZero p 4) := by
    rw [ha5]; push_cast; ring
  have hrv := ravichandran_verma_ineq hp ravichandranVermaCond_a5
  rw [hcomb, norm_mul, norm_neg, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
  linarith

/-- Sixth Taylor coefficient upper bound `‖taylorCoeffZero f 6‖ ≤ 13 / 48` for
`IsGregoryStarlike f`. -/
theorem norm_taylorCoeffZero_six_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 6‖ ≤ 13 / 48 := by
  obtain ⟨p, hp, _, _, _, _, _, ha6⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  set S : ℂ := ((2267 / 29520 : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 4 +
    ((779 / 984 : ℝ) : ℂ) * taylorCoeffZero p 2 ^ 2 +
    2 * ((181 / 492 : ℝ) : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
    (3 / 2 : ℂ) * ((15677 / 44280 : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
    taylorCoeffZero p 4
  set T : ℂ := taylorCoeffZero p 5 - (23 / 24 : ℂ) * taylorCoeffZero p 2 * taylorCoeffZero p 3
  have hcomb : taylorCoeffZero f 6 =
      (41 / 960 : ℂ) * taylorCoeffZero p 1 * S + (1 / 20 : ℂ) * T := by
    rw [ha6]; dsimp only [S, T]; push_cast; ring
  have hp1 : ‖taylorCoeffZero p 1‖ ≤ 2 := caratheodory_coeff_norm_le_two hp (by decide : 1 ≤ 1)
  have hS : ‖S‖ ≤ 2 := ravichandran_verma_ineq hp ravichandranVermaCond_a6
  have hT : ‖T‖ ≤ 2 := by
    have hpom := caratheodory_coeff_add_sub_mul_le hp (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
      (23 / 24 : ℂ)
    have hmax : max (1 : ℝ) ‖2 * (23 / 24 : ℂ) - 1‖ = 1 := by
      have heq : (2 : ℂ) * (23 / 24 : ℂ) - 1 = ((11 / 12 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [show (2 + 3 : ℕ) = 5 by rfl, hmax, mul_one] at hpom
    exact hpom
  have hprod : ‖(41 / 960 : ℂ) * taylorCoeffZero p 1 * S‖ ≤ 41 / 240 := by
    rw [norm_mul, norm_mul, show ‖(41 / 960 : ℂ)‖ = 41 / 960 by norm_num]
    nlinarith [norm_nonneg (taylorCoeffZero p 1), norm_nonneg S]
  have hrem : ‖(1 / 20 : ℂ) * T‖ ≤ 1 / 10 := by
    rw [norm_mul, show ‖(1 / 20 : ℂ)‖ = 1 / 20 by norm_num]
    linarith
  rw [hcomb]
  exact (norm_add_le _ _).trans (by linarith)

/-- Combined Taylor coefficient bounds for `IsGregoryStarlike f`:
`‖a_n‖ ≤ 1 / (2 * (n - 1))` for `2 ≤ n ≤ 5` and `‖a_6‖ ≤ 13 / 48`. -/
theorem gregoryStarlike_taylorCoeff_bounds {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    (∀ n : ℕ, 2 ≤ n → n ≤ 5 → ‖taylorCoeffZero f n‖ ≤ 1 / (2 * ((n - 1 : ℕ) : ℝ))) ∧
      ‖taylorCoeffZero f 6‖ ≤ 13 / 48 := by
  refine ⟨fun n hn2 hn5 ↦ ?_, norm_taylorCoeffZero_six_le hf⟩
  interval_cases n
  · norm_num; exact norm_taylorCoeffZero_two_le hf
  · norm_num; exact norm_taylorCoeffZero_three_le hf
  · norm_num; exact norm_taylorCoeffZero_four_le hf
  · norm_num; exact norm_taylorCoeffZero_five_le hf

/-- For every `n ≥ 2`, the extremal map `gregoryExtremal (n - 1)` belongs to `IsGregoryStarlike`
and attains `‖taylorCoeffZero (gregoryExtremal (n - 1)) n‖ = 1 / (2 * ((n - 1 : ℕ) : ℝ))`. -/
theorem gregoryExtremal_coeff_attains {n : ℕ} (hn : 2 ≤ n) :
    IsGregoryStarlike (gregoryExtremal (n - 1)) ∧
      ‖taylorCoeffZero (gregoryExtremal (n - 1)) n‖ = 1 / (2 * ((n - 1 : ℕ) : ℝ)) := by
  have hk1 : 1 ≤ n - 1 := by omega
  refine ⟨isGregoryStarlike_gregoryExtremal hk1, ?_⟩
  have hc := taylorCoeffZero_gregoryExtremal_succ hk1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hc
  rw [hc]
  have hcast : (1 : ℂ) / (2 * ((n - 1 : ℕ) : ℂ)) =
      ((1 / (2 * ((n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Sharpness witness: for every `2 ≤ n`, there exists `f ∈ IsGregoryStarlike` attaining
`‖taylorCoeffZero f n‖ = 1 / (2 * ((n - 1 : ℕ) : ℝ))`. -/
theorem exists_isGregoryStarlike_norm_taylorCoeffZero_eq {n : ℕ} (hn2 : 2 ≤ n) :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ‖taylorCoeffZero f n‖ = 1 / (2 * ((n - 1 : ℕ) : ℝ)) :=
  ⟨gregoryExtremal (n - 1), gregoryExtremal_coeff_attains hn2⟩

/-- For every `2 ≤ n ≤ 5`, `1 / (2 * (n - 1))` is the exact maximum (`IsGreatest`) of
`‖taylorCoeffZero f n‖` over `IsGregoryStarlike`. -/
theorem isGreatest_norm_taylorCoeffZero {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorCoeffZero f n‖) '' {f | IsGregoryStarlike f})
      (1 / (2 * ((n - 1 : ℕ) : ℝ))) :=
  ⟨let ⟨f, hf, heq⟩ := exists_isGregoryStarlike_norm_taylorCoeffZero_eq hn2; ⟨f, hf, heq⟩,
    fun _ ⟨_, hf, heq⟩ ↦ heq ▸ (gregoryStarlike_taylorCoeff_bounds hf).1 n hn2 hn5⟩

/-- `1 / 2` is the exact maximum (`IsGreatest`) of `‖a₂‖` over `IsGregoryStarlike`. -/
theorem isGreatest_norm_taylorCoeffZero_two :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorCoeffZero f 2‖) '' {f | IsGregoryStarlike f}) (1 / 2) :=
  ⟨⟨gregoryExtremal 1, (gregoryExtremal_coeff_attains (n := 2) (by decide)).1, by
    dsimp only; have h := (gregoryExtremal_coeff_attains (n := 2) (by decide)).2
    norm_num at h; exact h⟩,
    fun _ ⟨_, hf, heq⟩ ↦ heq ▸ norm_taylorCoeffZero_two_le hf⟩

/-- `1 / 4` is the exact maximum (`IsGreatest`) of `‖a₃‖` over `IsGregoryStarlike`. -/
theorem isGreatest_norm_taylorCoeffZero_three :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorCoeffZero f 3‖) '' {f | IsGregoryStarlike f}) (1 / 4) :=
  ⟨⟨gregoryExtremal 2, (gregoryExtremal_coeff_attains (n := 3) (by decide)).1, by
    dsimp only; have h := (gregoryExtremal_coeff_attains (n := 3) (by decide)).2
    norm_num at h; exact h⟩,
    fun _ ⟨_, hf, heq⟩ ↦ heq ▸ norm_taylorCoeffZero_three_le hf⟩

/-- `1 / 6` is the exact maximum (`IsGreatest`) of `‖a₄‖` over `IsGregoryStarlike`. -/
theorem isGreatest_norm_taylorCoeffZero_four :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorCoeffZero f 4‖) '' {f | IsGregoryStarlike f}) (1 / 6) :=
  ⟨⟨gregoryExtremal 3, (gregoryExtremal_coeff_attains (n := 4) (by decide)).1, by
    dsimp only; have h := (gregoryExtremal_coeff_attains (n := 4) (by decide)).2
    norm_num at h; exact h⟩,
    fun _ ⟨_, hf, heq⟩ ↦ heq ▸ norm_taylorCoeffZero_four_le hf⟩

/-- `1 / 8` is the exact maximum (`IsGreatest`) of `‖a₅‖` over `IsGregoryStarlike`. -/
theorem isGreatest_norm_taylorCoeffZero_five :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorCoeffZero f 5‖) '' {f | IsGregoryStarlike f}) (1 / 8) :=
  ⟨⟨gregoryExtremal 4, (gregoryExtremal_coeff_attains (n := 5) (by decide)).1, by
    dsimp only; have h := (gregoryExtremal_coeff_attains (n := 5) (by decide)).2
    norm_num at h; exact h⟩,
    fun _ ⟨_, hf, heq⟩ ↦ heq ▸ norm_taylorCoeffZero_five_le hf⟩

end TheoremOne

/-! ### 2. Conjecture 1: Sharp sixth and all-order coefficient conjectures -/

section ConjectureOne

/-- Conjectured sharp sixth coefficient bound: every `f ∈ IsGregoryStarlike` satisfies
`‖taylorCoeffZero f 6‖ ≤ 1 / 10`. -/
def GregorySixthCoeffConjecture : Prop :=
  ∀ f : ℂ → ℂ, IsGregoryStarlike f → ‖taylorCoeffZero f 6‖ ≤ 1 / 10

/-- Definitional formula for `GregorySixthCoeffConjecture`. -/
theorem gregorySixthCoeffConjecture_def :
    GregorySixthCoeffConjecture =
      (∀ f : ℂ → ℂ, IsGregoryStarlike f → ‖taylorCoeffZero f 6‖ ≤ 1 / 10) := by
  rw [GregorySixthCoeffConjecture]

/-- Equivalence characterization for `GregorySixthCoeffConjecture`. -/
@[simp, grind =]
theorem gregorySixthCoeffConjecture_iff :
    GregorySixthCoeffConjecture ↔
      ∀ f : ℂ → ℂ, IsGregoryStarlike f → ‖taylorCoeffZero f 6‖ ≤ 1 / 10 :=
  Iff.rfl

/-- Conjectured sharp all-order bound (`n ≥ 2`): every `f ∈ IsGregoryStarlike` satisfies
`‖taylorCoeffZero f n‖ ≤ 1 / (2 * (n - 1))` for all `2 ≤ n`. -/
def GregoryAllCoeffsConjecture : Prop :=
  ∀ f : ℂ → ℂ, IsGregoryStarlike f → ∀ n : ℕ, 2 ≤ n →
    ‖taylorCoeffZero f n‖ ≤ 1 / (2 * ((n - 1 : ℕ) : ℝ))

/-- Definitional formula for `GregoryAllCoeffsConjecture`. -/
theorem gregoryAllCoeffsConjecture_def :
    GregoryAllCoeffsConjecture =
      (∀ f : ℂ → ℂ, IsGregoryStarlike f → ∀ n : ℕ, 2 ≤ n →
        ‖taylorCoeffZero f n‖ ≤ 1 / (2 * ((n - 1 : ℕ) : ℝ))) := by
  rw [GregoryAllCoeffsConjecture]

/-- Equivalence characterization for `GregoryAllCoeffsConjecture`. -/
@[simp, grind =]
theorem gregoryAllCoeffsConjecture_iff :
    GregoryAllCoeffsConjecture ↔
      ∀ f : ℂ → ℂ, IsGregoryStarlike f → ∀ n : ℕ, 2 ≤ n →
        ‖taylorCoeffZero f n‖ ≤ 1 / (2 * ((n - 1 : ℕ) : ℝ)) :=
  Iff.rfl

/-- `GregoryAllCoeffsConjecture` implies `GregorySixthCoeffConjecture`. -/
theorem GregoryAllCoeffsConjecture.sixth (h : GregoryAllCoeffsConjecture) :
    GregorySixthCoeffConjecture := fun f hf ↦ by
  have h6 := (gregoryAllCoeffsConjecture_iff.mp h) f hf 6 (by decide)
  norm_num at h6
  exact h6

/-- Extremal sharpness witness for the sixth coefficient conjecture: `gregoryExtremal 5` is in
`IsGregoryStarlike` and attains `‖taylorCoeffZero (gregoryExtremal 5) 6‖ = 1 / 10`. -/
theorem gregoryExtremal_five_sixth_coeff :
    IsGregoryStarlike (gregoryExtremal 5) ∧ ‖taylorCoeffZero (gregoryExtremal 5) 6‖ = 1 / 10 :=
  ⟨isGregoryStarlike_gregoryExtremal (by decide), by
    rw [(gregoryExtremal_coeff_attains (n := 6) (by decide)).2]; norm_num⟩

end ConjectureOne

/-! ### 3. Theorem 2: Fekete–Szegő functional, $a_2 a_3 - a_4$, and $H_2(2)$ -/

section TheoremTwo

/-- Sharp Fekete–Szegő inequality for `IsGregoryStarlike`:
`‖feketeSzego f μ‖ ≤ (1 / 4) * max 1 ‖μ - 1 / 3‖` for all `μ : ℂ`. -/
theorem norm_feketeSzego_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) (μ : ℂ) :
    ‖feketeSzego f μ‖ ≤ (1 / 4 : ℝ) * max 1 ‖μ - 1 / 3‖ := by
  obtain ⟨p, hp, _, ha2, ha3, _, _, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hfs : feketeSzego f μ =
      (1 / 8 : ℂ) * (taylorCoeffZero p 2 -
        ((3 * μ + 2) / 6) * taylorCoeffZero p 1 * taylorCoeffZero p 1) := by
    rw [feketeSzego_apply, ha2, ha3]; ring
  have hpom := caratheodory_coeff_add_sub_mul_le hp (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
    ((3 * μ + 2) / 6)
  rw [show (1 : ℕ) + 1 = 2 by rfl,
    show 2 * ((3 * μ + 2) / 6) - 1 = μ - 1 / 3 by ring] at hpom
  rw [hfs, norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]
  linarith

/-- Sharpness witness for the Fekete–Szegő inequality: attained by
`gregoryExtremal 2` when `‖μ - 1 / 3‖ ≤ 1` and by `gregoryExtremal 1` otherwise. -/
theorem exists_isGregoryStarlike_norm_feketeSzego_eq (μ : ℂ) :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ‖feketeSzego f μ‖ = (1 / 4 : ℝ) * max 1 ‖μ - 1 / 3‖ := by
  by_cases hμ : ‖μ - 1 / 3‖ ≤ 1
  · refine ⟨gregoryExtremal 2, isGregoryStarlike_gregoryExtremal (by decide), ?_⟩
    have ha2 : taylorCoeffZero (gregoryExtremal 2) 2 = 0 :=
      taylorCoeffZero_gregoryExtremal_eq_zero (by decide) (by decide) (by decide)
    have ha3 : taylorCoeffZero (gregoryExtremal 2) 3 = 1 / 4 := by
      rw [taylorCoeffZero_gregoryExtremal_succ (k := 2) (by decide)]; norm_num
    rw [feketeSzego_apply, ha2, ha3, max_eq_left hμ]
    norm_num
  · refine ⟨gregoryExtremal 1, isGregoryStarlike_gregoryExtremal le_rfl, ?_⟩
    have ha2 : taylorCoeffZero (gregoryExtremal 1) 2 = 1 / 2 := by
      rw [taylorCoeffZero_gregoryExtremal_succ (k := 1) le_rfl]; norm_num
    have ha3 : taylorCoeffZero (gregoryExtremal 1) 3 = 1 / 12 :=
      taylorCoeffZero_gregoryExtremal_one_three
    have hfs : feketeSzego (gregoryExtremal 1) μ = -(1 / 4 : ℂ) * (μ - 1 / 3) := by
      rw [feketeSzego_apply, ha2, ha3]; ring
    rw [hfs, norm_mul, norm_neg, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num,
      max_eq_right (le_of_not_ge hμ)]

/-- `(1 / 4) * max 1 ‖μ - 1 / 3‖` is the exact maximum (`IsGreatest`) of `‖feketeSzego f μ‖`
over `IsGregoryStarlike`. -/
theorem isGreatest_norm_feketeSzego (μ : ℂ) :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖feketeSzego f μ‖) '' {f | IsGregoryStarlike f})
      ((1 / 4 : ℝ) * max 1 ‖μ - 1 / 3‖) :=
  ⟨let ⟨f, hf, heq⟩ := exists_isGregoryStarlike_norm_feketeSzego_eq μ; ⟨f, hf, heq⟩,
    fun _ ⟨_, hf, heq⟩ ↦ heq ▸ norm_feketeSzego_le hf μ⟩

/-- Sharp bound `‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤ 1 / 6` for
`IsGregoryStarlike f`. -/
theorem norm_taylorCoeff_two_mul_three_sub_four_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤ 1 / 6 := by
  obtain ⟨p, hp, _, ha2, ha3, ha4, _, _⟩ :=
    exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hcomb : taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4 =
      -(1 / 12 : ℂ) * (taylorCoeffZero p 3 -
        2 * ((7 / 12 : ℝ) : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        ((7 / 24 : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 3) := by
    rw [ha2, ha3, ha4]; push_cast; ring
  have hlz := caratheodory_third_sub_two_mul_add_le_two hp (Q := 7 / 12) (R := 7 / 24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hcomb, norm_mul, norm_neg, show ‖(1 / 12 : ℂ)‖ = 1 / 12 by norm_num]
  linarith

/-- Sharpness witness for `‖a₂ * a₃ - a₄‖ ≤ 1 / 6`, attained by `gregoryExtremal 3`. -/
theorem exists_isGregoryStarlike_norm_two_mul_three_sub_four_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ = 1 / 6 := by
  refine ⟨gregoryExtremal 3, isGregoryStarlike_gregoryExtremal (by decide), ?_⟩
  have ha2 : taylorCoeffZero (gregoryExtremal 3) 2 = 0 :=
    taylorCoeffZero_gregoryExtremal_eq_zero (by decide) (by decide) (by decide)
  have ha3 : taylorCoeffZero (gregoryExtremal 3) 3 = 0 :=
    taylorCoeffZero_gregoryExtremal_eq_zero (by decide) (by decide) (by decide)
  have ha4 : taylorCoeffZero (gregoryExtremal 3) 4 = 1 / 6 := by
    rw [taylorCoeffZero_gregoryExtremal_succ (k := 3) (by decide)]; norm_num
  rw [ha2, ha3, ha4]
  norm_num

/-- `1 / 6` is the exact maximum (`IsGreatest`) of `‖a₂ * a₃ - a₄‖` over `IsGregoryStarlike`. -/
theorem isGreatest_norm_two_mul_three_sub_four :
    IsGreatest
      ((fun f : ℂ → ℂ ↦ ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖) ''
        {f | IsGregoryStarlike f})
      (1 / 6) :=
  ⟨let ⟨f, hf, heq⟩ := exists_isGregoryStarlike_norm_two_mul_three_sub_four_eq; ⟨f, hf, heq⟩,
    fun _ ⟨_, hf, heq⟩ ↦ heq ▸ norm_taylorCoeff_two_mul_three_sub_four_le hf⟩

/-- Sharp second Hankel determinant bound `‖taylorHankelDet f 2 2‖ ≤ 1 / 16` for
`IsGregoryStarlike f`. -/
theorem norm_taylorHankelDet_two_two_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorHankelDet f 2 2‖ ≤ 1 / 16 := by
  obtain ⟨u, p, hu, hg, hp, ⟨s, hs0, hs2, hp1⟩, heq⟩ :=
    isGregoryStarlike_conj_unit_caratheodory_nonneg hf
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hnorm_eq : ‖taylorHankelDet g 2 2‖ = ‖taylorHankelDet f 2 2‖ :=
    norm_taylorHankelDet_two_two_conj_unit hf.isNormalizedAnalytic hu
  rw [← hnorm_eq]
  obtain ⟨ha2, ha3, ha4, _, _⟩ := gregoryStarlike_taylorCoeffs hg hp heq
  obtain ⟨_, x, y, hx, hy, hp2, hp3⟩ := libera_zlotkiewicz_repr hp hs0 hp1
  have hT : taylorHankelDet g 2 2 =
      ((4 - s ^ 2 : ℝ) : ℂ) / 2304 *
        (-(s : ℂ) ^ 2 * x - 3 * ((s ^ 2 + 12 : ℝ) : ℂ) * x ^ 2 +
          24 * (s : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y) := by
    rw [taylorHankelDet_two_two_eq, ha2, ha3, ha4]
    have hp2' : taylorCoeffZero p 2 = ((s : ℂ) ^ 2 + x * ((4 - s ^ 2 : ℝ) : ℂ)) / 2 := by
      linear_combination hp2 / 2
    have hp3' : taylorCoeffZero p 3 =
        ((s : ℂ) ^ 3 + 2 * ((4 - s ^ 2 : ℝ) : ℂ) * (s : ℂ) * x -
          (s : ℂ) * ((4 - s ^ 2 : ℝ) : ℂ) * x ^ 2 +
          2 * ((4 - s ^ 2 : ℝ) : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y) / 4 := by
      linear_combination hp3 / 4
    rw [hp1, hp2', hp3']
    push_cast
    ring
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [hT]
    have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hsimp : ((4 - (0 : ℝ) ^ 2 : ℝ) : ℂ) / 2304 *
        (-((0 : ℝ) : ℂ) ^ 2 * x - 3 * (((0 : ℝ) ^ 2 + 12 : ℝ) : ℂ) * x ^ 2 +
          24 * ((0 : ℝ) : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y) =
        -(1 / 16 : ℂ) * x ^ 2 := by
      push_cast; ring
    rw [hsimp, norm_mul, norm_neg, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num, norm_pow]
    linarith
  · rcases eq_or_lt_of_le hs2 with rfl | hs_lt
    · rw [hT]
      have h0 : ((4 - (2 : ℝ) ^ 2 : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h0, zero_div, zero_mul, norm_zero]
      norm_num
    · let a : ℝ := 0
      let b : ℝ := -s / 24
      let c : ℝ := -(s ^ 2 + 12) / (8 * s)
      have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs_pos.ne'
      have hinner :
          -(s : ℂ) ^ 2 * x - 3 * ((s ^ 2 + 12 : ℝ) : ℂ) * x ^ 2 +
            24 * (s : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y =
          24 * (s : ℂ) *
            (((a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2) + ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y) := by
        dsimp only [a, b, c]
        push_cast
        field_simp [hsC]
        ring
      have h4s : 0 ≤ 4 - s ^ 2 := by nlinarith
      have hpref :
          ‖((4 - s ^ 2 : ℝ) : ℂ) / 2304 * (24 * (s : ℂ))‖ = s * (4 - s ^ 2) / 96 := by
        have hcast : ((4 - s ^ 2 : ℝ) : ℂ) / 2304 * (24 * (s : ℂ)) =
            ((s * (4 - s ^ 2) / 96 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have hy_term : ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y‖ ≤ 1 - ‖x‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1x]
        nlinarith
      have hdisc := ohno_sugawa_disc_max_le a b c (mem_closedBall_zero_iff.mpr hx)
      have hY : choiKimSugawaY a b c = (s ^ 2 + 9) / (6 * s) := by
        have ha_eq : |a| = 0 := by simp [a]
        have hb_eq : |b| = s / 24 := by
          dsimp only [b]; rw [abs_of_neg (by linarith)]; ring
        have hc_eq : |c| = (s ^ 2 + 12) / (8 * s) := by
          dsimp only [c]
          rw [abs_of_neg (div_neg_of_neg_of_pos (by nlinarith) (by positivity))]
          ring
        have hquad : 0 < 7 * s ^ 2 - 48 * s + 72 := by nlinarith [sq_nonneg (2 - s)]
        have hB : 2 * (1 - |c|) ≤ |b| := by
          rw [hb_eq, hc_eq, ← sub_nonneg]
          rw [show s / 24 - 2 * (1 - (s ^ 2 + 12) / (8 * s)) =
              (7 * s ^ 2 - 48 * s + 72) / (24 * s) by field_simp; ring]
          exact div_nonneg hquad.le (by positivity)
        rw [choiKimSugawaY_of_mul_nonneg_of_ge (by simp [a]) hB, ha_eq, hb_eq, hc_eq]
        field_simp
        ring
      have hcomb :
          ‖((a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2) + ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y‖ ≤
            (s ^ 2 + 9) / (6 * s) := by
        calc ‖((a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2) + ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y‖
            ≤ ‖(a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2‖ + ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y‖ :=
              norm_add_le _ _
          _ ≤ ‖(a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2‖ + 1 - ‖x‖ ^ 2 := by linarith
          _ ≤ choiKimSugawaY a b c := hdisc
          _ = (s ^ 2 + 9) / (6 * s) := hY
      rw [hT, hinner, ← mul_assoc, norm_mul, hpref]
      calc (s * (4 - s ^ 2) / 96) *
            ‖((a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2) + ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y‖
          ≤ (s * (4 - s ^ 2) / 96) * ((s ^ 2 + 9) / (6 * s)) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = (-s ^ 4 - 5 * s ^ 2 + 36) / 576 := by field_simp; ring
        _ ≤ 1 / 16 := by nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]

/-- Sharp second Hankel determinant bound written explicitly as
`‖a₂ * a₄ - a₃²‖ ≤ 1 / 16` for `IsGregoryStarlike f`. -/
theorem norm_taylorCoeff_two_mul_four_sub_three_sq_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2‖ ≤ 1 / 16 := by
  simpa only [taylorHankelDet_two_two_eq] using norm_taylorHankelDet_two_two_le hf

/-- Sharpness witness for `H₂(2)`: `gregoryExtremal 2 ∈ IsGregoryStarlike`
attains `‖taylorHankelDet (gregoryExtremal 2) 2 2‖ = 1 / 16`. -/
theorem exists_isGregoryStarlike_norm_taylorHankelDet_two_two_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧ ‖taylorHankelDet f 2 2‖ = 1 / 16 := by
  refine ⟨gregoryExtremal 2, isGregoryStarlike_gregoryExtremal (by decide), ?_⟩
  have ha2 : taylorCoeffZero (gregoryExtremal 2) 2 = 0 :=
    taylorCoeffZero_gregoryExtremal_eq_zero (by decide) (by decide) (by decide)
  have ha3 : taylorCoeffZero (gregoryExtremal 2) 3 = 1 / 4 := by
    rw [taylorCoeffZero_gregoryExtremal_succ (k := 2) (by decide)]; norm_num
  rw [taylorHankelDet_two_two_eq, ha2, ha3]
  norm_num

/-- `1 / 16` is the exact maximum (`IsGreatest`) of `‖taylorHankelDet f 2 2‖` over
`IsGregoryStarlike`. -/
theorem isGreatest_norm_taylorHankelDet_two_two :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) '' {f | IsGregoryStarlike f})
      (1 / 16) :=
  ⟨let ⟨f, hf, heq⟩ := exists_isGregoryStarlike_norm_taylorHankelDet_two_two_eq; ⟨f, hf, heq⟩,
    fun _ ⟨_, hf, heq⟩ ↦ heq ▸ norm_taylorHankelDet_two_two_le hf⟩

end TheoremTwo

/-! ### 4. Remark 2: Third Hankel determinant $H_3(1)$ and sanity checks -/

section RemarkTwo

/-- Third Hankel determinant bound `‖taylorHankelDet f 3 1‖ ≤ 43 / 576` for
`IsGregoryStarlike f`. -/
theorem norm_taylorHankelDet_three_one_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorHankelDet f 3 1‖ ≤ 43 / 576 := by
  have hexp := taylorHankelDet_three_one_of_normalized hf.isNormalizedAnalytic.deriv_zero
  have hsplit : taylorHankelDet f 3 1 =
      taylorCoeffZero f 3 * taylorHankelDet f 2 2 +
        taylorCoeffZero f 4 * (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4) +
        taylorCoeffZero f 5 * feketeSzego f 1 := by
    rw [hexp, taylorHankelDet_two_two_eq, feketeSzego_apply]; ring
  have ha3 : ‖taylorCoeffZero f 3‖ ≤ 1 / 4 := norm_taylorCoeffZero_three_le hf
  have ha4 : ‖taylorCoeffZero f 4‖ ≤ 1 / 6 := norm_taylorCoeffZero_four_le hf
  have ha5 : ‖taylorCoeffZero f 5‖ ≤ 1 / 8 := norm_taylorCoeffZero_five_le hf
  have h22 : ‖taylorHankelDet f 2 2‖ ≤ 1 / 16 := norm_taylorHankelDet_two_two_le hf
  have h234 : ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤ 1 / 6 :=
    norm_taylorCoeff_two_mul_three_sub_four_le hf
  have hfs : ‖feketeSzego f 1‖ ≤ 1 / 4 := by
    have h := norm_feketeSzego_le hf 1
    have hmax : max (1 : ℝ) ‖(1 : ℂ) - 1 / 3‖ = 1 := by
      have heq : (1 : ℂ) - 1 / 3 = ((2 / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rwa [hmax, mul_one] at h
  have ht1 : ‖taylorCoeffZero f 3 * taylorHankelDet f 2 2‖ ≤ 1 / 64 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (taylorCoeffZero f 3), norm_nonneg (taylorHankelDet f 2 2)]
  have ht2 : ‖taylorCoeffZero f 4 *
      (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4)‖ ≤ 1 / 36 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (taylorCoeffZero f 4),
      norm_nonneg (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4)]
  have ht3 : ‖taylorCoeffZero f 5 * feketeSzego f 1‖ ≤ 1 / 32 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (taylorCoeffZero f 5), norm_nonneg (feketeSzego f 1)]
  rw [hsplit]
  calc ‖taylorCoeffZero f 3 * taylorHankelDet f 2 2 +
        taylorCoeffZero f 4 * (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4) +
        taylorCoeffZero f 5 * feketeSzego f 1‖
      ≤ ‖taylorCoeffZero f 3 * taylorHankelDet f 2 2 +
          taylorCoeffZero f 4 *
            (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4)‖ +
          ‖taylorCoeffZero f 5 * feketeSzego f 1‖ := norm_add_le _ _
    _ ≤ ‖taylorCoeffZero f 3 * taylorHankelDet f 2 2‖ +
          ‖taylorCoeffZero f 4 *
            (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4)‖ +
          ‖taylorCoeffZero f 5 * feketeSzego f 1‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 1 / 64 + 1 / 36 + 1 / 32 := by linarith
    _ = 43 / 576 := by norm_num

/-- Sanity check: the identity map `id ∈ IsGregoryStarlike` has vanishing third Hankel determinant
`taylorHankelDet id 3 1 = 0`. -/
theorem taylorHankelDet_three_one_id_eq_zero :
    IsGregoryStarlike id ∧ taylorHankelDet id 3 1 = 0 := by
  refine ⟨isGregoryStarlike_id, ?_⟩
  rw [taylorHankelDet_three_one_of_normalized (by simp),
    show taylorCoeffZero (id : ℂ → ℂ) 2 = 0 by simp [taylorCoeffZero_def, iteratedDeriv_succ'],
    show taylorCoeffZero (id : ℂ → ℂ) 3 = 0 by simp [taylorCoeffZero_def, iteratedDeriv_succ'],
    show taylorCoeffZero (id : ℂ → ℂ) 4 = 0 by simp [taylorCoeffZero_def, iteratedDeriv_succ'],
    show taylorCoeffZero (id : ℂ → ℂ) 5 = 0 by simp [taylorCoeffZero_def, iteratedDeriv_succ']]
  ring

/-- Negative sanity check: the Koebe function `z ↦ z / (1 - z) ^ 2` does not belong to
`IsGregoryStarlike`, because its second Taylor coefficient has norm `2 > 1 / 2`. -/
theorem not_isGregoryStarlike_koebe : ¬ IsGregoryStarlike (fun z : ℂ ↦ z / (1 - z) ^ 2) := by
  intro hK
  have h2 := norm_taylorCoeffZero_two_le hK
  have hk2 : taylorCoeffZero (fun z : ℂ ↦ z / (1 - z) ^ 2) 2 = 2 := by
    rw [← koebeFun_def]
    simpa using taylorCoeffZero_koebeFun_succ 1
  rw [hk2] at h2
  norm_num at h2

/-- Joint satisfiability sanity check: `gregoryExtremal 1 ∈ IsGregoryStarlike` simultaneously
satisfies the coefficient and Hankel bounds with `‖a₂‖ = 1 / 2` and `‖a₃‖ = 1 / 12`. -/
theorem gregoryExtremal_one_satisfies_bounds :
    IsGregoryStarlike (gregoryExtremal 1) ∧
      ‖taylorCoeffZero (gregoryExtremal 1) 2‖ = 1 / 2 ∧
      ‖taylorCoeffZero (gregoryExtremal 1) 3‖ = 1 / 12 ∧
      ‖taylorCoeffZero (gregoryExtremal 1) 6‖ ≤ 13 / 48 ∧
      ‖taylorHankelDet (gregoryExtremal 1) 2 2‖ ≤ 1 / 16 ∧
      ‖taylorHankelDet (gregoryExtremal 1) 3 1‖ ≤ 43 / 576 := by
  have hg : IsGregoryStarlike (gregoryExtremal 1) := isGregoryStarlike_gregoryExtremal le_rfl
  refine ⟨hg, by rw [(gregoryExtremal_coeff_attains (n := 2) (by decide)).2]; norm_num, ?_,
    norm_taylorCoeffZero_six_le hg, norm_taylorHankelDet_two_two_le hg,
    norm_taylorHankelDet_three_one_le hg⟩
  rw [taylorCoeffZero_gregoryExtremal_one_three]
  norm_num

end RemarkTwo

end Papers.arxiv_2306_02431
