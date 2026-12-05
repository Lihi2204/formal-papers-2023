module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, "The
   mathematical foundations of the asymptotic iteration method", arXiv:2303.03262 (v1),
   https://arxiv.org/abs/2303.03262, DOI: https://doi.org/10.1002/mma.9154. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03262.ContinuedFractionCriteria
public import PaperLib.Analysis.DifferenceEquation.BirkhoffAdamsDistinct
public import PaperLib.Analysis.DifferenceEquation.BirkhoffAdamsFrobenius

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birkhoff–Adams Asymptotic Criteria for Minimal Solutions and AIM Convergence

Formalization of Section 4.2, Case 5 of Davide Batic and Marek Nowakowski, *The mathematical
foundations of the asymptotic iteration method* (`arXiv:2303.03262`), covering recurrences
`x (n + 2) = p n * x (n + 1) + q n * x n` with all-orders Poincaré expansions in `n⁻ʲ` (`b 0 ≠ 0`,
`∀ n, q n ≠ 0`), smooth AIM ODE specializations, and verified counterexamples to the compiled
source discrepancies, proved under standard Lean axioms. Writing the recurrence in Wong–Li form
`x (n + 2) + A n * x (n + 1) + B n * x n = 0` sets `(A, B) = (-p, -q)` and negates `(a, b)`.

## Main declarations

* `aimBACharPoly`, `aimBACharPoly_def`, `aimBACharPoly_apply`, `aim_ba_distinct_exp_neg`,
  `hasAllOrdersPoincareExpansion_invNatScale_ofReal_iff`, `aim_ba_distinct_denom_ne_zero`,
  `aim_ba_distinct_coeff_recurrence`, `case_5a_repaired_distinct`,
  `case_5a_not_exists_minimal_equimodular`, `case_5a_repaired_real`, `case_5a_aim`,
  `case_5a_real_neg_disc_not_exists_minimal`.
* `aim_ba_sub_exp_neg`, `aim_ba_sub_coeff_one`, `case_5b_repaired_subexp`,
  `case_5b_repaired_real`, `case_5b_aim`.
* `aimBAIndicial`, `aimBAIndicial_def`, `aimBAIndicial_eq_baIndicial_neg`,
  `case_5c_i_repaired_frob_nonres`, `case_5c_i_repaired_real`, `case_5c_i_aim`,
  `case_5c_ii_repaired_frob_log_res`, `case_5c_ii_repaired_real`, `case_5c_ii_aim`,
  `case_5c_iii_repaired_frob_equal`, `case_5c_iii_repaired_real`, `case_5c_iii_aim`.
* `case_5_erratum_char_poly_aim_counterexample`, `case_5b_erratum_double_root_counterexample`,
  `case_5c_erratum_equal_roots_harmonic_counterexample`.

## Source correspondence

- `main.tex`, Section 4.2, Case 5 & 5(a) (lines 652–681):
  `aimBACharPoly`, `aim_ba_distinct_exp_neg`, `aim_ba_distinct_denom_ne_zero`,
  `aim_ba_distinct_coeff_recurrence`, `case_5a_repaired_distinct`, `case_5a_repaired_real`,
  `case_5a_aim`, `case_5a_not_exists_minimal_equimodular`,
  `case_5a_real_neg_disc_not_exists_minimal`, `case_5_erratum_char_poly_aim_counterexample`.
- `main.tex`, Section 4.2, Case 5(b) (lines 683–694):
  `aim_ba_sub_exp_neg`, `aim_ba_sub_coeff_one`, `case_5b_repaired_subexp`,
  `case_5b_repaired_real`, `case_5b_aim`, `case_5b_erratum_double_root_counterexample`.
- `main.tex`, Section 4.2, Case 5(c)(i)–(iii) (lines 696–723):
  `aimBAIndicial`, `case_5c_i_repaired_frob_nonres`, `case_5c_i_repaired_real`, `case_5c_i_aim`,
  `case_5c_ii_repaired_frob_log_res`, `case_5c_ii_repaired_real`, `case_5c_ii_aim`,
  `case_5c_iii_repaired_frob_equal`, `case_5c_iii_repaired_real`, `case_5c_iii_aim`,
  `case_5c_erratum_equal_roots_harmonic_counterexample`.

## Formalization Notes

- Lines 657–680 omit `(A, B) = (-p, -q)`, writing `r^2 + a_0 r + b_0 = 0` instead of
  `r^2 - a_0 r - b_0 = 0` and `+a_{s-k}, +b_{s-j}` instead of `-a_{s-k}, -b_{s-j}`
  (`case_5_erratum_char_poly_aim_counterexample`, `aim_ba_distinct_coeff_recurrence`).
- Lines 683–694 write `r = -a_0 / 2` instead of `a_0 / 2`, `(a_0 a_1 - 2 b_1) / (2 b_0)` instead
  of `-(a_0 a_1 + 2 b_1) / (2 b_0)`, and omit cubic sign flips in `c_{\pm,1}`
  (`aim_ba_sub_coeff_one`, `case_5b_erratum_double_root_counterexample`).
- Lines 696–722 write `2 b_1 = a_0 a_1` instead of `a_0 a_1 + 2 b_1 = 0`, un-negated signs in
  the indicial quadratic, `+` instead of `*` in line 714, and omit `\ln n` while duplicating
  `\sum d_s / n^s` in line 719 (`case_5c_erratum_equal_roots_harmonic_counterexample`).
-/

public section

namespace Papers.arxiv_2303_03262

open Asymptotics DifferenceEquation Filter Finset Set Topology
open scoped ContDiff BigOperators

/-! ### 1. Wong–Li Negation Bridge and Characteristic / Formal Recurrence Identities -/

/-- Characteristic polynomial `r ^ 2 - a₀ * r - b₀` associated to the three-term recurrence
`x (n + 2) = p n * x (n + 1) + q n * x n` with leading asymptotic limits `a₀` and `b₀`. -/
def aimBACharPoly (a₀ b₀ r : ℂ) : ℂ := r ^ 2 - a₀ * r - b₀

/-- Unapplied definitional equality for `aimBACharPoly`. -/
theorem aimBACharPoly_def : aimBACharPoly = fun a₀ b₀ r : ℂ ↦ r ^ 2 - a₀ * r - b₀ := by rfl

/-- Pointwise evaluation of `aimBACharPoly`. -/
@[simp, grind =]
theorem aimBACharPoly_apply (a₀ b₀ r : ℂ) : aimBACharPoly a₀ b₀ r = r ^ 2 - a₀ * r - b₀ := by rfl

private lemma wong_li_char_iff {a b : ℕ → ℂ} {r : ℂ} :
    r ^ 2 + (-a) 0 * r + (-b) 0 = 0 ↔ aimBACharPoly (a 0) (b 0) r = 0 := by
  simp only [Pi.neg_apply, aimBACharPoly_apply]; constructor <;> intro h <;> linear_combination h

private lemma aim_ode_from_real_minimal {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hxI : x ∈ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) {ψ : ℕ → ℝ}
    (hmin : IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ) :
    ∃ ψR : ℕ → ℝ, IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψR ∧
      (ψR 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψR 1 / ψR 0)))) :=
  ⟨ψ, hmin, fun hψ0 ↦ theorem_4_3_repaired_aim hI (singleton_subset_iff.mpr hxI) hlam hs hq_ne
    (ψ := fun _ ↦ ψ) (fun _ ht ↦ ht.symm ▸ hmin) (fun _ _ ↦ hψ0) x rfl⟩

/-- Equivalence between real all-orders Poincaré expansions in `(n⁻¹)^k` and complex
`invNatScale` expansions of the complexified sequence. -/
theorem hasAllOrdersPoincareExpansion_invNatScale_ofReal_iff (f c : ℕ → ℝ) :
    HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n : ℕ ↦ (f n : ℂ)) (fun k : ℕ ↦ (c k : ℂ)) ↔
      HasAllOrdersPoincareExpansion atTop (fun k (n : ℕ) ↦ ((n : ℝ)⁻¹) ^ k) f c := by
  simp only [hasAllOrdersPoincareExpansion_iff, hasPoincareExpansion_iff, isBigO_iff]
  refine forall_congr' fun N ↦ exists_congr fun C ↦ eventually_congr <|
    Eventually.of_forall fun n ↦ ?_
  have hsub : (f n : ℂ) - ∑ k ∈ Finset.range N, invNatScale k n • (c k : ℂ) =
      (((f n - ∑ k ∈ Finset.range N, ((n : ℝ)⁻¹) ^ k • c k) : ℝ) : ℂ) := by
    simp only [invNatScale_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hscale : invNatScale N n = ((((n : ℝ)⁻¹) ^ N : ℝ) : ℂ) := by
    simp only [invNatScale_apply, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hsub, hscale, Complex.norm_real, Complex.norm_real]

/-- Exact cancellation of Wong–Li negation signs in the simple-root power exponent:
`baDistinctExp (-a) (-b) r = (a 1 * r + b 1) / (a 0 * r + 2 * b 0)`. -/
theorem aim_ba_distinct_exp_neg (a b : ℕ → ℂ) (r : ℂ) :
    baDistinctExp (-a) (-b) r = (a 1 * r + b 1) / (a 0 * r + 2 * b 0) := by
  rw [baDistinctExp_def]; simp only [Pi.neg_apply]
  rw [show -a 1 * r + -b 1 = -(a 1 * r + b 1) by ring,
    show -a 0 * r + 2 * -b 0 = -(a 0 * r + 2 * b 0) by ring, neg_div_neg_eq]

/-- For `b 0 ≠ 0` and distinct roots `r₁ ≠ r₂` of `aimBACharPoly (a 0) (b 0)`, both roots are
nonzero, satisfy `r₁ + r₂ = a 0` and `-(r₁ * r₂) = b 0`, and have automatically nonvanishing
exponent denominators `a 0 * r₁ + 2 * b 0 ≠ 0` and `a 0 * r₂ + 2 * b 0 ≠ 0`. -/
theorem aim_ba_distinct_denom_ne_zero {a b : ℕ → ℂ} {r₁ r₂ : ℂ} (hb0 : b 0 ≠ 0)
    (hr₁ : aimBACharPoly (a 0) (b 0) r₁ = 0) (hr₂ : aimBACharPoly (a 0) (b 0) r₂ = 0)
    (hne : r₁ ≠ r₂) :
    r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₁ + r₂ = a 0 ∧ -(r₁ * r₂) = b 0 ∧
      a 0 * r₁ + 2 * b 0 ≠ 0 ∧ a 0 * r₂ + 2 * b 0 ≠ 0 := by
  obtain ⟨hr₁0, hr₂0, hsum, hprod, hden₁, hden₂⟩ := ba_distinct_char_props (neg_ne_zero.mpr hb0)
    (wong_li_char_iff.mpr hr₁) (wong_li_char_iff.mpr hr₂) hne
  simp only [Pi.neg_apply, neg_neg] at hsum hprod hden₁ hden₂
  exact ⟨hr₁0, hr₂0, hsum, by linear_combination -hprod,
    fun h0 ↦ hden₁ (by linear_combination -h0), fun h0 ↦ hden₂ (by linear_combination -h0)⟩

/-- Formal recurrence identity for the simple-root series coefficients
`baDistinctCoeff (-a) (-b) r` associated to `x (n + 2) = p n * x (n + 1) + q n * x n`, carrying
the negated `-a` and `-b` contributions at every order `s ≥ 1`. -/
theorem aim_ba_distinct_coeff_recurrence {a b : ℕ → ℂ} {r : ℂ}
    (hr : aimBACharPoly (a 0) (b 0) r = 0) (hden : a 0 * r + 2 * b 0 ≠ 0) :
    baDistinctCoeff (-a) (-b) r 0 = 1 ∧ ∀ s : ℕ, 1 ≤ s → ∑ j ∈ Finset.range s,
      (r ^ 2 * (2 : ℂ) ^ (s - j) * genBinom (baDistinctExp (-a) (-b) r - (j : ℂ)) (s - j) -
        r * (∑ k ∈ Finset.Ico j (s + 1),
          genBinom (baDistinctExp (-a) (-b) r - (j : ℂ)) (k - j) * a (s - k)) -
        b (s - j)) * baDistinctCoeff (-a) (-b) r j = 0 := by
  refine ⟨baDistinctCoeff_zero (-a) (-b) r, fun s _ ↦ ?_⟩
  have hr_char : r ^ 2 + (-a) 0 * r + (-b) 0 = 0 := wong_li_char_iff.mpr hr
  have hden' : (-a) 0 * r + 2 * (-b) 0 ≠ 0 := fun h0 ↦
    hden (by simp only [Pi.neg_apply] at h0; linear_combination -h0)
  have hrec := baDistinctCoeff_recurrence hr_char hden' s
  rw [Finset.sum_range_succ, Nat.sub_self, baOpCoeff_zero, hr_char, zero_mul, add_zero] at hrec
  rw [← hrec]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjs : j < s := Finset.mem_range.mp hj
  congr 1; rw [baOpCoeff_def, Finset.sum_Ico_eq_sum_range, show s + 1 - j = s - j + 1 by omega]
  have hinner : ∑ l ∈ Finset.range (s - j + 1),
      genBinom (baDistinctExp (-a) (-b) r - (j : ℂ)) l * (-a) (s - j - l) =
    -(∑ l ∈ Finset.range (s - j + 1),
      genBinom (baDistinctExp (-a) (-b) r - (j : ℂ)) (j + l - j) * a (s - (j + l))) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.add_sub_cancel_left, show s - (j + l) = s - j - l by omega, Pi.neg_apply, mul_neg]
  rw [hinner, Pi.neg_apply]; ring

/-! ### 2. Distinct Characteristic Roots: Global Basis, Minimality, and Real Discriminant Split -/

/-- **Distinct-root Birkhoff–Adams criterion**: if `p, q` have all-orders `invNatScale` expansions
`(a, b)` with `b 0 ≠ 0`, `∀ n, q n ≠ 0`, and distinct roots `r₁ ≠ r₂` of
`aimBACharPoly (a 0) (b 0)`, then `x (n + 2) = p n * x (n + 1) + q n * x n` admits a global
fundamental basis `(x₁, x₂)` with all-orders `invNatScale` expansions `baDistinctCoeff (-a) (-b)`
and Casoratian ratio limit `r₂ - r₁`; moreover `x₁` is minimal when `r₁` is strictly subdominant
in modulus or exponent real part. -/
theorem case_5a_repaired_distinct {p q a b : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale p a)
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale q b) (hq_ne : ∀ n : ℕ, q n ≠ 0)
    (hb0 : b 0 ≠ 0) (hr₁ : aimBACharPoly (a 0) (b 0) r₁ = 0)
    (hr₂ : aimBACharPoly (a 0) (b 0) r₂ = 0) (hne : r₁ ≠ r₂) :
    ∃ (N : ℕ) (x₁ x₂ : ℕ → ℂ),
      IsOrderTwoSol p q x₁ ∧ IsOrderTwoSol p q x₂ ∧ casoratian x₁ x₂ 0 ≠ 0 ∧
      (∀ n ≥ N, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₁ n / (r₁ ^ n * (n : ℂ) ^ baDistinctExp (-a) (-b) r₁))
        (baDistinctCoeff (-a) (-b) r₁) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₂ n / (r₂ ^ n * (n : ℂ) ^ baDistinctExp (-a) (-b) r₂))
        (baDistinctCoeff (-a) (-b) r₂) ∧
      Tendsto (fun n ↦ casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
        atTop (𝓝 (r₂ - r₁)) ∧
      ((‖r₁‖ < ‖r₂‖ ∨
          (‖r₁‖ = ‖r₂‖ ∧ (baDistinctExp (-a) (-b) r₁).re < (baDistinctExp (-a) (-b) r₂).re)) →
        Tendsto (fun n ↦ x₁ n / x₂ n) atTop (𝓝 0) ∧ IsMinimalSol p q x₁) := by
  obtain ⟨N, x₁, x₂, hx₁, hx₂, hW0, hnz, hexp₁, hexp₂, hcas, hmin⟩ :=
    exists_birkhoff_adams_distinct_global hp.neg hq.neg
      (fun n ↦ neg_ne_zero.mpr (hq_ne n)) (neg_ne_zero.mpr hb0)
      (wong_li_char_iff.mpr hr₁) (wong_li_char_iff.mpr hr₂) hne
  simp only [Pi.neg_apply, neg_neg] at hx₁ hx₂ hmin
  exact ⟨N, x₁, x₂, hx₁, hx₂, hW0, hnz, hexp₁, hexp₂, hcas, hmin⟩

/-- **Equimodular equal-exponent non-minimality**: when the distinct roots `r₁ ≠ r₂` of
`aimBACharPoly (a 0) (b 0)` satisfy `‖r₁‖ = ‖r₂‖` and
`(baDistinctExp (-a) (-b) r₁).re = (baDistinctExp (-a) (-b) r₂).re`, the recurrence
`x (n + 2) = p n * x (n + 1) + q n * x n` admits no minimal solution over `ℂ`. -/
theorem case_5a_not_exists_minimal_equimodular {p q a b : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale p a)
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale q b) (hq_ne : ∀ n : ℕ, q n ≠ 0)
    (hb0 : b 0 ≠ 0) (hr₁ : aimBACharPoly (a 0) (b 0) r₁ = 0)
    (hr₂ : aimBACharPoly (a 0) (b 0) r₂ = 0) (hne : r₁ ≠ r₂) (heq_norm : ‖r₁‖ = ‖r₂‖)
    (heq_re : (baDistinctExp (-a) (-b) r₁).re = (baDistinctExp (-a) (-b) r₂).re) :
    ¬ ∃ ψ : ℕ → ℂ, IsMinimalSol p q ψ := by
  simpa only [Pi.neg_apply, neg_neg] using
    not_exists_isMinimalSol_of_birkhoff_adams_distinct_equimodular
      hp.neg hq.neg (fun n ↦ neg_ne_zero.mpr (hq_ne n)) (neg_ne_zero.mpr hb0)
      (wong_li_char_iff.mpr hr₁) (wong_li_char_iff.mpr hr₂) hne heq_norm heq_re

/-- **Positive-discriminant real distinct-root criterion**: for real sequences `p, q` with
all-orders `invNatScale` expansions `(a, b)`, `b 0 ≠ 0`, `∀ n, q n ≠ 0`, `0 < a 0 ^ 2 + 4 * b 0`,
and `a 0 ≠ 0`, the characteristic roots are real with distinct absolute values and `(p, q)` admits
a real minimal solution `ψ` yielding continued-fraction convergence whenever `ψ 0 ≠ 0`. -/
theorem case_5a_repaired_real {p q a b : ℕ → ℝ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (p n : ℂ)) (fun k ↦ (a k : ℂ)))
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (q n : ℂ)) (fun k ↦ (b k : ℂ)))
    (hq_ne : ∀ n : ℕ, q n ≠ 0) (hb0 : b 0 ≠ 0) (hdisc : 0 < a 0 ^ 2 + 4 * b 0) (ha0 : a 0 ≠ 0) :
    ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ ∧ (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimPartDen p q n ≠ 0) ∧
      Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  let δ : ℝ := Real.sqrt (a 0 ^ 2 + 4 * b 0)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdisc
  have hδ_sq : δ ^ 2 = a 0 ^ 2 + 4 * b 0 := Real.sq_sqrt hdisc.le
  let sSub : ℝ := if 0 < a 0 then -δ else δ
  have hsSub_sq : sSub ^ 2 = a 0 ^ 2 + 4 * b 0 := by dsimp [sSub]; split_ifs <;> simp [hδ_sq]
  let rSub : ℝ := (a 0 + sSub) / 2; let rDom : ℝ := (a 0 - sSub) / 2
  have hrSub : rSub ^ 2 - a 0 * rSub - b 0 = 0 := by dsimp [rSub]; linear_combination hsSub_sq / 4
  have hrDom : rDom ^ 2 - a 0 * rDom - b 0 = 0 := by dsimp [rDom]; linear_combination hsSub_sq / 4
  have hsq_lt : rSub ^ 2 < rDom ^ 2 := by
    have hdiff : rDom ^ 2 - rSub ^ 2 = -(a 0 * sSub) := by dsimp only [rSub, rDom]; ring
    dsimp only [sSub] at hdiff; split_ifs at hdiff with ha_pos
    · linarith [mul_pos ha_pos hδ_pos]
    · linarith [mul_pos (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp ha_pos) ha0)) hδ_pos]
  have hnorm_lt : ‖(rSub : ℂ)‖ < ‖(rDom : ℂ)‖ := by
    nlinarith [norm_nonneg (rSub : ℂ), norm_nonneg (rDom : ℂ),
      (by simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsq_lt :
        ‖(rSub : ℂ)‖ ^ 2 < ‖(rDom : ℂ)‖ ^ 2)]
  obtain ⟨_, x₁, _, _, _, _, _, _, _, _, hmin⟩ :=
    case_5a_repaired_distinct hp hq (fun n ↦ Complex.ofReal_ne_zero.mpr (hq_ne n))
      (Complex.ofReal_ne_zero.mpr hb0) (by rw [aimBACharPoly_apply]; exact_mod_cast hrSub)
      (by rw [aimBACharPoly_apply]; exact_mod_cast hrDom)
      (fun h ↦ (ne_of_lt hnorm_lt) (congrArg norm h))
  obtain ⟨ψ, hψ⟩ :=
    (exists_isMinimalSol_real_iff_complex p q).mpr ⟨x₁, (hmin (Or.inl hnorm_lt)).2⟩
  exact ⟨ψ, hψ, fun hψ0 ↦ theorem_4_3_repaired_pincherle hψ hψ0⟩

/-- **Pointwise AIM ODE positive-discriminant distinct-root criterion**: for smooth ODE
coefficients `lam₀, s₀` on an open set `I` with nonvanishing `aimQ` on `I`, if on `ℐ ⊆ I` the
elimination sequences `aimP, aimQ` admit all-orders `invNatScale` expansions `(a · x, b · x)` with
`b 0 x ≠ 0`, `0 < a 0 x ^ 2 + 4 * b 0 x`, and `a 0 x ≠ 0`, then each `x ∈ ℐ` admits a real minimal
solution `ψ` with `ψ 0 ≠ 0` implying `aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x → -(ψ 1 / ψ 0)`. -/
theorem case_5a_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) {a b : ℕ → ℝ → ℝ}
    (hp : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimP lam₀ s₀ n x : ℂ)) (fun k ↦ (a k x : ℂ)))
    (hq : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimQ lam₀ s₀ n x : ℂ)) (fun k ↦ (b k x : ℂ)))
    (hb0 : ∀ x ∈ ℐ, b 0 x ≠ 0) (hdisc : ∀ x ∈ ℐ, 0 < a 0 x ^ 2 + 4 * b 0 x)
    (ha0 : ∀ x ∈ ℐ, a 0 x ≠ 0) :
    ∀ x ∈ ℐ, ∃ ψ : ℕ → ℝ, IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ 1 / ψ 0)))) := fun x hx ↦ by
  obtain ⟨ψ, hmin, _⟩ := case_5a_repaired_real (hp x hx) (hq x hx)
    (fun n ↦ hq_ne n x (hℐ hx)) (hb0 x hx) (hdisc x hx) (ha0 x hx)
  exact aim_ode_from_real_minimal hI (hℐ hx) hlam hs hq_ne hmin

/-- **Negative-discriminant real non-minimality**: when `a 0 ^ 2 + 4 * b 0 < 0` for real
sequences `p, q` with `∀ n, q n ≠ 0` and all-orders `invNatScale` expansions `(a, b)`, the
characteristic roots form a non-real complex-conjugate pair with equal moduli and equal exponent
real parts, so `x (n + 2) = p n * x (n + 1) + q n * x n` admits no minimal solution over `ℝ`. -/
theorem case_5a_real_neg_disc_not_exists_minimal {p q a b : ℕ → ℝ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (p n : ℂ)) (fun k ↦ (a k : ℂ)))
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (q n : ℂ)) (fun k ↦ (b k : ℂ)))
    (hq_ne : ∀ n : ℕ, q n ≠ 0) (hdisc : a 0 ^ 2 + 4 * b 0 < 0) :
    ¬ ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ := by
  have hb0 : b 0 ≠ 0 := by nlinarith [sq_nonneg (a 0)]
  let τ : ℝ := Real.sqrt (-(a 0 ^ 2 + 4 * b 0)) / 2
  have hτ_pos : 0 < τ := div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hdisc)) two_pos
  have hτ_sq : τ ^ 2 = -(a 0 ^ 2 + 4 * b 0) / 4 := by
    dsimp only [τ]; rw [div_pow, Real.sq_sqrt (neg_nonneg.mpr hdisc.le)]; ring
  let r₁ : ℂ := ((a 0 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I; let r₂ : ℂ := star r₁
  have hne : r₁ ≠ r₂ := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [r₁, r₂, Complex.star_def, Complex.conj_im, Complex.add_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, zero_add] at him; linarith
  have hr₁ : aimBACharPoly (a 0 : ℂ) (b 0 : ℂ) r₁ = 0 := by
    rw [aimBACharPoly_apply]; dsimp only [r₁]
    have hcalc : (((a 0 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2 -
        (a 0 : ℂ) * (((a 0 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) - (b 0 : ℂ) =
        ((-(a 0 ^ 2 + 4 * b 0) / 4 - τ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [show (((a 0 : ℂ) / 2 + (τ : ℂ) * Complex.I) ^ 2) =
        (a 0 : ℂ) ^ 2 / 4 + (a 0 : ℂ) * (τ : ℂ) * Complex.I + (τ : ℂ) ^ 2 * Complex.I ^ 2 by ring,
        Complex.I_sq]; ring
    rw [hcalc, hτ_sq, sub_self, Complex.ofReal_zero]
  have hr₂ : aimBACharPoly (a 0 : ℂ) (b 0 : ℂ) r₂ = 0 := by
    rw [aimBACharPoly_apply]; dsimp only [r₂]
    simpa only [aimBACharPoly_apply, map_sub, map_pow, map_mul, Complex.star_def,
      Complex.conj_ofReal, star_zero] using congrArg star hr₁
  let aC : ℕ → ℂ := fun k ↦ (a k : ℂ); let bC : ℕ → ℂ := fun k ↦ (b k : ℂ)
  have hexp_conj : baDistinctExp (-aC) (-bC) r₂ = star (baDistinctExp (-aC) (-bC) r₁) := by
    rw [aim_ba_distinct_exp_neg, aim_ba_distinct_exp_neg]; dsimp only [aC, bC, r₂]
    simp only [Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal, map_ofNat]
  have heq_re : (baDistinctExp (-aC) (-bC) r₁).re = (baDistinctExp (-aC) (-bC) r₂).re := by
    rw [hexp_conj, Complex.star_def, Complex.conj_re]
  exact fun hR ↦ case_5a_not_exists_minimal_equimodular hp hq
    (fun n ↦ Complex.ofReal_ne_zero.mpr (hq_ne n)) (Complex.ofReal_ne_zero.mpr hb0) hr₁ hr₂ hne
    (norm_star r₁).symm heq_re ((exists_isMinimalSol_real_iff_complex p q).mp hR)

/-! ### 3. Double Characteristic Root, Subexponential Regime -/

/-- Exact cancellation of Wong–Li negation signs in the subexponential power exponent:
`baSubExp (-b) = 1 / 4 + b 1 / (2 * b 0)`. -/
theorem aim_ba_sub_exp_neg (b : ℕ → ℂ) : baSubExp (-b) = (1 : ℂ) / 4 + b 1 / (2 * b 0) := by
  rw [baSubExp_def]; simp only [Pi.neg_apply, mul_neg, neg_div_neg_eq]

private lemma wong_li_sub_neg {a b : ℕ → ℂ} {r γ : ℂ} (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2))
    (hγ2 : r ^ 2 * γ ^ 2 - 4 * (a 1 * r + b 1) = 0) :
    (-a) 0 = -2 * r ∧ (-b) 0 = r ^ 2 ∧ r ^ 2 * γ ^ 2 + 4 * ((-a) 1 * r + (-b) 1) = 0 :=
  ⟨by simp only [Pi.neg_apply, ha0]; ring, by simp only [Pi.neg_apply, hb0]; ring,
    by simp only [Pi.neg_apply]; linear_combination hγ2⟩

/-- Explicit closed form for the first subexponential coefficient `baSubCoeff (-a) (-b) r γ 1`
associated to `x (n + 2) = p n * x (n + 1) + q n * x n` at a double root `a 0 = 2 * r`,
`b 0 = -(r ^ 2)`, where the cubic `(a, b)` terms reverse sign relative to Wong–Li normal form. -/
theorem aim_ba_sub_coeff_one {a b : ℕ → ℂ} {r γ : ℂ} (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2))
    (hr : r ≠ 0) (hγ : γ ≠ 0) (hγ2 : r ^ 2 * γ ^ 2 - 4 * (a 1 * r + b 1) = 0) :
    baSubCoeff (-a) (-b) r γ 1 =
      (a 0 ^ 2 * a 1 ^ 2 + 24 * a 0 * a 1 * b 0 - 8 * a 0 * a 1 * b 1 + 24 * a 0 * a 2 * b 0 -
        9 * b 0 ^ 2 - 32 * b 1 ^ 2 + 24 * b 0 * b 1 + 48 * b 0 * b 2) / (24 * b 0 ^ 2 * γ) := by
  obtain ⟨ha0', hb0', hγ2'⟩ := wong_li_sub_neg ha0 hb0 hγ2
  rw [baSubCoeff_one ha0' hb0' hr hγ hγ2']; simp only [Pi.neg_apply]; ring

/-- **Subexponential double-root Birkhoff–Adams criterion**: when `a 0 = 2 * r`,
`b 0 = -(r ^ 2)` (`r ≠ 0`), `γ ≠ 0`, `r ^ 2 * γ ^ 2 - 4 * (a 1 * r + b 1) = 0`, and
`∀ n, q n ≠ 0`, the recurrence `x (n + 2) = p n * x (n + 1) + q n * x n` admits a global
fundamental basis `(xNeg, xPos)` with all-orders `invSqrtNatScale` expansions
`baSubCoeff (-a) (-b) r (∓γ)` and Casoratian limit `r * γ`, with `xNeg` minimal whenever
`0 < γ.re`. -/
theorem case_5b_repaired_subexp {p q a b : ℕ → ℂ} {r γ : ℂ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale p a)
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale q b) (hq_ne : ∀ n : ℕ, q n ≠ 0)
    (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2)) (hr : r ≠ 0) (hγ : γ ≠ 0)
    (hγ2 : r ^ 2 * γ ^ 2 - 4 * (a 1 * r + b 1) = 0) :
    ∃ (N : ℕ) (xNeg xPos : ℕ → ℂ),
      IsOrderTwoSol p q xNeg ∧ IsOrderTwoSol p q xPos ∧ casoratian xNeg xPos 0 ≠ 0 ∧
      (∀ n ≥ N, xNeg n ≠ 0 ∧ xPos n ≠ 0 ∧ casoratian xNeg xPos n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invSqrtNatScale
        (fun n ↦ xNeg n /
          (r ^ n * Complex.exp (-γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ baSubExp (-b)))
        (baSubCoeff (-a) (-b) r (-γ)) ∧
      HasAllOrdersPoincareExpansion atTop invSqrtNatScale
        (fun n ↦ xPos n /
          (r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ baSubExp (-b)))
        (baSubCoeff (-a) (-b) r γ) ∧
      Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ) * casoratian xNeg xPos (n + 1) /
          (xNeg (n + 1) * xPos (n + 1))) atTop (𝓝 (r * γ)) ∧
      (0 < γ.re → Tendsto (fun n ↦ xNeg n / xPos n) atTop (𝓝 0) ∧ IsMinimalSol p q xNeg) := by
  obtain ⟨ha0', hb0', hγ2'⟩ := wong_li_sub_neg ha0 hb0 hγ2
  obtain ⟨N, xNeg, xPos, hxNeg, hxPos, hW0, hnz, hexpNeg, hexpPos, hcas, hmin⟩ :=
    exists_birkhoff_adams_subexp_global hp.neg hq.neg (fun n ↦ neg_ne_zero.mpr (hq_ne n))
      ha0' hb0' hr hγ hγ2'
  simp only [Pi.neg_apply, neg_neg] at hxNeg hxPos hmin
  exact ⟨N, xNeg, xPos, hxNeg, hxPos, hW0, hnz, hexpNeg, hexpPos, hcas, hmin⟩

/-- **Real subexponential double-root minimal-solution criterion**: for real sequences `p, q`
with `a 0 = 2 * r`, `b 0 = -(r ^ 2)` (`r ≠ 0`), `∀ n, q n ≠ 0`, and
`(a 0 * a 1 + 2 * b 1) / b 0 < 0`, the subexponential growth parameter
`γ = 2 * √((a 1 * r + b 1) / r ^ 2)` is strictly positive and `(p, q)` admits a real minimal
solution `ψ` yielding continued-fraction convergence whenever `ψ 0 ≠ 0`. -/
theorem case_5b_repaired_real {p q a b : ℕ → ℝ} {r : ℝ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (p n : ℂ)) (fun k ↦ (a k : ℂ)))
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (q n : ℂ)) (fun k ↦ (b k : ℂ)))
    (hq_ne : ∀ n : ℕ, q n ≠ 0) (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2)) (hr : r ≠ 0)
    (hrad : (a 0 * a 1 + 2 * b 1) / b 0 < 0) :
    ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ ∧ (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimPartDen p q n ≠ 0) ∧
      Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hquot_pos : 0 < (a 1 * r + b 1) / r ^ 2 := by
    linarith [show (a 0 * a 1 + 2 * b 1) / b 0 = -2 * ((a 1 * r + b 1) / r ^ 2) by
      rw [ha0, hb0]; field_simp [hr2_pos.ne']]
  let γR : ℝ := 2 * Real.sqrt ((a 1 * r + b 1) / r ^ 2)
  have hγR_pos : 0 < γR := mul_pos two_pos (Real.sqrt_pos.mpr hquot_pos)
  have hγR_sq : r ^ 2 * γR ^ 2 - 4 * (a 1 * r + b 1) = 0 := by
    dsimp only [γR]; rw [mul_pow, Real.sq_sqrt hquot_pos.le]; field_simp [hr2_pos.ne']; ring
  obtain ⟨_, xNeg, _, _, _, _, _, _, _, _, hmin⟩ :=
    case_5b_repaired_subexp (r := (r : ℂ)) (γ := (γR : ℂ)) hp hq
      (fun n ↦ Complex.ofReal_ne_zero.mpr (hq_ne n)) (by exact_mod_cast ha0)
      (by exact_mod_cast hb0) (Complex.ofReal_ne_zero.mpr hr)
      (Complex.ofReal_ne_zero.mpr hγR_pos.ne') (by exact_mod_cast hγR_sq)
  have hγ_re : 0 < ((γR : ℂ)).re := by simpa only [Complex.ofReal_re] using hγR_pos
  obtain ⟨ψ, hψ⟩ := (exists_isMinimalSol_real_iff_complex p q).mpr ⟨xNeg, (hmin hγ_re).2⟩
  exact ⟨ψ, hψ, fun hψ0 ↦ theorem_4_3_repaired_pincherle hψ hψ0⟩

/-- **Pointwise AIM ODE subexponential double-root criterion**: for smooth ODE coefficients
`lam₀, s₀` on an open set `I` with nonvanishing `aimQ` on `I`, if on `ℐ ⊆ I` the elimination
sequences `aimP, aimQ` admit all-orders `invNatScale` expansions `(a · x, b · x)` with
`a 0 x = 2 * r x`, `b 0 x = -(r x ^ 2)` (`r x ≠ 0`), and
`(a 0 x * a 1 x + 2 * b 1 x) / b 0 x < 0`, then each `x ∈ ℐ` admits a real minimal solution `ψ`
with `ψ 0 ≠ 0` implying `aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x → -(ψ 1 / ψ 0)`. -/
theorem case_5b_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) {a b : ℕ → ℝ → ℝ} {r : ℝ → ℝ}
    (hp : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimP lam₀ s₀ n x : ℂ)) (fun k ↦ (a k x : ℂ)))
    (hq : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimQ lam₀ s₀ n x : ℂ)) (fun k ↦ (b k x : ℂ)))
    (ha0 : ∀ x ∈ ℐ, a 0 x = 2 * r x) (hb0 : ∀ x ∈ ℐ, b 0 x = -(r x ^ 2))
    (hr : ∀ x ∈ ℐ, r x ≠ 0) (hrad : ∀ x ∈ ℐ, (a 0 x * a 1 x + 2 * b 1 x) / b 0 x < 0) :
    ∀ x ∈ ℐ, ∃ ψ : ℕ → ℝ, IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ 1 / ψ 0)))) := fun x hx ↦ by
  obtain ⟨ψ, hmin, _⟩ := case_5b_repaired_real (hp x hx) (hq x hx)
    (fun n ↦ hq_ne n x (hℐ hx)) (ha0 x hx) (hb0 x hx) (hr x hx) (hrad x hx)
  exact aim_ode_from_real_minimal hI (hℐ hx) hlam hs hq_ne hmin

/-! ### 4. Double Characteristic Root, Regular Frobenius Regimes -/

/-- Regular Frobenius indicial quadratic `β * (β - 1) * r ^ 2 - (a 1 * β + a 2) * r - b 2`
associated to `x (n + 2) = p n * x (n + 1) + q n * x n` when `a 0 = 2 * r`, `b 0 = -(r ^ 2)`, and
`a 1 * r + b 1 = 0`. -/
def aimBAIndicial (a b : ℕ → ℂ) (r β : ℂ) : ℂ := β * (β - 1) * r ^ 2 - (a 1 * β + a 2) * r - b 2

/-- Definitional formula for `aimBAIndicial`. -/
theorem aimBAIndicial_def (a b : ℕ → ℂ) (r β : ℂ) :
    aimBAIndicial a b r β = β * (β - 1) * r ^ 2 - (a 1 * β + a 2) * r - b 2 := by rfl

/-- Evaluating Wong–Li's `baIndicial` on negated formal coefficients `(-a, -b)` yields
`aimBAIndicial a b r β`. -/
@[simp, grind =]
theorem aimBAIndicial_eq_baIndicial_neg (a b : ℕ → ℂ) (r β : ℂ) :
    baIndicial (-a) (-b) r β = aimBAIndicial a b r β := by
  rw [baIndicial_def, aimBAIndicial_def]; simp only [Pi.neg_apply]; ring

private lemma wong_li_frob_neg {a b : ℕ → ℂ} {r : ℂ} (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2))
    (hb1 : a 1 * r + b 1 = 0) : (-a) 0 = -2 * r ∧ (-b) 0 = r ^ 2 ∧ (-a) 1 * r + (-b) 1 = 0 :=
  ⟨by simp only [Pi.neg_apply, ha0]; ring, by simp only [Pi.neg_apply, hb0]; ring,
    by simp only [Pi.neg_apply]; linear_combination -hb1⟩

/-- **Nonresonant Frobenius double-root Birkhoff–Adams criterion**: when `a 0 = 2 * r`,
`b 0 = -(r ^ 2)` (`r ≠ 0`), `a 1 * r + b 1 = 0`, `∀ n, q n ≠ 0`, and `aimBAIndicial a b r` has
distinct roots `αm ≠ αp` whose difference is not a nonzero integer, `(p, q)` admits a global
fundamental basis `(xMinus, xPlus)` with all-orders `invNatScale` expansions
`baFrobCoeff (-a) (-b) r αm` and `baFrobCoeff (-a) (-b) r αp`, and `xMinus` is minimal whenever
`αm.re < αp.re`. -/
theorem case_5c_i_repaired_frob_nonres {p q a b : ℕ → ℂ} {r αm αp : ℂ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale p a)
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale q b) (hq_ne : ∀ n : ℕ, q n ≠ 0)
    (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2)) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hαm : aimBAIndicial a b r αm = 0) (hαp : aimBAIndicial a b r αp = 0) (hne : αm ≠ αp)
    (hnonres₁ : ∀ m : ℕ, αm - αp ≠ ((m + 1 : ℕ) : ℂ))
    (hnonres₂ : ∀ m : ℕ, αp - αm ≠ ((m + 1 : ℕ) : ℂ)) :
    ∃ (N : ℕ) (xMinus xPlus : ℕ → ℂ),
      IsOrderTwoSol p q xMinus ∧ IsOrderTwoSol p q xPlus ∧ casoratian xMinus xPlus 0 ≠ 0 ∧
      (∀ n ≥ N, xMinus n ≠ 0 ∧ xPlus n ≠ 0 ∧ casoratian xMinus xPlus n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ xMinus n / (r ^ n * (n : ℂ) ^ αm)) (baFrobCoeff (-a) (-b) r αm) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ xPlus n / (r ^ n * (n : ℂ) ^ αp)) (baFrobCoeff (-a) (-b) r αp) ∧
      Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
          (xMinus (n + 1) * xPlus (n + 1))) atTop (𝓝 (r * (αp - αm))) ∧
      (αm.re < αp.re →
        Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) ∧ IsMinimalSol p q xMinus) := by
  obtain ⟨ha0', hb0', hb1'⟩ := wong_li_frob_neg ha0 hb0 hb1
  obtain ⟨N, xMinus, xPlus, hxM, hxP, hW0, hnz, hexpM, hexpP, hW, hdom⟩ :=
    exists_birkhoff_adams_frob_nonres_global hp.neg hq.neg ha0' hb0' hr hb1'
      (aimBAIndicial_eq_baIndicial_neg a b r αm ▸ hαm)
      (aimBAIndicial_eq_baIndicial_neg a b r αp ▸ hαp) hne hnonres₁ hnonres₂
      (fun n ↦ neg_ne_zero.mpr (hq_ne n))
  rw [neg_neg, neg_neg] at hxM hxP; simp only [Pi.neg_apply, neg_neg] at hdom
  exact ⟨N, xMinus, xPlus, hxM, hxP, hW0, hnz, hexpM, hexpP, hW, hdom⟩

/-- **Real nonresonant Frobenius minimal-solution criterion**: for real sequences `p, q` in the
nonresonant Frobenius double-root regime with indicial roots satisfying `αm.re < αp.re`, `(p, q)`
admits a real minimal solution `ψ` yielding continued-fraction convergence whenever `ψ 0 ≠ 0`. -/
theorem case_5c_i_repaired_real {p q a b : ℕ → ℝ} {r : ℝ} {αm αp : ℂ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (p n : ℂ)) (fun k ↦ (a k : ℂ)))
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (q n : ℂ)) (fun k ↦ (b k : ℂ)))
    (hq_ne : ∀ n : ℕ, q n ≠ 0) (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2)) (hr : r ≠ 0)
    (hb1 : a 1 * r + b 1 = 0)
    (hαm : aimBAIndicial (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) (r : ℂ) αm = 0)
    (hαp : aimBAIndicial (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) (r : ℂ) αp = 0)
    (hne : αm ≠ αp) (hnonres₁ : ∀ m : ℕ, αm - αp ≠ ((m + 1 : ℕ) : ℂ))
    (hnonres₂ : ∀ m : ℕ, αp - αm ≠ ((m + 1 : ℕ) : ℂ)) (hre : αm.re < αp.re) :
    ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ ∧ (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimPartDen p q n ≠ 0) ∧
      Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  obtain ⟨_, xMinus, _, _, _, _, _, _, _, _, hdom⟩ :=
    case_5c_i_repaired_frob_nonres hp hq (fun n ↦ Complex.ofReal_ne_zero.mpr (hq_ne n))
      (by exact_mod_cast ha0) (by exact_mod_cast hb0) (Complex.ofReal_ne_zero.mpr hr)
      (by exact_mod_cast hb1) hαm hαp hne hnonres₁ hnonres₂
  obtain ⟨ψ, hψ⟩ := (exists_isMinimalSol_real_iff_complex p q).mpr ⟨xMinus, (hdom hre).2⟩
  exact ⟨ψ, hψ, fun hψ0 ↦ theorem_4_3_repaired_pincherle hψ hψ0⟩

/-- **Pointwise AIM ODE nonresonant Frobenius criterion**: on `ℐ ⊆ I` where smooth ODE
coefficients `lam₀, s₀` generate nonresonant Frobenius double-root coefficients with
`(αm x).re < (αp x).re`, each `x ∈ ℐ` admits a real minimal solution `ψ` with `ψ 0 ≠ 0` implying
`aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x → -(ψ 1 / ψ 0)`. -/
theorem case_5c_i_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) {a b : ℕ → ℝ → ℝ} {r : ℝ → ℝ} {αm αp : ℝ → ℂ}
    (hp : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimP lam₀ s₀ n x : ℂ)) (fun k ↦ (a k x : ℂ)))
    (hq : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimQ lam₀ s₀ n x : ℂ)) (fun k ↦ (b k x : ℂ)))
    (ha0 : ∀ x ∈ ℐ, a 0 x = 2 * r x) (hb0 : ∀ x ∈ ℐ, b 0 x = -(r x ^ 2))
    (hr : ∀ x ∈ ℐ, r x ≠ 0) (hb1 : ∀ x ∈ ℐ, a 1 x * r x + b 1 x = 0)
    (hαm : ∀ x ∈ ℐ,
      aimBAIndicial (fun k ↦ (a k x : ℂ)) (fun k ↦ (b k x : ℂ)) (r x : ℂ) (αm x) = 0)
    (hαp : ∀ x ∈ ℐ,
      aimBAIndicial (fun k ↦ (a k x : ℂ)) (fun k ↦ (b k x : ℂ)) (r x : ℂ) (αp x) = 0)
    (hne : ∀ x ∈ ℐ, αm x ≠ αp x) (hnonres₁ : ∀ x ∈ ℐ, ∀ m : ℕ, αm x - αp x ≠ ((m + 1 : ℕ) : ℂ))
    (hnonres₂ : ∀ x ∈ ℐ, ∀ m : ℕ, αp x - αm x ≠ ((m + 1 : ℕ) : ℂ))
    (hre : ∀ x ∈ ℐ, (αm x).re < (αp x).re) :
    ∀ x ∈ ℐ, ∃ ψ : ℕ → ℝ, IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ 1 / ψ 0)))) := fun x hx ↦ by
  obtain ⟨ψ, hmin, _⟩ := case_5c_i_repaired_real (hp x hx) (hq x hx)
    (fun n ↦ hq_ne n x (hℐ hx)) (ha0 x hx) (hb0 x hx) (hr x hx) (hb1 x hx)
    (hαm x hx) (hαp x hx) (hne x hx) (hnonres₁ x hx) (hnonres₂ x hx) (hre x hx)
  exact aim_ode_from_real_minimal hI (hℐ hx) hlam hs hq_ne hmin

/-- **Resonant integer-difference logarithmic Frobenius Birkhoff–Adams criterion**: when
`a 0 = 2 * r`, `b 0 = -(r ^ 2)` (`r ≠ 0`), `a 1 * r + b 1 = 0`, `∀ n, q n ≠ 0`, and the roots of
`aimBAIndicial a b r` satisfy `αp - αm = k` for an integer `1 ≤ k`, `(p, q)` admits a global
fundamental basis `(xMinus, xPlus)` where `xMinus / (r ^ n * n ^ αm)` and
`(xPlus - baFrobLogConst (-a) (-b) r αp αm k * xMinus * log n) / (r ^ n * n ^ αp)` expand to all
orders along `invNatScale`, and `xMinus` is unconditionally minimal. -/
theorem case_5c_ii_repaired_frob_log_res {p q a b : ℕ → ℂ} {r αp αm : ℂ} {k : ℕ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale p a)
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale q b) (hq_ne : ∀ n : ℕ, q n ≠ 0)
    (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2)) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hαp : aimBAIndicial a b r αp = 0) (hαm : aimBAIndicial a b r αm = 0)
    (hk : 1 ≤ k) (hdiff : αp - αm = (k : ℂ)) :
    ∃ (N : ℕ) (xMinus xPlus : ℕ → ℂ),
      IsOrderTwoSol p q xMinus ∧ IsOrderTwoSol p q xPlus ∧ casoratian xMinus xPlus 0 ≠ 0 ∧
      (∀ n ≥ N, xMinus n ≠ 0 ∧ xPlus n ≠ 0 ∧ casoratian xMinus xPlus n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ xMinus n / (r ^ n * (n : ℂ) ^ αm)) (baFrobCoeff (-a) (-b) r αm) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ (xPlus n -
            baFrobLogConst (-a) (-b) r αp αm k * xMinus n * Complex.log (n : ℂ)) /
          (r ^ n * (n : ℂ) ^ αp)) (baFrobLogShiftCoeff (-a) (-b) r αp αm k) ∧
      Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
          (xMinus (n + 1) * (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ αp))) atTop (𝓝 (r * (k : ℂ))) ∧
      Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) ∧ IsMinimalSol p q xMinus := by
  obtain ⟨ha0', hb0', hb1'⟩ := wong_li_frob_neg ha0 hb0 hb1
  obtain ⟨N, xMinus, xPlus, hxM, hxP, hW0, hnz, hexpM, hexpP, hW, hrat, hmin⟩ :=
    exists_birkhoff_adams_frob_log_res_global hp.neg hq.neg ha0' hb0' hr hb1'
      (aimBAIndicial_eq_baIndicial_neg a b r αp ▸ hαp)
      (aimBAIndicial_eq_baIndicial_neg a b r αm ▸ hαm) hk hdiff
      (fun n ↦ neg_ne_zero.mpr (hq_ne n))
  rw [neg_neg, neg_neg] at hxM hxP; simp only [Pi.neg_apply, neg_neg] at hmin
  exact ⟨N, xMinus, xPlus, hxM, hxP, hW0, hnz, hexpM, hexpP, hW, hrat, hmin⟩

/-- **Real resonant logarithmic Frobenius minimal-solution criterion**: for real sequences `p, q`
in the integer-difference Frobenius regime (`αp - αm = k ≥ 1`), `(p, q)` unconditionally admits a
real minimal solution `ψ` yielding continued-fraction convergence whenever `ψ 0 ≠ 0`. -/
theorem case_5c_ii_repaired_real {p q a b : ℕ → ℝ} {r : ℝ} {αp αm : ℂ} {k : ℕ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (p n : ℂ)) (fun k ↦ (a k : ℂ)))
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (q n : ℂ)) (fun k ↦ (b k : ℂ)))
    (hq_ne : ∀ n : ℕ, q n ≠ 0) (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2)) (hr : r ≠ 0)
    (hb1 : a 1 * r + b 1 = 0)
    (hαp : aimBAIndicial (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) (r : ℂ) αp = 0)
    (hαm : aimBAIndicial (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) (r : ℂ) αm = 0)
    (hk : 1 ≤ k) (hdiff : αp - αm = (k : ℂ)) :
    ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ ∧ (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimPartDen p q n ≠ 0) ∧
      Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  obtain ⟨_, xMinus, _, _, _, _, _, _, _, _, _, hmin⟩ :=
    case_5c_ii_repaired_frob_log_res hp hq (fun n ↦ Complex.ofReal_ne_zero.mpr (hq_ne n))
      (by exact_mod_cast ha0) (by exact_mod_cast hb0) (Complex.ofReal_ne_zero.mpr hr)
      (by exact_mod_cast hb1) hαp hαm hk hdiff
  obtain ⟨ψ, hψ⟩ := (exists_isMinimalSol_real_iff_complex p q).mpr ⟨xMinus, hmin⟩
  exact ⟨ψ, hψ, fun hψ0 ↦ theorem_4_3_repaired_pincherle hψ hψ0⟩

/-- **Pointwise AIM ODE resonant logarithmic Frobenius criterion**: on `ℐ ⊆ I` where smooth ODE
coefficients `lam₀, s₀` generate Frobenius double-root coefficients with indicial roots satisfying
`αp x - αm x = k x` (`1 ≤ k x`), each `x ∈ ℐ` unconditionally admits a real minimal solution `ψ`
with `ψ 0 ≠ 0` implying `aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x → -(ψ 1 / ψ 0)`. -/
theorem case_5c_ii_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ j : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ j t ≠ 0) {a b : ℕ → ℝ → ℝ} {r : ℝ → ℝ}
    {αp αm : ℝ → ℂ} {k : ℝ → ℕ}
    (hp : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimP lam₀ s₀ n x : ℂ)) (fun j ↦ (a j x : ℂ)))
    (hq : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimQ lam₀ s₀ n x : ℂ)) (fun j ↦ (b j x : ℂ)))
    (ha0 : ∀ x ∈ ℐ, a 0 x = 2 * r x) (hb0 : ∀ x ∈ ℐ, b 0 x = -(r x ^ 2))
    (hr : ∀ x ∈ ℐ, r x ≠ 0) (hb1 : ∀ x ∈ ℐ, a 1 x * r x + b 1 x = 0)
    (hαp : ∀ x ∈ ℐ,
      aimBAIndicial (fun j ↦ (a j x : ℂ)) (fun j ↦ (b j x : ℂ)) (r x : ℂ) (αp x) = 0)
    (hαm : ∀ x ∈ ℐ,
      aimBAIndicial (fun j ↦ (a j x : ℂ)) (fun j ↦ (b j x : ℂ)) (r x : ℂ) (αm x) = 0)
    (hk : ∀ x ∈ ℐ, 1 ≤ k x) (hdiff : ∀ x ∈ ℐ, αp x - αm x = (k x : ℂ)) :
    ∀ x ∈ ℐ, ∃ ψ : ℕ → ℝ, IsMinimalSol (fun j ↦ aimP lam₀ s₀ j x) (fun j ↦ aimQ lam₀ s₀ j x) ψ ∧
      (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ 1 / ψ 0)))) := fun x hx ↦ by
  obtain ⟨ψ, hmin, _⟩ := case_5c_ii_repaired_real (hp x hx) (hq x hx)
    (fun n ↦ hq_ne n x (hℐ hx)) (ha0 x hx) (hb0 x hx) (hr x hx) (hb1 x hx)
    (hαp x hx) (hαm x hx) (hk x hx) (hdiff x hx)
  exact aim_ode_from_real_minimal hI (hℐ hx) hlam hs hq_ne hmin

/-- **Equal-indicial-root logarithmic Frobenius Birkhoff–Adams criterion**: when `a 0 = 2 * r`,
`b 0 = -(r ^ 2)` (`r ≠ 0`), `a 1 * r + b 1 = 0`, `∀ n, q n ≠ 0`, and
`∀ β, aimBAIndicial a b r β = r ^ 2 * (β - α) ^ 2`, `(p, q)` admits a global fundamental basis
`(xMinus, xPlus)` such that `xMinus / (r ^ n * n ^ α)` expands as `baFrobCoeff (-a) (-b) r α`,
`(xPlus - xMinus * log n) / (r ^ n * n ^ α)` expands as `baFrobEqualCoeff (-a) (-b) r α`,
`xPlus n / (xMinus n * log n) → 1`, and `xMinus` is unconditionally minimal. -/
theorem case_5c_iii_repaired_frob_equal {p q a b : ℕ → ℂ} {r α : ℂ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale p a)
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale q b) (hq_ne : ∀ n : ℕ, q n ≠ 0)
    (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2)) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hfac : ∀ β : ℂ, aimBAIndicial a b r β = r ^ 2 * (β - α) ^ 2) :
    ∃ (N : ℕ) (xMinus xPlus : ℕ → ℂ),
      IsOrderTwoSol p q xMinus ∧ IsOrderTwoSol p q xPlus ∧ casoratian xMinus xPlus 0 ≠ 0 ∧
      (∀ n ≥ N, xMinus n ≠ 0 ∧ xPlus n ≠ 0 ∧ casoratian xMinus xPlus n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ xMinus n / (r ^ n * (n : ℂ) ^ α)) (baFrobCoeff (-a) (-b) r α) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ (xPlus n - xMinus n * Complex.log (n : ℂ)) / (r ^ n * (n : ℂ) ^ α))
        (baFrobEqualCoeff (-a) (-b) r α) ∧
      Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
          (xMinus (n + 1) * xMinus (n + 1))) atTop (𝓝 r) ∧
      Tendsto (fun n ↦ xPlus n / (xMinus n * Complex.log (n : ℂ))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) ∧ IsMinimalSol p q xMinus := by
  obtain ⟨ha0', hb0', hb1'⟩ := wong_li_frob_neg ha0 hb0 hb1
  obtain ⟨N, xMinus, xPlus, hxM, hxP, hW0, hnz, hexpM, hexpP, hW, hlog, hrat, hmin⟩ :=
    exists_birkhoff_adams_frob_equal_global hp.neg hq.neg ha0' hb0' hr hb1'
      (fun β ↦ aimBAIndicial_eq_baIndicial_neg a b r β ▸ hfac β)
      (fun n ↦ neg_ne_zero.mpr (hq_ne n))
  rw [neg_neg, neg_neg] at hxM hxP; simp only [Pi.neg_apply, neg_neg] at hmin
  exact ⟨N, xMinus, xPlus, hxM, hxP, hW0, hnz, hexpM, hexpP, hW, hlog, hrat, hmin⟩

/-- **Real equal-indicial-root logarithmic Frobenius minimal-solution criterion**: for real
sequences `p, q` with repeated indicial root `α` (`aimBAIndicial = r ^ 2 * (β - α) ^ 2`), `(p, q)`
unconditionally admits a real minimal solution `ψ` yielding continued-fraction convergence
whenever `ψ 0 ≠ 0`. -/
theorem case_5c_iii_repaired_real {p q a b : ℕ → ℝ} {r : ℝ} {α : ℂ}
    (hp : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (p n : ℂ)) (fun k ↦ (a k : ℂ)))
    (hq : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (q n : ℂ)) (fun k ↦ (b k : ℂ)))
    (hq_ne : ∀ n : ℕ, q n ≠ 0) (ha0 : a 0 = 2 * r) (hb0 : b 0 = -(r ^ 2)) (hr : r ≠ 0)
    (hb1 : a 1 * r + b 1 = 0)
    (hfac : ∀ β : ℂ, aimBAIndicial (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) (r : ℂ) β =
      (r : ℂ) ^ 2 * (β - α) ^ 2) :
    ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ ∧ (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimPartDen p q n ≠ 0) ∧
      Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  obtain ⟨_, xMinus, _, _, _, _, _, _, _, _, _, _, hmin⟩ :=
    case_5c_iii_repaired_frob_equal hp hq (fun n ↦ Complex.ofReal_ne_zero.mpr (hq_ne n))
      (by exact_mod_cast ha0) (by exact_mod_cast hb0) (Complex.ofReal_ne_zero.mpr hr)
      (by exact_mod_cast hb1) hfac
  obtain ⟨ψ, hψ⟩ := (exists_isMinimalSol_real_iff_complex p q).mpr ⟨xMinus, hmin⟩
  exact ⟨ψ, hψ, fun hψ0 ↦ theorem_4_3_repaired_pincherle hψ hψ0⟩

/-- **Pointwise AIM ODE equal-indicial-root logarithmic Frobenius criterion**: on `ℐ ⊆ I` where
smooth ODE coefficients `lam₀, s₀` generate Frobenius double-root coefficients with repeated
indicial root `α x`, each `x ∈ ℐ` unconditionally admits a real minimal solution `ψ` with
`ψ 0 ≠ 0` implying `aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x → -(ψ 1 / ψ 0)`. -/
theorem case_5c_iii_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ j : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ j t ≠ 0) {a b : ℕ → ℝ → ℝ} {r : ℝ → ℝ} {α : ℝ → ℂ}
    (hp : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimP lam₀ s₀ n x : ℂ)) (fun j ↦ (a j x : ℂ)))
    (hq : ∀ x ∈ ℐ, HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (aimQ lam₀ s₀ n x : ℂ)) (fun j ↦ (b j x : ℂ)))
    (ha0 : ∀ x ∈ ℐ, a 0 x = 2 * r x) (hb0 : ∀ x ∈ ℐ, b 0 x = -(r x ^ 2))
    (hr : ∀ x ∈ ℐ, r x ≠ 0) (hb1 : ∀ x ∈ ℐ, a 1 x * r x + b 1 x = 0)
    (hfac : ∀ x ∈ ℐ, ∀ β : ℂ, aimBAIndicial (fun j ↦ (a j x : ℂ)) (fun j ↦ (b j x : ℂ))
      (r x : ℂ) β = (r x : ℂ) ^ 2 * (β - α x) ^ 2) :
    ∀ x ∈ ℐ, ∃ ψ : ℕ → ℝ, IsMinimalSol (fun j ↦ aimP lam₀ s₀ j x) (fun j ↦ aimQ lam₀ s₀ j x) ψ ∧
      (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ 1 / ψ 0)))) := fun x hx ↦ by
  obtain ⟨ψ, hmin, _⟩ := case_5c_iii_repaired_real (hp x hx) (hq x hx)
    (fun n ↦ hq_ne n x (hℐ hx)) (ha0 x hx) (hb0 x hx) (hr x hx) (hb1 x hx) (hfac x hx)
  exact aim_ode_from_real_minimal hI (hℐ hx) hlam hs hq_ne hmin

/-! ### 5. Compiled Source Erratum Counterexamples -/

private lemma has_all_orders_const_real (c₀ : ℝ) :
    HasAllOrdersPoincareExpansion atTop (fun k (n : ℕ) ↦ ((n : ℝ)⁻¹) ^ k)
      (fun _ : ℕ ↦ c₀) (fun k : ℕ ↦ if k = 0 then c₀ else 0) :=
  hasAllOrdersPoincareExpansion_iff.mpr fun N ↦ hasPoincareExpansion_iff.mpr <| by
    rcases N with _ | m
    · exact isBigO_iff.mpr ⟨‖c₀‖, Eventually.of_forall fun _ ↦ by simp⟩
    · refine (isBigO_zero _ atTop).congr_left fun _ ↦ ?_
      rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]; simp

private lemma has_all_orders_inv_nat_add_real {d : ℝ} (hd : 0 < d) :
    HasAllOrdersPoincareExpansion atTop (fun k (n : ℕ) ↦ ((n : ℝ)⁻¹) ^ k)
      (fun n : ℕ ↦ 1 / ((n : ℝ) + d)) (fun k : ℕ ↦ if k = 0 then 0 else (-d) ^ (k - 1)) :=
  hasAllOrdersPoincareExpansion_iff.mpr fun N ↦ hasPoincareExpansion_iff.mpr <| by
    rcases N with _ | m
    · refine isBigO_iff.mpr ⟨d⁻¹, Eventually.of_forall fun n ↦ ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_div,
        Real.norm_eq_abs, abs_one, mul_one, abs_of_pos (by positivity : 0 < ((n : ℝ) + d)⁻¹)]
      exact inv_anti₀ hd (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · refine isBigO_iff.mpr ⟨d ^ m, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hnd : (0 : ℝ) < (n : ℝ) + d := by positivity
      let S : ℝ := ∑ j ∈ Finset.range m, (-d * (n : ℝ)⁻¹) ^ j
      let R : ℝ := ((-d) ^ m * ((n : ℝ) / ((n : ℝ) + d))) * ((n : ℝ)⁻¹) ^ (m + 1)
      have hsum : ∑ k ∈ Finset.range (m + 1),
          ((n : ℝ)⁻¹) ^ k • (if k = 0 then (0 : ℝ) else (-d) ^ (k - 1)) = (n : ℝ)⁻¹ * S := by
        rw [Finset.sum_range_succ', ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          smul_zero, add_zero, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, smul_eq_mul, pow_succ', mul_pow]; ring
      have hgeom : S * (1 + d * (n : ℝ)⁻¹) = 1 - (-d * (n : ℝ)⁻¹) ^ m := by
        simpa only [S, sub_neg_eq_add, neg_mul] using geom_sum_mul_neg (-d * (n : ℝ)⁻¹) m
      have h1d : (n : ℝ) + d = (n : ℝ) * (1 + d * (n : ℝ)⁻¹) := by field_simp [hn0.ne']
      have hinv : (n : ℝ)⁻¹ * ((n : ℝ) * (1 + d * (n : ℝ)⁻¹)) = 1 + d * (n : ℝ)⁻¹ := by
        rw [← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
      have hpow : (-d) ^ m * (n : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ m) =
          (-d) ^ m * ((n : ℝ)⁻¹) ^ m := by
        rw [mul_assoc ((-d) ^ m), ← mul_assoc (n : ℝ), mul_inv_cancel₀ hn0.ne', one_mul]
      have hcal : (1 / ((n : ℝ) + d) - (n : ℝ)⁻¹ * S - R) * ((n : ℝ) + d) = 0 := by
        have hstep : (1 / ((n : ℝ) + d) - (n : ℝ)⁻¹ * S - R) * ((n : ℝ) + d) =
            1 - (n : ℝ)⁻¹ * ((n : ℝ) + d) * S - (-d) ^ m * (n : ℝ) * ((n : ℝ)⁻¹) ^ (m + 1) := by
          dsimp only [R]; field_simp [hnd.ne']
        rw [hstep, h1d, pow_succ', hinv, hpow]
        linear_combination -hgeom + (show (-d) ^ m * ((n : ℝ)⁻¹) ^ m = (-d * (n : ℝ)⁻¹) ^ m by
          rw [mul_pow]).symm
      have hrem : 1 / ((n : ℝ) + d) - ∑ k ∈ Finset.range (m + 1),
          ((n : ℝ)⁻¹) ^ k • (if k = 0 then (0 : ℝ) else (-d) ^ (k - 1)) = R := by
        rw [hsum]; exact eq_of_sub_eq_zero ((mul_eq_zero.mp hcal).resolve_right hnd.ne')
      rw [hrem]; dsimp only [R]
      rw [norm_mul, norm_mul, Real.norm_eq_abs ((-d) ^ m), abs_pow, abs_neg,
        abs_of_pos hd, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) ((div_le_one hnd).mpr (by linarith)))
        (norm_nonneg _)

private lemma tendsto_harmonic_at_top :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) atTop atTop := by
  have h0 : ¬ Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹) := Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1] at h0
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ by positivity).mp fun hs ↦
    h0 (hs.congr fun k ↦ by push_cast; rw [one_div])

/-- **Counterexample refuting the un-negated characteristic polynomial
`r ^ 2 + a₀ * r + b₀ = 0`**: on the smooth golden-ratio AIM ODE `lam₀ ≡ 1, s₀ ≡ 1` (`aimP ≡ 1,
aimQ ≡ 1`, `a₀ = 1, b₀ = 1`), every complex root `z` of `z ^ 2 + 1 * z + 1 = 0` has unit modulus
`‖z‖ = 1` and fails to solve `x (n + 2) = x (n + 1) + x n`, whereas `aimBACharPoly 1 1` has
distinct real roots `(1 ± √5) / 2` and `((1 - √5) / 2) ^ n` is the minimal solution governing
`aimS / aimLambda`. -/
theorem case_5_erratum_char_poly_aim_counterexample :
    let lam₀ : ℝ → ℝ := fun _ ↦ 1; let s₀ : ℝ → ℝ := fun _ ↦ 1
    let r₁ : ℝ := (1 - Real.sqrt 5) / 2; let r₂ : ℝ := (1 + Real.sqrt 5) / 2
    ContDiffOn ℝ ∞ lam₀ Set.univ ∧ ContDiffOn ℝ ∞ s₀ Set.univ ∧
      (∀ n : ℕ, ∀ x : ℝ, aimP lam₀ s₀ n x = 1 ∧ aimQ lam₀ s₀ n x = 1) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale (fun _ : ℕ ↦ (1 : ℂ))
        (fun k : ℕ ↦ if k = 0 then 1 else 0) ∧
      (∀ z : ℂ, z ^ 2 + 1 * z + 1 = 0 →
        ‖z‖ = 1 ∧ ¬ IsOrderTwoSol (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) (fun n ↦ z ^ n)) ∧
      aimBACharPoly 1 1 (r₁ : ℂ) = 0 ∧ aimBACharPoly 1 1 (r₂ : ℂ) = 0 ∧ |r₁| < |r₂| ∧
      IsMinimalSol (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun n ↦ r₁ ^ n) ∧
      (∀ x : ℝ, Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
        atTop (𝓝 ((Real.sqrt 5 - 1) / 2))) := by
  intro lam₀ s₀ r₁ r₂
  obtain ⟨hlam, hs, hpq, hmin, _, _, _, hlim, _⟩ := theorem_4_3_erratum_sign_counterexample
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt1 : (1 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, hsqrt5_sq]
  have hr₁_root : aimBACharPoly 1 1 (r₁ : ℂ) = 0 := by
    rw [aimBACharPoly_apply]; exact_mod_cast (by dsimp only [r₁]; linarith [show
      ((1 - Real.sqrt 5) / 2) ^ 2 = (1 - 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring] :
      r₁ ^ 2 - 1 * r₁ - 1 = 0)
  have hr₂_root : aimBACharPoly 1 1 (r₂ : ℂ) = 0 := by
    rw [aimBACharPoly_apply]; exact_mod_cast (by dsimp only [r₂]; linarith [show
      ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring] :
      r₂ ^ 2 - 1 * r₂ - 1 = 0)
  have habs_lt : |r₁| < |r₂| := by
    rw [abs_of_neg (by dsimp only [r₁]; linarith), abs_of_pos (by dsimp only [r₂]; linarith)]
    dsimp only [r₁, r₂]; linarith
  have hexp1 : HasAllOrdersPoincareExpansion atTop invNatScale (fun _ : ℕ ↦ (1 : ℂ))
      (fun k : ℕ ↦ if k = 0 then 1 else 0) :=
    hasAllOrdersPoincareExpansion_iff.mpr fun N ↦ (hasAllOrdersPoincareExpansion_iff.mp
      ((hasAllOrdersPoincareExpansion_invNatScale_ofReal_iff (fun _ ↦ (1 : ℝ))
        (fun k ↦ if k = 0 then 1 else 0)).mpr (has_all_orders_const_real 1)) N
      ).congr_coeff fun k _ ↦ by split_ifs <;> simp
  refine ⟨hlam, hs, hpq, hexp1, fun z hz ↦ ?_, hr₁_root, hr₂_root, habs_lt, hmin, hlim⟩
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hfac : (‖z‖ - 1) * (‖z‖ ^ 2 + ‖z‖ + 1) = 0 := by
    linear_combination (by rw [← norm_pow, hz3, norm_one, sub_self] : ‖z‖ ^ 3 - 1 = 0)
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
    (by nlinarith [norm_nonneg z] : 0 < ‖z‖ ^ 2 + ‖z‖ + 1).ne'), fun hsol ↦ ?_⟩
  have hz_neg1 : z = -1 := by linear_combination (hz - hsol 0) / 2
  rw [hz_neg1] at hz; norm_num at hz

/-- **Counterexample refuting the double-root formula `r = -a₀ / 2` and radicand
`(a₀ a₁ - 2 b₁) / (2 b₀)`**: for `p n = 2 + 1 / (n + 1)` and `q n = -1` (`a₀ = 2, b₀ = -1,
a₁ = 1, b₁ = 0`), `-a₀ / 2 = -1` fails `aimBACharPoly 2 (-1) (-1) = 0` and gives negative
displayed radicand `(a₀ a₁ - 2 b₁) / (2 b₀) = -1 < 0`, whereas `r = a₀ / 2 = 1` satisfies
`(a₀ a₁ + 2 b₁) / b₀ = -2 < 0` (`γ = 2 > 0`) and `(p, q)` admits a real minimal solution. -/
theorem case_5b_erratum_double_root_counterexample :
    let p : ℕ → ℝ := fun n ↦ 2 + 1 / ((n : ℝ) + 1); let q : ℕ → ℝ := fun _ ↦ -1
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 2 else (-1 : ℝ) ^ (k - 1)
    let b : ℕ → ℝ := fun k ↦ if k = 0 then -1 else 0
    (∀ n : ℕ, q n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (p n : ℂ)) (fun k ↦ (a k : ℂ)) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (q n : ℂ)) (fun k ↦ (b k : ℂ)) ∧
      a 0 = 2 ∧ b 0 = -1 ∧ a 1 = 1 ∧ b 1 = 0 ∧
      aimBACharPoly (a 0 : ℂ) (b 0 : ℂ) ((-a 0 / 2 : ℝ) : ℂ) = 4 ∧
      aimBACharPoly (a 0 : ℂ) (b 0 : ℂ) ((-a 0 / 2 : ℝ) : ℂ) ≠ 0 ∧
      (a 0 * a 1 - 2 * b 1) / (2 * b 0) = -1 ∧ (a 0 * a 1 - 2 * b 1) / (2 * b 0) < 0 ∧
      (∀ z : ℂ, aimBACharPoly (a 0 : ℂ) (b 0 : ℂ) z = (z - 1) ^ 2) ∧
      (a 0 * a 1 + 2 * b 1) / b 0 = -2 ∧ (a 0 * a 1 + 2 * b 1) / b 0 < 0 ∧
      ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ := by
  intro p q a b
  have hp_real : HasAllOrdersPoincareExpansion atTop (fun k (n : ℕ) ↦ ((n : ℝ)⁻¹) ^ k) p a :=
    hasAllOrdersPoincareExpansion_iff.mpr fun N ↦ (hasAllOrdersPoincareExpansion_iff.mp
      ((has_all_orders_const_real 2).add (has_all_orders_inv_nat_add_real zero_lt_one)) N
      ).congr_coeff fun k _ ↦ by rcases k with _ | k <;> simp [a]
  have hp_exp := (hasAllOrdersPoincareExpansion_invNatScale_ofReal_iff p a).mpr hp_real
  have hq_exp := (hasAllOrdersPoincareExpansion_invNatScale_ofReal_iff q b).mpr
    (has_all_orders_const_real (-1))
  have hq_ne : ∀ n : ℕ, q n ≠ 0 := fun _ ↦ by norm_num [q]
  obtain ⟨ψ, hψ, _⟩ := case_5b_repaired_real (r := 1) hp_exp hq_exp hq_ne
    (by norm_num [a]) (by norm_num [b]) one_ne_zero (by norm_num [a, b])
  exact ⟨hq_ne, hp_exp, hq_exp, by simp [a], by simp [b], by simp [a], by simp [b],
    by norm_num [aimBACharPoly_apply, a, b], by norm_num [aimBACharPoly_apply, a, b],
    by norm_num [a, b], by norm_num [a, b], fun z ↦ by
      simp only [aimBACharPoly_apply, a, b, ↓reduceIte]; push_cast; ring,
    by norm_num [a, b], by norm_num [a, b], ψ, hψ⟩

/-- **Counterexample refuting the Frobenius threshold, indicial signs, additive `+` ansatz,
and log-free equal-indicial-root ansatz**:
(i) for `p n = (2 n + 3) / (n + 2)`, `q n = -(n + 1) / (n + 2)` (`a₀ = 2, b₀ = -1, a₁ = -1,
b₁ = 1, a₂ = 2, b₂ = -2`, double root `r = 1`), `x₁ ≡ 1` and the harmonic numbers
`x₂ n = ∑_{k=0}^{n-1} 1 / (k + 1)` form a global basis with `x₁` minimal;
(ii) `a₀ a₁ + 2 b₁ = 0` holds while `2 b₁ = a₀ a₁` fails, and `aimBAIndicial a b 1 β = β ^ 2` has
double root `α = 0` while the un-negated indicial polynomial equals `β (β - 2)`;
(iii) every global solution `u` not proportional to `x₁` is unbounded, refuting any bounded
log-free `n^{0 - k₀ + 2}` (`k₀ ≥ 3`) ansatz; and
(iv) on `p' ≡ 4, q' ≡ -4` (`r = 2, α_- = 0, α_+ = 1`), `2 ^ n * n` is a solution while no
`2 ^ n * n + δ n` with `δ n → d₀ ≠ 0` solves the recurrence, refuting the `+` for `*` typo. -/
theorem case_5c_erratum_equal_roots_harmonic_counterexample :
    let p : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 3) / ((n : ℝ) + 2)
    let q : ℕ → ℝ := fun n ↦ -(((n : ℝ) + 1) / ((n : ℝ) + 2))
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 2 else -((-2 : ℝ) ^ (k - 1))
    let b : ℕ → ℝ := fun k ↦ if k = 0 then -1 else (-2 : ℝ) ^ (k - 1)
    let x₁ : ℕ → ℝ := fun _ ↦ 1; let x₂ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)
    (∀ n : ℕ, q n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (p n : ℂ)) (fun k ↦ (a k : ℂ)) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ (q n : ℂ)) (fun k ↦ (b k : ℂ)) ∧
      a 0 = 2 ∧ b 0 = -1 ∧ a 1 = -1 ∧ b 1 = 1 ∧ a 2 = 2 ∧ b 2 = -2 ∧
      IsOrderTwoSol p q x₁ ∧ IsOrderTwoSol p q x₂ ∧ casoratian x₁ x₂ 0 ≠ 0 ∧ IsMinimalSol p q x₁ ∧
      a 0 * a 1 + 2 * b 1 = 0 ∧ 2 * b 1 ≠ a 0 * a 1 ∧
      (∀ β : ℂ, aimBAIndicial (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) 1 β = β ^ 2) ∧
      (∀ β : ℂ, β * (β - 1) * (1 : ℂ) ^ 2 + ((a 1 : ℂ) * β + (a 2 : ℂ)) * 1 + (b 2 : ℂ) =
        β * (β - 2)) ∧
      (∀ u : ℕ → ℝ, IsOrderTwoSol p q u → (∀ c : ℝ, ∃ n : ℕ, u n ≠ c * x₁ n) →
        ¬ BddAbove (Set.range fun n ↦ |u n|)) ∧
      IsOrderTwoSol (fun _ ↦ (4 : ℝ)) (fun _ ↦ (-4 : ℝ)) (fun n ↦ (2 : ℝ) ^ n * (n : ℝ)) ∧
      (∀ (δ : ℕ → ℝ) (d₀ : ℝ), d₀ ≠ 0 → Tendsto δ atTop (𝓝 d₀) →
        ¬ IsOrderTwoSol (fun _ ↦ (4 : ℝ)) (fun _ ↦ (-4 : ℝ))
          (fun n ↦ (2 : ℝ) ^ n * (n : ℝ) + δ n)) := by
  intro p q a b x₁ x₂
  have hn2R : ∀ n : ℕ, (n : ℝ) + 2 ≠ 0 := fun n ↦ by positivity
  have hq_ne : ∀ n : ℕ, q n ≠ 0 := fun n ↦ neg_ne_zero.mpr (div_ne_zero (by positivity) (hn2R n))
  have hp_real : HasAllOrdersPoincareExpansion atTop (fun k (n : ℕ) ↦ ((n : ℝ)⁻¹) ^ k) p a := by
    have hsub := ((has_all_orders_const_real 2).sub (has_all_orders_inv_nat_add_real two_pos)
      ).congr_left (f₂ := p) (Eventually.of_forall fun n ↦ by
        dsimp only [Pi.sub_apply, p]; field_simp [hn2R n]; ring)
    exact hasAllOrdersPoincareExpansion_iff.mpr fun N ↦ (hasAllOrdersPoincareExpansion_iff.mp
      hsub N).congr_coeff fun k _ ↦ by rcases k with _ | k <;> simp [a]
  have hq_real : HasAllOrdersPoincareExpansion atTop (fun k (n : ℕ) ↦ ((n : ℝ)⁻¹) ^ k) q b := by
    have hadd := ((has_all_orders_const_real (-1)).add (has_all_orders_inv_nat_add_real two_pos)
      ).congr_left (f₂ := q) (Eventually.of_forall fun n ↦ by
        dsimp only [Pi.add_apply, q]; field_simp [hn2R n]; ring)
    exact hasAllOrdersPoincareExpansion_iff.mpr fun N ↦ (hasAllOrdersPoincareExpansion_iff.mp
      hadd N).congr_coeff fun k _ ↦ by rcases k with _ | k <;> simp [b]
  have hp_exp := (hasAllOrdersPoincareExpansion_invNatScale_ofReal_iff p a).mpr hp_real
  have hq_exp := (hasAllOrdersPoincareExpansion_invNatScale_ofReal_iff q b).mpr hq_real
  have hx₁_sol : IsOrderTwoSol p q x₁ := fun n ↦ by dsimp [p, q, x₁]; field_simp [hn2R n]; ring
  have hx₂_sol : IsOrderTwoSol p q x₂ := fun n ↦ by
    have hn1R : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [x₂, p, q]
    rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast; field_simp [hn1R, hn2R n]; ring
  have hW0 : casoratian x₁ x₂ 0 ≠ 0 := by simp [casoratian_apply, x₁, x₂]
  have hx₂_pos : ∀ n : ℕ, 1 ≤ n → 0 < x₂ n := by
    rintro (_ | m) hn
    · omega
    · dsimp only [x₂]; rw [Finset.sum_range_succ]
      linarith [Finset.sum_nonneg (s := Finset.range m) fun k _ ↦
        (by positivity : 0 ≤ 1 / ((k : ℝ) + 1)), (by positivity : 0 < 1 / ((m : ℝ) + 1))]
  have hdiv_zero : Tendsto (fun n ↦ x₁ n / x₂ n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_harmonic_at_top).congr fun n ↦ by simp [x₁, x₂, one_div]
  have hx₁_min : IsMinimalSol p q x₁ := isMinimalSol_of_tendsto_div_zero hx₁_sol hx₂_sol
    ⟨0, one_ne_zero⟩ ((eventually_ge_atTop 1).mono fun n hn ↦ (hx₂_pos n hn).ne') hdiv_zero
  have hunbdd : ∀ u : ℕ → ℝ, IsOrderTwoSol p q u → (∀ c : ℝ, ∃ n : ℕ, u n ≠ c * x₁ n) →
      ¬ BddAbove (Set.range fun n ↦ |u n|) := by
    intro u hu hnp ⟨M, hM⟩
    obtain ⟨c₁, c₂, hcomb⟩ := exists_linear_comb_of_casoratian_zero_ne_zero hx₁_sol hx₂_sol hW0 hu
    have hc₂ : c₂ ≠ 0 := fun hc0 ↦ (hnp c₁).elim fun n hn ↦
      hn (by simpa only [hc0, zero_mul, add_zero] using congrFun hcomb n)
    have hgrow : Tendsto (fun n : ℕ ↦ |c₂| * x₂ n - |c₁|) atTop atTop :=
      (tendsto_harmonic_at_top.const_mul_atTop (abs_pos.mpr hc₂)).atTop_add tendsto_const_nhds
    obtain ⟨n, hn⟩ := (hgrow.eventually_gt_atTop M).exists
    have hleM : |u n| ≤ M := hM ⟨n, rfl⟩
    have hx2nn : 0 ≤ x₂ n := Finset.sum_nonneg fun k _ ↦ by positivity
    have h1 := abs_add_le (u n) (-c₁)
    have heq : u n + -c₁ = c₂ * x₂ n := by
      have hun := congrFun hcomb n; dsimp only [x₁] at hun; linarith
    rw [heq, abs_mul, abs_of_nonneg hx2nn, abs_neg] at h1; linarith
  have hsol4 : IsOrderTwoSol (fun _ ↦ (4 : ℝ)) (fun _ ↦ (-4 : ℝ))
      (fun n ↦ (2 : ℝ) ^ n * (n : ℝ)) := fun n ↦ by push_cast; rw [pow_add, pow_succ]; ring
  have hno_add : ∀ (δ : ℕ → ℝ) (d₀ : ℝ), d₀ ≠ 0 → Tendsto δ atTop (𝓝 d₀) →
      ¬ IsOrderTwoSol (fun _ ↦ (4 : ℝ)) (fun _ ↦ (-4 : ℝ))
        (fun n ↦ (2 : ℝ) ^ n * (n : ℝ) + δ n) := by
    intro δ d₀ hd₀ hδ hsol
    have hδ_rec : ∀ n : ℕ, δ (n + 2) = 4 * δ (n + 1) - 4 * δ n := fun n ↦ by
      have h1 := hsol n; have h2 := hsol4 n; dsimp only at h1 h2; linarith
    have hlhs : Tendsto (fun n : ℕ ↦ δ (n + 2)) atTop (𝓝 d₀) := hδ.comp (tendsto_add_atTop_nat 2)
    have hrhs : Tendsto (fun n : ℕ ↦ 4 * δ (n + 1) - 4 * δ n) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_def] using
        ((hδ.comp (tendsto_add_atTop_nat 1)).const_mul 4).sub (hδ.const_mul 4)
    exact hd₀ (tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hδ_rec n).symm))
  exact ⟨hq_ne, hp_exp, hq_exp, by simp [a], by simp [b], by simp [a], by simp [b],
    by norm_num [a], by norm_num [b], hx₁_sol, hx₂_sol, hW0, hx₁_min, by norm_num [a, b],
    by norm_num [a, b], fun β ↦ by simp only [aimBAIndicial_def, a, b]; norm_num; ring,
    fun β ↦ by simp only [a, b]; norm_num; ring, hunbdd, hsol4, hno_add⟩

end Papers.arxiv_2303_03262
