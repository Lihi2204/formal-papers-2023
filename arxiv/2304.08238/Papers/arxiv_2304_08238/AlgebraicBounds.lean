module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie He, Youde Wang, Guodong Wei, "Gradient
   estimate for solutions of the equation $\Delta_p v + a v^q = 0$ on a complete Riemannian
   manifold", arXiv:2304.08238, https://arxiv.org/abs/2304.08238, DOI:
   https://doi.org/10.1007/s00209-024-03446-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Algebraic Parameter Regimes and Bochner Quadratic Bounds

Algebraic foundation (under standard Lean axioms) for gradient estimates and Liouville theorems on
the quasilinear elliptic equation `Δ_p v + a v^q = 0` on an `n`-dimensional Riemannian manifold
(`n ≥ 2`, `p > 1`).

This module isolates:
1. Parameter admissibility regimes (`Cond1`, `Cond2`, `AdmissibleParams`, `CorollaryParams`) and
   the equivalence between nonzero admissible parameters and the sign-split corollary regime;
2. Explicit `(n, p, q)`-only constants (`bochnerC1`, `betaParam`, `cond2Gap`, `alpha0Case2`,
   `heAlpha0`, `heBeta`) independent of the coupling coefficient `a`;
3. Pointwise quadratic completion-of-squares bounds governing both regimes of the linearized
   `p`-Laplace Bochner inequality and their unified `(n, p, q)`-parameterized form;
4. Exponent comparison inequalities contrasting `(n + 3) / (n - 1) * (p - 1)` with the Euclidean
   Serrin-Zou threshold `n * p / (n - p) - 1` and the semilinear `p = 2` exponent.

## Main declarations

* `Papers.arxiv_2304_08238.Cond1`, `Papers.arxiv_2304_08238.Cond2`,
  `Papers.arxiv_2304_08238.AdmissibleParams`, `Papers.arxiv_2304_08238.CorollaryParams`:
  parameter conditions and combined admissibility predicates.
* `Papers.arxiv_2304_08238.corollaryParams_iff_admissibleParams_and_ne_zero`: equivalence between
  `CorollaryParams n a p q` and `AdmissibleParams n a p q ∧ a ≠ 0` for `2 ≤ n` and `1 < p`.
* `Papers.arxiv_2304_08238.bochnerC1`, `Papers.arxiv_2304_08238.betaParam`,
  `Papers.arxiv_2304_08238.cond2Gap`, `Papers.arxiv_2304_08238.alpha0Case2`,
  `Papers.arxiv_2304_08238.heAlpha0`, `Papers.arxiv_2304_08238.heBeta`: explicit
  `(n, p, q)`-only constants and unified Bochner parameters.
* `Papers.arxiv_2304_08238.cond2_iff_cond2Gap_pos`: equivalence between `Cond2 n p q` and
  `0 < cond2Gap n p q` for `2 ≤ n` and `1 < p`.
* `Papers.arxiv_2304_08238.cond2Gap_div_two_le_betaParam_of_cond2`,
  `Papers.arxiv_2304_08238.betaParam_pos_of_cond2`, `Papers.arxiv_2304_08238.heBeta_pos`: strict
  positivity and explicit lower bounds for `betaParam` and `heBeta`.
* `Papers.arxiv_2304_08238.bochner_algebraic_case1`,
  `Papers.arxiv_2304_08238.bochner_algebraic_case2`,
  `Papers.arxiv_2304_08238.bochner_algebraic_unified`: quadratic lower bounds for the Bochner
  reaction-hessian form in each regime and in unified `(heAlpha0, heBeta)` form.
* `Papers.arxiv_2304_08238.remark1_2_serrin_zou_gap`,
  `Papers.arxiv_2304_08238.remark1_3_wang_wei_improvement`: strict exponent comparison
  inequalities for `2 ≤ n`.

## Source correspondence

* `main.tex` (`arXiv:2304.08238v5`), Section 1, lines 215–288:
  Theorem 1.1, Eq. (1.4) (`Cond1`), Eq. (1.5) (`Cond2`), `AdmissibleParams`; Corollary 1.2 and
  lines 1065–1075 (`CorollaryParams`, `corollaryParams_iff_admissibleParams_and_ne_zero`); Remark 1
  items (2)–(3) on lines 263–275 (`remark1_2_serrin_zou_gap`, `remark1_3_wang_wei_improvement`).
* `main.tex` (`arXiv:2304.08238v5`), Section 3.1, lines 458–715:
  Lemma 3.1, `a_1` (`bochnerC1`), Eq. (3.9) (`bochner_algebraic_case1`, `bochner_algebraic_case2`),
  Eq. (3.11) on line 641 whose `α → ∞` limit is `cond2Gap` (`betaParam`, `cond2Gap`, `alpha0Case2`,
  `cond2_iff_cond2Gap_pos`, `betaParam_pos_of_cond2`), and Eq. (3.15) on lines 693–715 (`heAlpha0`,
  `heBeta`, `heBeta_pos`, `bochner_algebraic_unified`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_08238

private lemma sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) - 1 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

/-! ### Parameter conditions and regime equivalences -/

/-- First parameter condition `0 ≤ a * ((n + 1) / (n - 1) - q / (p - 1))`, under which the
reaction-trace cross term in the linearized `p`-Laplace Bochner formula is nonnegative. -/
def Cond1 (n : ℕ) (a p q : ℝ) : Prop :=
  0 ≤ a * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1))

theorem cond1_def (n : ℕ) (a p q : ℝ) :
    Cond1 n a p q = (0 ≤ a * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1))) := rfl

@[grind =]
theorem cond1_iff {n : ℕ} {a p q : ℝ} :
    Cond1 n a p q ↔ 0 ≤ a * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) := Iff.rfl

/-- When `a = 0`, `Cond1` holds unconditionally for all dimensions and exponents. -/
@[simp]
theorem cond1_zero_a (n : ℕ) (p q : ℝ) : Cond1 n 0 p q := by rw [cond1_iff, zero_mul]

/-- Second parameter condition `p - 1 < q < (n + 3) / (n - 1) * (p - 1)`, independent of `a`. -/
def Cond2 (n : ℕ) (p q : ℝ) : Prop :=
  p - 1 < q ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1)

theorem cond2_def (n : ℕ) (p q : ℝ) :
    Cond2 n p q = (p - 1 < q ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1)) := rfl

@[grind =]
theorem cond2_iff {n : ℕ} {p q : ℝ} :
    Cond2 n p q ↔ p - 1 < q ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) := Iff.rfl

/-- Combined parameter admissibility condition `Cond1 n a p q ∨ Cond2 n p q`. -/
def AdmissibleParams (n : ℕ) (a p q : ℝ) : Prop := Cond1 n a p q ∨ Cond2 n p q

theorem admissibleParams_def (n : ℕ) (a p q : ℝ) :
    AdmissibleParams n a p q = (Cond1 n a p q ∨ Cond2 n p q) := rfl

@[grind =]
theorem admissibleParams_iff {n : ℕ} {a p q : ℝ} :
    AdmissibleParams n a p q ↔ Cond1 n a p q ∨ Cond2 n p q := Iff.rfl

/-- Pure `p`-harmonic parameters (`a = 0`) are admissible for every dimension and exponents. -/
@[simp]
theorem admissibleParams_zero_a (n : ℕ) (p q : ℝ) : AdmissibleParams n 0 p q :=
  Or.inl (cond1_zero_a n p q)

/-- Sign-split parameter regime `(0 < a ∧ q < (n + 3) / (n - 1) * (p - 1)) ∨ (a < 0 ∧ p - 1 < q)`
characterizing admissible parameters with `a ≠ 0`. -/
def CorollaryParams (n : ℕ) (a p q : ℝ) : Prop :=
  (0 < a ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1)) ∨ (a < 0 ∧ p - 1 < q)

theorem corollaryParams_def (n : ℕ) (a p q : ℝ) :
    CorollaryParams n a p q =
      ((0 < a ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1)) ∨ (a < 0 ∧ p - 1 < q)) := rfl

@[grind =]
theorem corollaryParams_iff {n : ℕ} {a p q : ℝ} :
    CorollaryParams n a p q ↔
      (0 < a ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1)) ∨ (a < 0 ∧ p - 1 < q) := Iff.rfl

/-- Any parameter tuple satisfying `CorollaryParams` has a nonzero coupling constant `a`. -/
theorem ne_zero_of_corollaryParams {n : ℕ} {a p q : ℝ} (h : CorollaryParams n a p q) : a ≠ 0 := by
  cases h with
  | inl hpos => exact ne_of_gt hpos.1
  | inr hneg => exact ne_of_lt hneg.1

/-- For `2 ≤ n` and `1 < p`, `CorollaryParams n a p q` is equivalent to
`AdmissibleParams n a p q ∧ a ≠ 0`, since `(n + 1) / (n - 1) * (p - 1)` lies strictly inside
`(p - 1, (n + 3) / (n - 1) * (p - 1))`. -/
theorem corollaryParams_iff_admissibleParams_and_ne_zero {n : ℕ} (hn : 2 ≤ n) {a p q : ℝ}
    (hp : 1 < p) :
    CorollaryParams n a p q ↔ AdmissibleParams n a p q ∧ a ≠ 0 := by
  have hn1 : 0 < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmid_lo : p - 1 < ((n : ℝ) + 1) / ((n : ℝ) - 1) * (p - 1) := by
    have hgt : 1 < ((n : ℝ) + 1) / ((n : ℝ) - 1) := by rw [one_lt_div hn1]; linarith
    nlinarith
  have hmid_hi :
      ((n : ℝ) + 1) / ((n : ℝ) - 1) * (p - 1) < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hn1) hp1
  constructor
  · intro hcor
    rcases corollaryParams_iff.mp hcor with ⟨ha, hq⟩ | ⟨ha, hq⟩
    · refine ⟨?_, ne_of_gt ha⟩
      rw [admissibleParams_iff]
      by_cases hqm : q ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) * (p - 1)
      · exact Or.inl (cond1_iff.mpr
          (mul_nonneg ha.le (sub_nonneg.mpr ((div_le_iff₀ hp1).mpr hqm))))
      · exact Or.inr (cond2_iff.mpr ⟨by linarith [not_le.mp hqm], hq⟩)
    · refine ⟨?_, ne_of_lt ha⟩
      rw [admissibleParams_iff]
      by_cases hqm : ((n : ℝ) + 1) / ((n : ℝ) - 1) * (p - 1) ≤ q
      · exact Or.inl (cond1_iff.mpr
          (mul_nonneg_of_nonpos_of_nonpos ha.le (sub_nonpos.mpr ((le_div_iff₀ hp1).mpr hqm))))
      · exact Or.inr (cond2_iff.mpr ⟨hq, by linarith [not_le.mp hqm]⟩)
  · rintro ⟨hadm, ha0⟩
    rw [corollaryParams_iff]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · right; refine ⟨ha, ?_⟩
      rcases admissibleParams_iff.mp hadm with h1 | h2
      · have hX : ((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1) ≤ 0 := by
          nlinarith [cond1_iff.mp h1]
        linarith [(le_div_iff₀ hp1).mp (sub_nonpos.mp hX)]
      · exact (cond2_iff.mp h2).1
    · exact (ha0 rfl).elim
    · left; refine ⟨ha, ?_⟩
      rcases admissibleParams_iff.mp hadm with h1 | h2
      · have hX : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1) := by
          nlinarith [cond1_iff.mp h1]
        linarith [(div_le_iff₀ hp1).mp (sub_nonneg.mp hX)]
      · exact (cond2_iff.mp h2).2

/-- Concrete non-vacuity and non-triviality witnesses at `(n, p) = (3, 2)` showing that the
parameter predicates are both satisfiable and refutable. -/
theorem exists_and_exists_not_admissible_and_corollaryParams :
    (∃ q : ℝ, Cond2 3 2 q) ∧ (∃ q : ℝ, ¬ Cond2 3 2 q) ∧
      (∃ a q : ℝ, CorollaryParams 3 a 2 q) ∧ (∃ a q : ℝ, ¬ AdmissibleParams 3 a 2 q) := by
  refine ⟨⟨2, ?_⟩, ⟨0, ?_⟩, ⟨1, 2, ?_⟩, ⟨1, 4, ?_⟩⟩
  · rw [cond2_iff]; norm_num
  · rw [cond2_iff]; norm_num
  · rw [corollaryParams_iff]; norm_num
  · rw [admissibleParams_iff, cond1_iff, cond2_iff]; norm_num

/-! ### Explicit `(n, p, q)`-only constants and unified Bochner parameters -/

/-- Coefficient `|p - 2 * (p - 1) / (n - 1)|` bounding the first-order gradient-of-norm term in the
pointwise `p`-Laplace Bochner estimate. -/
def bochnerC1 (n : ℕ) (p : ℝ) : ℝ := |p - 2 * (p - 1) / ((n : ℝ) - 1)|

theorem bochnerC1_def (n : ℕ) (p : ℝ) :
    bochnerC1 n p = |p - 2 * (p - 1) / ((n : ℝ) - 1)| := rfl

/-- `bochnerC1 n p` is nonnegative for all `n` and `p`. -/
theorem bochnerC1_nonneg (n : ℕ) (p : ℝ) : 0 ≤ bochnerC1 n p := abs_nonneg _

/-- Quadratic leading coefficient `β_{n,p,q,α}` obtained after completing the square in the
reaction and Hessian-trace terms at exponent `α`. -/
def betaParam (n : ℕ) (p q α : ℝ) : ℝ :=
  1 / ((n : ℝ) - 1) -
    (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 *
      (((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) / (4 * (2 * α - 1)))

theorem betaParam_def (n : ℕ) (p q α : ℝ) :
    betaParam n p q α =
      1 / ((n : ℝ) - 1) -
        (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 *
          (((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) / (4 * (2 * α - 1))) := rfl

/-- For `1 < p`, `betaParam n p q α` is monotone nondecreasing in `α` on `[1, ∞)`. -/
theorem betaParam_mono {n : ℕ} {p q α₁ α₂ : ℝ} (hp : 1 < p) (hα₁ : 1 ≤ α₁) (hα : α₁ ≤ α₂) :
    betaParam n p q α₁ ≤ betaParam n p q α₂ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw1 : 0 < 2 * α₁ - 1 := by linarith
  have hw2 : 0 < 2 * α₂ - 1 := by linarith
  have hα12 : 0 ≤ α₂ - α₁ := sub_nonneg.mpr hα
  have hdiff :
      betaParam n p q α₂ - betaParam n p q α₁ =
        (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 *
          (2 * (p - 1) * (α₂ - α₁) / (4 * (2 * α₁ - 1) * (2 * α₂ - 1))) := by
    rw [betaParam_def, betaParam_def]; field_simp; ring
  have hnonneg :
      0 ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 *
        (2 * (p - 1) * (α₂ - α₁) / (4 * (2 * α₁ - 1) * (2 * α₂ - 1))) := by positivity
  linarith

/-- For `2 ≤ n`, `1 < p`, and `1 ≤ α`, `betaParam n p q α` does not exceed `1 / (n - 1)`. -/
theorem betaParam_le_inv_sub_one {n : ℕ} (hn : 2 ≤ n) {p q α : ℝ} (hp : 1 < p) (hα : 1 ≤ α) :
    betaParam n p q α ≤ 1 / ((n : ℝ) - 1) := by
  have hn1 : 0 < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw : 0 < 2 * α - 1 := by linarith
  rw [betaParam_def]
  have hsub :
      0 ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 *
        (((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) / (4 * (2 * α - 1))) := by positivity
  linarith

/-- Away from `q = (n + 1) / (n - 1) * (p - 1)`, `betaParam n p q α` is strictly smaller than
`1 / (n - 1)` for `2 ≤ n`, `1 < p`, and `1 ≤ α`. -/
theorem betaParam_lt_inv_sub_one {n : ℕ} (hn : 2 ≤ n) {p q α : ℝ} (hp : 1 < p) (hα : 1 ≤ α)
    (hq : q ≠ ((n : ℝ) + 1) / ((n : ℝ) - 1) * (p - 1)) :
    betaParam n p q α < 1 / ((n : ℝ) - 1) := by
  have hn1 : 0 < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw : 0 < 2 * α - 1 := by linarith
  have hXne : ((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1) ≠ 0 := fun hzero =>
    hq ((div_eq_iff hp1.ne').mp (sub_eq_zero.mp hzero).symm)
  rw [betaParam_def]
  have hsq : 0 < (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 := sq_pos_of_ne_zero hXne
  have hpos :
      0 < (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 *
        (((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) / (4 * (2 * α - 1))) := by positivity
  linarith

/-- Asymptotic limit `lim_{α → ∞} betaParam n p q α`, equal to
`1 / (n - 1) - (n - 1) / 4 * ((n + 1) / (n - 1) - q / (p - 1)) ^ 2`. -/
def cond2Gap (n : ℕ) (p q : ℝ) : ℝ :=
  1 / ((n : ℝ) - 1) - ((n : ℝ) - 1) / 4 * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2

theorem cond2Gap_def (n : ℕ) (p q : ℝ) :
    cond2Gap n p q =
      1 / ((n : ℝ) - 1) -
        ((n : ℝ) - 1) / 4 * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 := rfl

/-- For `2 ≤ n` and `1 < p`, `Cond2 n p q` holds iff `0 < cond2Gap n p q`. -/
theorem cond2_iff_cond2Gap_pos {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) :
    Cond2 n p q ↔ 0 < cond2Gap n p q := by
  have hn1 : 0 < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hfac :
      cond2Gap n p q =
        ((n : ℝ) - 1) / (4 * (p - 1) ^ 2) *
          ((q - (p - 1)) * (((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) - q)) := by
    rw [cond2Gap_def]; field_simp; ring
  have hcoef : 0 < ((n : ℝ) - 1) / (4 * (p - 1) ^ 2) := by positivity
  rw [cond2_iff, hfac]
  constructor
  · rintro ⟨hq1, hq2⟩
    have h1 : 0 < q - (p - 1) := sub_pos.mpr hq1
    have h2 : 0 < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) - q := sub_pos.mpr hq2
    positivity
  · intro hpos
    have hprod : 0 < (q - (p - 1)) * (((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) - q) :=
      pos_of_mul_pos_right hpos hcoef.le
    have hsum : 0 < (q - (p - 1)) + (((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) - q) := by
      have hsum_eq :
          (q - (p - 1)) + (((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) - q) =
            4 * (p - 1) / ((n : ℝ) - 1) := by field_simp; ring
      rw [hsum_eq]; positivity
    constructor <;> nlinarith

/-- Explicit threshold exponent `α_0(n, p, q) ≥ 2` in the second parameter regime, chosen so that
`betaParam n p q α ≥ cond2Gap n p q / 2 > 0` for all `α ≥ alpha0Case2 n p q`. -/
def alpha0Case2 (n : ℕ) (p q : ℝ) : ℝ :=
  max 2 (1 + (p - 1) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 / (4 * cond2Gap n p q))

theorem alpha0Case2_def (n : ℕ) (p q : ℝ) :
    alpha0Case2 n p q =
      max 2
        (1 + (p - 1) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 / (4 * cond2Gap n p q)) :=
  rfl

/-- `alpha0Case2 n p q` is always at least `2`. -/
theorem two_le_alpha0Case2 (n : ℕ) (p q : ℝ) : 2 ≤ alpha0Case2 n p q := le_max_left _ _

/-- `alpha0Case2 n p q` is always at least `3 / 2`. -/
theorem three_halves_le_alpha0Case2 (n : ℕ) (p q : ℝ) : (3 : ℝ) / 2 ≤ alpha0Case2 n p q := by
  linarith [two_le_alpha0Case2 n p q]

/-- `alpha0Case2 n p q` is always at least `1`. -/
theorem one_le_alpha0Case2 (n : ℕ) (p q : ℝ) : 1 ≤ alpha0Case2 n p q := by
  linarith [two_le_alpha0Case2 n p q]

/-- Under `Cond2 n p q`, any `α ≥ alpha0Case2 n p q` satisfies
`cond2Gap n p q / 2 ≤ betaParam n p q α`. -/
theorem cond2Gap_div_two_le_betaParam_of_cond2 {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p)
    (hq : Cond2 n p q) {α : ℝ} (hα : alpha0Case2 n p q ≤ α) :
    cond2Gap n p q / 2 ≤ betaParam n p q α := by
  have hgap : 0 < cond2Gap n p q := (cond2_iff_cond2Gap_pos hn hp).mp hq
  have hα2 : 2 ≤ α := (two_le_alpha0Case2 n p q).trans hα
  have hw : 0 < 2 * α - 1 := by linarith
  have hfrac :
      ((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) / (4 * (2 * α - 1)) =
        ((n : ℝ) - 1) / 4 + (p - 1) / (4 * (2 * α - 1)) := by field_simp
  have hsplit :
      betaParam n p q α =
        cond2Gap n p q -
          (p - 1) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 / (4 * (2 * α - 1)) := by
    rw [betaParam_def, cond2Gap_def, hfrac]; ring
  have hbound :
      1 + (p - 1) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 / (4 * cond2Gap n p q) ≤
        α := (le_max_right _ _).trans hα
  have h4g : 0 < 4 * cond2Gap n p q := by positivity
  have hmul :
      (p - 1) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 ≤
        2 * cond2Gap n p q * (2 * α - 1) := by
    have hdiv :
        (p - 1) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 / (4 * cond2Gap n p q) ≤
          α - 1 := by linarith
    linarith [(div_le_iff₀ h4g).mp hdiv]
  have h4w : 0 < 4 * (2 * α - 1) := by positivity
  have hrem :
      (p - 1) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) ^ 2 / (4 * (2 * α - 1)) ≤
        cond2Gap n p q / 2 := by rw [div_le_iff₀ h4w]; linarith
  linarith [hsplit, hrem]

/-- Under `Cond2 n p q`, `betaParam n p q α` is positive for all `α ≥ alpha0Case2 n p q`. -/
theorem betaParam_pos_of_cond2 {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) (hq : Cond2 n p q)
    {α : ℝ} (hα : alpha0Case2 n p q ≤ α) :
    0 < betaParam n p q α := by
  linarith [(cond2_iff_cond2Gap_pos hn hp).mp hq,
    cond2Gap_div_two_le_betaParam_of_cond2 hn hp hq hα]

/-- Unified `(n, p, q)`-only power `α_0(n, p, q)`, equal to `alpha0Case2 n p q` when `Cond2 n p q`
holds and `2` otherwise, independent of `a`. -/
def heAlpha0 (n : ℕ) (p q : ℝ) : ℝ :=
  if p - 1 < q ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) then alpha0Case2 n p q else 2

/-- Unified `(n, p, q)`-only leading coefficient `β_{n,p,q}`, equal to
`betaParam n p q (alpha0Case2 n p q)` when `Cond2 n p q` holds and `1 / (n - 1)` otherwise,
independent of `a`. -/
def heBeta (n : ℕ) (p q : ℝ) : ℝ :=
  if p - 1 < q ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) then
    betaParam n p q (alpha0Case2 n p q)
  else
    1 / ((n : ℝ) - 1)

theorem heAlpha0_def (n : ℕ) (p q : ℝ) :
    heAlpha0 n p q =
      if p - 1 < q ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) then
        alpha0Case2 n p q
      else
        2 := rfl

theorem heBeta_def (n : ℕ) (p q : ℝ) :
    heBeta n p q =
      if p - 1 < q ∧ q < ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) then
        betaParam n p q (alpha0Case2 n p q)
      else
        1 / ((n : ℝ) - 1) := rfl

/-- Evaluation of `heAlpha0` when `Cond2 n p q` holds. -/
theorem heAlpha0_of_cond2 {n : ℕ} {p q : ℝ} (hq : Cond2 n p q) :
    heAlpha0 n p q = alpha0Case2 n p q := by
  rw [heAlpha0_def]; split_ifs with h
  · rfl
  · exact (h (cond2_iff.mp hq)).elim

/-- Evaluation of `heAlpha0` when `Cond2 n p q` fails. -/
theorem heAlpha0_of_not_cond2 {n : ℕ} {p q : ℝ} (hq : ¬ Cond2 n p q) : heAlpha0 n p q = 2 := by
  rw [heAlpha0_def]; split_ifs with h
  · exact (hq (cond2_iff.mpr h)).elim
  · rfl

/-- Evaluation of `heBeta` when `Cond2 n p q` holds. -/
theorem heBeta_of_cond2 {n : ℕ} {p q : ℝ} (hq : Cond2 n p q) :
    heBeta n p q = betaParam n p q (alpha0Case2 n p q) := by
  rw [heBeta_def]; split_ifs with h
  · rfl
  · exact (h (cond2_iff.mp hq)).elim

/-- Evaluation of `heBeta` when `Cond2 n p q` fails. -/
theorem heBeta_of_not_cond2 {n : ℕ} {p q : ℝ} (hq : ¬ Cond2 n p q) :
    heBeta n p q = 1 / ((n : ℝ) - 1) := by
  rw [heBeta_def]; split_ifs with h
  · exact (hq (cond2_iff.mpr h)).elim
  · rfl

/-- `heAlpha0 n p q` is unconditionally at least `2`. -/
theorem two_le_heAlpha0 (n : ℕ) (p q : ℝ) : 2 ≤ heAlpha0 n p q := by
  rw [heAlpha0_def]; split_ifs
  · exact two_le_alpha0Case2 n p q
  · exact le_rfl

/-- `heAlpha0 n p q` is unconditionally at least `3 / 2`. -/
theorem three_halves_le_heAlpha0 (n : ℕ) (p q : ℝ) : (3 : ℝ) / 2 ≤ heAlpha0 n p q := by
  linarith [two_le_heAlpha0 n p q]

/-- `heAlpha0 n p q` is unconditionally at least `1`. -/
theorem one_le_heAlpha0 (n : ℕ) (p q : ℝ) : 1 ≤ heAlpha0 n p q := by
  linarith [two_le_heAlpha0 n p q]

/-- `heBeta n p q` is strictly positive for all `2 ≤ n`, `1 < p`, and arbitrary `q : ℝ`. -/
theorem heBeta_pos {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) : 0 < heBeta n p q := by
  rw [heBeta_def]; split_ifs with hq
  · exact betaParam_pos_of_cond2 hn hp (cond2_iff.mpr hq) le_rfl
  · have hn1 : 0 < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
    positivity

/-- `heBeta n p q` never exceeds `1 / (n - 1)` for `2 ≤ n` and `1 < p`. -/
theorem heBeta_le_inv_sub_one {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) :
    heBeta n p q ≤ 1 / ((n : ℝ) - 1) := by
  rw [heBeta_def]; split_ifs
  · exact betaParam_le_inv_sub_one hn hp (one_le_alpha0Case2 n p q)
  · exact le_rfl

/-! ### Algebraic core of the linearized Bochner estimate -/

/-- First-regime algebraic Bochner bound: under `Cond1 n a p q`, `0 ≤ f`, `0 ≤ S`, `2 ≤ n`, `1 < p`,
and `1 ≤ α`, all reaction and Hessian-square terms are nonnegative, yielding leading term
`1 / (n - 1) * f ^ 2`. -/
theorem bochner_algebraic_case1 {n : ℕ} {a p q α f S : ℝ} (hn : 2 ≤ n) (hp : 1 < p)
    (hα : 1 ≤ α) (hf : 0 ≤ f) (hS : 0 ≤ S) (hcond : Cond1 n a p q) (A : ℝ) :
    1 / ((n : ℝ) - 1) * f ^ 2 ≤
      (p - 1) * (2 * α - 1) * A ^ 2 + 1 / ((n : ℝ) - 1) * f ^ 2 +
        (a * S) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f +
        1 / ((n : ℝ) - 1) * (a * S - (p - 1) * A) ^ 2 := by
  have hn1 : 0 < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw : 0 < 2 * α - 1 := by linarith
  have ht1 : 0 ≤ (p - 1) * (2 * α - 1) * A ^ 2 := by positivity
  have ht2 : 0 ≤ (a * S) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f := by
    have hrew :
        (a * S) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f =
          S * f * (a * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1))) := by ring
    rw [hrew]; exact mul_nonneg (mul_nonneg hS hf) (cond1_iff.mp hcond)
  have ht3 : 0 ≤ 1 / ((n : ℝ) - 1) * (a * S - (p - 1) * A) ^ 2 := by positivity
  linarith

/-- Second-regime algebraic Bochner bound: for `2 ≤ n`, `1 < p`, `1 ≤ α`, and arbitrary `B, A, f`,
completing the square in `A` and `B` bounds the quadratic form below by `betaParam n p q α * f ^ 2`.
-/
theorem bochner_algebraic_case2 {n : ℕ} {p q α : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hα : 1 ≤ α)
    (B A f : ℝ) :
    betaParam n p q α * f ^ 2 ≤
      (p - 1) * (2 * α - 1) * A ^ 2 + 1 / ((n : ℝ) - 1) * f ^ 2 +
        B * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f +
        1 / ((n : ℝ) - 1) * (B - (p - 1) * A) ^ 2 := by
  have hn1 : 0 < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw : 0 < 2 * α - 1 := by linarith
  have hD : 0 < (2 * α - 1) * ((n : ℝ) - 1) + (p - 1) := by positivity
  have hsos :
      (p - 1) * (2 * α - 1) * A ^ 2 + 1 / ((n : ℝ) - 1) * f ^ 2 +
          B * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f +
          1 / ((n : ℝ) - 1) * (B - (p - 1) * A) ^ 2 -
        betaParam n p q α * f ^ 2 =
        (p - 1) * ((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) / ((n : ℝ) - 1) *
            (A - B / ((2 * α - 1) * ((n : ℝ) - 1) + (p - 1))) ^ 2 +
          (2 * α - 1) / ((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) *
            (B + ((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) / (2 * (2 * α - 1)) *
              (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f) ^ 2 := by
    rw [betaParam_def]; field_simp; ring
  have hnonneg :
      0 ≤ (p - 1) * ((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) / ((n : ℝ) - 1) *
            (A - B / ((2 * α - 1) * ((n : ℝ) - 1) + (p - 1))) ^ 2 +
          (2 * α - 1) / ((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) *
            (B + ((2 * α - 1) * ((n : ℝ) - 1) + (p - 1)) / (2 * (2 * α - 1)) *
              (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f) ^ 2 := by positivity
  linarith

/-- Unified algebraic Bochner bound: under `AdmissibleParams n a p q`, `2 ≤ n`, `1 < p`, `0 ≤ f`,
and `0 ≤ S`, evaluating at `heAlpha0 n p q` yields the positive `(n, p, q)`-only leading coefficient
`heBeta n p q`. -/
theorem bochner_algebraic_unified {n : ℕ} {a p q f S : ℝ} (hn : 2 ≤ n) (hp : 1 < p)
    (hf : 0 ≤ f) (hS : 0 ≤ S) (hadm : AdmissibleParams n a p q) (A : ℝ) :
    heBeta n p q * f ^ 2 ≤
      (p - 1) * (2 * heAlpha0 n p q - 1) * A ^ 2 + 1 / ((n : ℝ) - 1) * f ^ 2 +
        (a * S) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f +
        1 / ((n : ℝ) - 1) * (a * S - (p - 1) * A) ^ 2 := by
  by_cases h2 : Cond2 n p q
  · rw [heAlpha0_of_cond2 h2, heBeta_of_cond2 h2]
    exact bochner_algebraic_case2 hn hp (one_le_alpha0Case2 n p q) (a * S) A f
  · rw [heAlpha0_of_not_cond2 h2, heBeta_of_not_cond2 h2]
    have h1 : Cond1 n a p q := (admissibleParams_iff.mp hadm).resolve_right h2
    exact bochner_algebraic_case1 hn hp (by norm_num) hf hS h1 A

/-! ### Exponent comparison inequalities -/

/-- For `2 ≤ n` and `1 < p < n`, the gradient-estimate upper exponent `(n + 3) / (n - 1) * (p - 1)`
lies strictly below the Euclidean critical Sobolev-Serrin-Zou exponent `n * p / (n - p) - 1`. -/
theorem remark1_2_serrin_zou_gap {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 < p) (hpn : p < n) :
    ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) < (n : ℝ) * p / ((n : ℝ) - p) - 1 := by
  have hn1 : 0 < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hp_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hdiff :
      ((n : ℝ) * p / ((n : ℝ) - p) - 1) - ((n : ℝ) + 3) / ((n : ℝ) - 1) * (p - 1) =
        (((n : ℝ) - 1) * (p - 2) ^ 2 + 4 * (p - 1) ^ 2) / (((n : ℝ) - 1) * ((n : ℝ) - p)) := by
    field_simp; ring
  have hpos :
      0 < (((n : ℝ) - 1) * (p - 2) ^ 2 + 4 * (p - 1) ^ 2) / (((n : ℝ) - 1) * ((n : ℝ) - p)) := by
    positivity
  linarith

/-- For `2 ≤ n`, the semilinear exponent `(n + 1) / (n - 1) + 2 / √(n * (n - 1))` is strictly
smaller than `(n + 3) / (n - 1)`. -/
theorem remark1_3_wang_wei_improvement {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 1) / ((n : ℝ) - 1) + 2 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) <
      ((n : ℝ) + 3) / ((n : ℝ) - 1) := by
  have hn1 : 0 < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hsq_lt : ((n : ℝ) - 1) ^ 2 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hsqrt_lt : (n : ℝ) - 1 < Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) :=
    calc
      (n : ℝ) - 1 = Real.sqrt (((n : ℝ) - 1) ^ 2) := (Real.sqrt_sq hn1.le).symm
      _ < Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hdiv_lt : 2 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) < 2 / ((n : ℝ) - 1) :=
    div_lt_div_of_pos_left (by norm_num) hn1 hsqrt_lt
  have hsub : ((n : ℝ) + 3) / ((n : ℝ) - 1) - ((n : ℝ) + 1) / ((n : ℝ) - 1) =
      2 / ((n : ℝ) - 1) := by ring
  linarith

end Papers.arxiv_2304_08238
