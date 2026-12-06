module

/- Source paper attribution (adapted work):
Authors/Creators: S. R. Mane.
Title: Convexity and monotonicity of the probability mass function of the Poisson distribution of
order k.
Source: arXiv:2310.05671 (staged preprint dated 2023-10-09), https://arxiv.org/abs/2310.05671.
Copyright: Copyright © 2023 S. R. Mane (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original author is implied. -/

public import PaperLib.Probability.Distributions.PoissonOrder.Combinatorics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_05671.Defs

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Second-Block Monotonicity, Concavity, and Critical Thresholds for Order-$k$ Poisson PMFs

Formalizes the first part of Section 4 of S. R. Mane's preprint *Convexity and monotonicity of the
probability mass function of the Poisson distribution of order $k$*
(`CC23_8.tex`, arXiv:2310.05671, dated 2023-10-09), covering
inductive tail extension from a $(k+1)$-block, second-block formulas and backward differences
$\Delta_1, \Delta_2$ with leading Taylor terms, small-rate decrease and concavity, strict positivity
of `poissonOrderDecSup k` for $k \ge 2$, unconditional first-pair decrease for $h_k(k; r) \le 2$,
the normalized adjacent root $\lambda_{k+1,k+2}$ with upper bounds, and concrete evaluations at
$k = 2$, $k = 3$, and $k = 10$.

## Main declarations

- `Papers.arxiv_2310_05671.poissonOrderScaledPMF_succ_lt_of_strictAnti`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_succ_lt_of_strictAnti`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_strictAnti_Ici_of_Icc`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_strictAnti_Ici_of_Icc`.
- `Papers.arxiv_2310_05671.poissonOrderScaledPMF_secondBlock_eq`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_one_secondBlock`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_two_secondBlock`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_one_secondBlock_expansion`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_two_secondBlock_expansion`.
- `Papers.arxiv_2310_05671.poissonOrderScaledPMF_succ_lt_of_le_two`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_succ_lt_of_le_levelTwoRoot`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_succ_lt_of_le_levelOneRoot`,
  `Papers.arxiv_2310_05671.exists_pos_strictAntiOn_Icc_two_mul`,
  `Papers.arxiv_2310_05671.exists_pos_strictAntiOn_secondBlock`,
  `Papers.arxiv_2310_05671.exists_pos_concave_secondBlock`,
  `Papers.arxiv_2310_05671.poissonOrderDecSup_pos`.
- `Papers.arxiv_2310_05671.poissonOrderAdjPoly`, `Papers.arxiv_2310_05671.poissonOrderAdjPoly_def`,
  `Papers.arxiv_2310_05671.eval_poissonOrderAdjPoly_zero`,
  `Papers.arxiv_2310_05671.strictMonoOn_eval_poissonOrderAdjPoly`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_add_two_sub_add_one`,
  `Papers.arxiv_2310_05671.existsUnique_poissonOrderAdjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_pos`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_eq`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_unique`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_adjPoly_eq_zero`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_add_two_lt_add_one_iff`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_lt_five_div_two_mul`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_two_lt_thirteen_tenths`.
- `Papers.arxiv_2310_05671.poissonOrderAdjRoot_two_eq`,
  `Papers.arxiv_2310_05671.poissonOrderLevelTwoRoot_two_lt_adjRoot_two`,
  `Papers.arxiv_2310_05671.two_lt_poissonOrderScaledPMF_two_two_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_three_lt_two_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_three_cubic`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_three_bounds`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_three_eq_cardano`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_three_three_lt_two_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_three_four_lt_three_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_ten_one_fifth_strictAntiOn`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_two_ten_one_fifth_neg`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_two_ten_three_tenths_neg`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_ten_three_tenths_local_peak`.

## Source correspondence

- `CC23_8.tex` (arXiv:2310.05671, dated 2023-10-09):
  - Proposition 4.1 (`CC23_8.tex:564-569`):
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_succ_lt_of_strictAnti`
    through `Papers.arxiv_2310_05671.poissonOrderPMF_strictAnti_Ici_of_Icc`.
  - Line 211 and lines 577–582, 717, 736:
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_succ_lt_of_le_two`,
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_succ_lt_of_le_levelTwoRoot`,
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_succ_lt_of_le_levelOneRoot`,
    `Papers.arxiv_2310_05671.poissonOrderDecSup_pos`.
  - Eq. (4.5) (`CC23_8.tex:656-711`):
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_secondBlock_eq` through
    `Papers.arxiv_2310_05671.exists_pos_concave_secondBlock`.
  - Definition 4.2 (`CC23_8.tex:721-724`): `Papers.arxiv_2310_05671.poissonOrderAdjPoly` through
    `Papers.arxiv_2310_05671.poissonOrderAdjRoot_two_lt_thirteen_tenths`.
  - Lines 631–640 and 738–756:
    `Papers.arxiv_2310_05671.poissonOrderAdjRoot_two_eq` through
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_ten_three_tenths_local_peak`.

## Formalization Notes

- In `CC23_8.tex` (arXiv:2310.05671, dated 2023-10-09):
  - Line 686 prints `\lambda^4 / 4!` in the intermediate line of $p_n - p_{n-1}$ before line 688
    correctly gives `(3k + 4 - 2n) \lambda^3 / 3!`.
  - Line 740 prints `\frac{1}{6}\lambda^3 + \frac{1}{2}\lambda^2 - \lambda = 0` (`p_3 - p_2 = 0`)
    when describing `\lambda_{3,4}` for $k = 2$, whereas `p_4 - p_3 = 0` is
    `\frac{1}{24}\lambda^4 + \frac{1}{3}\lambda^3 - \frac{1}{2}\lambda^2 = 0`; the reported root
    `2(\sqrt{7} - 2)` is the exact positive root of `p_4 - p_3 = 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Nat NNReal

namespace Papers.arxiv_2310_05671

/-! ### Private helpers -/

private lemma poissonOrderPMF_strictAntiOn_iff {k : ℕ} {r : ℝ≥0} {s : Set ℕ} :
    StrictAntiOn (poissonOrderPMF k r) s ↔
      StrictAntiOn (poissonOrderScaledPMF k (r : ℝ)) s := by
  simp_rw [StrictAntiOn, poissonOrderPMF_eq_exp_neg_mul_scaledPMF]
  exact ⟨fun h x hx y hy hxy ↦ (mul_lt_mul_iff_right₀ (Real.exp_pos _)).mp (h hx hy hxy),
    fun h x hx y hy hxy ↦ (mul_lt_mul_iff_right₀ (Real.exp_pos _)).mpr (h hx hy hxy)⟩

private lemma strictAntiOn_Icc_of_succ_lt {f : ℕ → ℝ} {a b : ℕ}
    (hstep : ∀ n : ℕ, a ≤ n → n < b → f (n + 1) < f n) :
    StrictAntiOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  induction y, hxy using Nat.le_induction with
  | base => exact hstep x hx.1 hy.2
  | succ m hm ih =>
    exact (hstep m (hx.1.trans (Nat.le_of_lt hm)) hy.2).trans
      (ih ⟨hx.1.trans (Nat.le_of_lt hm), Nat.le_of_lt hy.2⟩)

private lemma strictAntiOn_Ici_of_succ_lt {f : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ n : ℕ, k ≤ n → f (n + 1) < f n) :
    StrictAntiOn f (Set.Ici k) := by
  intro x hx y _ hxy
  induction y, hxy using Nat.le_induction with
  | base => exact hstep x hx
  | succ m hm ih =>
    exact (hstep m (hx.trans (Nat.le_of_lt hm))).trans (ih (hx.trans (Nat.le_of_lt hm)))

private lemma sum_Icc_choose_sub_succ_div {c s : ℕ} (hs : 1 ≤ s) (r : ℝ) :
    (∑ j ∈ Finset.Icc c (c + s), (s.choose (j - c) : ℝ) * r ^ j / (j ! : ℝ)) -
      (∑ j ∈ Finset.Icc c (c + s - 1), ((s - 1).choose (j - c) : ℝ) * r ^ j / (j ! : ℝ)) =
      ∑ j ∈ Finset.Icc (c + 1) (c + s),
        ((s - 1).choose (j - (c + 1)) : ℝ) * r ^ j / (j ! : ℝ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  let f : ℕ → ℝ := fun j ↦ r ^ j / (j ! : ℝ)
  have hrew : ∀ (g : ℕ → ℝ) (S : Finset ℕ),
      ∑ j ∈ S, g j * r ^ j / (j ! : ℝ) = ∑ j ∈ S, g j * f j :=
    fun g S ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring
  rw [hrew _ _, hrew _ _, hrew _ _]
  have h1 : ∑ j ∈ Finset.Icc c (c + (t + 1)), ((t + 1).choose (j - c) : ℝ) * f j =
      f c + (∑ j ∈ Finset.Ico (c + 1) (c + t + 1), ((t + 1).choose (j - c) : ℝ) * f j) +
        f (c + t + 1) := by
    rw [show Finset.Icc c (c + (t + 1)) = Finset.Ico c (c + t + 1 + 1) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : c < c + t + 1 + 1),
      Finset.sum_Ico_succ_top (by omega : c + 1 ≤ c + t + 1)]
    simp [add_assoc]
  have h2 : ∑ j ∈ Finset.Icc c (c + t), (t.choose (j - c) : ℝ) * f j =
      f c + ∑ j ∈ Finset.Ico (c + 1) (c + t + 1), (t.choose (j - c) : ℝ) * f j := by
    rw [show Finset.Icc c (c + t) = Finset.Ico c (c + t + 1) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : c < c + t + 1)]
    simp
  have h3 : ∑ j ∈ Finset.Icc (c + 1) (c + (t + 1)), (t.choose (j - (c + 1)) : ℝ) * f j =
      (∑ j ∈ Finset.Ico (c + 1) (c + t + 1), (t.choose (j - (c + 1)) : ℝ) * f j) +
        f (c + t + 1) := by
    rw [show Finset.Icc (c + 1) (c + (t + 1)) = Finset.Ico (c + 1) (c + t + 1 + 1) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_succ_top (by omega : c + 1 ≤ c + t + 1)]
    simp [show c + t + 1 - (c + 1) = t by omega]
  have hmid :
      (∑ j ∈ Finset.Ico (c + 1) (c + t + 1), ((t + 1).choose (j - c) : ℝ) * f j) -
          (∑ j ∈ Finset.Ico (c + 1) (c + t + 1), (t.choose (j - c) : ℝ) * f j) =
        ∑ j ∈ Finset.Ico (c + 1) (c + t + 1), (t.choose (j - (c + 1)) : ℝ) * f j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : c + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [show j - c = (j - (c + 1)) + 1 by omega, Nat.choose_succ_succ]
    push_cast; ring
  rw [Nat.add_sub_cancel, show c + (t + 1) - 1 = c + t by omega, h1, h2, h3]
  linarith

private lemma sum_Icc_choose_split_two {a b : ℕ} (hab : a ≤ b) (r : ℝ) :
    ∑ j ∈ Finset.Icc a b, ((b - a).choose (j - a) : ℝ) * r ^ j / (j ! : ℝ) =
      r ^ a / (a ! : ℝ) + ((b : ℝ) - (a : ℝ)) * r ^ (a + 1) / ((a + 1)! : ℝ) +
        r ^ (a + 2) * ∑ j ∈ Finset.Icc (a + 2) b,
          ((b - a).choose (j - a) : ℝ) * r ^ (j - (a + 2)) / (j ! : ℝ) := by
  rw [show Finset.Icc a b = Finset.Ico a (b + 1) from rfl,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : a < b + 1)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
  by_cases h1 : a + 1 ≤ b
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a + 1 < b + 1), Nat.add_sub_cancel_left,
      Nat.choose_one_right]
    have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) :=
      by exact_mod_cast (by omega : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ))
    have hrem :
        ∑ j ∈ Finset.Ico (a + 2) (b + 1), ((b - a).choose (j - a) : ℝ) * r ^ j / (j ! : ℝ) =
          r ^ (a + 2) * ∑ j ∈ Finset.Icc (a + 2) b,
            ((b - a).choose (j - a) : ℝ) * r ^ (j - (a + 2)) / (j ! : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : a + 2 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [show r ^ j = r ^ (a + 2) * r ^ (j - (a + 2)) by
        rw [← pow_add, show a + 2 + (j - (a + 2)) = j by omega]]
      ring
    rw [hcast, hrem]; ring
  · have hba : b = a := by omega
    rw [hba, show Finset.Ico (a + 1) (a + 1) = ∅ from by
        ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega,
      show Finset.Icc (a + 2) a = ∅ from by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega,
      Finset.sum_empty, Finset.sum_empty]
    ring

private lemma sum_Icc_choose_div_factorial_le_two_pow {a b s k : ℕ} (hab : a ≤ b) (has : a ≤ s)
    (hbk : b - a ≤ 2 * k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ j ∈ Finset.Icc s b, ((b - a).choose (j - a) : ℝ) * r ^ (j - s) / (j ! : ℝ) ≤
      (2 : ℝ) ^ (2 * k) := by
  have hle1 : ∑ j ∈ Finset.Icc s b, ((b - a).choose (j - a) : ℝ) * r ^ (j - s) / (j ! : ℝ) ≤
      ∑ j ∈ Finset.Icc s b, ((b - a).choose (j - a) : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpow : r ^ (j - s) ≤ 1 := pow_le_one₀ hr0 hr1
    have hfac : (1 : ℝ) ≤ (j ! : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j)
    have hc : 0 ≤ ((b - a).choose (j - a) : ℝ) := Nat.cast_nonneg _
    exact (div_le_self (mul_nonneg hc (pow_nonneg hr0 _)) hfac).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hc)
  have hle2 : ∑ j ∈ Finset.Icc s b, ((b - a).choose (j - a) : ℝ) ≤
      ∑ j ∈ Finset.Icc a b, ((b - a).choose (j - a) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨has.trans (Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2⟩) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hshift : ∑ j ∈ Finset.Icc a b, ((b - a).choose (j - a) : ℝ) = (2 : ℝ) ^ (b - a) := by
    rw [show ∑ j ∈ Finset.Icc a b, ((b - a).choose (j - a) : ℝ) =
        ∑ i ∈ Finset.range (b - a + 1), ((b - a).choose i : ℝ) from
      Finset.sum_bij (fun j _ ↦ j - a)
        (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_Icc.mp hj; omega))
        (fun x hx y hy hxy ↦ by
          have hx' := Finset.mem_Icc.mp hx; have hy' := Finset.mem_Icc.mp hy; omega)
        (fun i hi ↦ ⟨a + i, Finset.mem_Icc.mpr ⟨by omega, by
          have hi' := Finset.mem_range.mp hi; omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)]
    exact_mod_cast Nat.sum_range_choose (b - a)
  exact hle1.trans (hle2.trans (hshift.le.trans (pow_le_pow_right₀ (by norm_num) hbk)))

private lemma neg_of_lead_neg_add_taylor {c B r lin rem1 rem2 : ℝ} (hc : 0 < c)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hrB : r * B < c / 2)
    (hsum : lin + rem1 ≤ B) (hrem1 : 0 ≤ rem1) (hrem2 : 0 ≤ rem2) :
    -c + r * lin + r ^ 2 * (rem1 - rem2) < 0 := by
  have hrr : r ^ 2 ≤ r := by nlinarith
  have h1 : r ^ 2 * (rem1 - rem2) ≤ r ^ 2 * rem1 :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
  have h2 : r ^ 2 * rem1 ≤ r * rem1 := mul_le_mul_of_nonneg_right hrr hrem1
  have h3 : r * lin + r * rem1 ≤ r * B := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hsum hr0
  linarith

/-! ### Inductive block extension (`n ≥ 2k`) -/

/-- If `poissonOrderScaledPMF k r` decreases strictly on `[n - k, n]` with `2 ≤ k`,
`2 * k ≤ n`, and `0 < r`, then `h_k(n + 1; r) - h_k(n; r) < 0`. -/
theorem poissonOrderScaledPMF_succ_lt_of_strictAnti {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {r : ℝ} (hr : 0 < r)
    (hdec : StrictAntiOn (poissonOrderScaledPMF k r) (Set.Icc (n - k) n)) :
    poissonOrderScaledPMF k r (n + 1) - poissonOrderScaledPMF k r n < 0 := by
  set h := poissonOrderScaledPMF k r
  have hrec1 := mul_poissonOrderScaledPMF_succ k r n
  have hrec0 := mul_poissonOrderScaledPMF_succ k r (n - 1)
  rw [show n - 1 + 1 = n by omega, min_eq_left (by omega : k ≤ n)] at hrec0
  rw [min_eq_left (by omega : k ≤ n + 1)] at hrec1
  have hsplit1 : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * h (n + 1 - j) =
      ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) * h (n - i) :=
    Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega)
      (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by
        have hi' := Finset.mem_range.mp hi; omega⟩, by omega⟩)
      (fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp hj
        rw [show j - 1 + 1 = j by omega, show n + 1 - j = n - (j - 1) by omega])
  have hsplit0 : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * h (n - j) =
      ∑ i ∈ Finset.range k, (i : ℝ) * h (n - i) + (k : ℝ) * h (n - k) := by
    have hIcc : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * h (n - j) =
        ∑ i ∈ Finset.range (k + 1), (i : ℝ) * h (n - i) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k), Nat.cast_zero,
        zero_mul, zero_add]; rfl
    rw [hIcc, Finset.sum_range_succ]
  have hdiff : ((n + 1 : ℕ) : ℝ) * h (n + 1) - (n : ℝ) * h n =
      r * ∑ j ∈ Finset.range k, (h (n - j) - h (n - k)) := by
    rw [hrec1, hrec0, ← mul_sub, hsplit1, hsplit0, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    congr 1
    have hsub : ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) * h (n - i) -
          ∑ i ∈ Finset.range k, (i : ℝ) * h (n - i) = ∑ i ∈ Finset.range k, h (n - i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    linarith
  have hsum_neg : ∑ j ∈ Finset.range k, (h (n - j) - h (n - k)) < 0 :=
    Finset.sum_lt_sum (fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      exact sub_nonpos.mpr (hdec ⟨le_rfl, by omega⟩ ⟨by omega, Nat.sub_le n j⟩ (by omega)).le)
      ⟨0, Finset.mem_range.mpr (by omega), by
        simpa only [Nat.sub_zero] using
          sub_neg.mpr (hdec ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega))⟩
      |>.trans_eq (by simp)
  have hdiff_neg : ((n + 1 : ℕ) : ℝ) * h (n + 1) - (n : ℝ) * h n < 0 :=
    hdiff ▸ mul_neg_of_pos_of_neg hr hsum_neg
  have hp_pos : 0 < h n := poissonOrderScaledPMF_pos (by omega) hr n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 1) * (h (n + 1) - h n) < 0 := by push_cast at hdiff_neg; linarith
  exact neg_of_mul_neg_right hmul hn_pos.le

/-- Unscaled PMF version of the inductive block-extension step: if `poissonOrderPMF k r`
decreases strictly on `[n - k, n]` with `2 ≤ k`, `2 * k ≤ n`, and `0 < r`, then
`f_k(n + 1; r) - f_k(n; r) < 0`. -/
theorem poissonOrderPMF_succ_lt_of_strictAnti {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {r : ℝ≥0} (hr : 0 < r)
    (hdec : StrictAntiOn (poissonOrderPMF k r) (Set.Icc (n - k) n)) :
    poissonOrderPMF k r (n + 1) - poissonOrderPMF k r n < 0 := by
  have hscaled := poissonOrderScaledPMF_succ_lt_of_strictAnti hk hn (NNReal.coe_pos.mpr hr)
    (poissonOrderPMF_strictAntiOn_iff.mp hdec)
  rw [poissonOrderPMF_eq_exp_neg_mul_scaledPMF, poissonOrderPMF_eq_exp_neg_mul_scaledPMF,
    ← mul_sub]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hscaled

/-- Inductive tail extension for the scaled PMF: if `poissonOrderScaledPMF k r` is strictly
decreasing on `[k, 2 * k]` with `2 ≤ k` and `0 < r`, then it is strictly decreasing on
`[k, ∞)`. -/
theorem poissonOrderScaledPMF_strictAnti_Ici_of_Icc {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    (hdec : StrictAntiOn (poissonOrderScaledPMF k r) (Set.Icc k (2 * k))) :
    StrictAntiOn (poissonOrderScaledPMF k r) (Set.Ici k) := by
  have hstep : ∀ n : ℕ, k ≤ n →
      poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n := by
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hlt : n < 2 * k
      · exact hdec ⟨hn, by omega⟩ ⟨by omega, by omega⟩ (Nat.lt_succ_self n)
      · have hsub : StrictAntiOn (poissonOrderScaledPMF k r) (Set.Icc (n - k) n) :=
          strictAntiOn_Icc_of_succ_lt fun m _ hm2 ↦ ih m hm2 (by omega)
        exact sub_neg.mp (poissonOrderScaledPMF_succ_lt_of_strictAnti hk (by omega) hr hsub)
  exact strictAntiOn_Ici_of_succ_lt hstep

/-- Inductive tail extension for `poissonOrderPMF`: if `poissonOrderPMF k r` is strictly
decreasing on `[k, 2 * k]` with `2 ≤ k` and `0 < r`, then it is strictly decreasing on
`[k, ∞)`. -/
theorem poissonOrderPMF_strictAnti_Ici_of_Icc {k : ℕ} (hk : 2 ≤ k) {r : ℝ≥0} (hr : 0 < r)
    (hdec : StrictAntiOn (poissonOrderPMF k r) (Set.Icc k (2 * k))) :
    StrictAntiOn (poissonOrderPMF k r) (Set.Ici k) :=
  poissonOrderPMF_strictAntiOn_iff.mpr
    (poissonOrderScaledPMF_strictAnti_Ici_of_Icc hk (NNReal.coe_pos.mpr hr)
      (poissonOrderPMF_strictAntiOn_iff.mp hdec))

/-! ### Second-block exact and finite-difference formulas -/

/-- Exact Kostadinova–Minkova expansion of `poissonOrderScaledPMF k r n` on the second block
`k + 1 ≤ n ≤ 2 * k + 1`. -/
theorem poissonOrderScaledPMF_secondBlock_eq {k : ℕ} (hk : 1 ≤ k) (r : ℝ) {n : ℕ}
    (hn1 : k + 1 ≤ n) (hn2 : n ≤ 2 * k + 1) :
    poissonOrderScaledPMF k r n =
      (∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ)) -
        r * ∑ j ∈ Finset.Icc 0 (n - k - 1),
          ((n - k - 1).choose j : ℝ) * r ^ j / (j ! : ℝ) := by
  rw [poissonOrderScaledPMF_def, poissonOrderPoly_eq_sum_block_two hk hn1 hn2]
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · congr 1
    rw [show Finset.range (n - k) = Finset.Icc 0 (n - k - 1) by
      ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- First backward finite difference `Δ_1(n)` on the second block (`2 ≤ k`,
`k + 2 ≤ n ≤ 2 * k + 1`). -/
theorem poissonOrderBackwardDiff_one_secondBlock {k : ℕ} (hk : 2 ≤ k) (r : ℝ) {n : ℕ}
    (hn1 : k + 2 ≤ n) (hn2 : n ≤ 2 * k + 1) :
    poissonOrderBackwardDiff k r 1 n =
      (∑ j ∈ Finset.Icc 2 n, ((n - 2).choose (j - 2) : ℝ) * r ^ j / (j ! : ℝ)) -
        r * ∑ j ∈ Finset.Icc 1 (n - k - 1),
          ((n - k - 2).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  rw [poissonOrderBackwardDiff_one k r (by omega : 1 ≤ n),
    poissonOrderScaledPMF_secondBlock_eq hk1 r (by omega : k + 1 ≤ n) hn2,
    poissonOrderScaledPMF_secondBlock_eq hk1 r (by omega : k + 1 ≤ n - 1) (by omega)]
  have hA := sum_Icc_choose_sub_succ_div (c := 1) (s := n - 1) (by omega) r
  rw [show 1 + (n - 1) = n by omega, show n - 1 - 1 = n - 2 by omega,
    show 1 + 1 = 2 by rfl] at hA
  have hB := sum_Icc_choose_sub_succ_div (c := 0) (s := n - k - 1) (by omega) r
  simp only [zero_add, Nat.sub_zero] at hB
  rw [show n - k - 1 - 1 = n - k - 2 by omega] at hB
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - k - 1 = n - k - 2 by omega]
  linear_combination hA - r * hB

/-- Second backward finite difference `Δ_2(n)` on the second block (`2 ≤ k`,
`k + 3 ≤ n ≤ 2 * k + 1`). -/
theorem poissonOrderBackwardDiff_two_secondBlock {k : ℕ} (hk : 2 ≤ k) (r : ℝ) {n : ℕ}
    (hn1 : k + 3 ≤ n) (hn2 : n ≤ 2 * k + 1) :
    poissonOrderBackwardDiff k r 2 n =
      (∑ j ∈ Finset.Icc 3 n, ((n - 3).choose (j - 3) : ℝ) * r ^ j / (j ! : ℝ)) -
        r * ∑ j ∈ Finset.Icc 2 (n - k - 1),
          ((n - k - 3).choose (j - 2) : ℝ) * r ^ j / (j ! : ℝ) := by
  rw [poissonOrderBackwardDiff_succ k r 1 (by omega : 1 ≤ n),
    poissonOrderBackwardDiff_one_secondBlock hk r (by omega : k + 2 ≤ n) hn2,
    poissonOrderBackwardDiff_one_secondBlock hk r (by omega : k + 2 ≤ n - 1) (by omega)]
  have hA := sum_Icc_choose_sub_succ_div (c := 2) (s := n - 2) (by omega) r
  rw [show 2 + (n - 2) = n by omega, show n - 2 - 1 = n - 3 by omega,
    show 2 + 1 = 3 by rfl] at hA
  have hB := sum_Icc_choose_sub_succ_div (c := 1) (s := n - k - 2) (by omega) r
  rw [show 1 + (n - k - 2) = n - k - 1 by omega, show n - k - 2 - 1 = n - k - 3 by omega,
    show 1 + 1 = 2 by rfl] at hB
  rw [show n - k - 1 - 1 = n - k - 2 by omega] at hB
  rw [show n - 1 - 2 = n - 3 by omega, show n - 1 - k - 1 = n - k - 2 by omega,
    show n - 1 - k - 2 = n - k - 3 by omega]
  linear_combination hA - r * hB

/-- Leading-order small-rate expansion of `Δ_1(n)` on `k + 2 ≤ n ≤ 2 * k + 1`:
`Δ_1(n) = -(r^2 / 2) + (3*k + 4 - 2*n) * (r^3 / 6) + r^4 * R(r)`. -/
theorem poissonOrderBackwardDiff_one_secondBlock_expansion {k : ℕ} (hk : 2 ≤ k) (r : ℝ)
    {n : ℕ} (hn1 : k + 2 ≤ n) (hn2 : n ≤ 2 * k + 1) :
    poissonOrderBackwardDiff k r 1 n =
      -(r ^ 2 / 2) + (3 * (k : ℝ) + 4 - 2 * (n : ℝ)) * (r ^ 3 / 6) +
        r ^ 4 * ((∑ j ∈ Finset.Icc 4 n,
            ((n - 2).choose (j - 2) : ℝ) * r ^ (j - 4) / (j ! : ℝ)) -
          ∑ j ∈ Finset.Icc 3 (n - k - 1),
            ((n - k - 2).choose (j - 1) : ℝ) * r ^ (j - 3) / (j ! : ℝ)) := by
  rw [poissonOrderBackwardDiff_one_secondBlock hk r hn1 hn2]
  have h1 := sum_Icc_choose_split_two (a := 2) (b := n) (by omega) r
  have h2 := sum_Icc_choose_split_two (a := 1) (b := n - k - 1) (by omega) r
  have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 :=
    by exact_mod_cast (by omega : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1)
  rw [show n - k - 1 - 1 = n - k - 2 by omega, hcast] at h2
  have hf1 : (1 ! : ℝ) = 1 := by norm_num
  have hf2 : (2 ! : ℝ) = 2 := by norm_num
  have hf3 : (3 ! : ℝ) = 6 := by norm_num
  rw [hf2, show (2 + 1 : ℕ) = 3 by rfl, hf3] at h1
  rw [hf1, show (1 + 1 : ℕ) = 2 by rfl, hf2] at h2
  rw [h1, h2]; ring

/-- Leading-order small-rate expansion of `Δ_2(n)` on `k + 3 ≤ n ≤ 2 * k + 1`:
`Δ_2(n) = -(r^3 / 3) + (4*k + 9 - 3*n) * (r^4 / 24) + r^5 * R(r)`. -/
theorem poissonOrderBackwardDiff_two_secondBlock_expansion {k : ℕ} (hk : 2 ≤ k) (r : ℝ)
    {n : ℕ} (hn1 : k + 3 ≤ n) (hn2 : n ≤ 2 * k + 1) :
    poissonOrderBackwardDiff k r 2 n =
      -(r ^ 3 / 3) + (4 * (k : ℝ) + 9 - 3 * (n : ℝ)) * (r ^ 4 / 24) +
        r ^ 5 * ((∑ j ∈ Finset.Icc 5 n,
            ((n - 3).choose (j - 3) : ℝ) * r ^ (j - 5) / (j ! : ℝ)) -
          ∑ j ∈ Finset.Icc 4 (n - k - 1),
            ((n - k - 3).choose (j - 2) : ℝ) * r ^ (j - 4) / (j ! : ℝ)) := by
  rw [poissonOrderBackwardDiff_two_secondBlock hk r hn1 hn2]
  have h1 := sum_Icc_choose_split_two (a := 3) (b := n) (by omega) r
  have h2 := sum_Icc_choose_split_two (a := 2) (b := n - k - 1) (by omega) r
  have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 :=
    by exact_mod_cast (by omega : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1)
  rw [show n - k - 1 - 2 = n - k - 3 by omega, hcast] at h2
  have hf2 : (2 ! : ℝ) = 2 := by norm_num
  have hf3 : (3 ! : ℝ) = 6 := by norm_num
  have hf4 : (4 ! : ℝ) = 24 := by norm_num
  rw [hf3, show (3 + 1 : ℕ) = 4 by rfl, hf4] at h1
  rw [hf2, show (2 + 1 : ℕ) = 3 by rfl, hf3] at h2
  rw [h1, h2]; ring

/-! ### Unconditional first-pair bounds and small-rate second-block behavior -/

private lemma scaledPMF_succ_at_k_identity {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    poissonOrderScaledPMF k r (k + 1) =
      poissonOrderScaledPMF k r k - r +
        r * ∑ j ∈ Finset.Icc 1 k,
          (((k - 1).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ)) / ((j : ℝ) + 1) := by
  have hk_sum : poissonOrderScaledPMF k r k =
      ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ) := by
    rw [poissonOrderScaledPMF_def, poissonOrderPoly_eq_sum_of_le hk hk le_rfl]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hkp1 := poissonOrderScaledPMF_secondBlock_eq hk r le_rfl (by omega : k + 1 ≤ 2 * k + 1)
  rw [show k + 1 - k - 1 = 0 by omega, Nat.add_sub_cancel, show Finset.Icc 0 0 = {0} from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega,
    Finset.sum_singleton] at hkp1
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero,
    div_one] at hkp1
  have hsplit_top :
      ∑ j ∈ Finset.Icc 1 (k + 1), (k.choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ) =
        r + ∑ m ∈ Finset.Icc 1 k, (k.choose m : ℝ) * r ^ (m + 1) / ((m + 1)! : ℝ) := by
    rw [show Finset.Icc 1 (k + 1) = Finset.Ico 1 (k + 2) from rfl,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 2)]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_one, one_mul,
      Nat.factorial_one, div_one]
    congr 1
    exact Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_Icc.mpr (by have hj' := Finset.mem_Ico.mp hj; omega))
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.mpr (by have hm' := Finset.mem_Icc.mp hm; omega),
        by omega⟩)
      (fun j hj ↦ by have hj' := Finset.mem_Ico.mp hj; rw [show j - 1 + 1 = j by omega])
  have hpascal :
      ∑ m ∈ Finset.Icc 1 k, (k.choose m : ℝ) * r ^ (m + 1) / ((m + 1)! : ℝ) =
        (r * ∑ j ∈ Finset.Icc 1 k,
            (((k - 1).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ)) / ((j : ℝ) + 1)) +
          ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose m : ℝ) * r ^ (m + 1) / ((m + 1)! : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hch : k.choose m = (k - 1).choose (m - 1) + (k - 1).choose m := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ, add_comm]
    have hfac : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf_ne : (m ! : ℝ) ≠ 0 := by positivity
    rw [hch, Nat.cast_add, hfac, pow_succ']; field_simp
  have hshift_rem :
      ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose m : ℝ) * r ^ (m + 1) / ((m + 1)! : ℝ) =
        poissonOrderScaledPMF k r k - r := by
    rw [show Finset.Icc 1 k = Finset.Ico 1 (k + 1) from rfl,
      Finset.sum_Ico_succ_top hk, Nat.choose_eq_zero_of_lt (Nat.sub_lt hk zero_lt_one),
      Nat.cast_zero, zero_mul, zero_div, add_zero, hk_sum,
      show Finset.Icc 1 k = Finset.Ico 1 (k + 1) from rfl,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_one, one_mul,
      Nat.factorial_one, div_one, add_sub_cancel_left]
    exact Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Ico.mpr (by have hm' := Finset.mem_Ico.mp hm; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_Ico.mpr (by have hj' := Finset.mem_Ico.mp hj; omega), by
        have hj' := Finset.mem_Ico.mp hj; omega⟩)
      (fun _ _ ↦ by rw [Nat.add_sub_cancel])
  linarith

/-- Unconditional first-pair bound: for `2 ≤ k` and `0 < r`, if
`poissonOrderScaledPMF k r k ≤ 2`, then `h_k(k + 1; r) < h_k(k; r)`. -/
theorem poissonOrderScaledPMF_succ_lt_of_le_two {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    (hle : poissonOrderScaledPMF k r k ≤ 2) :
    poissonOrderScaledPMF k r (k + 1) < poissonOrderScaledPMF k r k := by
  have hk1 : 1 ≤ k := by omega
  let c : ℕ → ℝ := fun j ↦ ((k - 1).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ)
  have hk_sum : poissonOrderScaledPMF k r k = ∑ j ∈ Finset.Icc 1 k, c j := by
    rw [poissonOrderScaledPMF_def, poissonOrderPoly_eq_sum_of_le hk1 hk1 le_rfl]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, c]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hid := scaledPMF_succ_at_k_identity hk1 r
  change poissonOrderScaledPMF k r (k + 1) =
    poissonOrderScaledPMF k r k - r + r * ∑ j ∈ Finset.Icc 1 k, c j / ((j : ℝ) + 1) at hid
  have hsum_lt :
      ∑ j ∈ Finset.Icc 1 k, c j / ((j : ℝ) + 1) < ∑ j ∈ Finset.Icc 1 k, c j / 2 := by
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨2, Finset.mem_Icc.mpr ⟨by omega, hk⟩, ?_⟩
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hc0 : 0 ≤ c j := by dsimp [c]; positivity
      exact div_le_div_of_nonneg_left hc0 (by positivity) (by linarith)
    · have hc2 : 0 < c 2 := by
        dsimp [c]
        have hch : 0 < ((k - 1).choose 1 : ℝ) := by
          rw [Nat.choose_one_right]; exact_mod_cast (by omega : 0 < k - 1)
        positivity
      exact div_lt_div_of_pos_left hc2 (by norm_num) (by norm_num)
  have hhalf : ∑ j ∈ Finset.Icc 1 k, c j / 2 = poissonOrderScaledPMF k r k / 2 := by
    rw [← Finset.sum_div, hk_sum]
  have hmul : r * ∑ j ∈ Finset.Icc 1 k, c j / ((j : ℝ) + 1) < r := by
    calc
      r * ∑ j ∈ Finset.Icc 1 k, c j / ((j : ℝ) + 1)
          < r * (poissonOrderScaledPMF k r k / 2) :=
        mul_lt_mul_of_pos_left (hsum_lt.trans_eq hhalf) hr
      _ ≤ r * (2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = r := by ring
  linarith

/-- For `2 ≤ k` and `0 < r ≤ t_k` (`poissonOrderLevelTwoRoot`), `h_k(k + 1; r) < h_k(k; r)`. -/
theorem poissonOrderScaledPMF_succ_lt_of_le_levelTwoRoot {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr : 0 < r) (hle : r ≤ poissonOrderLevelTwoRoot k (by omega)) :
    poissonOrderScaledPMF k r (k + 1) < poissonOrderScaledPMF k r k := by
  have hk1 : 1 ≤ k := by omega
  have hle2 : poissonOrderScaledPMF k r k ≤ 2 :=
    ((poissonOrderScaledPMF_strictMonoOn hk1 hk1).monotoneOn hr.le
      (poissonOrderLevelTwoRoot_pos hk1).le hle).trans_eq
      (poissonOrderLevelTwoRoot_scaledPMF_eq hk1)
  exact poissonOrderScaledPMF_succ_lt_of_le_two hk hr hle2

/-- For `2 ≤ k` and `0 < r ≤ r_k` (`poissonOrderLevelOneRoot`), `h_k(k + 1; r) < h_k(k; r)`. -/
theorem poissonOrderScaledPMF_succ_lt_of_le_levelOneRoot {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr : 0 < r) (hle : r ≤ poissonOrderLevelOneRoot k (by omega)) :
    poissonOrderScaledPMF k r (k + 1) < poissonOrderScaledPMF k r k :=
  poissonOrderScaledPMF_succ_lt_of_le_levelTwoRoot hk hr
    (hle.trans (poissonOrderLevelOneRoot_lt_levelTwoRoot (by omega)).le)

/-- For every `k ≥ 2`, there exists `δ > 0` such that `n ↦ h_k(n; r)` is strictly decreasing
on `[k, 2 * k]` for all `r ∈ (0, δ)`. -/
theorem exists_pos_strictAntiOn_Icc_two_mul {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      StrictAntiOn (poissonOrderScaledPMF k r) (Set.Icc k (2 * k)) := by
  let B : ℝ := (k : ℝ) + (2 : ℝ) ^ (2 * k)
  let δ : ℝ := min (min 1 (1 / (4 * B))) (poissonOrderLevelTwoRoot k (by omega))
  have hB : 0 < B := by positivity
  have hδ : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (poissonOrderLevelTwoRoot_pos _)
  refine ⟨δ, hδ, fun r hr0 hrδ ↦ strictAntiOn_Icc_of_succ_lt fun n hn1 hn2 ↦ ?_⟩
  have hr_le_one : r ≤ 1 := (hrδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hrB : r < 1 / (4 * B) := hrδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr_t : r ≤ poissonOrderLevelTwoRoot k (by omega) := (hrδ.trans_le (min_le_right _ _)).le
  rcases eq_or_lt_of_le hn1 with rfl | hgt
  · exact poissonOrderScaledPMF_succ_lt_of_le_levelTwoRoot hk hr0 hr_t
  · have hexp := poissonOrderBackwardDiff_one_secondBlock_expansion hk r
      (by omega : k + 2 ≤ n + 1) (by omega : n + 1 ≤ 2 * k + 1)
    rw [poissonOrderBackwardDiff_one k r (by omega : 1 ≤ n + 1), Nat.add_sub_cancel] at hexp
    let lin : ℝ := (3 * (k : ℝ) + 4 - 2 * ((n + 1 : ℕ) : ℝ)) / 6
    let rem1 : ℝ := ∑ j ∈ Finset.Icc 4 (n + 1),
      ((n + 1 - 2).choose (j - 2) : ℝ) * r ^ (j - 4) / (j ! : ℝ)
    let rem2 : ℝ := ∑ j ∈ Finset.Icc 3 (n + 1 - k - 1),
      ((n + 1 - k - 2).choose (j - 1) : ℝ) * r ^ (j - 3) / (j ! : ℝ)
    have hlin : lin ≤ (k : ℝ) := by
      have hn_real : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
      dsimp [lin]; push_cast; linarith
    have hrem1 : rem1 ≤ (2 : ℝ) ^ (2 * k) :=
      sum_Icc_choose_div_factorial_le_two_pow (a := 2) (b := n + 1) (s := 4) (k := k)
        (by omega) (by omega) (by omega) hr0.le hr_le_one
    have hneg := neg_of_lead_neg_add_taylor (c := (1 / 2 : ℝ)) (B := B) (lin := lin)
      (rem1 := rem1) (rem2 := rem2) (by norm_num) hr0.le hr_le_one
      (by have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * B)).mp hrB; linarith)
      (by dsimp [B]; linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hfac : poissonOrderScaledPMF k r (n + 1) - poissonOrderScaledPMF k r n =
        r ^ 2 * (-(1 / 2 : ℝ) + r * lin + r ^ 2 * (rem1 - rem2)) := by
      rw [hexp]; dsimp [lin, rem1, rem2]; ring
    exact sub_neg.mp (hfac ▸ mul_neg_of_pos_of_neg (pow_pos hr0 2) hneg)

/-- For every `k ≥ 2`, there exists `δ > 0` such that `n ↦ h_k(n; r)` is strictly decreasing
on `[k + 1, 2 * k]` for all `r ∈ (0, δ)`. -/
theorem exists_pos_strictAntiOn_secondBlock {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      StrictAntiOn (poissonOrderScaledPMF k r) (Set.Icc (k + 1) (2 * k)) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_strictAntiOn_Icc_two_mul hk
  exact ⟨δ, hδ, fun r hr0 hrδ ↦ (h r hr0 hrδ).mono (Set.Icc_subset_Icc_left (Nat.le_succ k))⟩

/-- For every `k ≥ 2`, there exists `δ > 0` such that `n ↦ h_k(n; r)` is strictly concave
(`Δ_2(n) < 0` for all `k + 3 ≤ n ≤ 2 * k`) on `[k + 1, 2 * k]` for all `r ∈ (0, δ)`. -/
theorem exists_pos_concave_secondBlock {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ∀ n : ℕ, k + 3 ≤ n → n ≤ 2 * k → poissonOrderBackwardDiff k r 2 n < 0 := by
  let B : ℝ := (k : ℝ) + (2 : ℝ) ^ (2 * k)
  let δ : ℝ := min 1 (1 / (6 * B))
  have hB : 0 < B := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, fun r hr0 hrδ n hn1 hn2 ↦ ?_⟩
  have hr_le_one : r ≤ 1 := (hrδ.trans_le (min_le_left _ _)).le
  have hrB : r < 1 / (6 * B) := hrδ.trans_le (min_le_right _ _)
  have hexp := poissonOrderBackwardDiff_two_secondBlock_expansion hk r hn1 (by omega)
  let lin : ℝ := (4 * (k : ℝ) + 9 - 3 * (n : ℝ)) / 24
  let rem1 : ℝ := ∑ j ∈ Finset.Icc 5 n, ((n - 3).choose (j - 3) : ℝ) * r ^ (j - 5) / (j ! : ℝ)
  let rem2 : ℝ := ∑ j ∈ Finset.Icc 4 (n - k - 1),
    ((n - k - 3).choose (j - 2) : ℝ) * r ^ (j - 4) / (j ! : ℝ)
  have hlin : lin ≤ (k : ℝ) := by
    have hn_real : (k : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn1
    dsimp [lin]; linarith
  have hrem1 : rem1 ≤ (2 : ℝ) ^ (2 * k) :=
    sum_Icc_choose_div_factorial_le_two_pow (a := 3) (b := n) (s := 5) (k := k)
      (by omega) (by omega) (by omega) hr0.le hr_le_one
  have hneg := neg_of_lead_neg_add_taylor (c := (1 / 3 : ℝ)) (B := B) (lin := lin)
    (rem1 := rem1) (rem2 := rem2) (by norm_num) hr0.le hr_le_one
    (by have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * B)).mp hrB; linarith)
    (by dsimp [B]; linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hfac : poissonOrderBackwardDiff k r 2 n =
      r ^ 3 * (-(1 / 3 : ℝ) + r * lin + r ^ 2 * (rem1 - rem2)) := by
    rw [hexp]; dsimp [lin, rem1, rem2]; ring
  exact hfac ▸ mul_neg_of_pos_of_neg (pow_pos hr0 3) hneg

/-- Positivity of the monotone-tail supremum `poissonOrderDecSup k` for all `k ≥ 2`. -/
theorem poissonOrderDecSup_pos {k : ℕ} (hk : 2 ≤ k) : 0 < poissonOrderDecSup k := by
  obtain ⟨δ, hδ, hdec⟩ := exists_pos_strictAntiOn_Icc_two_mul hk
  let S : Set ℝ := {Λ : ℝ | 0 < Λ ∧ ∀ ⦃r : ℝ≥0⦄, 0 < r → (r : ℝ) < Λ →
    ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n}
  have hmem : δ ∈ S := by
    refine ⟨hδ, fun r hr0 hrδ n hn ↦ ?_⟩
    have htail := poissonOrderPMF_strictAnti_Ici_of_Icc hk hr0
      (poissonOrderPMF_strictAntiOn_iff.mpr (hdec (r : ℝ) (NNReal.coe_pos.mpr hr0) hrδ))
    exact htail hn (hn.trans (Nat.le_succ n)) (Nat.lt_succ_self n)
  have hbdd : BddAbove S := by
    refine ⟨8 / ((k : ℝ) + 1), fun Λ hΛ ↦ ?_⟩
    let r : ℝ≥0 := ⟨Λ / 2, by linarith [hΛ.1]⟩
    have hr0 : 0 < r := NNReal.coe_pos.mp (by change 0 < Λ / 2; linarith [hΛ.1])
    have hrΛ : (r : ℝ) < Λ := by change Λ / 2 < Λ; linarith [hΛ.1]
    have hlt := lt_four_div_succ_of_strictAnti_tail (by omega) hr0 (hΛ.2 hr0 hrΛ)
    change Λ / 2 < 4 / ((k : ℝ) + 1) at hlt
    rw [show (8 : ℝ) / ((k : ℝ) + 1) = 2 * (4 / ((k : ℝ) + 1)) by ring]
    linarith
  rw [poissonOrderDecSup_def]
  exact lt_of_lt_of_le hδ (le_csSup hbdd hmem)

/-! ### Normalized adjacent-pair polynomial and threshold root `λ_{k+1,k+2}` -/

/-- Normalized polynomial `poissonOrderAdjPoly k` whose evaluation satisfies
`h_k(k + 2; r) - h_k(k + 1; r) = r ^ 2 * (poissonOrderAdjPoly k).eval r`. -/
@[expose] def poissonOrderAdjPoly (k : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    if m = 0 then Polynomial.C (-1 / 2)
    else Polynomial.C ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * Polynomial.X ^ m

/-- Definitional unfolding of `Papers.arxiv_2310_05671.poissonOrderAdjPoly`. -/
lemma poissonOrderAdjPoly_def (k : ℕ) :
    poissonOrderAdjPoly k =
      ∑ m ∈ Finset.range (k + 1),
        if m = 0 then Polynomial.C (-1 / 2)
        else Polynomial.C ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * Polynomial.X ^ m :=
  rfl

/-- Evaluation of `poissonOrderAdjPoly k` at `0` equals `-1 / 2`. -/
@[simp]
theorem eval_poissonOrderAdjPoly_zero (k : ℕ) : (poissonOrderAdjPoly k).eval 0 = -1 / 2 := by
  rw [poissonOrderAdjPoly_def, Polynomial.eval_finsetSum, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  have htail : ∑ m ∈ Finset.Ico 1 (k + 1),
      (if m = 0 then Polynomial.C (-1 / 2)
      else Polynomial.C ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * Polynomial.X ^ m).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    rw [ite_eq_right (by omega)]; simp [Nat.ne_of_gt hm1]
  simp [htail]

/-- For `1 ≤ k`, `r ↦ (poissonOrderAdjPoly k).eval r` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_eval_poissonOrderAdjPoly {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun r ↦ (poissonOrderAdjPoly k).eval r) (Set.Ici 0) := by
  intro x hx y _ hxy
  dsimp only
  simp_rw [poissonOrderAdjPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  · split_ifs with hm
    · simp
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le m) (by positivity)
  · simp only [one_ne_zero, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, pow_one,
      Polynomial.eval_X, Nat.choose_one_right]
    exact mul_lt_mul_of_pos_left hxy (by positivity)

private lemma eval_poissonOrderAdjPoly_ge_one {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    (poissonOrderAdjPoly k).eval r = -1 / 2 + (k : ℝ) * r / 6 +
      ∑ m ∈ Finset.Ico 2 (k + 1), ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * r ^ m := by
  rw [poissonOrderAdjPoly_def, Polynomial.eval_finsetSum, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)]
  simp only [↓reduceIte, one_ne_zero, Polynomial.eval_C, Polynomial.eval_mul, pow_one,
    Polynomial.eval_X, Nat.choose_one_right, show ((1 + 2)! : ℝ) = 6 by norm_num]
  rw [← add_assoc]
  congr 1
  · ring
  · rw [show (1 + 1 : ℕ) = 2 by rfl]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
    rw [ite_eq_right (by omega)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Factorization `h_k(k + 2; r) - h_k(k + 1; r) = r ^ 2 * (poissonOrderAdjPoly k).eval r` for
every `1 ≤ k` and `r : ℝ`. -/
theorem poissonOrderScaledPMF_add_two_sub_add_one {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    poissonOrderScaledPMF k r (k + 2) - poissonOrderScaledPMF k r (k + 1) =
      r ^ 2 * (poissonOrderAdjPoly k).eval r := by
  rw [poissonOrderScaledPMF_secondBlock_eq hk r (by omega : k + 1 ≤ k + 2) (by omega),
    poissonOrderScaledPMF_secondBlock_eq hk r le_rfl (by omega : k + 1 ≤ 2 * k + 1)]
  have hA := sum_Icc_choose_sub_succ_div (c := 1) (s := k + 1) (by omega) r
  rw [show 1 + (k + 1) = k + 2 by omega, Nat.add_sub_cancel, show 1 + 1 = 2 by rfl] at hA
  rw [show Finset.Icc 0 (k + 2 - k - 1) = {0, 1} from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
    show Finset.Icc 0 (k + 1 - k - 1) = {0} from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega,
    show k + 2 - k - 1 = 1 by omega, show k + 1 - k - 1 = 0 by omega,
    Finset.sum_pair (by decide), Finset.sum_singleton]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero, div_one,
    Nat.choose_self, pow_one, Nat.factorial_one, one_mul, Nat.add_sub_cancel]
  have hsplit_first :
      ∑ j ∈ Finset.Icc 2 (k + 2), (k.choose (j - 2) : ℝ) * r ^ j / (j ! : ℝ) =
        r ^ 2 / 2 +
          ∑ m ∈ Finset.Ico 1 (k + 1), (k.choose m : ℝ) * r ^ (m + 2) / ((m + 2)! : ℝ) := by
    rw [show Finset.Icc 2 (k + 2) = Finset.Ico 2 (k + 3) from rfl,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k + 3)]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
      show (2 ! : ℝ) = 2 by norm_num]
    congr 1
    exact Finset.sum_bij (fun j _ ↦ j - 2)
      (fun j hj ↦ Finset.mem_Ico.mpr (by have hj' := Finset.mem_Ico.mp hj; omega))
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega)
      (fun m hm ↦ ⟨m + 2, Finset.mem_Ico.mpr (by have hm' := Finset.mem_Ico.mp hm; omega),
        by omega⟩)
      (fun j hj ↦ by have hj' := Finset.mem_Ico.mp hj; rw [show j - 2 + 2 = j by omega])
  have hrhs :
      r ^ 2 * (poissonOrderAdjPoly k).eval r =
        -(r ^ 2 / 2) +
          ∑ m ∈ Finset.Ico 1 (k + 1), (k.choose m : ℝ) * r ^ (m + 2) / ((m + 2)! : ℝ) := by
    rw [poissonOrderAdjPoly_def, Polynomial.eval_finsetSum, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
    simp only [↓reduceIte, Polynomial.eval_C, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      rw [ite_eq_right (by omega), Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, show r ^ (m + 2) = r ^ 2 * r ^ m by rw [pow_add, mul_comm]]
      ring
  have hA' :
      (∑ j ∈ Finset.Icc 1 (k + 2), ((k + 1).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ)) -
          ∑ j ∈ Finset.Icc 1 (k + 1), (k.choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ) =
        ∑ j ∈ Finset.Icc 2 (k + 2), (k.choose (j - 2) : ℝ) * r ^ j / (j ! : ℝ) := by
    simpa [show k + 2 - 1 = k + 1 by omega] using hA
  rw [show k + 2 - 1 = k + 1 by omega]
  linarith [hA', hsplit_first, hrhs]

/-- Existence and uniqueness of a positive real root of `h_k(k + 2; r) - h_k(k + 1; r) = 0` for
all `1 ≤ k`. -/
theorem existsUnique_poissonOrderAdjRoot {k : ℕ} (hk : 1 ≤ k) :
    ∃! r : ℝ, 0 < r ∧
      poissonOrderScaledPMF k r (k + 2) - poissonOrderScaledPMF k r (k + 1) = 0 := by
  have heval0 : (poissonOrderAdjPoly k).eval 0 < 0 := by
    rw [eval_poissonOrderAdjPoly_zero]; norm_num
  have heval4 : 0 < (poissonOrderAdjPoly k).eval 4 := by
    rw [eval_poissonOrderAdjPoly_ge_one hk]
    have htail : 0 ≤ ∑ m ∈ Finset.Ico 2 (k + 1),
        ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * (4 : ℝ) ^ m :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4)
    (poissonOrderAdjPoly k).continuousOn ⟨heval0.le, heval4.le⟩
  dsimp only at hr_eq
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by
    rw [← h] at hr_eq; linarith [heval0, hr_eq]
  have hmono := strictMonoOn_eval_poissonOrderAdjPoly hk
  refine ⟨r, ⟨hr_pos, ?_⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ ?_⟩
  · rw [poissonOrderScaledPMF_add_two_sub_add_one hk, hr_eq, mul_zero]
  · rw [poissonOrderScaledPMF_add_two_sub_add_one hk] at hr'_eq
    have hr'_poly : (poissonOrderAdjPoly k).eval r' = 0 := by
      rcases mul_eq_zero.mp hr'_eq with hpow | hzero
      · exact absurd (eq_zero_of_pow_eq_zero hpow) hr'_pos.ne'
      · exact hzero
    exact hmono.injOn hr'_pos.le hr_pos.le (hr'_poly.trans hr_eq.symm)

/-- The unique positive real root `λ_{k+1,k+2}` of `h_k(k + 2; r) - h_k(k + 1; r) = 0` for
`1 ≤ k`. -/
def poissonOrderAdjRoot (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  Classical.choose (existsUnique_poissonOrderAdjRoot hk).exists

/-- Positivity of `poissonOrderAdjRoot k hk`. -/
theorem poissonOrderAdjRoot_pos {k : ℕ} (hk : 1 ≤ k) : 0 < poissonOrderAdjRoot k hk :=
  (Classical.choose_spec (existsUnique_poissonOrderAdjRoot hk).exists).1

/-- Defining equation `h_k(k + 2; λ_{k+1,k+2}) = h_k(k + 1; λ_{k+1,k+2})`. -/
theorem poissonOrderAdjRoot_eq {k : ℕ} (hk : 1 ≤ k) :
    poissonOrderScaledPMF k (poissonOrderAdjRoot k hk) (k + 2) =
      poissonOrderScaledPMF k (poissonOrderAdjRoot k hk) (k + 1) :=
  sub_eq_zero.mp (Classical.choose_spec (existsUnique_poissonOrderAdjRoot hk).exists).2

/-- Uniqueness of the positive root `λ_{k+1,k+2}` solving `h_k(k + 2; r) = h_k(k + 1; r)`. -/
theorem poissonOrderAdjRoot_unique {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (heq : poissonOrderScaledPMF k r (k + 2) = poissonOrderScaledPMF k r (k + 1)) :
    r = poissonOrderAdjRoot k hk :=
  (existsUnique_poissonOrderAdjRoot hk).unique ⟨hr, sub_eq_zero.mpr heq⟩
    ⟨poissonOrderAdjRoot_pos hk, sub_eq_zero.mpr (poissonOrderAdjRoot_eq hk)⟩

/-- Root characterization on the normalized polynomial:
`(poissonOrderAdjPoly k).eval (poissonOrderAdjRoot k hk) = 0`. -/
theorem poissonOrderAdjRoot_adjPoly_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    (poissonOrderAdjPoly k).eval (poissonOrderAdjRoot k hk) = 0 := by
  have h := sub_eq_zero.mpr (poissonOrderAdjRoot_eq hk)
  rw [poissonOrderScaledPMF_add_two_sub_add_one hk] at h
  rcases mul_eq_zero.mp h with hpow | hzero
  · exact absurd (eq_zero_of_pow_eq_zero hpow) (poissonOrderAdjRoot_pos hk).ne'
  · exact hzero

/-- Strict sign equivalence for `r > 0`: `h_k(k + 2; r) < h_k(k + 1; r)` if and only if
`r < λ_{k+1,k+2}`. -/
theorem poissonOrderScaledPMF_add_two_lt_add_one_iff {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    poissonOrderScaledPMF k r (k + 2) < poissonOrderScaledPMF k r (k + 1) ↔
      r < poissonOrderAdjRoot k hk := by
  rw [← sub_neg, poissonOrderScaledPMF_add_two_sub_add_one hk]
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hmul : r ^ 2 * (poissonOrderAdjPoly k).eval r < 0 ↔ (poissonOrderAdjPoly k).eval r < 0 := by
    simpa only [mul_zero] using
      mul_lt_mul_iff_right₀ (b := (poissonOrderAdjPoly k).eval r) (c := 0) hr2
  exact hmul.trans (by
    rw [← poissonOrderAdjRoot_adjPoly_eq_zero hk]
    exact (strictMonoOn_eval_poissonOrderAdjPoly hk).lt_iff_lt hr.le
      (poissonOrderAdjRoot_pos hk).le)

/-- Upper bound `λ_{k+1,k+2} < 5 / (2 * k)` for all `3 ≤ k`. -/
theorem poissonOrderAdjRoot_lt_five_div_two_mul {k : ℕ} (hk : 3 ≤ k) :
    poissonOrderAdjRoot k (by omega) < 5 / (2 * (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  let x : ℝ := 5 / (2 * (k : ℝ))
  have hx_pos : 0 < x := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have heval : 0 < (poissonOrderAdjPoly k).eval x := by
    rw [eval_poissonOrderAdjPoly_ge_one hk1, Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k + 1)]
    have hc2 : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hnat := Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have hreal : (2 : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        zify [show 1 ≤ k by omega] at hnat ⊢; exact_mod_cast hnat
      linarith
    have hm2 : ((k.choose 2 : ℝ) / ((2 + 2)! : ℝ)) * x ^ 2 =
        25 * ((k : ℝ) - 1) / (192 * (k : ℝ)) := by
      rw [hc2, show ((2 + 2)! : ℝ) = 24 by norm_num]; dsimp [x]; field_simp; ring
    have hm1 : (k : ℝ) * x / 6 = 5 / 12 := by dsimp [x]; field_simp; norm_num
    have htail : 0 ≤ ∑ m ∈ Finset.Ico 3 (k + 1),
        ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hhead : 0 < -1 / 2 + 5 / 12 + 25 * ((k : ℝ) - 1) / (192 * (k : ℝ)) := by
      rw [show -1 / 2 + 5 / 12 + 25 * ((k : ℝ) - 1) / (192 * (k : ℝ)) =
        (9 * (k : ℝ) - 25) / (192 * (k : ℝ)) by field_simp; ring]
      exact div_pos (by linarith) (by positivity)
    rw [hm1, hm2]; linarith
  have hlt : (poissonOrderAdjPoly k).eval (poissonOrderAdjRoot k hk1) <
      (poissonOrderAdjPoly k).eval x := by
    rw [poissonOrderAdjRoot_adjPoly_eq_zero]; exact heval
  exact (strictMonoOn_eval_poissonOrderAdjPoly hk1).lt_iff_lt
    (poissonOrderAdjRoot_pos hk1).le hx_pos.le |>.mp hlt

/-- Upper bound `λ_{3,4} < 13 / 10` for `k = 2`. -/
theorem poissonOrderAdjRoot_two_lt_thirteen_tenths :
    poissonOrderAdjRoot 2 (by omega) < 13 / 10 := by
  have hk1 : 1 ≤ (2 : ℕ) := by omega
  have heval : 0 < (poissonOrderAdjPoly 2).eval (13 / 10) := by
    rw [poissonOrderAdjPoly_def, Polynomial.eval_finsetSum, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose, Nat.factorial]
  have hlt : (poissonOrderAdjPoly 2).eval (poissonOrderAdjRoot 2 hk1) <
      (poissonOrderAdjPoly 2).eval (13 / 10) := by
    rw [poissonOrderAdjRoot_adjPoly_eq_zero]; exact heval
  exact (strictMonoOn_eval_poissonOrderAdjPoly hk1).lt_iff_lt
    (poissonOrderAdjRoot_pos hk1).le (by norm_num) |>.mp hlt

/-! ### Concrete remarks (`k = 2`, `k = 3`, and `k = 10`) -/

/-- Closed form `λ_{3,4} = 2 * (√7 - 2)` at order `k = 2`. -/
theorem poissonOrderAdjRoot_two_eq :
    poissonOrderAdjRoot 2 (by omega) = 2 * (Real.sqrt 7 - 2) := by
  let r₀ : ℝ := 2 * (Real.sqrt 7 - 2)
  have hsqrt : 2 < Real.sqrt 7 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hpoly : (poissonOrderAdjPoly 2).eval r₀ = 0 := by
    rw [poissonOrderAdjPoly_def, Polynomial.eval_finsetSum, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose, Nat.factorial]
    dsimp [r₀]
    linarith [show (2 * (Real.sqrt 7 - 2)) ^ 2 = 4 * (Real.sqrt 7 ^ 2 - 4 * Real.sqrt 7 + 4)
      by ring]
  have heq : poissonOrderScaledPMF 2 r₀ 4 = poissonOrderScaledPMF 2 r₀ 3 := by
    have h := poissonOrderScaledPMF_add_two_sub_add_one (by omega : 1 ≤ 2) r₀
    rw [hpoly, mul_zero] at h
    exact sub_eq_zero.mp h
  exact (poissonOrderAdjRoot_unique (by omega) hr₀_pos heq).symm

/-- Strict ordering `t_2 < λ_{3,4}` at `k = 2`. -/
theorem poissonOrderLevelTwoRoot_two_lt_adjRoot_two :
    poissonOrderLevelTwoRoot 2 (by omega) < poissonOrderAdjRoot 2 (by omega) := by
  rw [poissonOrderLevelTwoRoot_two_eq, poissonOrderAdjRoot_two_eq]
  have hlt_sq : (Real.sqrt 5 + 3) ^ 2 < (2 * Real.sqrt 7) ^ 2 := by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hsqrt45 : Real.sqrt 5 < 7 / 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith
  linarith [(abs_lt_of_sq_lt_sq' hlt_sq (by positivity)).2]

/-- At `k = 2` and `r = λ_{3,4}`, `h_2(2; λ_{3,4}) > 2`. -/
theorem two_lt_poissonOrderScaledPMF_two_two_adjRoot :
    2 < poissonOrderScaledPMF 2 (poissonOrderAdjRoot 2 (by omega)) 2 := by
  have hk1 : 1 ≤ (2 : ℕ) := by omega
  have hmono := poissonOrderScaledPMF_strictMonoOn hk1 (by omega : 1 ≤ 2)
  have hlt := (hmono.lt_iff_lt (poissonOrderLevelTwoRoot_pos hk1).le
    (poissonOrderAdjRoot_pos hk1).le).mpr poissonOrderLevelTwoRoot_two_lt_adjRoot_two
  rwa [poissonOrderLevelTwoRoot_scaledPMF_eq hk1] at hlt

/-- At `k = 2` and `r = λ_{3,4}`, `h_2(3; λ_{3,4}) < h_2(2; λ_{3,4})`. -/
theorem poissonOrderScaledPMF_two_three_lt_two_adjRoot :
    poissonOrderScaledPMF 2 (poissonOrderAdjRoot 2 (by omega)) 3 <
      poissonOrderScaledPMF 2 (poissonOrderAdjRoot 2 (by omega)) 2 := by
  let r := poissonOrderAdjRoot 2 (by omega)
  have hr0 : 0 < r := poissonOrderAdjRoot_pos (by omega)
  have hr_lt : r < 13 / 10 := poissonOrderAdjRoot_two_lt_thirteen_tenths
  rw [poissonOrderScaledPMF_two_three, poissonOrderScaledPMF_two_two]
  have hfac : r ^ 3 / 6 + r ^ 2 - (r ^ 2 / 2 + r) = r * (r ^ 2 / 6 + r / 2 - 1) := by ring
  have hneg : r ^ 2 / 6 + r / 2 - 1 < 0 := by nlinarith
  exact sub_neg.mp (hfac ▸ mul_neg_of_pos_of_neg hr0 hneg)

private lemma eval_poissonOrderAdjPoly_three (r : ℝ) :
    (poissonOrderAdjPoly 3).eval r = -1 / 2 + r / 2 + r ^ 2 / 8 + r ^ 3 / 120 := by
  rw [poissonOrderAdjPoly_def, Polynomial.eval_finsetSum, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose, Nat.factorial]; ring

private lemma scaledPMF_three_three (r : ℝ) :
    poissonOrderScaledPMF 3 r 3 = r ^ 3 / 6 + r ^ 2 + r := by
  rw [poissonOrderScaledPMF_def, poissonOrderPoly_eq_sum_of_le (by omega) (by omega) le_rfl]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [show Finset.Icc 1 3 = {1, 2, 3} by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega]
  norm_num [Nat.choose, Nat.factorial]; ring

/-- Cubic equation satisfied by `λ_{4,5}` at `k = 3`:
`r ^ 3 / 60 + r ^ 2 / 4 + r - 1 = 0`. -/
theorem poissonOrderAdjRoot_three_cubic :
    let r := poissonOrderAdjRoot 3 (by omega)
    r ^ 3 / 60 + r ^ 2 / 4 + r - 1 = 0 := by
  intro r
  have h := poissonOrderAdjRoot_adjPoly_eq_zero (k := 3) (by omega)
  change (poissonOrderAdjPoly 3).eval r = 0 at h
  rw [eval_poissonOrderAdjPoly_three] at h
  linarith

/-- Numerical bracket `0.821876 < λ_{4,5} < 0.821877` at `k = 3`. -/
theorem poissonOrderAdjRoot_three_bounds :
    (0.821876 : ℝ) < poissonOrderAdjRoot 3 (by omega) ∧
      poissonOrderAdjRoot 3 (by omega) < (0.821877 : ℝ) := by
  have hk1 : 1 ≤ (3 : ℕ) := by omega
  have heval_lo : (poissonOrderAdjPoly 3).eval (0.821876 : ℝ) < 0 := by
    rw [eval_poissonOrderAdjPoly_three]; norm_num
  have heval_hi : 0 < (poissonOrderAdjPoly 3).eval (0.821877 : ℝ) := by
    rw [eval_poissonOrderAdjPoly_three]; norm_num
  have hmono := strictMonoOn_eval_poissonOrderAdjPoly hk1
  have hroot := poissonOrderAdjRoot_adjPoly_eq_zero hk1
  have hr_pos := poissonOrderAdjRoot_pos hk1
  exact ⟨(hmono.lt_iff_lt (by norm_num) hr_pos.le).mp (heval_lo.trans_eq hroot.symm),
    (hmono.lt_iff_lt hr_pos.le (by norm_num)).mp (hroot.trans_lt heval_hi)⟩

/-- Cardano radical closed form for `λ_{4,5}` at `k = 3`:
`λ_{4,5} = -5 + (55 - 10 * √29)^(1/3) + (55 + 10 * √29)^(1/3)`. -/
theorem poissonOrderAdjRoot_three_eq_cardano :
    poissonOrderAdjRoot 3 (by omega) =
      -5 + Real.rpow (55 - 10 * Real.sqrt 29) (1 / 3) +
        Real.rpow (55 + 10 * Real.sqrt 29) (1 / 3) := by
  let a : ℝ := 55 - 10 * Real.sqrt 29
  let b : ℝ := 55 + 10 * Real.sqrt 29
  let u : ℝ := a ^ (1 / 3 : ℝ)
  let v : ℝ := b ^ (1 / 3 : ℝ)
  have hsqrt_lo : 5 < Real.sqrt 29 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_hi : Real.sqrt 29 < 27 / 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ha_gt1 : 1 < a := by dsimp [a]; linarith
  have hb_gt64 : 64 < b := by dsimp [b]; linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hu3 : u ^ 3 = a := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]; norm_num
  have hv3 : v ^ 3 = b := by
    dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; norm_num
  have hsq29 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have huv3 : (u * v) ^ 3 = 5 ^ 3 := by rw [mul_pow, hu3, hv3]; dsimp [a, b]; nlinarith
  have huv : u * v = 5 := by
    have hfac : (u * v - 5) * ((u * v) ^ 2 + 5 * (u * v) + 25) = (u * v) ^ 3 - 5 ^ 3 := by ring
    have hpos_q : 0 < (u * v) ^ 2 + 5 * (u * v) + 25 := by positivity
    nlinarith
  have hu_gt1 : 1 < u := by
    have hfac : (u - 1) * (u ^ 2 + u + 1) = u ^ 3 - 1 ^ 3 := by ring
    have hpos_q : 0 < u ^ 2 + u + 1 := by positivity
    nlinarith [hu3]
  have hv_gt4 : 4 < v := by
    have hfac : (v - 4) * (v ^ 2 + 4 * v + 16) = v ^ 3 - 4 ^ 3 := by ring
    have hpos_q : 0 < v ^ 2 + 4 * v + 16 := by positivity
    nlinarith [hv3]
  let r₀ : ℝ := -5 + u + v
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hcubic : r₀ ^ 3 / 60 + r₀ ^ 2 / 4 + r₀ - 1 = 0 := by
    have hdep : (u + v) ^ 3 - 15 * (u + v) - 110 = 0 := by
      have hid : (u + v) ^ 3 = u ^ 3 + v ^ 3 + 3 * (u * v) * (u + v) := by ring
      rw [hid, hu3, hv3, huv]; dsimp [a, b]; ring
    rw [show r₀ ^ 3 / 60 + r₀ ^ 2 / 4 + r₀ - 1 = ((u + v) ^ 3 - 15 * (u + v) - 110) / 60 by
      dsimp [r₀]; ring, hdep, zero_div]
  have heq : poissonOrderScaledPMF 3 r₀ 5 = poissonOrderScaledPMF 3 r₀ 4 := by
    rw [← sub_eq_zero, poissonOrderScaledPMF_three_five_sub_four, hcubic, mul_zero]
  exact (poissonOrderAdjRoot_unique (by omega) hr₀_pos heq).symm

/-- At `k = 3` and `r = λ_{4,5}`, `h_3(3; λ_{4,5}) < 2`. -/
theorem poissonOrderScaledPMF_three_three_lt_two_adjRoot :
    poissonOrderScaledPMF 3 (poissonOrderAdjRoot 3 (by omega)) 3 < 2 := by
  let r := poissonOrderAdjRoot 3 (by omega)
  have hr_pos : 0 < r := poissonOrderAdjRoot_pos (by omega)
  have hr_lt : r < 0.821877 := poissonOrderAdjRoot_three_bounds.2
  rw [scaledPMF_three_three]
  have hp3 : r ^ 3 < (0.821877 : ℝ) ^ 3 := pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)
  have hp2 : r ^ 2 < (0.821877 : ℝ) ^ 2 := pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)
  linarith

/-- At `k = 3` and `r = λ_{4,5}`, `h_3(4; λ_{4,5}) < h_3(3; λ_{4,5})`. -/
theorem poissonOrderScaledPMF_three_four_lt_three_adjRoot :
    poissonOrderScaledPMF 3 (poissonOrderAdjRoot 3 (by omega)) 4 <
      poissonOrderScaledPMF 3 (poissonOrderAdjRoot 3 (by omega)) 3 :=
  poissonOrderScaledPMF_succ_lt_of_le_two (by omega) (poissonOrderAdjRoot_pos (by omega))
    poissonOrderScaledPMF_three_three_lt_two_adjRoot.le

/-! #### Order `k = 10` evaluations (`r = 1 / 5` and `r = 3 / 10`) -/

private def listAtNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listAtNat xs n

private def natPrefixSum (n den mul fac : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, q :: qs =>
      j * mul * fac * q + natPrefixSum n den (mul * den) (fac * (n + 1 - j)) (j + 1) qs

private def scaledNatRev (k num den : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
      let prev := scaledNatRev k num den n
      (num * natPrefixSum n den 1 1 1 (prev.take k)) :: prev

private lemma natPrefixSum_take_eq (n den m : ℕ) (f : ℕ → ℝ) :
    ∀ (mul fac a : ℕ) (l : List ℕ), 1 ≤ a → a + m ≤ n + 2 →
      (∀ i < min m l.length,
        (listAtNat l i : ℝ) = (den : ℝ) ^ (n + 1 - (a + i)) *
          ((n + 1 - (a + i))! : ℝ) * f (n + 1 - (a + i))) →
      (natPrefixSum n den mul fac a (l.take m) : ℝ) =
        (mul : ℝ) * (fac : ℝ) * (den : ℝ) ^ (n + 1 - a) * ((n + 1 - a)! : ℝ) *
          ∑ i ∈ Finset.range (min m l.length), ((a + i : ℕ) : ℝ) * f (n + 1 - (a + i)) := by
  induction m with
  | zero => intro mul fac a l _ _ _; simp [natPrefixSum]
  | succ m ih =>
    intro mul fac a l ha ham hvals
    rcases l with _ | ⟨q, qs⟩
    · simp [natPrefixSum]
    · simp only [List.take_succ_cons, List.length_cons, Nat.succ_min_succ, natPrefixSum,
        Nat.cast_add, Finset.sum_range_succ', add_zero]
      have hq : (q : ℝ) = (den : ℝ) ^ (n + 1 - a) * ((n + 1 - a)! : ℝ) * f (n + 1 - a) := by
        simpa [listAtNat] using hvals 0 (by simp)
      by_cases hm0 : m = 0
      · subst hm0; simp [natPrefixSum, hq]; ring
      · have han : a ≤ n := by omega
        have htail := ih (mul * den) (fac * (n + 1 - a)) (a + 1) qs (by omega) (by omega)
          (fun i hi ↦ by
            have hi' : i + 1 < min (m + 1) (q :: qs).length := by
              simp only [List.length_cons, Nat.succ_min_succ]; exact Nat.succ_lt_succ hi
            simpa [listAtNat, show a + (i + 1) = a + 1 + i by omega] using hvals (i + 1) hi')
        have hpow_fac :
            ((mul * den : ℕ) : ℝ) * ((fac * (n + 1 - a) : ℕ) : ℝ) *
                (den : ℝ) ^ (n + 1 - (a + 1)) * ((n + 1 - (a + 1))! : ℝ) =
              (mul : ℝ) * (fac : ℝ) * (den : ℝ) ^ (n + 1 - a) * ((n + 1 - a)! : ℝ) := by
          have h1 : n + 1 - a = (n + 1 - (a + 1)) + 1 := by omega
          have hpow_eq : (den : ℝ) ^ (n + 1 - a) = (den : ℝ) * (den : ℝ) ^ (n + 1 - (a + 1)) := by
            conv_lhs => rw [h1, pow_succ']
          have hfac_eq : ((n + 1 - a)! : ℝ) =
              ((n + 1 - a : ℕ) : ℝ) * ((n + 1 - (a + 1))! : ℝ) := by
            conv_lhs => rw [h1, Nat.factorial_succ, Nat.cast_mul, ← h1]
          rw [hpow_eq, hfac_eq]; push_cast; ring
        have hsum_congr :
            ∑ i ∈ Finset.range (min m qs.length),
                ((a + 1 + i : ℕ) : ℝ) * f (n + 1 - (a + 1 + i)) =
              ∑ k ∈ Finset.range (min m qs.length),
                ((a + (k + 1) : ℕ) : ℝ) * f (n + 1 - (a + (k + 1))) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [show a + 1 + i = a + (i + 1) by omega]
        simp only [Nat.cast_mul]
        rw [htail, hq, hpow_fac, hsum_congr]
        push_cast; ring

private lemma scaledNatRev_spec (k num den : ℕ) (hden : den ≠ 0) (n : ℕ) :
    (scaledNatRev k num den n).length = n + 1 ∧
      ∀ j ≤ n, (listAtNat (scaledNatRev k num den n) j : ℝ) =
        (den : ℝ) ^ (n - j) * ((n - j)! : ℝ) *
          poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n - j) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    simp [scaledNatRev, listAtNat]
  | succ n ih =>
    rcases ih with ⟨hlen, hval⟩
    refine ⟨by simp [scaledNatRev, hlen], fun j hj ↦ ?_⟩
    rcases j with _ | j
    · simp only [scaledNatRev, listAtNat, Nat.sub_zero, Nat.cast_mul]
      have hp := natPrefixSum_take_eq n den (min k (n + 1))
        (poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ))) 1 1 1
        (scaledNatRev k num den n) le_rfl (by omega) (fun i hi ↦ by
          rw [hval i (by omega)]
          simp [show n + 1 - (1 + i) = n - i by omega])
      have htake : (scaledNatRev k num den n).take k =
          (scaledNatRev k num den n).take (min k (n + 1)) := by
        by_cases hkn : k ≤ n + 1
        · rw [min_eq_left hkn]
        · rw [min_eq_right (by omega), List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)]
      have hmin : min (min k (n + 1)) (scaledNatRev k num den n).length = min k (n + 1) := by
        rw [hlen, min_eq_left (min_le_right k (n + 1))]
      rw [htake, hp, hmin]
      have hsum :
          ∑ i ∈ Finset.range (min k (n + 1)),
              ((1 + i : ℕ) : ℝ) * poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ))
                (n + 1 - (1 + i)) =
            ∑ i ∈ Finset.Icc 1 (min k (n + 1)),
              (i : ℝ) * poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n + 1 - i) :=
        Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ Finset.mem_Icc.mpr (by have hi' := Finset.mem_range.mp hi; omega))
          (fun _ _ _ _ h ↦ by omega)
          (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have hi' := Finset.mem_Icc.mp hi; omega),
            by have hi' := Finset.mem_Icc.mp hi; omega⟩)
          (fun i _ ↦ by rw [show (1 + i : ℕ) = i + 1 by omega])
      have hrec := mul_poissonOrderScaledPMF_succ k ((num : ℝ) / (den : ℝ)) n
      have hden_ne : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden
      rw [hsum]
      simp only [Nat.cast_one, one_mul, Nat.add_sub_cancel]
      calc
        (num : ℝ) * ((den : ℝ) ^ n * (n ! : ℝ) *
            ∑ i ∈ Finset.Icc 1 (min k (n + 1)),
              (i : ℝ) * poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n + 1 - i))
            = (den : ℝ) ^ (n + 1) * (n ! : ℝ) *
                (((num : ℝ) / (den : ℝ)) * ∑ i ∈ Finset.Icc 1 (min k (n + 1)),
                  (i : ℝ) * poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n + 1 - i)) := by
              rw [pow_succ]; field_simp
        _ = (den : ℝ) ^ (n + 1) * (n ! : ℝ) *
              (((n + 1 : ℕ) : ℝ) * poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n + 1)) := by
              rw [hrec]
        _ = (den : ℝ) ^ (n + 1) * ((n + 1)! : ℝ) *
              poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n + 1) := by
              rw [Nat.factorial_succ, Nat.cast_mul]; ring
    · simpa [scaledNatRev, listAtNat, Nat.succ_sub_succ] using hval j (by omega)

private lemma poissonOrderScaledPMF_eq_listAtNat (k num den : ℕ) (hden : den ≠ 0) {n N : ℕ}
    (hn : n ≤ N) :
    (den : ℝ) ^ n * (n ! : ℝ) * poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) n =
      (listAtNat (scaledNatRev k num den N) (N - n) : ℝ) := by
  have h := (scaledNatRev_spec k num den hden N).2 (N - n) (Nat.sub_le N n)
  rw [show N - (N - n) = n by omega] at h
  exact h.symm

private lemma backwardDiff_two_neg_of_scaledNat {k num den n N : ℕ} (hden : den ≠ 0)
    (hn2 : 2 ≤ n) (hnN : n ≤ N)
    (hlt : listAtNat (scaledNatRev k num den N) (N - n) +
        den ^ 2 * n * (n - 1) * listAtNat (scaledNatRev k num den N) (N - (n - 2)) <
      2 * den * n * listAtNat (scaledNatRev k num den N) (N - (n - 1))) :
    poissonOrderBackwardDiff k ((num : ℝ) / (den : ℝ)) 2 n < 0 := by
  rw [poissonOrderBackwardDiff_two k _ hn2]
  have hltR : (listAtNat (scaledNatRev k num den N) (N - n) : ℝ) +
      (den : ℝ) ^ 2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
        (listAtNat (scaledNatRev k num den N) (N - (n - 2)) : ℝ) <
      2 * (den : ℝ) * (n : ℝ) *
        (listAtNat (scaledNatRev k num den N) (N - (n - 1)) : ℝ) := by
    exact_mod_cast hlt
  have h0 := poissonOrderScaledPMF_eq_listAtNat k num den hden hnN
  have h1 := poissonOrderScaledPMF_eq_listAtNat k num den hden (by omega : n - 1 ≤ N)
  have h2 := poissonOrderScaledPMF_eq_listAtNat k num den hden (by omega : n - 2 ≤ N)
  rw [← h0, ← h1, ← h2] at hltR
  have hpow1 : (den : ℝ) ^ n = (den : ℝ) * (den : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpow2 : (den : ℝ) ^ n = (den : ℝ) ^ 2 * (den : ℝ) ^ (n - 2) := by
    calc (den : ℝ) ^ n = (den : ℝ) ^ (2 + (n - 2)) := by congr 1; omega
      _ = (den : ℝ) ^ 2 * (den : ℝ) ^ (n - 2) := pow_add _ _ _
  have hfac1 : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [show (n - 1 + 1 : ℕ) = n by omega]
  have hfac2 : (n ! : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2)! : ℝ) := by
    rw [hfac1]; conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [show (n - 2 + 1 : ℕ) = n - 1 by omega]; ring
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
  have hpos : (0 : ℝ) < (den : ℝ) ^ n * (n ! : ℝ) := by positivity
  have hmul : (den : ℝ) ^ n * (n ! : ℝ) * (poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) n -
      2 * poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n - 1) +
      poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n - 2)) < 0 := by
    linarith [show (den : ℝ) ^ n * (n ! : ℝ) *
        poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n - 2) =
        (den : ℝ) ^ 2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
          ((den : ℝ) ^ (n - 2) * ((n - 2)! : ℝ) *
            poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n - 2)) by
          rw [hpow2, hfac2]; ring,
      show 2 * ((den : ℝ) ^ n * (n ! : ℝ) *
          poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n - 1)) =
        2 * (den : ℝ) * (n : ℝ) * ((den : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) *
          poissonOrderScaledPMF k ((num : ℝ) / (den : ℝ)) (n - 1)) by
          rw [hpow1, hfac1]; ring]
  exact neg_of_mul_neg_right hmul hpos.le

/-- At `k = 10` and `r = 1 / 5`, `n ↦ h_10(n; 1 / 5)` is strictly decreasing on `[11, 20]`. -/
theorem poissonOrderScaledPMF_ten_one_fifth_strictAntiOn :
    StrictAntiOn (poissonOrderScaledPMF 10 (1 / 5)) (Set.Icc 11 20) := by
  refine strictAntiOn_Icc_of_succ_lt fun n hn1 hn2 ↦ ?_
  have hdec : listAtNat (scaledNatRev 10 1 5 20) (20 - (n + 1)) <
      5 * (n + 1) * listAtNat (scaledNatRev 10 1 5 20) (20 - n) :=
    (by decide : ∀ n ∈ Finset.Icc 11 19,
      listAtNat (scaledNatRev 10 1 5 20) (20 - (n + 1)) <
        5 * (n + 1) * listAtNat (scaledNatRev 10 1 5 20) (20 - n)) n
      (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
  have hdecR : (listAtNat (scaledNatRev 10 1 5 20) (20 - (n + 1)) : ℝ) <
      (5 : ℝ) * ((n : ℝ) + 1) * (listAtNat (scaledNatRev 10 1 5 20) (20 - n) : ℝ) := by
    exact_mod_cast hdec
  have h1 := poissonOrderScaledPMF_eq_listAtNat 10 1 5 (by decide) (by omega : n + 1 ≤ 20)
  have h0 := poissonOrderScaledPMF_eq_listAtNat 10 1 5 (by decide) (by omega : n ≤ 20)
  norm_num at h1 h0
  rw [show 20 - (n + 1) = 19 - n by omega] at hdecR
  rw [← h1, ← h0, pow_succ', Nat.factorial_succ, Nat.cast_mul] at hdecR
  have hpos : (0 : ℝ) < (5 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (n ! : ℝ)) := by positivity
  have hmul : (5 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (n ! : ℝ)) *
      poissonOrderScaledPMF 10 (1 / 5) (n + 1) <
      (5 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (n ! : ℝ)) *
        poissonOrderScaledPMF 10 (1 / 5) n := by
    rw [pow_succ']; push_cast at hdecR ⊢; linarith
  exact (mul_lt_mul_iff_right₀ hpos).mp hmul

/-- At `k = 10` and `r = 1 / 5`, all second backward finite differences on `[13, 20]` are
strictly negative (concave on `[11, 20]`). -/
theorem poissonOrderBackwardDiff_two_ten_one_fifth_neg :
    ∀ n : ℕ, 13 ≤ n → n ≤ 20 → poissonOrderBackwardDiff 10 (1 / 5) 2 n < 0 := by
  intro n hn1 hn2
  simpa [show ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 1 / 5 by norm_num] using
    backwardDiff_two_neg_of_scaledNat (k := 10) (num := 1) (den := 5) (by decide)
      (by omega : 2 ≤ n) hn2
      ((by decide : ∀ n ∈ Finset.Icc 13 20,
        listAtNat (scaledNatRev 10 1 5 20) (20 - n) +
          5 ^ 2 * n * (n - 1) * listAtNat (scaledNatRev 10 1 5 20) (20 - (n - 2)) <
          2 * 5 * n * listAtNat (scaledNatRev 10 1 5 20) (20 - (n - 1))) n
        (Finset.mem_Icc.mpr ⟨hn1, hn2⟩))

/-- At `k = 10` and `r = 3 / 10`, all second backward finite differences on `[13, 20]` are
strictly negative (concave on `[11, 20]`). -/
theorem poissonOrderBackwardDiff_two_ten_three_tenths_neg :
    ∀ n : ℕ, 13 ≤ n → n ≤ 20 → poissonOrderBackwardDiff 10 (3 / 10) 2 n < 0 := by
  intro n hn1 hn2
  simpa [show ((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = 3 / 10 by norm_num] using
    backwardDiff_two_neg_of_scaledNat (k := 10) (num := 3) (den := 10) (by decide)
      (by omega : 2 ≤ n) hn2
      ((by decide : ∀ n ∈ Finset.Icc 13 20,
        listAtNat (scaledNatRev 10 3 10 20) (20 - n) +
          10 ^ 2 * n * (n - 1) * listAtNat (scaledNatRev 10 3 10 20) (20 - (n - 2)) <
          2 * 10 * n * listAtNat (scaledNatRev 10 3 10 20) (20 - (n - 1))) n
        (Finset.mem_Icc.mpr ⟨hn1, hn2⟩))

/-- At `k = 10` and `r = 3 / 10`, `n ↦ h_10(n; 3 / 10)` is non-monotonic on `[11, 20]` with a
local peak at `n = 15`: `h_10(14; 3 / 10) < h_10(15; 3 / 10)` and
`h_10(16; 3 / 10) < h_10(15; 3 / 10)`. -/
theorem poissonOrderScaledPMF_ten_three_tenths_local_peak :
    poissonOrderScaledPMF 10 (3 / 10) 14 < poissonOrderScaledPMF 10 (3 / 10) 15 ∧
      poissonOrderScaledPMF 10 (3 / 10) 16 < poissonOrderScaledPMF 10 (3 / 10) 15 := by
  have h14 := poissonOrderScaledPMF_eq_listAtNat 10 3 10 (by decide) (by omega : 14 ≤ 20)
  have h15 := poissonOrderScaledPMF_eq_listAtNat 10 3 10 (by decide) (by omega : 15 ≤ 20)
  have h16 := poissonOrderScaledPMF_eq_listAtNat 10 3 10 (by decide) (by omega : 16 ≤ 20)
  norm_num at h14 h15 h16
  have hlt1R : (10 : ℝ) * 15 * (listAtNat (scaledNatRev 10 3 10 20) (20 - 14) : ℝ) <
      (listAtNat (scaledNatRev 10 3 10 20) (20 - 15) : ℝ) := by
    exact_mod_cast (by decide :
      10 * 15 * listAtNat (scaledNatRev 10 3 10 20) (20 - 14) <
        listAtNat (scaledNatRev 10 3 10 20) (20 - 15))
  have hlt2R : (listAtNat (scaledNatRev 10 3 10 20) (20 - 16) : ℝ) <
      (10 : ℝ) * 16 * (listAtNat (scaledNatRev 10 3 10 20) (20 - 15) : ℝ) := by
    exact_mod_cast (by decide :
      listAtNat (scaledNatRev 10 3 10 20) (20 - 16) <
        10 * 16 * listAtNat (scaledNatRev 10 3 10 20) (20 - 15))
  rw [← h14, ← h15] at hlt1R
  rw [← h15, ← h16] at hlt2R
  have hpos15 : (0 : ℝ) < (10 : ℝ) ^ 15 * ((15)! : ℝ) := by positivity
  have hpos16 : (0 : ℝ) < (10 : ℝ) ^ 16 * ((16)! : ℝ) := by positivity
  have hpow15 : (10 : ℝ) ^ 15 = 10 * (10 : ℝ) ^ 14 := by norm_num
  have hfac15 : ((15)! : ℝ) = 15 * ((14)! : ℝ) := by
    rw [show (15 : ℕ) = 14 + 1 by rfl, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hpow16 : (10 : ℝ) ^ 16 = 10 * (10 : ℝ) ^ 15 := by norm_num
  have hfac16 : ((16)! : ℝ) = 16 * ((15)! : ℝ) := by
    rw [show (16 : ℕ) = 15 + 1 by rfl, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  refine ⟨(mul_lt_mul_iff_right₀ hpos15).mp (by rw [hpow15, hfac15] at *; linarith),
    (mul_lt_mul_iff_right₀ hpos16).mp (by rw [hpow16, hfac16] at *; linarith)⟩

end Papers.arxiv_2310_05671
