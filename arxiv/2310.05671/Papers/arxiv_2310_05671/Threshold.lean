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

public import Papers.arxiv_2310_05671.FirstBlock
public import Papers.arxiv_2310_05671.SecondBlock

/-!
# Exact Monotonicity Threshold, Second-Block Concavity, and Rational Bounds

Completes Sections 4 and 5 of S. R. Mane's preprint *Convexity and monotonicity of the probability
mass function of the Poisson distribution of order $k$*
(`CC23_8.tex`, arXiv:2310.05671, dated 2023-10-09), proving
unconditionally under standard Lean axioms:

- First-pair decrease `h_k(k + 1; r) < h_k(k; r)` for `k ≥ 2` and second-block concavity
  `Δ_2(n) < 0` on `k + 3 ≤ n ≤ 2 * k` for `k ≥ 3` throughout `0 < r ≤ λ_{k+1,k+2}`.
- Unconditional proof of the exact decreasing-tail threshold conjecture: `λ_k^{\mathrm{dec}} =
  λ_{k+1,k+2}`, equivalence of strict decrease on `n ≥ k` with `r < λ_{k+1,k+2}`, sufficiency of
  `h_k(k + 2; r) < h_k(k + 1; r)`, and the critical boundary behavior at `r = λ_{k+1,k+2}`.
- The global upper bound `λ_k^{\mathrm{dec}} < 4 / (k + 1)` and the Section 5 sufficient-not-
  necessary lower bound `9 / (4 * k - 1) < λ_{k+1,k+2}` together with failure of monotonicity at
  `9.05 / (4 * k - 1)` for all `k ≥ 2`, plus Table 1 rational brackets for `2 ≤ k ≤ 10`.

## Main declarations

- **First-pair and second-block concavity up to `λ_{k+1,k+2}`**:
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_succ_lt_at_k_of_le_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_two_secondBlock_neg_of_le_adjRoot`.
- **Exact decreasing-tail threshold and boundary behavior**:
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_strictAntiOn_Icc_of_lt_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_strictAnti_Ici_iff_lt_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_strictAnti_Ici_iff_lt_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderDecSup_eq_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_strictAnti_Ici_of_add_two_lt_add_one`,
  `Papers.arxiv_2310_05671.ConjectureUpboundMonotoneDecrease`,
  `Papers.arxiv_2310_05671.conjectureUpboundMonotoneDecrease`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_at_adjRoot_eq`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_at_adjRoot_strictAnti_tail`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_at_adjRoot_strictAnti_tail`.
- **Upper bound `4 / (k + 1)`**:
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_lt_four_div_succ`,
  `Papers.arxiv_2310_05671.poissonOrderDecSup_lt_four_div_succ`.
- **Sufficient bound `9 / (4k - 1)`, failure at `9.05 / (4k - 1)`, and Table 1 brackets**:
  `Papers.arxiv_2310_05671.nine_div_four_mul_sub_one_lt_adjRoot`,
  `Papers.arxiv_2310_05671.nine_div_four_mul_sub_one_lt_decSup`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_strictAnti_Ici_of_lt_nine_div`,
  `Papers.arxiv_2310_05671.ConjectureSuffNotNecUpboundMonotoneDecrease`,
  `Papers.arxiv_2310_05671.conjectureSuffNotNecUpboundMonotoneDecrease`,
  `Papers.arxiv_2310_05671.adjRoot_lt_905_div_four_mul_sub_one`,
  `Papers.arxiv_2310_05671.not_poissonOrderPMF_anti_at_905_div`,
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_table_bounds_le_ten`.

## Source correspondence

- `CC23_8.tex` (arXiv:2310.05671, dated 2023-10-09):
  - Lines 617–618, 711:
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_strictAnti_Ici_of_add_two_lt_add_one`.
  - Conjecture 4.3 and eq. (4.10) (`CC23_8.tex:725-734`):
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_strictAntiOn_Icc_of_lt_adjRoot`,
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_strictAnti_Ici_iff_lt_adjRoot`,
    `Papers.arxiv_2310_05671.poissonOrderPMF_strictAnti_Ici_iff_lt_adjRoot`,
    `Papers.arxiv_2310_05671.poissonOrderDecSup_eq_adjRoot`,
    `Papers.arxiv_2310_05671.ConjectureUpboundMonotoneDecrease`,
    `Papers.arxiv_2310_05671.conjectureUpboundMonotoneDecrease`.
  - Lines 742–755 (Remark 4.5 generalized to `k ≥ 2`):
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_at_adjRoot_eq`,
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_at_adjRoot_strictAnti_tail`,
    `Papers.arxiv_2310_05671.poissonOrderPMF_at_adjRoot_strictAnti_tail`.
  - Proposition 4.7 and eq. (4.13) (`CC23_8.tex:788-796`):
    `Papers.arxiv_2310_05671.poissonOrderAdjRoot_lt_four_div_succ`,
    `Papers.arxiv_2310_05671.poissonOrderDecSup_lt_four_div_succ`.
  - Conjecture 5.1 and eq. (5.2) (`CC23_8.tex:842-851`):
    `Papers.arxiv_2310_05671.nine_div_four_mul_sub_one_lt_adjRoot`,
    `Papers.arxiv_2310_05671.nine_div_four_mul_sub_one_lt_decSup`,
    `Papers.arxiv_2310_05671.poissonOrderPMF_strictAnti_Ici_of_lt_nine_div`,
    `Papers.arxiv_2310_05671.ConjectureSuffNotNecUpboundMonotoneDecrease`,
    `Papers.arxiv_2310_05671.conjectureSuffNotNecUpboundMonotoneDecrease`.
  - Line 853 (Remark 5.2): `Papers.arxiv_2310_05671.adjRoot_lt_905_div_four_mul_sub_one`,
    `Papers.arxiv_2310_05671.not_poissonOrderPMF_anti_at_905_div`.
  - Table 1 (`CC23_8.tex:928-951`):
    `Papers.arxiv_2310_05671.poissonOrderAdjRoot_table_bounds_le_ten`.

## Formalization Notes

None beyond those already recorded in `Defs.lean`, `FirstBlock.lean`, `SecondBlock.lean`, and
`Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Nat NNReal

namespace Papers.arxiv_2310_05671

/-! ### Private combinatorial, geometric-tail, and inductive helpers -/

private lemma sum_range_pow_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction N with
  | zero => simp [hq1.le]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    calc
      (∑ x ∈ Finset.range N, q ^ (x + 1)) + q ^ 0
          = q * (∑ x ∈ Finset.range N, q ^ x) + 1 := by simp [pow_succ', Finset.mul_sum]
      _ ≤ q * (1 / (1 - q)) + 1 := by gcongr
      _ = 1 / (1 - q) := by field_simp; ring

private lemma sum_Ico_le_div_one_sub_of_ratio {a : ℕ → ℝ} {m₀ M : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ha0 : 0 ≤ a m₀)
    (hstep : ∀ m : ℕ, m₀ ≤ m → a (m + 1) ≤ q * a m) :
    ∑ m ∈ Finset.Ico m₀ M, a m ≤ a m₀ / (1 - q) := by
  by_cases hM : M ≤ m₀
  · rw [Finset.Ico_eq_empty (not_lt.mpr hM), Finset.sum_empty]
    exact div_nonneg ha0 (sub_pos.mpr hq1).le
  · have hbound : ∀ j : ℕ, a (m₀ + j) ≤ a m₀ * q ^ j := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc, pow_succ]
        calc
          a (m₀ + j + 1) ≤ q * a (m₀ + j) := hstep (m₀ + j) (Nat.le_add_right m₀ j)
          _ ≤ q * (a m₀ * q ^ j) := mul_le_mul_of_nonneg_left ih hq0
          _ = a m₀ * (q ^ j * q) := by ring
    have hshift : ∑ m ∈ Finset.Ico m₀ M, a m = ∑ j ∈ Finset.range (M - m₀), a (m₀ + j) :=
      Finset.sum_bij (fun m _ ↦ m - m₀)
        (fun m hm ↦ Finset.mem_range.mpr (by have hm' := Finset.mem_Ico.mp hm; omega))
        (fun a ha b hb _ ↦ by
          have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega)
        (fun j hj ↦ ⟨m₀ + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
          have hj' := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun m hm ↦ by have hm' := Finset.mem_Ico.mp hm; rw [Nat.add_sub_cancel' hm'.1])
    rw [hshift]
    calc
      ∑ j ∈ Finset.range (M - m₀), a (m₀ + j)
          ≤ ∑ j ∈ Finset.range (M - m₀), a m₀ * q ^ j := Finset.sum_le_sum fun j _ ↦ hbound j
      _ = a m₀ * ∑ j ∈ Finset.range (M - m₀), q ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ a m₀ * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hq0 hq1 _) ha0
      _ = a m₀ / (1 - q) := by ring

private lemma sum_Ico_pow_div_factorial_prod_le {c q B : ℝ} {d m₀ M : ℕ}
    (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hratio : c / (((m₀ : ℝ) + 1) * ((m₀ : ℝ) + (d : ℝ) + 1)) ≤ q)
    (hB : (c ^ m₀ / ((m₀ ! : ℝ) * ((m₀ + d)! : ℝ))) / (1 - q) ≤ B) :
    ∑ m ∈ Finset.Ico m₀ M, c ^ m / ((m ! : ℝ) * ((m + d)! : ℝ)) ≤ B := by
  refine (sum_Ico_le_div_one_sub_of_ratio hq0 hq1 (by positivity) fun m hm ↦ ?_).trans hB
  have hm_real : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_le : (((m₀ : ℝ) + 1) * ((m₀ : ℝ) + (d : ℝ) + 1)) ≤
      (((m : ℝ) + 1) * ((m : ℝ) + (d : ℝ) + 1)) := by nlinarith
  have hstep_ratio : c / (((m : ℝ) + 1) * ((m : ℝ) + (d : ℝ) + 1)) ≤ q :=
    (div_le_div_of_nonneg_left hc (by positivity) hden_le).trans hratio
  have hfac1 : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hfac2 : ((m + 1 + d)! : ℝ) = ((m : ℝ) + (d : ℝ) + 1) * ((m + d)! : ℝ) := by
    rw [show m + 1 + d = (m + d) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring
  rw [pow_succ', hfac1, hfac2]
  have : (c * c ^ m) / (((m : ℝ) + 1) * (m ! : ℝ) * (((m : ℝ) + (d : ℝ) + 1) *
      ((m + d)! : ℝ))) = (c / (((m : ℝ) + 1) * ((m : ℝ) + (d : ℝ) + 1))) *
      (c ^ m / ((m ! : ℝ) * ((m + d)! : ℝ))) := by
    have hmf : (m ! : ℝ) ≠ 0 := by positivity
    have hmdf : ((m + d)! : ℝ) ≠ 0 := by positivity
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmd1 : (m : ℝ) + (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right hstep_ratio (by positivity)

private lemma choose_mul_factorial_le_of_base {N j₀ j : ℕ} {A B : ℝ} (hjj : j₀ ≤ j)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hNB : (N : ℝ) - (j₀ : ℝ) ≤ B)
    (hbase : (N.choose j₀ : ℝ) * (j₀ ! : ℝ) ≤ A) :
    (N.choose j : ℝ) * (j ! : ℝ) ≤ A * B ^ (j - j₀) := by
  induction j, hjj using Nat.le_induction with
  | base => simpa only [Nat.sub_self, pow_zero, mul_one] using hbase
  | succ m hm ih =>
    by_cases hmN : m < N
    · have hrec : N.choose (m + 1) * (m + 1)! = N.choose m * m ! * (N - m) := by
        have hch := Nat.choose_succ_right_eq N m
        rw [Nat.factorial_succ]; nlinarith [hch]
      have hrecR : (N.choose (m + 1) : ℝ) * ((m + 1)! : ℝ) =
          ((N.choose m : ℝ) * (m ! : ℝ)) * ((N : ℝ) - (m : ℝ)) := by
        have hcast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := by zify [hmN.le]
        rw [← hcast]; exact_mod_cast hrec
      have hm' : (j₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmN' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN.le
      rw [hrecR, show m + 1 - j₀ = (m - j₀) + 1 by omega, pow_succ]
      exact (mul_le_mul ih (by linarith) (by linarith) (by positivity)).trans_eq (by
        ring : (A * B ^ (m - j₀)) * B = A * (B ^ (m - j₀) * B))
    · rw [Nat.choose_eq_zero_of_lt (by omega : N < m + 1), Nat.cast_zero, zero_mul]; positivity

private lemma choose_mul_pow_div_factorial_le {N j d : ℕ} {r c K : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ c / K) (hK : 0 < K) (hNK : (N : ℝ) ≤ K) :
    (N.choose j : ℝ) * r ^ j / ((j + d)! : ℝ) ≤ c ^ j / ((j ! : ℝ) * ((j + d)! : ℝ)) := by
  have hch := choose_mul_factorial_le_of_base (N := N) (j₀ := 0) (j := j) (A := 1) (B := K)
    (Nat.zero_le _) zero_le_one hK.le (by simpa using hNK) (by simp)
  simp only [Nat.sub_zero, one_mul] at hch
  have hch_div : (N.choose j : ℝ) ≤ K ^ j / (j ! : ℝ) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (j ! : ℝ))).mpr hch
  have hcomb : (N.choose j : ℝ) * r ^ j ≤ c ^ j / (j ! : ℝ) := by
    calc
      (N.choose j : ℝ) * r ^ j ≤ (K ^ j / (j ! : ℝ)) * (c / K) ^ j :=
        mul_le_mul hch_div (pow_le_pow_left₀ hr0 hr j) (pow_nonneg hr0 j) (by positivity)
      _ = c ^ j / (j ! : ℝ) := by
        have hKj : K ^ j ≠ 0 := pow_ne_zero j hK.ne'
        rw [div_pow]; field_simp
  exact (div_le_div_of_nonneg_right hcomb (by positivity)).trans_eq (div_div _ _ _)

private lemma choose_two_cast {k : ℕ} (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hnat : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by zify [hk]
  have hreal : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rw [← hsub]; exact_mod_cast hnat
  linarith

private lemma choose_three_cast {k : ℕ} (hk : 2 ≤ k) :
    (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
  have h3 : 3 * k.choose 3 = (k - 2) * k.choose 2 := by
    simpa [mul_comm] using Nat.choose_succ_right_eq k 2
  have h2 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hnat : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by nlinarith
  have hs1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by zify [show 1 ≤ k by omega]
  have hs2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by zify [hk]
  have hreal : (6 : ℝ) * (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    rw [← hs1, ← hs2]; exact_mod_cast hnat
  linarith

private lemma choose_four_cast {k : ℕ} (hk : 3 ≤ k) :
    (k.choose 4 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 := by
  have h4 : 4 * k.choose 4 = (k - 3) * k.choose 3 := by
    simpa [mul_comm] using Nat.choose_succ_right_eq k 3
  have hs3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by zify [hk]
  have h4r : (4 : ℝ) * (k.choose 4 : ℝ) = ((k : ℝ) - 3) * (k.choose 3 : ℝ) := by
    rw [← hs3]; exact_mod_cast h4
  rw [choose_three_cast (by omega)] at h4r; linarith

private lemma scaledPMF_succ_at_k_sub {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    poissonOrderScaledPMF k r (k + 1) - poissonOrderScaledPMF k r k =
      -r + ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose (m - 1) : ℝ) * r ^ (m + 1) / ((m + 1)! : ℝ) := by
  rw [poissonOrderScaledPMF_secondBlock_eq hk r le_rfl (by omega : k + 1 ≤ 2 * k + 1),
    poissonOrderScaledPMF_eq_sum_of_le hk r hk le_rfl, show k + 1 - k - 1 = 0 by omega,
    show Finset.Icc 0 0 = {0} from by decide, Finset.sum_singleton]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero, div_one,
    Nat.add_sub_cancel]
  have hdiff :
      (∑ j ∈ Finset.Icc 1 (k + 1), (k.choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ)) -
          (∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ)) =
        ∑ j ∈ Finset.Icc 2 (k + 1), ((k - 1).choose (j - 2) : ℝ) * r ^ j / (j ! : ℝ) := by
    rw [show Finset.Icc 1 (k + 1) = Finset.Ico 1 (k + 2) from rfl,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), show k + 1 - 1 = k by omega,
      Nat.choose_self, Nat.cast_one, one_mul, show Finset.Ico 1 (k + 1) = Finset.Icc 1 k from rfl,
      add_sub_right_comm, ← Finset.sum_sub_distrib,
      show Finset.Icc 1 k = Finset.Ico 1 (k + 1) from rfl,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_one, one_mul,
      Nat.factorial_one, div_one, sub_self, zero_add]
    have hmid :
        ∑ j ∈ Finset.Ico 2 (k + 1), ((k.choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ) -
            ((k - 1).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ)) =
          ∑ j ∈ Finset.Ico 2 (k + 1), ((k - 1).choose (j - 2) : ℝ) * r ^ j / (j ! : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      have hch : k.choose (j - 1) = (k - 1).choose (j - 2) + (k - 1).choose (j - 1) := by
        have h := Nat.choose_succ_succ (k - 1) (j - 2)
        rwa [show (k - 1).succ = k by omega, show (j - 2).succ = j - 1 by omega] at h
      rw [hch, Nat.cast_add]; ring
    rw [hmid, add_comm, show Finset.Icc 2 (k + 1) = Finset.Ico 2 (k + 2) from rfl,
      Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), show k + 1 - 2 = k - 1 by omega,
      Nat.choose_self, Nat.cast_one, one_mul, add_comm]
  rw [show ∑ j ∈ Finset.Icc 2 (k + 1), ((k - 1).choose (j - 2) : ℝ) * r ^ j / (j ! : ℝ) =
      ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose (m - 1) : ℝ) * r ^ (m + 1) / ((m + 1)! : ℝ) from
    Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_Icc.mpr (by have hj' := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb _ ↦ by
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr (by
        have hm' := Finset.mem_Icc.mp hm; omega), by omega⟩)
      (fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp hj
        rw [show j - 1 - 1 = j - 2 by omega, show j - 1 + 1 = j by omega])] at hdiff
  linarith

private lemma eval_poissonOrderAdjPoly_eq_sum_Icc (k : ℕ) (r : ℝ) :
    (poissonOrderAdjPoly k).eval r =
      (-1 / 2 : ℝ) + ∑ m ∈ Finset.Icc 1 k, ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * r ^ m := by
  rw [poissonOrderAdjPoly_def, Polynomial.eval_finsetSum, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  simp only [↓reduceIte, Polynomial.eval_C]; congr 1
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [ite_eq_right (Nat.ne_of_gt (Finset.mem_Ico.mp hm).1)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma eval_poissonOrderAdjPoly_split_three {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    (poissonOrderAdjPoly k).eval r =
      -1 / 2 + (k : ℝ) * r / 6 + (k.choose 2 : ℝ) * r ^ 2 / 24 +
        ∑ m ∈ Finset.Ico 3 (k + 1), ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * r ^ m := by
  rw [eval_poissonOrderAdjPoly_eq_sum_Icc,
    show Finset.Icc 1 k = Finset.Ico 1 (k + 1) from rfl,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k + 1)]
  simp only [Nat.choose_one_right, pow_one, show ((1 + 2)! : ℝ) = 6 by norm_num,
    show ((2 + 2)! : ℝ) = 24 by norm_num]
  ring

private lemma eval_poissonOrderAdjPoly_ge_partial {k M : ℕ} (hMk : M ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (-1 / 2 : ℝ) + ∑ m ∈ Finset.Icc 1 M, ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m ≤
      (poissonOrderAdjPoly k).eval x := by
  rw [eval_poissonOrderAdjPoly_eq_sum_Icc]
  gcongr

private lemma scaledPMF_succ_lt_of_antitone_and_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {r : ℝ} (hr : 0 < r)
    (hanti : AntitoneOn (poissonOrderScaledPMF k r) (Set.Icc (n - k) n))
    (hlt : poissonOrderScaledPMF k r n < poissonOrderScaledPMF k r (n - k)) :
    poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n := by
  set h := poissonOrderScaledPMF k r
  have hrec1 := mul_poissonOrderScaledPMF_succ k r n
  have hrec0 := mul_poissonOrderScaledPMF_succ k r (n - 1)
  rw [show n - 1 + 1 = n by omega, min_eq_left (by omega : k ≤ n)] at hrec0
  rw [min_eq_left (by omega : k ≤ n + 1)] at hrec1
  have hsplit1 : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * h (n + 1 - j) =
      ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) * h (n - i) :=
    Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb _ ↦ by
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
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    linarith
  have hsum_neg : ∑ j ∈ Finset.range k, (h (n - j) - h (n - k)) < 0 :=
    Finset.sum_lt_sum (fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      exact sub_nonpos.mpr (hanti ⟨le_rfl, by omega⟩ ⟨by omega, Nat.sub_le n j⟩ (by omega)))
      ⟨0, Finset.mem_range.mpr (by omega), by simpa only [Nat.sub_zero] using sub_neg.mpr hlt⟩
      |>.trans_eq (by simp)
  have hdiff_neg : ((n + 1 : ℕ) : ℝ) * h (n + 1) - (n : ℝ) * h n < 0 :=
    hdiff ▸ mul_neg_of_pos_of_neg hr hsum_neg
  have hp_pos : 0 < h n := poissonOrderScaledPMF_pos (by omega) hr n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 1) * (h (n + 1) - h n) < 0 := by push_cast at hdiff_neg; linarith
  exact sub_neg.mp (neg_of_mul_neg_right hmul hn_pos.le)

private lemma secondBlock_strictAnti_of_concave {k n₀ : ℕ} {r : ℝ}
    (hfirst : poissonOrderScaledPMF k r (n₀ + 1) < poissonOrderScaledPMF k r n₀)
    (hconc : ∀ n : ℕ, n₀ + 2 ≤ n → n ≤ 2 * k → poissonOrderBackwardDiff k r 2 n < 0) :
    ∀ n : ℕ, n₀ ≤ n → n < 2 * k →
      poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n := by
  intro n hn1 hn2
  induction n, hn1 using Nat.le_induction with
  | base => exact hfirst
  | succ m hm ih =>
    have hm1 : poissonOrderScaledPMF k r (m + 1) < poissonOrderScaledPMF k r m := ih (by omega)
    have h2 : poissonOrderBackwardDiff k r 2 (m + 2) < 0 := hconc (m + 2) (by omega) (by omega)
    rw [poissonOrderBackwardDiff_two k r (by omega : 2 ≤ m + 2),
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at h2
    linarith

/-! ### First-pair decrease and second-block concavity for `0 < r ≤ λ_{k+1,k+2}` -/

/-- For every `k ≥ 2` and `0 < r ≤ λ_{k+1,k+2}`, `h_k(k + 1; r) < h_k(k; r)`. -/
theorem poissonOrderScaledPMF_succ_lt_at_k_of_le_adjRoot {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ poissonOrderAdjRoot k (by omega)) :
    poissonOrderScaledPMF k r (k + 1) < poissonOrderScaledPMF k r k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hr_lt : r < 13 / 10 := hr.trans_lt poissonOrderAdjRoot_two_lt_thirteen_tenths
    rw [poissonOrderScaledPMF_two_three, poissonOrderScaledPMF_two_two]
    have hfac : r ^ 3 / 6 + r ^ 2 - (r ^ 2 / 2 + r) = r * (r ^ 2 / 6 + r / 2 - 1) := by ring
    have hneg : r ^ 2 / 6 + r / 2 - 1 < 0 := by nlinarith
    exact sub_neg.mp (hfac ▸ mul_neg_of_pos_of_neg hr0 hneg)
  · have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hr_lt : r < 5 / (2 * (k : ℝ)) := hr.trans_lt (poissonOrderAdjRoot_lt_five_div_two_mul hk3)
    let b : ℕ → ℝ := fun m ↦ (5 / 2 : ℝ) ^ m / (((m - 1)! : ℝ) * ((m + 1)! : ℝ))
    have hterm_le (m : ℕ) (hm1 : 1 ≤ m) :
        ((k - 1).choose (m - 1) : ℝ) * r ^ m / ((m + 1)! : ℝ) ≤ b m / (k : ℝ) := by
      have hbound := choose_mul_pow_div_factorial_le (N := k - 1) (j := m - 1) (d := 2)
        (c := 5 / 2) (K := (k : ℝ)) hr0.le
        (by rw [show (5 / 2 : ℝ) / (k : ℝ) = 5 / (2 * (k : ℝ)) by ring]; exact hr_lt.le)
        hk_pos (by exact_mod_cast Nat.sub_le k 1)
      rw [show m - 1 + 2 = m + 1 by omega] at hbound
      have hrm : r ^ m = r * r ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
      calc
        ((k - 1).choose (m - 1) : ℝ) * r ^ m / ((m + 1)! : ℝ)
            = r * (((k - 1).choose (m - 1) : ℝ) * r ^ (m - 1) / ((m + 1)! : ℝ)) := by rw [hrm]; ring
        _ ≤ (5 / (2 * (k : ℝ))) * ((5 / 2 : ℝ) ^ (m - 1) / (((m - 1)! : ℝ) * ((m + 1)! : ℝ))) :=
          mul_le_mul hr_lt.le hbound (by positivity) (by positivity)
        _ = b m / (k : ℝ) := by
          dsimp only [b]; rw [show (5 / 2 : ℝ) ^ m = (5 / 2 : ℝ) * (5 / 2 : ℝ) ^ (m - 1) by
            rw [← pow_succ', show m - 1 + 1 = m by omega]]; ring
    have htail_le : ∑ m ∈ Finset.Ico 3 (k + 1), b m ≤ 25 / 64 := by
      have hshift : ∑ m ∈ Finset.Ico 3 (k + 1), b m =
          (5 / 2 : ℝ) * ∑ j ∈ Finset.Ico 2 k, (5 / 2 : ℝ) ^ j / ((j ! : ℝ) * ((j + 2)! : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_bij (fun m _ ↦ m - 1)
          (fun m hm ↦ Finset.mem_Ico.mpr (by have hm' := Finset.mem_Ico.mp hm; omega))
          (fun a ha b hb _ ↦ by
            have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr (by
            have hj' := Finset.mem_Ico.mp hj; omega), by omega⟩)
          (fun m hm ↦ by
            have hm' := Finset.mem_Ico.mp hm; dsimp only [b]
            rw [show m - 1 + 2 = m + 1 by omega, show (5 / 2 : ℝ) ^ m = (5 / 2 : ℝ) *
              (5 / 2 : ℝ) ^ (m - 1) by rw [← pow_succ', show m - 1 + 1 = m by omega]]; ring)
      have hgeo := sum_Ico_pow_div_factorial_prod_le (c := 5 / 2) (q := 1 / 6) (B := 5 / 32)
        (d := 2) (m₀ := 2) (M := k) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
      rw [hshift]; linarith
    have hid := scaledPMF_succ_at_k_sub hk1 r
    have hfactor :
        ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose (m - 1) : ℝ) * r ^ (m + 1) / ((m + 1)! : ℝ) =
          r * ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose (m - 1) : ℝ) * r ^ m / ((m + 1)! : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']; ring
    have hsum_le :
        ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose (m - 1) : ℝ) * r ^ m / ((m + 1)! : ℝ) ≤
          515 / (192 * (k : ℝ)) := by
      have hb1 : b 1 = 5 / 4 := by dsimp [b]; norm_num [Nat.factorial]
      have hb2 : b 2 = 25 / 24 := by dsimp [b]; norm_num [Nat.factorial]
      calc
        ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose (m - 1) : ℝ) * r ^ m / ((m + 1)! : ℝ)
            ≤ (∑ m ∈ Finset.Ico 1 (k + 1), b m) / (k : ℝ) := by
          rw [Finset.sum_div]; exact Finset.sum_le_sum fun m hm ↦
            hterm_le m (Finset.mem_Icc.mp hm).1
        _ = (b 1 + b 2 + ∑ m ∈ Finset.Ico 3 (k + 1), b m) / (k : ℝ) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1),
            Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k + 1)]; ring
        _ ≤ (5 / 4 + 25 / 24 + 25 / 64) / (k : ℝ) := by
          rw [hb1, hb2]; exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
        _ = 515 / (192 * (k : ℝ)) := by ring
    have h515 : 515 / (192 * (k : ℝ)) ≤ 515 / 576 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hsub_neg : poissonOrderScaledPMF k r (k + 1) - poissonOrderScaledPMF k r k < 0 := by
      rw [hid, hfactor, show -r + r * ∑ m ∈ Finset.Icc 1 k,
            ((k - 1).choose (m - 1) : ℝ) * r ^ m / ((m + 1)! : ℝ) =
          r * (-1 + ∑ m ∈ Finset.Icc 1 k,
            ((k - 1).choose (m - 1) : ℝ) * r ^ m / ((m + 1)! : ℝ)) by ring]
      exact mul_neg_of_pos_of_neg hr0 (by linarith)
    exact sub_neg.mp hsub_neg

/-- For every `k ≥ 3`, `k + 3 ≤ n ≤ 2 * k`, and `0 < r ≤ λ_{k+1,k+2}`, the second backward
finite difference `Δ_2(n)` is strictly negative (second-block concavity). -/
theorem poissonOrderBackwardDiff_two_secondBlock_neg_of_le_adjRoot {k n : ℕ} (hk : 3 ≤ k)
    (hn1 : k + 3 ≤ n) (hn2 : n ≤ 2 * k) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ poissonOrderAdjRoot k (by omega)) :
    poissonOrderBackwardDiff k r 2 n < 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hr_lt : r < 5 / (2 * (k : ℝ)) := hr.trans_lt (poissonOrderAdjRoot_lt_five_div_two_mul hk)
  have hexp := poissonOrderBackwardDiff_two_secondBlock_expansion (by omega : 2 ≤ k) r hn1
    (by omega : n ≤ 2 * k + 1)
  have hlin_le : (4 * (k : ℝ) + 9 - 3 * (n : ℝ)) * r / 24 ≤ 5 / 48 := by
    have hn_real : (k : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn1
    have h2 : (4 * (k : ℝ) + 9 - 3 * (n : ℝ)) * r ≤ (k : ℝ) * (5 / (2 * (k : ℝ))) :=
      mul_le_mul (by linarith) hr_lt.le hr0.le hk_pos.le
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have h3 : (k : ℝ) * (5 / (2 * (k : ℝ))) = 5 / 2 := by field_simp
    linarith
  have hrem1_le : r ^ 2 * ∑ j ∈ Finset.Icc 5 n,
      ((n - 3).choose (j - 3) : ℝ) * r ^ (j - 5) / (j ! : ℝ) ≤ 15 / 104 := by
    have hshift : r ^ 2 * ∑ j ∈ Finset.Icc 5 n,
          ((n - 3).choose (j - 3) : ℝ) * r ^ (j - 5) / (j ! : ℝ) =
        ∑ m ∈ Finset.Ico 2 (n - 2), ((n - 3).choose m : ℝ) * r ^ m / ((m + 3)! : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_bij (fun j _ ↦ j - 3)
        (fun j hj ↦ Finset.mem_Ico.mpr (by have hj' := Finset.mem_Icc.mp hj; omega))
        (fun a ha b hb _ ↦ by
          have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega)
        (fun m hm ↦ ⟨m + 3, Finset.mem_Icc.mpr (by
          have hm' := Finset.mem_Ico.mp hm; omega), by omega⟩)
        (fun j hj ↦ by
          have hj' := Finset.mem_Icc.mp hj
          rw [show j - 3 + 3 = j by omega, show r ^ (j - 3) = r ^ 2 * r ^ (j - 5) by
            rw [← pow_add, show 2 + (j - 5) = j - 3 by omega]]; ring)
    have hgeo := sum_Ico_pow_div_factorial_prod_le (c := 5) (q := 5 / 18) (B := 15 / 104)
      (d := 3) (m₀ := 2) (M := n - 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial])
    calc
      r ^ 2 * ∑ j ∈ Finset.Icc 5 n, ((n - 3).choose (j - 3) : ℝ) * r ^ (j - 5) / (j ! : ℝ)
          = ∑ m ∈ Finset.Ico 2 (n - 2), ((n - 3).choose m : ℝ) * r ^ m / ((m + 3)! : ℝ) := hshift
      _ ≤ ∑ m ∈ Finset.Ico 2 (n - 2), (5 : ℝ) ^ m / ((m ! : ℝ) * ((m + 3)! : ℝ)) :=
        Finset.sum_le_sum fun m _ ↦ choose_mul_pow_div_factorial_le (N := n - 3) (j := m)
          (d := 3) (c := 5) (K := 2 * (k : ℝ)) hr0.le hr_lt.le (by positivity)
          (by exact_mod_cast (by omega : n - 3 ≤ 2 * k))
      _ ≤ 15 / 104 := hgeo
  have hrem2_nn : 0 ≤ r ^ 2 * ∑ j ∈ Finset.Icc 4 (n - k - 1),
      ((n - k - 3).choose (j - 2) : ℝ) * r ^ (j - 4) / (j ! : ℝ) := by positivity
  rw [show poissonOrderBackwardDiff k r 2 n =
      r ^ 3 * (-1 / 3 + (4 * (k : ℝ) + 9 - 3 * (n : ℝ)) * r / 24 +
        (r ^ 2 * ∑ j ∈ Finset.Icc 5 n,
            ((n - 3).choose (j - 3) : ℝ) * r ^ (j - 5) / (j ! : ℝ) -
          r ^ 2 * ∑ j ∈ Finset.Icc 4 (n - k - 1),
            ((n - k - 3).choose (j - 2) : ℝ) * r ^ (j - 4) / (j ! : ℝ))) by rw [hexp]; ring]
  exact mul_neg_of_pos_of_neg (pow_pos hr0 3) (by linarith)

/-! ### Exact threshold theorem and boundary behavior at `λ_{k+1,k+2}` -/

/-- For `k ≥ 2` and `0 < r < λ_{k+1,k+2}`, `n ↦ h_k(n; r)` is strictly decreasing on
`[k, 2 * k]`. -/
theorem poissonOrderScaledPMF_strictAntiOn_Icc_of_lt_adjRoot {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hr : r < poissonOrderAdjRoot k (by omega)) :
    StrictAntiOn (poissonOrderScaledPMF k r) (Set.Icc k (2 * k)) := by
  have hk1 : poissonOrderScaledPMF k r (k + 1) < poissonOrderScaledPMF k r k :=
    poissonOrderScaledPMF_succ_lt_at_k_of_le_adjRoot hk hr0 hr.le
  have hk2 : poissonOrderScaledPMF k r (k + 2) < poissonOrderScaledPMF k r (k + 1) :=
    (poissonOrderScaledPMF_add_two_lt_add_one_iff (by omega) hr0).mpr hr
  have hstep : ∀ n : ℕ, k ≤ n → n < 2 * k →
      poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n := by
    intro n hn1 hn2
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · exact hk1
    · rcases eq_or_lt_of_le hk with rfl | hk3
      · obtain rfl : n = 3 := by omega
        exact hk2
      · exact secondBlock_strictAnti_of_concave (n₀ := k + 1) hk2 (fun m hm1 hm2 ↦
          poissonOrderBackwardDiff_two_secondBlock_neg_of_le_adjRoot hk3 hm1 hm2 hr0 hr.le)
          n (by omega) hn2
  intro a ha b hb hab
  induction b, hab using Nat.le_induction with
  | base => exact hstep a ha.1 hb.2
  | succ m hm ih =>
    exact (hstep m (ha.1.trans (Nat.le_of_lt hm)) hb.2).trans
      (ih ⟨ha.1.trans (Nat.le_of_lt hm), Nat.le_of_lt hb.2⟩)

/-- For `k ≥ 2` and `0 < r`, `n ↦ h_k(n; r)` decreases strictly on `n ≥ k` if and only if
`r < λ_{k+1,k+2}`. -/
theorem poissonOrderScaledPMF_strictAnti_Ici_iff_lt_adjRoot {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr0 : 0 < r) :
    (∀ n : ℕ, k ≤ n → poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n) ↔
      r < poissonOrderAdjRoot k (by omega) := by
  refine ⟨fun hdec ↦ (poissonOrderScaledPMF_add_two_lt_add_one_iff (by omega) hr0).mp
      (hdec (k + 1) (by omega)), fun hr n hn ↦ ?_⟩
  exact (poissonOrderScaledPMF_strictAnti_Ici_of_Icc hk hr0
    (poissonOrderScaledPMF_strictAntiOn_Icc_of_lt_adjRoot hk hr0 hr))
    hn (hn.trans (Nat.le_succ n)) (Nat.lt_succ_self n)

/-- For `k ≥ 2` and `0 < r`, `n ↦ poissonOrderPMF k r n` decreases strictly on `n ≥ k` if and
only if `(r : ℝ) < λ_{k+1,k+2}`. -/
theorem poissonOrderPMF_strictAnti_Ici_iff_lt_adjRoot {k : ℕ} (hk : 2 ≤ k) {r : ℝ≥0}
    (hr0 : 0 < r) :
    (∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n) ↔
      (r : ℝ) < poissonOrderAdjRoot k (by omega) := by
  have hscaled :
      (∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n) ↔
        ∀ n : ℕ, k ≤ n → poissonOrderScaledPMF k (r : ℝ) (n + 1) <
          poissonOrderScaledPMF k (r : ℝ) n := by
    simp_rw [poissonOrderPMF_eq_exp_neg_mul_scaledPMF]
    exact ⟨fun h n hn ↦ (mul_lt_mul_iff_right₀ (Real.exp_pos _)).mp (h n hn),
      fun h n hn ↦ (mul_lt_mul_iff_right₀ (Real.exp_pos _)).mpr (h n hn)⟩
  exact hscaled.trans (poissonOrderScaledPMF_strictAnti_Ici_iff_lt_adjRoot hk
    (NNReal.coe_pos.mpr hr0))

/-- Exact equality `poissonOrderDecSup k = λ_{k+1,k+2}` for every `k ≥ 2`. -/
theorem poissonOrderDecSup_eq_adjRoot {k : ℕ} (hk : 2 ≤ k) :
    poissonOrderDecSup k = poissonOrderAdjRoot k (by omega) := by
  rw [poissonOrderDecSup_def]
  let S : Set ℝ := {Λ : ℝ | 0 < Λ ∧ ∀ ⦃r : ℝ≥0⦄, 0 < r → (r : ℝ) < Λ →
    ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n}
  let r₀ : ℝ := poissonOrderAdjRoot k (by omega)
  have hr₀_pos : 0 < r₀ := poissonOrderAdjRoot_pos (by omega)
  have hmem : r₀ ∈ S := ⟨hr₀_pos, fun r hr0 hr ↦
    (poissonOrderPMF_strictAnti_Ici_iff_lt_adjRoot hk hr0).mpr hr⟩
  have hub : ∀ Λ ∈ S, Λ ≤ r₀ := by
    intro Λ hΛ; by_contra hgt; push Not at hgt
    let r : ℝ≥0 := ⟨(r₀ + Λ) / 2, by linarith⟩
    have hr0 : 0 < r := NNReal.coe_pos.mp (by change 0 < (r₀ + Λ) / 2; linarith)
    have hr_lt : (r : ℝ) < r₀ := (poissonOrderPMF_strictAnti_Ici_iff_lt_adjRoot hk hr0).mp
      (hΛ.2 hr0 (by change (r₀ + Λ) / 2 < Λ; linarith))
    change (r₀ + Λ) / 2 < r₀ at hr_lt; linarith
  exact le_antisymm (csSup_le ⟨r₀, hmem⟩ hub) (le_csSup ⟨r₀, hub⟩ hmem)

/-- For `k ≥ 2` and `0 < r`, `h_k(k + 2; r) < h_k(k + 1; r)` implies strict decrease
`h_k(n + 1; r) < h_k(n; r)` for all `n ≥ k`. -/
theorem poissonOrderScaledPMF_strictAnti_Ici_of_add_two_lt_add_one {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr0 : 0 < r)
    (hlt : poissonOrderScaledPMF k r (k + 2) < poissonOrderScaledPMF k r (k + 1)) :
    ∀ n : ℕ, k ≤ n → poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n :=
  (poissonOrderScaledPMF_strictAnti_Ici_iff_lt_adjRoot hk hr0).mpr
    ((poissonOrderScaledPMF_add_two_lt_add_one_iff (by omega) hr0).mp hlt)

/-- Statement that for all `k ≥ 2`, `poissonOrderDecSup k = poissonOrderAdjRoot k` and
`n ↦ poissonOrderPMF k r n` strictly decreases for `n ≥ k` whenever
`0 < r < poissonOrderAdjRoot k`. -/
@[expose] def ConjectureUpboundMonotoneDecrease : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k),
    poissonOrderDecSup k = poissonOrderAdjRoot k (by omega) ∧
      ∀ (r : ℝ≥0), 0 < r → (r : ℝ) < poissonOrderAdjRoot k (by omega) →
        ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n

/-- Unconditional proof of `ConjectureUpboundMonotoneDecrease`. -/
theorem conjectureUpboundMonotoneDecrease : ConjectureUpboundMonotoneDecrease :=
  fun _ hk ↦ ⟨poissonOrderDecSup_eq_adjRoot hk, fun _ hr0 hr ↦
    (poissonOrderPMF_strictAnti_Ici_iff_lt_adjRoot hk hr0).mpr hr⟩

/-- Critical adjacent equality `h_k(k + 1; λ_{k+1,k+2}) = h_k(k + 2; λ_{k+1,k+2})`. -/
theorem poissonOrderScaledPMF_at_adjRoot_eq {k : ℕ} (hk : 1 ≤ k) :
    poissonOrderScaledPMF k (poissonOrderAdjRoot k hk) (k + 1) =
      poissonOrderScaledPMF k (poissonOrderAdjRoot k hk) (k + 2) :=
  (poissonOrderAdjRoot_eq hk).symm

/-- Critical boundary behavior at `r = λ_{k+1,k+2}` for `k ≥ 2`: `h_k(k + 1; r) < h_k(k; r)`,
`h_k(k + 1; r) = h_k(k + 2; r)`, and `h_k(n + 1; r) < h_k(n; r)` for all `n ≥ k + 2`. -/
theorem poissonOrderScaledPMF_at_adjRoot_strictAnti_tail {k : ℕ} (hk : 2 ≤ k) :
    poissonOrderScaledPMF k (poissonOrderAdjRoot k (by omega)) (k + 1) <
        poissonOrderScaledPMF k (poissonOrderAdjRoot k (by omega)) k ∧
      poissonOrderScaledPMF k (poissonOrderAdjRoot k (by omega)) (k + 1) =
        poissonOrderScaledPMF k (poissonOrderAdjRoot k (by omega)) (k + 2) ∧
      ∀ n : ℕ, k + 2 ≤ n →
        poissonOrderScaledPMF k (poissonOrderAdjRoot k (by omega)) (n + 1) <
          poissonOrderScaledPMF k (poissonOrderAdjRoot k (by omega)) n := by
  let r := poissonOrderAdjRoot k (by omega)
  have hr0 : 0 < r := poissonOrderAdjRoot_pos (by omega)
  have h1 : poissonOrderScaledPMF k r (k + 1) < poissonOrderScaledPMF k r k :=
    poissonOrderScaledPMF_succ_lt_at_k_of_le_adjRoot hk hr0 le_rfl
  have h2 : poissonOrderScaledPMF k r (k + 1) = poissonOrderScaledPMF k r (k + 2) :=
    poissonOrderScaledPMF_at_adjRoot_eq (by omega)
  have hinit : ∀ n : ℕ, k + 2 ≤ n → n < 2 * k →
      poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n := by
    intro n hn1 hn2; rcases eq_or_lt_of_le hk with rfl | hk3
    · omega
    · have h32 : poissonOrderScaledPMF k r (k + 3) < poissonOrderScaledPMF k r (k + 2) := by
        have hconc := poissonOrderBackwardDiff_two_secondBlock_neg_of_le_adjRoot hk3
          (le_refl (k + 3)) (by omega : k + 3 ≤ 2 * k) hr0 le_rfl
        rw [poissonOrderBackwardDiff_two k r (by omega : 2 ≤ k + 3),
          show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at hconc; linarith
      exact secondBlock_strictAnti_of_concave (n₀ := k + 2) h32 (fun m hm1 hm2 ↦
        poissonOrderBackwardDiff_two_secondBlock_neg_of_le_adjRoot hk3 (by omega) hm2 hr0 le_rfl)
        n hn1 hn2
  have htail : ∀ n : ℕ, k + 2 ≤ n →
      poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n := by
    intro n hn; induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hlt : n < 2 * k
      · exact hinit n hn hlt
      · have hstep_le : ∀ m : ℕ, k ≤ m → m < n →
            poissonOrderScaledPMF k r (m + 1) ≤ poissonOrderScaledPMF k r m := by
          intro m hm1 hm2; rcases eq_or_lt_of_le hm1 with rfl | _
          · exact h1.le
          · by_cases hmk1 : m = k + 1
            · rw [hmk1, h2]
            · exact (ih m hm2 (by omega)).le
        have hanti : AntitoneOn (poissonOrderScaledPMF k r) (Set.Icc (n - k) n) := by
          intro a ha b hb hab; have ha1 : n - k ≤ a := ha.1
          induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ m hm ih_b =>
            have hb2 : m + 1 ≤ n := hb.2
            exact (hstep_le m (by omega) (by omega)).trans
              (ih_b ⟨ha1.trans hm, Nat.le_of_lt hb2⟩)
        have hstrict : poissonOrderScaledPMF k r n < poissonOrderScaledPMF k r (n - k) := by
          by_cases hnk : n = 2 * k
          · have hle := hanti ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ (by omega : k + 1 ≤ n)
            rw [hnk] at hle ⊢; rw [show 2 * k - k = k by omega]; exact hle.trans_lt h1
          · have hlast : poissonOrderScaledPMF k r n < poissonOrderScaledPMF k r (n - 1) := by
              simpa only [show n - 1 + 1 = n by omega] using ih (n - 1) (by omega) (by omega)
            exact hlast.trans_le (hanti ⟨le_rfl, by omega⟩ ⟨by omega, Nat.sub_le n 1⟩ (by omega))
        exact scaledPMF_succ_lt_of_antitone_and_lt hk (by omega : 2 * k ≤ n) hr0 hanti hstrict
  exact ⟨h1, h2, htail⟩

/-- Critical boundary behavior at `r = λ_{k+1,k+2}` for the unscaled PMF `poissonOrderPMF k r`
when `k ≥ 2`. -/
theorem poissonOrderPMF_at_adjRoot_strictAnti_tail {k : ℕ} (hk : 2 ≤ k) :
    let r : ℝ≥0 := ⟨poissonOrderAdjRoot k (by omega), (poissonOrderAdjRoot_pos (by omega)).le⟩
    poissonOrderPMF k r (k + 1) < poissonOrderPMF k r k ∧
      poissonOrderPMF k r (k + 1) = poissonOrderPMF k r (k + 2) ∧
      ∀ n : ℕ, k + 2 ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n := by
  intro r; obtain ⟨h1, h2, htail⟩ := poissonOrderScaledPMF_at_adjRoot_strictAnti_tail hk
  simp only [poissonOrderPMF_eq_exp_neg_mul_scaledPMF]
  have hexp := Real.exp_pos (-(k : ℝ) * (r : ℝ))
  exact ⟨mul_lt_mul_of_pos_left h1 hexp, congrArg _ h2, fun n hn ↦
    mul_lt_mul_of_pos_left (htail n hn) hexp⟩

/-! ### Global upper bound `4 / (k + 1)` -/

/-- Upper bound `λ_{k+1,k+2} < 4 / (k + 1)` for all `k ≥ 2`. -/
theorem poissonOrderAdjRoot_lt_four_div_succ {k : ℕ} (hk : 2 ≤ k) :
    poissonOrderAdjRoot k (by omega) < 4 / ((k : ℝ) + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact poissonOrderAdjRoot_two_lt_thirteen_tenths.trans (by norm_num)
  · have h52 := poissonOrderAdjRoot_lt_five_div_two_mul hk3
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hle : 5 / (2 * (k : ℝ)) ≤ 4 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact h52.trans_le hle

/-- Upper bound `poissonOrderDecSup k < 4 / (k + 1)` for all `k ≥ 2`. -/
theorem poissonOrderDecSup_lt_four_div_succ {k : ℕ} (hk : 2 ≤ k) :
    poissonOrderDecSup k < 4 / ((k : ℝ) + 1) :=
  (poissonOrderDecSup_eq_adjRoot hk).symm ▸ poissonOrderAdjRoot_lt_four_div_succ hk

/-! ### Section 5 sufficient lower bound `9 / (4k - 1)`, Remark 5.2, and Table 1 brackets -/

/-- For all `k ≥ 2`, `9 / (4 * k - 1) < λ_{k+1,k+2}`. -/
theorem nine_div_four_mul_sub_one_lt_adjRoot {k : ℕ} (hk : 2 ≤ k) :
    9 / (4 * (k : ℝ) - 1) < poissonOrderAdjRoot k (by omega) := by
  have hk1 : 1 ≤ k := by omega
  let x : ℝ := 9 / (4 * (k : ℝ) - 1)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx_pos : 0 < x := div_pos (by norm_num) (by linarith)
  suffices heval : (poissonOrderAdjPoly k).eval x < 0 from
    ((strictMonoOn_eval_poissonOrderAdjPoly hk1).lt_iff_lt hx_pos.le
      (poissonOrderAdjRoot_pos hk1).le).mp
        (heval.trans_eq (poissonOrderAdjRoot_adjPoly_eq_zero hk1).symm)
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [eval_poissonOrderAdjPoly_split_three (by omega : 2 ≤ 2),
      show Finset.Ico 3 (2 + 1) = ∅ from by simp, Finset.sum_empty]
    dsimp only [x]; norm_num [Nat.choose]
  · have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    let u : ℝ := 4 * (k : ℝ) - 1
    have hu : u ≠ 0 := by dsimp only [u]; linarith
    let B : ℝ := u / 4
    have hB_pos : 0 < B := by dsimp only [B, u]; linarith
    have hhead : -1 / 2 + (k : ℝ) * x / 6 + (k.choose 2 : ℝ) * x ^ 2 / 24 =
        -(5 * (k : ℝ) ^ 2 - 13 * (k : ℝ) + 8) / (16 * u ^ 2) := by
      rw [choose_two_cast hk1, show x = 9 / u from rfl,
        show (-1 / 2 : ℝ) + (k : ℝ) * (9 / u) / 6 + ((k : ℝ) * ((k : ℝ) - 1) / 2) *
          (9 / u) ^ 2 / 24 =
          (-8 * u ^ 2 + 24 * (k : ℝ) * u + 27 * (k : ℝ) * ((k : ℝ) - 1)) / (16 * u ^ 2) by
        field_simp [hu]; ring]
      congr 1; dsimp only [u]; ring
    let F : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / B ^ 3
    have hF_nn : 0 ≤ F := div_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (by linarith)) (by linarith)) (by positivity)
    have hterm_le (m : ℕ) (hm3 : 3 ≤ m) :
        ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m ≤
          F * ((9 / 4 : ℝ) ^ m / ((m ! : ℝ) * ((m + 2)! : ℝ))) := by
      have hch := choose_mul_factorial_le_of_base (N := k) (j₀ := 3) (j := m)
        (A := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) (B := B) hm3
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) hB_pos.le
        (by dsimp only [B, u]; linarith)
        (by rw [choose_three_cast hk, show (3! : ℝ) = 6 by norm_num]; ring_nf; rfl)
      have hch_div : (k.choose m : ℝ) ≤
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * B ^ (m - 3) / (m ! : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (m ! : ℝ))).mpr hch
      have hx_eq : x = (9 / 4 : ℝ) / B := by
        rw [show x = 9 / u from rfl]; dsimp only [B]; field_simp [hu]
      have hpow_m : B ^ m = B ^ 3 * B ^ (m - 3) := by
        rw [← pow_add, show 3 + (m - 3) = m by omega]
      have hdiv_pow : ((9 / 4 : ℝ) / B) ^ m = (9 / 4 : ℝ) ^ m / B ^ m := div_pow _ _ _
      calc
        ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m
            ≤ ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * B ^ (m - 3) /
                (m ! : ℝ) / ((m + 2)! : ℝ)) * ((9 / 4 : ℝ) / B) ^ m := by
              rw [← hx_eq]; exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hch_div (by positivity)) (pow_nonneg hx_pos.le m)
        _ = F * ((9 / 4 : ℝ) ^ m / ((m ! : ℝ) * ((m + 2)! : ℝ))) := by
          dsimp only [F]; rw [hdiv_pow, hpow_m]
          have h1 : B ^ 3 ≠ 0 := pow_ne_zero 3 hB_pos.ne'
          have h2 : B ^ (m - 3) ≠ 0 := pow_ne_zero _ hB_pos.ne'
          field_simp
    have htail_le :
        ∑ m ∈ Finset.Ico 3 (k + 1), ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m ≤
          F * (81 / 4640) := by
      have hgeo := sum_Ico_pow_div_factorial_prod_le (c := 9 / 4) (q := 3 / 32) (B := 81 / 4640)
        (d := 2) (m₀ := 3) (M := k + 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
      calc
        ∑ m ∈ Finset.Ico 3 (k + 1), ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m
            ≤ F * ∑ m ∈ Finset.Ico 3 (k + 1), (9 / 4 : ℝ) ^ m / ((m ! : ℝ) * ((m + 2)! : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun m hm ↦ hterm_le m (Finset.mem_Ico.mp hm).1
        _ ≤ F * (81 / 4640) := mul_le_mul_of_nonneg_left hgeo hF_nn
    have hdiff_id : -(5 * (k : ℝ) ^ 2 - 13 * (k : ℝ) + 8) / (16 * u ^ 2) + F * (81 / 4640) =
        -(308 * ((k : ℝ) - 3) ^ 3 + 2283 * ((k : ℝ) - 3) ^ 2 + 6723 * ((k : ℝ) - 3) + 6778) /
          (2320 * u ^ 3) := by
      dsimp only [F, B]
      rw [show -(5 * (k : ℝ) ^ 2 - 13 * (k : ℝ) + 8) / (16 * u ^ 2) +
            (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (u / 4) ^ 3 * (81 / 4640) =
          (-145 * u * (5 * (k : ℝ) ^ 2 - 13 * (k : ℝ) + 8) +
            2592 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) / (2320 * u ^ 3) by
        field_simp [hu]; ring]
      congr 1; dsimp only [u]; ring
    have ht : 0 ≤ (k : ℝ) - 3 := sub_nonneg.mpr hk3_real
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hnum_neg := neg_lt_zero.mpr (div_pos (by positivity : 0 < 308 * ((k : ℝ) - 3) ^ 3 +
      2283 * ((k : ℝ) - 3) ^ 2 + 6723 * ((k : ℝ) - 3) + 6778) (by positivity : 0 < 2320 * u ^ 3))
    rw [← neg_div] at hnum_neg
    rw [eval_poissonOrderAdjPoly_split_three hk, hhead]; linarith [hdiff_id, hnum_neg]

/-- For all `k ≥ 2`, `9 / (4 * k - 1) < poissonOrderDecSup k`. -/
theorem nine_div_four_mul_sub_one_lt_decSup {k : ℕ} (hk : 2 ≤ k) :
    9 / (4 * (k : ℝ) - 1) < poissonOrderDecSup k :=
  (poissonOrderDecSup_eq_adjRoot hk).symm ▸ nine_div_four_mul_sub_one_lt_adjRoot hk

/-- For all `k ≥ 2` and `0 < r < 9 / (4 * k - 1)`, `n ↦ poissonOrderPMF k r n` strictly decreases
for all `n ≥ k`. -/
theorem poissonOrderPMF_strictAnti_Ici_of_lt_nine_div {k : ℕ} (hk : 2 ≤ k) {r : ℝ≥0}
    (hr0 : 0 < r) (hr : (r : ℝ) < 9 / (4 * (k : ℝ) - 1)) :
    ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n :=
  (poissonOrderPMF_strictAnti_Ici_iff_lt_adjRoot hk hr0).mpr
    (hr.trans (nine_div_four_mul_sub_one_lt_adjRoot hk))

/-- Statement that `9 / (4 * k - 1)` is a sufficient, not strictly necessary, upper bound for
strict monotone decrease of `poissonOrderPMF k r` on `n ≥ k` for every `k ≥ 2`. -/
@[expose] def ConjectureSuffNotNecUpboundMonotoneDecrease : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    9 / (4 * (k : ℝ) - 1) < poissonOrderDecSup k ∧
      ∀ (r : ℝ≥0), 0 < r → (r : ℝ) < 9 / (4 * (k : ℝ) - 1) →
        ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n

/-- Unconditional proof of `ConjectureSuffNotNecUpboundMonotoneDecrease`. -/
theorem conjectureSuffNotNecUpboundMonotoneDecrease : ConjectureSuffNotNecUpboundMonotoneDecrease :=
  fun _ hk ↦ ⟨nine_div_four_mul_sub_one_lt_decSup hk, fun _ hr0 hr ↦
    poissonOrderPMF_strictAnti_Ici_of_lt_nine_div hk hr0 hr⟩

/-- For all `k ≥ 2`, `λ_{k+1,k+2} < 9.05 / (4 * k - 1)`. -/
theorem adjRoot_lt_905_div_four_mul_sub_one {k : ℕ} (hk : 2 ≤ k) :
    poissonOrderAdjRoot k (by omega) < (905 / 100 : ℝ) / (4 * (k : ℝ) - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hmono := strictMonoOn_eval_poissonOrderAdjPoly hk1
  have hroot := poissonOrderAdjRoot_adjPoly_eq_zero hk1
  have hr_pos := poissonOrderAdjRoot_pos hk1
  let x : ℝ := (905 / 100 : ℝ) / (4 * (k : ℝ) - 1)
  have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4k_pos : 0 < 4 * (k : ℝ) - 1 := by linarith
  have hx_pos : 0 < x := div_pos (by norm_num) h4k_pos
  suffices heval : 0 < (poissonOrderAdjPoly k).eval x from
    (hmono.lt_iff_lt hr_pos.le hx_pos.le).mp (hroot.trans_lt heval)
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hge := eval_poissonOrderAdjPoly_ge_partial (k := 2) (M := 2) le_rfl hx_pos.le
    rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)] at hge
    dsimp only [x] at hge ⊢; norm_num [Nat.choose, Nat.factorial] at hge ⊢; linarith
  · rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk4
    · have hge := eval_poissonOrderAdjPoly_ge_partial (k := 3) (M := 3) le_rfl hx_pos.le
      rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)] at hge
      dsimp only [x] at hge ⊢; norm_num [Nat.choose, Nat.factorial] at hge ⊢; linarith
    · have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hge := eval_poissonOrderAdjPoly_ge_partial (k := k) (M := 4) hk4 hx_pos.le
      rw [show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hge
      simp only [Nat.choose_one_right, show ((1 + 2)! : ℝ) = 6 by norm_num,
        show ((2 + 2)! : ℝ) = 24 by norm_num, show ((3 + 2)! : ℝ) = 120 by norm_num,
        show ((4 + 2)! : ℝ) = 720 by norm_num] at hge
      rw [choose_two_cast hk1, choose_three_cast (by omega), choose_four_cast (by omega)] at hge
      let u : ℝ := 4 * (k : ℝ) - 1
      have hu : u ≠ 0 := h4k_pos.ne'
      have hpoly : (-1 / 2 : ℝ) + ((k : ℝ) / 6 * x ^ 1 +
          ((k : ℝ) * ((k : ℝ) - 1) / 2 / 24 * x ^ 2 +
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 / 120 * x ^ 3 +
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 / 720 * x ^ 4))) =
          (940689841 * ((k : ℝ) - 4) ^ 4 + 12110618890 * ((k : ℝ) - 4) ^ 3 +
            57927084755 * ((k : ℝ) - 4) ^ 2 + 124021896530 * ((k : ℝ) - 4) + 102134839704) /
            (17280 * 20 ^ 4 * u ^ 4) := by
        rw [show x = (181 / 20 : ℝ) / u by dsimp only [x, u]; norm_num,
          show (-1 / 2 : ℝ) + ((k : ℝ) / 6 * ((181 / 20 : ℝ) / u) ^ 1 +
            ((k : ℝ) * ((k : ℝ) - 1) / 2 / 24 * ((181 / 20 : ℝ) / u) ^ 2 +
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 / 120 * ((181 / 20 : ℝ) / u) ^ 3 +
            (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 / 720 *
              ((181 / 20 : ℝ) / u) ^ 4))) =
            (-1382400000 * u ^ 4 + 4170240000 * (k : ℝ) * u ^ 3 +
              4717584000 * (k : ℝ) * ((k : ℝ) - 1) * u ^ 2 +
              2846275680 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * u +
              1073283121 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3)) /
              (17280 * 20 ^ 4 * u ^ 4) by field_simp [hu]; ring]
        congr 1; dsimp only [u]; ring
      have ht : 0 ≤ (k : ℝ) - 4 := sub_nonneg.mpr hk4_real
      have hpos_rhs : 0 < (940689841 * ((k : ℝ) - 4) ^ 4 + 12110618890 * ((k : ℝ) - 4) ^ 3 +
          57927084755 * ((k : ℝ) - 4) ^ 2 + 124021896530 * ((k : ℝ) - 4) + 102134839704) /
          (17280 * 20 ^ 4 * u ^ 4) := by dsimp only [u]; positivity
      linarith

/-- For every `k ≥ 2`, at rate `r = 9.05 / (4 * k - 1)`, `poissonOrderPMF k r` increases from
`k + 1` to `k + 2` (`f_k(k + 1; r) < f_k(k + 2; r)`), showing monotonicity on `n ≥ k` fails. -/
theorem not_poissonOrderPMF_anti_at_905_div {k : ℕ} (hk : 2 ≤ k) :
    let r : ℝ≥0 := ⟨(905 / 100 : ℝ) / (4 * (k : ℝ) - 1),
      div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ 4 * k)))⟩
    poissonOrderPMF k r (k + 1) < poissonOrderPMF k r (k + 2) := by
  intro r
  have hk1 : 1 ≤ k := by omega
  have hr_gt : poissonOrderAdjRoot k hk1 < (r : ℝ) := adjRoot_lt_905_div_four_mul_sub_one hk
  have hr_pos : 0 < (r : ℝ) := (poissonOrderAdjRoot_pos hk1).trans hr_gt
  have heval_pos : 0 < (poissonOrderAdjPoly k).eval (r : ℝ) := by
    rw [← poissonOrderAdjRoot_adjPoly_eq_zero hk1]
    exact (strictMonoOn_eval_poissonOrderAdjPoly hk1) (poissonOrderAdjRoot_pos hk1).le
      hr_pos.le hr_gt
  have hscaled : poissonOrderScaledPMF k (r : ℝ) (k + 1) <
      poissonOrderScaledPMF k (r : ℝ) (k + 2) := by
    rw [← sub_pos, poissonOrderScaledPMF_add_two_sub_add_one hk1]
    exact mul_pos (pow_pos hr_pos 2) heval_pos
  simp only [poissonOrderPMF_eq_exp_neg_mul_scaledPMF]
  exact mul_lt_mul_of_pos_left hscaled (Real.exp_pos _)

private def tailFacProd (m k : ℕ) : ℕ :=
  ∏ i ∈ Finset.Ioc (m + 2) (k + 2), i

private lemma tailFacProd_mul_factorial {m k : ℕ} (hmk : m ≤ k) :
    tailFacProd m k * (m + 2)! = (k + 2)! := by
  induction k, hmk using Nat.le_induction with
  | base => simp [tailFacProd]
  | succ k hk ih =>
    rw [tailFacProd, show k + 1 + 2 = (k + 2) + 1 by omega,
      Finset.prod_Ioc_succ_top (by omega : m + 2 ≤ k + 2)]
    rw [show (∏ i ∈ Finset.Ioc (m + 2) (k + 2), i) * (k + 2 + 1) * (m + 2)! =
        (k + 2 + 1) * (tailFacProd m k * (m + 2)!) by rw [tailFacProd]; ring,
      ih, ← Nat.factorial_succ]

private def adjPolyPosNumNat (k num den : ℕ) : ℕ :=
  2 * ∑ m ∈ Finset.Icc 1 k, k.choose m * tailFacProd m k * num ^ m * den ^ (k - m)

private lemma adjPoly_eval_mul_eq (k num den : ℕ) (hden : 0 < den) :
    2 * ((k + 2)! : ℝ) * (den : ℝ) ^ k *
        (poissonOrderAdjPoly k).eval ((num : ℝ) / (den : ℝ)) =
      (adjPolyPosNumNat k num den : ℝ) - (((k + 2)! * den ^ k : ℕ) : ℝ) := by
  rw [eval_poissonOrderAdjPoly_eq_sum_Icc, adjPolyPosNumNat]; push_cast
  rw [mul_add, Finset.mul_sum, Finset.mul_sum,
    show 2 * ((k + 2)! : ℝ) * (den : ℝ) ^ k * (-1 / 2 : ℝ) =
      -(((k + 2)! : ℝ) * (den : ℝ) ^ k) by ring, add_comm, sub_eq_add_neg]
  congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
  have hfac : ((tailFacProd m k : ℕ) : ℝ) * ((m + 2)! : ℝ) = ((k + 2)! : ℝ) := by
    exact_mod_cast tailFacProd_mul_factorial hmk
  have hpow : (den : ℝ) ^ m * (den : ℝ) ^ (k - m) = (den : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hmk]
  have hden_ne : (den : ℝ) ^ m ≠ 0 := pow_ne_zero m (by positivity)
  rw [div_pow, ← hfac, ← hpow]; field_simp [show ((m + 2)! : ℝ) ≠ 0 by positivity]

private lemma table_row_bounds {k : ℕ} (hk : 1 ≤ k) {lo hi : ℝ} (nlo nhi : ℕ)
    (hlo_eq : lo = (nlo : ℝ) / (1000000 : ℕ)) (hhi_eq : hi = (nhi : ℝ) / (1000000 : ℕ))
    (hlo : adjPolyPosNumNat k nlo 1000000 < (k + 2)! * 1000000 ^ k)
    (hhi : (k + 2)! * 1000000 ^ k < adjPolyPosNumNat k nhi 1000000) :
    lo < poissonOrderAdjRoot k hk ∧ poissonOrderAdjRoot k hk < hi := by
  have hmono := strictMonoOn_eval_poissonOrderAdjPoly hk
  have hroot := poissonOrderAdjRoot_adjPoly_eq_zero hk
  have hr_pos := poissonOrderAdjRoot_pos hk
  have hs : 0 < 2 * ((k + 2)! : ℝ) * ((1000000 : ℕ) : ℝ) ^ k := by positivity
  have hlo_eval : (poissonOrderAdjPoly k).eval lo < 0 := neg_of_mul_neg_right (by
    rw [hlo_eq, adjPoly_eval_mul_eq k nlo 1000000 (by decide)]
    exact sub_neg.mpr (by exact_mod_cast hlo)) hs.le
  have hhi_eval : 0 < (poissonOrderAdjPoly k).eval hi := pos_of_mul_pos_right (by
    rw [hhi_eq, adjPoly_eval_mul_eq k nhi 1000000 (by decide)]
    exact sub_pos.mpr (by exact_mod_cast hhi)) hs.le
  have hlo_nn : 0 ≤ lo := by rw [hlo_eq]; positivity
  have hhi_nn : 0 ≤ hi := by rw [hhi_eq]; positivity
  exact ⟨(hmono.lt_iff_lt hlo_nn hr_pos.le).mp (hlo_eval.trans_eq hroot.symm),
    (hmono.lt_iff_lt hr_pos.le hhi_nn).mp (hroot.trans_lt hhi_eval)⟩

/-- Table 1 rational brackets for `λ_{k+1,k+2}` across `2 ≤ k ≤ 10`, accurate to `10 ^ (-6)`. -/
theorem poissonOrderAdjRoot_table_bounds_le_ten :
    ((1.291502 : ℝ) < poissonOrderAdjRoot 2 (by omega) ∧
        poissonOrderAdjRoot 2 (by omega) < 1.291503) ∧
      ((0.821876 : ℝ) < poissonOrderAdjRoot 3 (by omega) ∧
        poissonOrderAdjRoot 3 (by omega) < 0.821877) ∧
      ((0.602607 : ℝ) < poissonOrderAdjRoot 4 (by omega) ∧
        poissonOrderAdjRoot 4 (by omega) < 0.602608) ∧
      ((0.475672 : ℝ) < poissonOrderAdjRoot 5 (by omega) ∧
        poissonOrderAdjRoot 5 (by omega) < 0.475673) ∧
      ((0.392901 : ℝ) < poissonOrderAdjRoot 6 (by omega) ∧
        poissonOrderAdjRoot 6 (by omega) < 0.392902) ∧
      ((0.334663 : ℝ) < poissonOrderAdjRoot 7 (by omega) ∧
        poissonOrderAdjRoot 7 (by omega) < 0.334664) ∧
      ((0.291459 : ℝ) < poissonOrderAdjRoot 8 (by omega) ∧
        poissonOrderAdjRoot 8 (by omega) < 0.291460) ∧
      ((0.258135 : ℝ) < poissonOrderAdjRoot 9 (by omega) ∧
        poissonOrderAdjRoot 9 (by omega) < 0.258136) ∧
      ((0.231648 : ℝ) < poissonOrderAdjRoot 10 (by omega) ∧
        poissonOrderAdjRoot 10 (by omega) < 0.231649) :=
  ⟨table_row_bounds (by omega) 1291502 1291503 (by norm_num) (by norm_num) (by decide) (by decide),
    table_row_bounds (by omega) 821876 821877 (by norm_num) (by norm_num) (by decide) (by decide),
    table_row_bounds (by omega) 602607 602608 (by norm_num) (by norm_num) (by decide) (by decide),
    table_row_bounds (by omega) 475672 475673 (by norm_num) (by norm_num) (by decide) (by decide),
    table_row_bounds (by omega) 392901 392902 (by norm_num) (by norm_num) (by decide) (by decide),
    table_row_bounds (by omega) 334663 334664 (by norm_num) (by norm_num) (by decide) (by decide),
    table_row_bounds (by omega) 291459 291460 (by norm_num) (by norm_num) (by decide) (by decide),
    table_row_bounds (by omega) 258135 258136 (by norm_num) (by norm_num) (by decide) (by decide),
    table_row_bounds (by omega) 231648 231649 (by norm_num) (by norm_num) (by decide) (by decide)⟩

end Papers.arxiv_2310_05671
