module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Structure of the probability
   mass function of the Poisson distribution of order $k$", arXiv:2309.13493,
   https://arxiv.org/abs/2309.13493. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13493.FirstDoubleMode

/-!
# Mode Jumps, Second Double Mode at $k = 2$, Sharpness, and Scaled Peak Asymptotics

This module formalizes the remaining structural results of Sections 3 and 5 of `arXiv:2309.13493`:

1. **First mode jump across $\hat\lambda_k$ (Section 3.6, line 717)**: for every $k \ge 2$, the
   mode jumps from $0$ (unique mode for $\lambda < \hat\lambda_k$) to $\hat m_k \ge k \ge 2$ at
   $\lambda = \hat\lambda_k$, skipping at least $1, \dots, k - 1$ (`firstDoubleMode_jump_ge_order`).
2. **Second double mode at $(2, 4)$ for $k = 2$ (Section 3.2 Item 4, Section 3.5 Item 1(d))**:
   existence of $\lambda_* \in (1, 2)$ where $h_2(2; \lambda_*) = h_2(4; \lambda_*)$ and
   `IsDoubleOrderPoissonMode 2 \lambda_* 2 4` (`exists_secondDoubleMode_two`).
3. **Sharpness of the non-asymptotic mode lower bound at $k = 2, \lambda = 4/3$ (Section 5
   Item 6)**: proof that $2$ is the unique mode of `orderPoissonMeasure 2 _ (4 / 3) _` and
   equals $\lfloor \kappa(2) \cdot (4/3) \rfloor - 2$ (`isUniqueOrderPoissonMode_two_four_thirds`).
4. **Conjectured non-asymptotic mode lower bound and counterexample (Section 5, Conjecture
   `conj:mode_low_bound`, eq. `eq:non_asymp_mode_lower_bound`, Item 1)**:
   - Canonical `Prop` definition `OrderPoissonModeLowerBoundConjecture` and conditional two-sided
     bounds $\lfloor \kappa \lambda \rfloor - k \le m_k(\lambda) \le \lfloor \kappa \lambda \rfloor$
     on $(\hat\lambda_k, 2)$ (`orderPoissonMode_bounds_of_conjecture`).
   - Counterexample refuting $m_k(\lambda) \le \lfloor \kappa \lambda \rfloor -
     \lfloor (3k + 5)/8 \rfloor$ for $\lambda < 2$ at $k = 2, \lambda = 3/2$
     (`not_forall_orderPoissonMode_le_floor_sub_shift`).
5. **Scaled standard deviation and mean-mode difference identities (Section 5, eqs. (5.5)–(5.7))**:
   - $\sigma_k(\lambda) / \kappa = \sqrt{2\lambda / 3}\sqrt{1/k + 1/(k+1)}$
     (`orderPoissonStdDev_div_kappa_eq`) and strict decrease in $k$
     (`orderPoissonStdDev_div_kappa_strictAnti`).
   - $(\mu_k(n/\kappa) - (n - \lfloor (3k+5)/8 \rfloor)) / \kappa \le \frac{1}{4}(5/k - 2/(k+1))$
     (`asymptoticMeanModeDiff_div_kappa_le`) and strict decrease in $k$
     (`asymptoticMeanModeDiffBound_strictAnti`).

## Main declarations

- `Papers.arxiv_2309_13493.firstDoubleMode_jump_ge_order`: universal mode jump of size $\ge k$
  at $\hat\lambda_k$ for $k \ge 2$.
- `Papers.arxiv_2309_13493.exists_secondDoubleMode_two`: existence of the second double mode
  $(2, 4)$ for $k = 2$.
- `Papers.arxiv_2309_13493.isUniqueOrderPoissonMode_two_four_thirds`: sharpness witness
  $m_2(4/3) = 2 = \lfloor \kappa(2) \cdot (4/3) \rfloor - 2$.
- `Papers.arxiv_2309_13493.OrderPoissonModeLowerBoundConjecture`: Section 5 Conjecture
  `conj:mode_low_bound`.
- `Papers.arxiv_2309_13493.not_forall_orderPoissonMode_le_floor_sub_shift`: Section 5 Item 1
  counterexample for $\lambda < 2$.
- `Papers.arxiv_2309_13493.orderPoissonStdDev_div_kappa_eq`,
  `Papers.arxiv_2309_13493.asymptoticMeanModeDiff_div_kappa_le`: Section 5 scaled peak width
  and mean-mode gap formulas.

## Source correspondence

- `CC23_6.tex`, Section 3.2 Item 4 & Section 3.5 Item 1(d):
  `exists_secondDoubleMode_two`.
- `CC23_6.tex`, Section 3.6 (`\label{sec:excluded}`, universal mode
  jump): `firstDoubleMode_jump_ge_order`.
- `CC23_6.tex`, Section 5 (`\label{sec:mode}`, Conjecture
  `conj:mode_low_bound`, Items 1, 3, 6, and eqs. (5.5)–(5.7)):
  `OrderPoissonModeLowerBoundConjecture`, `orderPoissonMode_bounds_of_conjecture`,
  `not_forall_orderPoissonMode_le_floor_sub_shift`, `isUniqueOrderPoissonMode_two_four_thirds`,
  `orderPoissonStdDev_div_kappa_eq`, `orderPoissonStdDev_div_kappa_strictAnti`,
  `asymptoticMeanModeDiff_div_kappa_le`, `asymptoticMeanModeDiffBound_strictAnti`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2309_13493

/-! ### Universal First Mode Jump Across $\hat\lambda_k$ (Section 3.6) -/

/-- **Section 3.6 Universal Mode Jump**: for every $k \ge 2$, $0$ is the unique mode for
$0 < \lambda < \hat\lambda_k$, and at $\lambda = \hat\lambda_k$ there is a double mode at $0$ and
$\hat m_k$ with jump $\hat m_k - 0 \ge k \ge 2$ (skipping all integers in $[1, k - 1]$). -/
theorem firstDoubleMode_jump_ge_order {k : ℕ} (hk : 2 ≤ k) :
    (∀ lam : ℝ, 0 < lam → lam < firstDoubleModeRate k hk → IsUniqueOrderPoissonMode k lam 0) ∧
      IsDoubleOrderPoissonMode k (firstDoubleModeRate k hk) 0 (firstDoubleModeLoc k hk) ∧
      k ≤ firstDoubleModeLoc k hk :=
  ⟨fun _ h0 hlt ↦ isUniqueOrderPoissonMode_zero_of_lt_firstDoubleModeRate hk h0 hlt,
    isDoubleOrderPoissonMode_firstDoubleMode k hk,
    firstDoubleModeLoc_ge_order k hk⟩

/-! ### Tail Bound for $k = 2$ and $\lambda < 5/3$ -/

private lemma orderPoissonScaledPmf_two_le_of_ge_five {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam_lt : lam < 5 / 3) (B : ℝ)
    (h3 : orderPoissonScaledPmf 2 lam 3 ≤ B)
    (h4 : orderPoissonScaledPmf 2 lam 4 ≤ B) :
    ∀ n : ℕ, 3 ≤ n → orderPoissonScaledPmf 2 lam n ≤ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn3
    rcases eq_or_lt_of_le hn3 with rfl | hn4
    · exact h3
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn4) with rfl | hn5
      · exact h4
      · have hrec := orderPoissonScaledPmf_recurrence (by omega : 1 ≤ 2) (by omega : 1 ≤ n) lam
        rw [Nat.min_eq_left (by omega : 2 ≤ n)] at hrec
        have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 2, (j : ℝ) * orderPoissonScaledPmf 2 lam (n - j) =
            orderPoissonScaledPmf 2 lam (n - 1) + 2 * orderPoissonScaledPmf 2 lam (n - 2) := by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
            Finset.sum_Icc_succ_top (by omega : 1 ≤ 1)]
          simp
        rw [hsum] at hrec
        have hB : 0 ≤ B := (orderPoissonScaledPmf_nonneg 2 hlam0 3).trans h3
        have hnm1 : orderPoissonScaledPmf 2 lam (n - 1) ≤ B := ih (n - 1) (by omega) (by omega)
        have hnm2 : orderPoissonScaledPmf 2 lam (n - 2) ≤ B := ih (n - 2) (by omega) (by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn_ge5 : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn5
        have hprod : (n : ℝ) * orderPoissonScaledPmf 2 lam n ≤ (n : ℝ) * B := by
          calc (n : ℝ) * orderPoissonScaledPmf 2 lam n
              = lam * (orderPoissonScaledPmf 2 lam (n - 1) +
                  2 * orderPoissonScaledPmf 2 lam (n - 2)) := hrec
            _ ≤ lam * (B + 2 * B) :=
                mul_le_mul_of_nonneg_left (by linarith) hlam0
            _ = 3 * lam * B := by ring
            _ ≤ 5 * B := mul_le_mul_of_nonneg_right (by linarith) hB
            _ ≤ (n : ℝ) * B := mul_le_mul_of_nonneg_right hn_ge5 hB
        exact (mul_le_mul_iff_of_pos_left hn_pos).mp hprod

/-! ### Second Double Mode at $(2, 4)$ for $k = 2$ (Section 3.2 Item 4 & Section 3.5 Item 1(d)) -/

/-- **Second Double Mode for $k = 2$ (Section 3.2 Item 4 & Section 3.5 Item 1(d))**: there exists
$\lambda_* \in (1.34, 1.35)$ at which $h_2(2; \lambda_*) = h_2(4; \lambda_*)$ and the Poisson
distribution of order $2$ has a double mode at $2$ and $4$. -/
theorem exists_secondDoubleMode_two :
    ∃ lam : ℝ, 1.34 < lam ∧ lam < 1.35 ∧
      orderPoissonScaledPmf 2 lam 2 = orderPoissonScaledPmf 2 lam 4 ∧
      IsDoubleOrderPoissonMode 2 lam 2 4 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 / 24 + x ^ 2 / 2 - 1
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg1 : g 1.34 ≤ 0 := by unfold g; norm_num
  have hg2 : 0 ≤ g 1.35 := by unfold g; norm_num
  obtain ⟨lam, hmem, hroot⟩ := intermediate_value_Icc (by norm_num : (1.34 : ℝ) ≤ 1.35)
    hg_cont.continuousOn ⟨hg1, hg2⟩
  dsimp only [g] at hroot
  have hlt1 : 1.34 < lam := by
    refine lt_of_le_of_ne hmem.1 fun h ↦ ?_
    rw [← h] at hroot; norm_num at hroot
  have hlt2 : lam < 1.35 := by
    refine lt_of_le_of_ne hmem.2 fun h ↦ ?_
    rw [h] at hroot; norm_num at hroot
  have hlam0 : 0 < lam := by linarith
  have heq24 : orderPoissonScaledPmf 2 lam 2 = orderPoissonScaledPmf 2 lam 4 := by
    rw [orderPoissonScaledPmf_two_arg le_rfl, orderPoissonScaledPmf_two_four]
    calc lam + lam ^ 2 / 2
        = lam ^ 2 / 2 + lam ^ 3 / 2 + lam ^ 4 / 24 - lam * (lam ^ 3 / 24 + lam ^ 2 / 2 - 1) := by
          ring
      _ = lam ^ 2 / 2 + lam ^ 3 / 2 + lam ^ 4 / 24 := by rw [hroot]; ring
  have hlt0 : orderPoissonScaledPmf 2 lam 0 < orderPoissonScaledPmf 2 lam 2 := by
    rw [orderPoissonScaledPmf_zero_arg, orderPoissonScaledPmf_two_arg le_rfl]
    nlinarith
  have hlt1' : orderPoissonScaledPmf 2 lam 1 < orderPoissonScaledPmf 2 lam 2 := by
    rw [orderPoissonScaledPmf_one_arg (by omega : 1 ≤ 2), orderPoissonScaledPmf_two_arg le_rfl]
    nlinarith
  have hlt3 : orderPoissonScaledPmf 2 lam 3 < orderPoissonScaledPmf 2 lam 2 := by
    rw [orderPoissonScaledPmf_two_three, orderPoissonScaledPmf_two_arg le_rfl]
    have hcube : lam ^ 3 = 24 - 12 * lam ^ 2 := by linarith
    have hsq : (1.34 : ℝ) ^ 2 < lam ^ 2 := by nlinarith
    nlinarith
  have htail := orderPoissonScaledPmf_two_le_of_ge_five hlam0.le (by linarith : lam < 5 / 3)
    (orderPoissonScaledPmf 2 lam 2) hlt3.le heq24.ge
  have hm2 : IsOrderPoissonMode 2 lam 2 := by
    rw [isOrderPoissonMode_iff_scaled]
    intro n
    rcases n with _ | _ | _ | n'
    · exact hlt0.le
    · exact hlt1'.le
    · exact le_rfl
    · exact htail (n' + 3) (by omega)
  have hm4 : IsOrderPoissonMode 2 lam 4 := by
    rw [isOrderPoissonMode_iff_scaled]
    intro n
    rw [← heq24]
    exact (isOrderPoissonMode_iff_scaled 2 lam 2).mp hm2 n
  exact ⟨lam, hlt1, hlt2, heq24, ⟨by omega, hm2, hm4⟩⟩

/-! ### Sharpness of Conjecture 5.1 at $k = 2, \lambda = 4/3$ (Section 5 Item 6) -/

/-- **Section 5 Item 6 Sharpness Witness**: at $k = 2$ and $\lambda = 4/3$, $2$ is the unique mode
of the Poisson distribution of order $2$, and $2 = \lfloor \kappa(2) \cdot (4/3) \rfloor - 2$. -/
theorem isUniqueOrderPoissonMode_two_four_thirds :
    IsUniqueOrderPoissonMode 2 (4 / 3) 2 ∧
      (2 : ℤ) = ⌊(kappa 2 : ℝ) * (4 / 3 : ℝ)⌋ - 2 := by
  have h0 : orderPoissonScaledPmf 2 (4 / 3) 0 < orderPoissonScaledPmf 2 (4 / 3) 2 := by
    rw [orderPoissonScaledPmf_zero_arg, orderPoissonScaledPmf_two_arg le_rfl]; norm_num
  have h1 : orderPoissonScaledPmf 2 (4 / 3) 1 < orderPoissonScaledPmf 2 (4 / 3) 2 := by
    rw [orderPoissonScaledPmf_one_arg (by omega : 1 ≤ 2), orderPoissonScaledPmf_two_arg le_rfl]
    norm_num
  have h3 : orderPoissonScaledPmf 2 (4 / 3) 3 < orderPoissonScaledPmf 2 (4 / 3) 2 := by
    rw [orderPoissonScaledPmf_two_three, orderPoissonScaledPmf_two_arg le_rfl]; norm_num
  have h4 : orderPoissonScaledPmf 2 (4 / 3) 4 < orderPoissonScaledPmf 2 (4 / 3) 2 := by
    rw [orderPoissonScaledPmf_two_four, orderPoissonScaledPmf_two_arg le_rfl]; norm_num
  have htail := orderPoissonScaledPmf_two_le_of_ge_five (by norm_num) (by norm_num)
    (orderPoissonScaledPmf 2 (4 / 3) 2) h3.le h4.le
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [isOrderPoissonMode_iff_scaled]
    constructor
    · intro hn
      rcases n with _ | _ | _ | _ | _ | n'
      · exfalso; exact not_le_of_gt h0 (hn 2)
      · exfalso; exact not_le_of_gt h1 (hn 2)
      · rfl
      · exfalso; exact not_le_of_gt h3 (hn 2)
      · exfalso; exact not_le_of_gt h4 (hn 2)
      · exfalso
        have h5 : orderPoissonScaledPmf 2 (4 / 3) (n' + 5) <
            orderPoissonScaledPmf 2 (4 / 3) 2 := by
          have hrec := orderPoissonScaledPmf_recurrence (by omega : 1 ≤ 2)
            (by omega : 1 ≤ n' + 5) (4 / 3 : ℝ)
          rw [Nat.min_eq_left (by omega : 2 ≤ n' + 5)] at hrec
          have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 2,
              (j : ℝ) * orderPoissonScaledPmf 2 (4 / 3) (n' + 5 - j) =
              orderPoissonScaledPmf 2 (4 / 3) (n' + 4) +
                2 * orderPoissonScaledPmf 2 (4 / 3) (n' + 3) := by
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
              Finset.sum_Icc_succ_top (by omega : 1 ≤ 1)]
            simp
          rw [hsum] at hrec
          have ha := htail (n' + 4) (by omega)
          have hb := htail (n' + 3) (by omega)
          have h2val : orderPoissonScaledPmf 2 (4 / 3) 2 = 20 / 9 := by
            rw [orderPoissonScaledPmf_two_arg le_rfl]; norm_num
          have hn_ge5 : (5 : ℝ) ≤ ((n' + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ n' + 5)
          have hnonneg := orderPoissonScaledPmf_nonneg 2 (by norm_num : (0 : ℝ) ≤ 4 / 3) (n' + 5)
          nlinarith
        exact not_le_of_gt h5 (hn 2)
    · rintro rfl m
      rcases m with _ | _ | _ | m'
      · exact h0.le
      · exact h1.le
      · exact le_rfl
      · exact htail (m' + 3) (by omega)
  · have hkappa2 : kappa 2 = 3 := rfl
    rw [hkappa2]
    norm_num

/-! ### Conjectured Non-Asymptotic Mode Lower Bound and Counterexample (Section 5) -/

/-- **Section 5 Conjecture (`\label{conj:mode_low_bound}`, eq. `eq:non_asymp_mode_lower_bound`)**:
for every $k \ge 2$ and $\lambda \in (\hat\lambda_k, 2)$, every mode $m$ of the Poisson
distribution of order $k$ satisfies $m \ge \lfloor \kappa \lambda \rfloor - k$. -/
def OrderPoissonModeLowerBoundConjecture : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (lam : ℝ),
    firstDoubleModeRate k hk < lam → lam < 2 →
      ∀ m : ℕ, IsOrderPoissonMode k lam m →
        ⌊(kappa k : ℝ) * lam⌋ - (k : ℤ) ≤ (m : ℤ)

/-- Combined two-sided mode bounds on $(\hat\lambda_k, 2)$ under Conjecture 5.1 and
Georghiou–Philippou–Saghafi Theorem 2.1 (`CC23_6.tex`, Section 5 Item 3). -/
theorem orderPoissonMode_bounds_of_conjecture
    (hconj : OrderPoissonModeLowerBoundConjecture)
    {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (hgt : firstDoubleModeRate k hk < lam) (hlt : lam < 2)
    {m : ℕ} (hm : IsOrderPoissonMode k lam m) :
    ⌊(kappa k : ℝ) * lam⌋ - (k : ℤ) ≤ (m : ℤ) ∧
      (m : ℤ) ≤ ⌊orderPoissonMean k lam⌋ := by
  have hlam0 : 0 < lam := (firstDoubleModeRate_pos k hk).trans hgt
  exact ⟨hconj k hk lam hgt hlt m hm,
    isOrderPoissonMode_le_floor_mean (by omega : 1 ≤ k) hlam0 hm⟩

/-- **Section 5 Item 1 Counterexample**: the large-$\lambda$ upper bound
$m_k(\lambda) \le \lfloor \kappa \lambda \rfloor - \lfloor (3k + 5)/8 \rfloor$ does not hold for
all $k \ge 2$ and $\lambda \in (\hat\lambda_k, 2)$ (witnessed at $k = 2, \lambda = 3/2$, where any
mode $m$ satisfies $m \ge 4 > 3 = \lfloor \kappa(2) \cdot (3/2) \rfloor - \lfloor 11/8 \rfloor$). -/
theorem not_forall_orderPoissonMode_le_floor_sub_shift :
    ¬ (∀ (k : ℕ) (hk : 2 ≤ k) (lam : ℝ),
        firstDoubleModeRate k hk < lam → lam < 2 →
          ∀ m : ℕ, IsOrderPoissonMode k lam m →
            (m : ℤ) ≤ ⌊(kappa k : ℝ) * lam⌋ - (((3 * k + 5) / 8 : ℕ) : ℤ)) := by
  intro hall
  have hlam_gt : firstDoubleModeRate 2 le_rfl < (3 / 2 : ℝ) :=
    (firstDoubleModeRate_lt_one 2 le_rfl).trans (by norm_num)
  have hlam0 : (0 : ℝ) < 3 / 2 := by norm_num
  have h0_lt : orderPoissonScaledPmf 2 (3 / 2) 0 < orderPoissonScaledPmf 2 (3 / 2) 4 := by
    rw [orderPoissonScaledPmf_zero_arg, orderPoissonScaledPmf_two_four]; norm_num
  have h2_lt : orderPoissonScaledPmf 2 (3 / 2) 2 < orderPoissonScaledPmf 2 (3 / 2) 4 := by
    rw [orderPoissonScaledPmf_two_arg le_rfl, orderPoissonScaledPmf_two_four]; norm_num
  have h3_lt : orderPoissonScaledPmf 2 (3 / 2) 3 < orderPoissonScaledPmf 2 (3 / 2) 4 := by
    rw [orderPoissonScaledPmf_two_three, orderPoissonScaledPmf_two_four]; norm_num
  have htail := orderPoissonScaledPmf_two_le_of_ge_five hlam0.le (by norm_num)
    (orderPoissonScaledPmf 2 (3 / 2) 4) h3_lt.le le_rfl
  have hex_mode : ∃ m : ℕ, IsOrderPoissonMode 2 (3 / 2) m := by
    refine ⟨4, ?_⟩
    rw [isOrderPoissonMode_iff_scaled]
    intro n
    rcases n with _ | _ | _ | _ | _ | n'
    · exact h0_lt.le
    · have h1_lt : orderPoissonScaledPmf 2 (3 / 2) 1 < orderPoissonScaledPmf 2 (3 / 2) 2 := by
        simpa using orderPoissonScaledPmf_lt_of_Icc (k := 2) (n := 2) le_rfl le_rfl hlam0
      exact (h1_lt.trans h2_lt).le
    · exact h2_lt.le
    · exact h3_lt.le
    · exact le_rfl
    · exact htail (n' + 5) (by omega)
  obtain ⟨m, hm⟩ := hex_mode
  have hm_ge4 : 4 ≤ m := by
    by_contra hlt4
    have hm_sc := (isOrderPoissonMode_iff_scaled 2 (3 / 2) m).mp hm 4
    rcases m with _ | _ | _ | _ | _
    · exact not_le_of_gt h0_lt hm_sc
    · exact not_isOrderPoissonMode_one le_rfl hlam0 hm
    · exact not_le_of_gt h2_lt hm_sc
    · exact not_le_of_gt h3_lt hm_sc
    · omega
  have hbound := hall 2 le_rfl (3 / 2) hlam_gt (by norm_num) m hm
  have hkappa2 : kappa 2 = 3 := rfl
  have hfloor : ⌊(kappa 2 : ℝ) * (3 / 2 : ℝ)⌋ = 4 := by
    rw [hkappa2]
    norm_num
  have hshift : ((3 * 2 + 5) / 8 : ℕ) = 1 := rfl
  rw [hfloor, hshift] at hbound
  omega

/-! ### Scaled Peak Width and Mean–Mode Gap Asymptotics (Section 5, eqs. (5.5)–(5.7)) -/

/-- **Section 5 Equation (5.5)**: for $k \ge 1$ and $\lambda \ge 0$, the scaled standard
deviation satisfies
$$\frac{\sigma_k(\lambda)}{\kappa(k)} = \sqrt{\frac{2\lambda}{3}} \,
\sqrt{\frac{1}{k} + \frac{1}{k + 1}} \,.$$ -/
theorem orderPoissonStdDev_div_kappa_eq {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.sqrt (orderPoissonVar k lam) / (kappa k : ℝ) =
      Real.sqrt (2 * lam / 3) * Real.sqrt (1 / (k : ℝ) + 1 / ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkappa_pos : (0 : ℝ) < (kappa k : ℝ) := Nat.cast_pos.mpr (kappa_pos hk)
  have hvar_nonneg : 0 ≤ orderPoissonVar k lam := by
    rw [orderPoissonVar_def]; positivity
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * lam / 3),
    div_eq_iff hkappa_pos.ne', ← Real.sqrt_sq hkappa_pos.le,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [orderPoissonVar_def, kappa_cast]
  field_simp [hk_pos.ne', hkp1_pos.ne']
  ring

/-- **Section 5 Scaled Peak-Width Monotonicity**: for $\lambda > 0$, the scaled standard
deviation $k \mapsto \sigma_k(\lambda) / \kappa(k)$ is strictly decreasing on
$\{k \in \mathbb{N} : 1 \le k\}$. -/
theorem orderPoissonStdDev_div_kappa_strictAnti {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (fun k : ℕ ↦ Real.sqrt (orderPoissonVar k lam) / (kappa k : ℝ))
      {k : ℕ | 1 ≤ k} := by
  intro k₁ hk₁ k₂ hk₂ hlt
  dsimp only [Set.mem_ofPred_eq] at hk₁ hk₂ ⊢
  rw [orderPoissonStdDev_div_kappa_eq hk₁ hlam.le, orderPoissonStdDev_div_kappa_eq hk₂ hlam.le]
  refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr (by positivity))
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₂_ge1 : 1 ≤ k₂ := hk₂
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_lt : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hlt
  have h1 : 1 / (k₂ : ℝ) < 1 / (k₁ : ℝ) := one_div_lt_one_div_of_lt hk₁_pos hk_lt
  have h2 : 1 / ((k₂ : ℝ) + 1) < 1 / ((k₁ : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- **Section 5 Equations (5.6)–(5.7)**: for $k \ge 1$ and $n \ge \lfloor (3k + 5)/8 \rfloor$,
setting $\lambda = n / \kappa(k)$ and $m_{\mathrm{asymp}} = n - \lfloor (3k + 5)/8 \rfloor$,
$$\frac{\mu_k(\lambda) - m_{\mathrm{asymp}}}{\kappa(k)} =
\frac{\lfloor (3k + 5)/8 \rfloor}{\kappa(k)} \le
\frac{1}{4}\Bigl(\frac{5}{k} - \frac{2}{k + 1}\Bigr) \,.$$ -/
theorem asymptoticMeanModeDiff_div_kappa_le {k n : ℕ} (hk : 1 ≤ k)
    (hn : (3 * k + 5) / 8 ≤ n) :
    (orderPoissonMean k ((n : ℝ) / (kappa k : ℝ)) -
        ((n - (3 * k + 5) / 8 : ℕ) : ℝ)) / (kappa k : ℝ) ≤
      (1 / 4 : ℝ) * (5 / (k : ℝ) - 2 / ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkappa_pos : (0 : ℝ) < (kappa k : ℝ) := Nat.cast_pos.mpr (kappa_pos hk)
  have hmean : orderPoissonMean k ((n : ℝ) / (kappa k : ℝ)) = (n : ℝ) := by
    rw [orderPoissonMean_def, mul_div_cancel₀ _ hkappa_pos.ne']
  rw [hmean, Nat.cast_sub hn, sub_sub_cancel]
  have hfloor_le : (((3 * k + 5) / 8 : ℕ) : ℝ) ≤ (3 * (k : ℝ) + 5) / 8 := by
    have hmul : 8 * ((3 * k + 5) / 8) ≤ 3 * k + 5 := Nat.mul_div_le (3 * k + 5) 8
    have hmul_r : (8 : ℝ) * (((3 * k + 5) / 8 : ℕ) : ℝ) ≤ 3 * (k : ℝ) + 5 := by exact_mod_cast hmul
    linarith
  calc (((3 * k + 5) / 8 : ℕ) : ℝ) / (kappa k : ℝ)
      ≤ ((3 * (k : ℝ) + 5) / 8) / (kappa k : ℝ) :=
        div_le_div_of_nonneg_right hfloor_le hkappa_pos.le
    _ = (1 / 4 : ℝ) * (5 / (k : ℝ) - 2 / ((k : ℝ) + 1)) := by
        rw [kappa_cast]
        field_simp [hk_pos.ne', hkp1_pos.ne']
        ring

/-- **Section 5 Mean–Mode Gap Monotonicity**: the upper bound
$k \mapsto \frac{1}{4}\bigl(\frac{5}{k} - \frac{2}{k + 1}\bigr)$ is strictly decreasing on
$\{k \in \mathbb{N} : 1 \le k\}$. -/
theorem asymptoticMeanModeDiffBound_strictAnti :
    StrictAntiOn (fun k : ℕ ↦ (1 / 4 : ℝ) * (5 / (k : ℝ) - 2 / ((k : ℝ) + 1)))
      {k : ℕ | 1 ≤ k} := by
  intro k₁ hk₁ k₂ hk₂ hlt
  dsimp only [Set.mem_ofPred_eq] at hk₁ hk₂ ⊢
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₂_ge1 : 1 ≤ k₂ := hk₂
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkp1₁ : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
  have hkp1₂ : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
  have hk_lt : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hdiff : (5 / (k₁ : ℝ) - 2 / ((k₁ : ℝ) + 1)) - (5 / (k₂ : ℝ) - 2 / ((k₂ : ℝ) + 1)) =
      ((k₂ : ℝ) - (k₁ : ℝ)) * (3 * (k₁ : ℝ) * (k₂ : ℝ) + 5 * ((k₁ : ℝ) + (k₂ : ℝ)) + 5) /
        ((k₁ : ℝ) * (k₂ : ℝ) * ((k₁ : ℝ) + 1) * ((k₂ : ℝ) + 1)) := by
    field_simp [hk₁_pos.ne', hk₂_pos.ne', hkp1₁.ne', hkp1₂.ne']
    ring
  have hpos : 0 < (5 / (k₁ : ℝ) - 2 / ((k₁ : ℝ) + 1)) - (5 / (k₂ : ℝ) - 2 / ((k₂ : ℝ) + 1)) := by
    rw [hdiff]
    positivity
  linarith

end Papers.arxiv_2309_13493
