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

public import Papers.arxiv_2309_13493.MomentsAndRecurrences

/-!
# Mode Structure, Threshold $r_k$, and Excluded Mode Values

This module formalizes the mode characterization, threshold parameter $r_k$, and excluded mode
values for the Poisson distribution of order $k$ (`arXiv:2309.13493`, Sections 2, 3.1, and 3.6):

1. **Modes and standard Poisson ($k = 1$) classification (Section 2, Section 3.1)**: global
   maximizers of $f_k(n; \lambda)$ (`IsOrderPoissonMode`), uniqueness (`IsUniqueOrderPoissonMode`),
   double modes (`IsDoubleOrderPoissonMode`), the upper bound $m \le \lfloor \kappa \lambda \rfloor$
   (Georghiou, Philippou, and Saghafi 2013, eq. `eq:mode_Georghiou_etal_Thm2.1`), and the exact
   classification of modes at $k = 1$.
2. **Threshold parameter $r_k$ and $[1, k]$ monotonicity (Section 2, Items 2–4)**: existence and
   uniqueness of $r_k \in (0, 1)$ solving $h_k(k; r_k) = 1$ for $k \ge 2$ (`orderPoissonRk`),
   strict monotonicity of $n \mapsto h_k(n; \lambda)$ on $\{1, \dots, k\}$ (Kwon and Philippou
   2023, Lemma 1), and local maximality $h_k(k; \lambda) > h_k(k + 1; \lambda)$ for
   $0 < \lambda \le r_k$ (Kwon and Philippou 2023, Lemma 3).
3. **Excluded mode values (Section 3.6, `\label{sec:excluded}`)**: proof that for all $k \ge 2$
   and $\lambda > 0$, neither $1$ nor $k + 1$ can ever be a mode.

## Main declarations

- `Papers.arxiv_2309_13493.IsOrderPoissonMode`,
  `Papers.arxiv_2309_13493.IsUniqueOrderPoissonMode`,
  `Papers.arxiv_2309_13493.IsDoubleOrderPoissonMode`: mode predicates.
- `Papers.arxiv_2309_13493.isOrderPoissonMode_le_floor_mean`: upper bound
  $m \le \lfloor \kappa \lambda \rfloor$.
- `Papers.arxiv_2309_13493.orderPoissonRk`: unique positive root $r_k \in (0, 1)$ of
  $h_k(k; \lambda) = 1$ for $k \ge 2$.
- `Papers.arxiv_2309_13493.orderPoissonScaledPmf_strictMonoOn_Icc`,
  `Papers.arxiv_2309_13493.orderPoissonScaledPmf_k_gt_succ`: Kwon–Philippou Lemmas 1 and 3.
- `Papers.arxiv_2309_13493.not_isOrderPoissonMode_one`,
  `Papers.arxiv_2309_13493.not_isOrderPoissonMode_succ_order`: $1$ and $k + 1$ are never modes.

## Source correspondence

- `CC23_6.tex`, Section 2 (mode definition, $k=1$ modes, Items 2–4):
  `IsOrderPoissonMode`, `isOrderPoissonMode_one_iff_of_not_natCast`,
  `isOrderPoissonMode_one_natCast_iff`, `orderPoissonRk`,
  `orderPoissonScaledPmf_strictMonoOn_Icc`, `orderPoissonScaledPmf_k_gt_succ`,
  `isStrictLocalMaxScaledPmf_self`.
- `CC23_6.tex`, Section 3.1 (`\label{sec:pmf_gen}`) and Section 3.6
  (`\label{sec:excluded}`): `not_isOrderPoissonMode_one`, `not_isOrderPoissonMode_succ_order`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2309_13493

/-! ### Modes of the Poisson Distribution of Order $k$ -/

/-- `m : ℕ` is a mode (global maximizer of the probability mass function) of the Poisson
distribution of order $k$ with rate parameter $\lambda$ (Section 2). -/
def IsOrderPoissonMode (k : ℕ) (lam : ℝ) (m : ℕ) : Prop :=
  ∀ n : ℕ, orderPoissonPmfReal k lam n ≤ orderPoissonPmfReal k lam m

/-- `m : ℕ` is the unique mode of the Poisson distribution of order $k$ with rate $\lambda$. -/
def IsUniqueOrderPoissonMode (k : ℕ) (lam : ℝ) (m : ℕ) : Prop :=
  ∀ n : ℕ, IsOrderPoissonMode k lam n ↔ n = m

/-- `m₁ ≠ m₂` are joint modes (a double mode) of the Poisson distribution of order $k$ with
rate $\lambda$ (Section 2). -/
def IsDoubleOrderPoissonMode (k : ℕ) (lam : ℝ) (m₁ m₂ : ℕ) : Prop :=
  m₁ ≠ m₂ ∧ IsOrderPoissonMode k lam m₁ ∧ IsOrderPoissonMode k lam m₂

/-- `m` is a strict local maximum of the scaled PMF $h_k(\cdot; \lambda)$ (for $m \ge 1$,
strictly larger than both neighbors $m - 1$ and $m + 1$). -/
def IsStrictLocalMaxScaledPmf (k : ℕ) (lam : ℝ) (m : ℕ) : Prop :=
  (0 < m → orderPoissonScaledPmf k lam (m - 1) < orderPoissonScaledPmf k lam m) ∧
    orderPoissonScaledPmf k lam (m + 1) < orderPoissonScaledPmf k lam m

/-- Since $f_k(n; \lambda) = e^{-k\lambda} h_k(n; \lambda)$ with $e^{-k\lambda} > 0$, mode
maximality is equivalent to maximizing the scaled PMF $h_k(n; \lambda)$. -/
theorem isOrderPoissonMode_iff_scaled (k : ℕ) (lam : ℝ) (m : ℕ) :
    IsOrderPoissonMode k lam m ↔
      ∀ n : ℕ, orderPoissonScaledPmf k lam n ≤ orderPoissonScaledPmf k lam m := by
  simp only [IsOrderPoissonMode, orderPoissonPmfReal_def]
  have hexp : 0 < Real.exp (-((k : ℝ) * lam)) := Real.exp_pos _
  exact forall_congr' fun n ↦ mul_le_mul_iff_of_pos_left hexp

/-- Uniqueness of a mode implies it is a mode. -/
theorem IsUniqueOrderPoissonMode.isMode {k : ℕ} {lam : ℝ} {m : ℕ}
    (h : IsUniqueOrderPoissonMode k lam m) : IsOrderPoissonMode k lam m :=
  (h m).mpr rfl

/-- **Mode upper bound (Georghiou, Philippou, and Saghafi 2013, Thm. 2.1, eq.
`eq:mode_Georghiou_etal_Thm2.1`)**: for $k \ge 1$ and $\lambda > 0$, every mode $m$ satisfies
$m \le \lfloor \kappa \lambda \rfloor$. -/
theorem isOrderPoissonMode_le_floor_mean {k m : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (hm : IsOrderPoissonMode k lam m) :
    (m : ℤ) ≤ ⌊orderPoissonMean k lam⌋ := by
  rw [Int.le_floor]
  cases m with
  | zero =>
      rw [Nat.cast_zero, Int.cast_zero, orderPoissonMean_def]
      exact mul_nonneg (Nat.cast_nonneg _) hlam.le
  | succ m' =>
      set m := m' + 1
      have hm_scaled := (isOrderPoissonMode_iff_scaled k lam m).mp hm
      have hrec := orderPoissonScaledPmf_recurrence hk (by omega : 1 ≤ m) lam
      have hsum_le : ∑ j ∈ Finset.Icc 1 (min k m), (j : ℝ) * orderPoissonScaledPmf k lam (m - j) ≤
          ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * orderPoissonScaledPmf k lam m := by
        calc ∑ j ∈ Finset.Icc 1 (min k m), (j : ℝ) * orderPoissonScaledPmf k lam (m - j)
            ≤ ∑ j ∈ Finset.Icc 1 (min k m), (j : ℝ) * orderPoissonScaledPmf k lam m := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (hm_scaled (m - j)) (Nat.cast_nonneg j)
          _ ≤ ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * orderPoissonScaledPmf k lam m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (Nat.min_le_left k m)) fun j _ _ ↦ ?_
              exact mul_nonneg (Nat.cast_nonneg j)
                (orderPoissonScaledPmf_nonneg k hlam.le m)
      have hkappa_sum : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * orderPoissonScaledPmf k lam m =
          (kappa k : ℝ) * orderPoissonScaledPmf k lam m := by
        rw [← Finset.sum_mul]
        congr 1
        simpa using congr_arg (Nat.cast : ℕ → ℝ) (sum_Icc_eq_kappa k)
      have hmul : (m : ℝ) * orderPoissonScaledPmf k lam m ≤
          orderPoissonMean k lam * orderPoissonScaledPmf k lam m := by
        calc (m : ℝ) * orderPoissonScaledPmf k lam m
            = lam * ∑ j ∈ Finset.Icc 1 (min k m),
                (j : ℝ) * orderPoissonScaledPmf k lam (m - j) := hrec
          _ ≤ lam * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * orderPoissonScaledPmf k lam m :=
              mul_le_mul_of_nonneg_left hsum_le hlam.le
          _ = orderPoissonMean k lam * orderPoissonScaledPmf k lam m := by
              rw [hkappa_sum, orderPoissonMean_def]
              ring
      exact le_of_mul_le_mul_right hmul (orderPoissonScaledPmf_pos hk hlam m)

/-! ### Standard Poisson ($k = 1$) Mode Classification (Section 2 & Section 3.1) -/

/-- Step ratio for $k = 1$: $h_1(n + 1; \lambda) = \frac{\lambda}{n + 1} h_1(n; \lambda)$. -/
theorem orderPoissonScaledPmf_one_succ (lam : ℝ) (n : ℕ) :
    orderPoissonScaledPmf 1 lam (n + 1) =
      (lam / ((n : ℝ) + 1)) * orderPoissonScaledPmf 1 lam n := by
  rw [orderPoissonScaledPmf_one_order, orderPoissonScaledPmf_one_order, Nat.factorial_succ]
  push_cast
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [pow_succ']
  field_simp [hn, hfac]

/-- For $k = 1$ and $0 < \lambda < 1$, $n \mapsto h_1(n; \lambda)$ is strictly decreasing and $0$ is
the unique mode (Section 3.1, Item 1). -/
theorem strictAnti_orderPoissonScaledPmf_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    StrictAnti (orderPoissonScaledPmf 1 lam) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [orderPoissonScaledPmf_one_succ]
  have hpos := orderPoissonScaledPmf_pos le_rfl hlam0 n
  have hlt : lam / ((n : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  nlinarith

/-- For $k = 1$ and $0 < \lambda < 1$, $0$ is the unique mode. -/
theorem isUniqueOrderPoissonMode_one_zero {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsUniqueOrderPoissonMode 1 lam 0 := by
  intro n
  rw [isOrderPoissonMode_iff_scaled]
  constructor
  · intro hn
    by_contra hne
    have hlt := strictAnti_orderPoissonScaledPmf_one hlam0 hlam1 (Nat.pos_of_ne_zero hne)
    exact not_le_of_gt hlt (hn 0)
  · intro hn
    subst hn
    intro m
    exact (strictAnti_orderPoissonScaledPmf_one hlam0 hlam1).antitone (Nat.zero_le m)

/-- For $k = 1$ and $\lambda > 0$ with $\lambda \notin \mathbb{N}$, the unique mode is
$\lfloor \lambda \rfloor_+$ (Section 2, Section 3.1 Item 5). -/
theorem isUniqueOrderPoissonMode_one_of_not_natCast {lam : ℝ} (hlam : 0 < lam)
    (hnotNat : ∀ N : ℕ, lam ≠ N) :
    IsUniqueOrderPoissonMode 1 lam ⌊lam⌋₊ := by
  have hfloor_lt : (⌊lam⌋₊ : ℝ) < lam :=
    lt_of_le_of_ne (Nat.floor_le hlam.le) (fun h ↦ hnotNat ⌊lam⌋₊ h.symm)
  have hlt_succ : lam < (⌊lam⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one lam
  have hinc : ∀ a b : ℕ, a ≤ b → b ≤ ⌊lam⌋₊ →
      orderPoissonScaledPmf 1 lam a ≤ orderPoissonScaledPmf 1 lam b := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _hm ih =>
        have hstep : orderPoissonScaledPmf 1 lam m < orderPoissonScaledPmf 1 lam (m + 1) := by
          rw [orderPoissonScaledPmf_one_succ]
          have hpos := orderPoissonScaledPmf_pos le_rfl hlam m
          have hm_lt : (m : ℝ) + 1 < lam := by
            have : ((m + 1 : ℕ) : ℝ) ≤ (⌊lam⌋₊ : ℝ) := Nat.cast_le.mpr hb
            push_cast at this
            linarith
          have hgt1 : 1 < lam / ((m : ℝ) + 1) := by
            rw [one_lt_div (by positivity)]
            exact hm_lt
          nlinarith
        exact (ih (by omega)).trans hstep.le
  have hdec : ∀ a b : ℕ, ⌊lam⌋₊ ≤ a → a ≤ b →
      orderPoissonScaledPmf 1 lam b ≤ orderPoissonScaledPmf 1 lam a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _hm ih =>
        have hstep : orderPoissonScaledPmf 1 lam (m + 1) < orderPoissonScaledPmf 1 lam m := by
          rw [orderPoissonScaledPmf_one_succ]
          have hpos := orderPoissonScaledPmf_pos le_rfl hlam m
          have hm_gt : lam < (m : ℝ) + 1 := by
            have : (⌊lam⌋₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (ha.trans _hm)
            linarith
          have hlt1 : lam / ((m : ℝ) + 1) < 1 := by
            rw [div_lt_one (by positivity)]
            exact hm_gt
          nlinarith
        exact hstep.le.trans ih
  intro n
  rw [isOrderPoissonMode_iff_scaled]
  constructor
  · intro hn
    rcases lt_trichotomy n ⌊lam⌋₊ with hlt | rfl | hgt
    · exfalso
      have hle := hinc (n + 1) ⌊lam⌋₊ hlt le_rfl
      have hstep : orderPoissonScaledPmf 1 lam n < orderPoissonScaledPmf 1 lam (n + 1) := by
        rw [orderPoissonScaledPmf_one_succ]
        have hpos := orderPoissonScaledPmf_pos le_rfl hlam n
        have hn_lt : (n : ℝ) + 1 < lam := by
          have : ((n + 1 : ℕ) : ℝ) ≤ (⌊lam⌋₊ : ℝ) := Nat.cast_le.mpr hlt
          push_cast at this
          linarith
        have hgt1 : 1 < lam / ((n : ℝ) + 1) := (one_lt_div (by positivity)).mpr hn_lt
        nlinarith
      exact not_le_of_gt (hstep.trans_le hle) (hn ⌊lam⌋₊)
    · rfl
    · exfalso
      have hle := hdec (⌊lam⌋₊ + 1) n (by omega) hgt
      have hstep : orderPoissonScaledPmf 1 lam (⌊lam⌋₊ + 1) <
          orderPoissonScaledPmf 1 lam ⌊lam⌋₊ := by
        rw [orderPoissonScaledPmf_one_succ]
        have hpos := orderPoissonScaledPmf_pos le_rfl hlam ⌊lam⌋₊
        have hlt1 : lam / ((⌊lam⌋₊ : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hlt_succ
        nlinarith
      exact not_le_of_gt (hle.trans_lt hstep) (hn ⌊lam⌋₊)
  · intro hn
    subst hn
    intro m
    rcases le_total m ⌊lam⌋₊ with hle | hge
    · exact hinc m ⌊lam⌋₊ hle le_rfl
    · exact hdec ⌊lam⌋₊ m le_rfl hge

/-- For $k = 1$ and $\lambda = N \in \mathbb{N}$ ($N \ge 1$), the distribution has a double mode at
$N - 1$ and $N$ (Section 2, Section 3.1 Items 2 and 4). -/
theorem isOrderPoissonMode_one_natCast_iff {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    IsOrderPoissonMode 1 (N : ℝ) m ↔ m = N - 1 ∨ m = N := by
  have hlam : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq_peak : orderPoissonScaledPmf 1 (N : ℝ) N = orderPoissonScaledPmf 1 (N : ℝ) (N - 1) := by
    have hN_eq : N = (N - 1) + 1 := by omega
    conv_lhs => arg 3; rw [hN_eq]
    rw [orderPoissonScaledPmf_one_succ]
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
      linarith
    rw [hcast, div_self hlam.ne', one_mul]
  have hinc : ∀ a b : ℕ, a ≤ b → b ≤ N - 1 →
      orderPoissonScaledPmf 1 (N : ℝ) a ≤ orderPoissonScaledPmf 1 (N : ℝ) b := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ r _hr ih =>
        have hstep : orderPoissonScaledPmf 1 (N : ℝ) r <
            orderPoissonScaledPmf 1 (N : ℝ) (r + 1) := by
          rw [orderPoissonScaledPmf_one_succ]
          have hpos := orderPoissonScaledPmf_pos le_rfl hlam r
          have hr_lt : (r : ℝ) + 1 < (N : ℝ) := by
            have : r + 1 ≤ N - 1 := hb
            exact_mod_cast (show r + 1 < N by omega)
          have hgt1 : 1 < (N : ℝ) / ((r : ℝ) + 1) := (one_lt_div (by positivity)).mpr hr_lt
          nlinarith
        exact (ih (by omega)).trans hstep.le
  have hdec : ∀ a b : ℕ, N ≤ a → a ≤ b →
      orderPoissonScaledPmf 1 (N : ℝ) b ≤ orderPoissonScaledPmf 1 (N : ℝ) a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
        have hstep : orderPoissonScaledPmf 1 (N : ℝ) (r + 1) <
            orderPoissonScaledPmf 1 (N : ℝ) r := by
          rw [orderPoissonScaledPmf_one_succ]
          have hpos := orderPoissonScaledPmf_pos le_rfl hlam r
          have hr_gt : (N : ℝ) < (r : ℝ) + 1 := by
            have : N ≤ r := ha.trans hr
            exact_mod_cast (show N < r + 1 by omega)
          have hlt1 : (N : ℝ) / ((r : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hr_gt
          nlinarith
        exact hstep.le.trans ih
  rw [isOrderPoissonMode_iff_scaled]
  constructor
  · intro hm
    by_cases hm1 : m < N - 1
    · exfalso
      have hle := hinc (m + 1) (N - 1) hm1 le_rfl
      have hstep : orderPoissonScaledPmf 1 (N : ℝ) m <
          orderPoissonScaledPmf 1 (N : ℝ) (m + 1) := by
        rw [orderPoissonScaledPmf_one_succ]
        have hpos := orderPoissonScaledPmf_pos le_rfl hlam m
        have hm_lt : (m : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (show m + 1 < N by omega)
        have hgt1 : 1 < (N : ℝ) / ((m : ℝ) + 1) := (one_lt_div (by positivity)).mpr hm_lt
        nlinarith
      exact not_le_of_gt (hstep.trans_le hle) (hm (N - 1))
    · by_cases hm2 : N < m
      · exfalso
        have hle := hdec (N + 1) m (by omega) hm2
        have hstep : orderPoissonScaledPmf 1 (N : ℝ) (N + 1) <
            orderPoissonScaledPmf 1 (N : ℝ) N := by
          rw [orderPoissonScaledPmf_one_succ]
          have hpos := orderPoissonScaledPmf_pos le_rfl hlam N
          have hlt1 : (N : ℝ) / ((N : ℝ) + 1) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith
          nlinarith
        exact not_le_of_gt (hle.trans_lt hstep) (hm N)
      · omega
  · rintro (hm | hm) n
    · rw [hm]
      by_cases hn : n ≤ N - 1
      · exact hinc n (N - 1) hn le_rfl
      · rw [← heq_peak]
        have hNn : N ≤ n := by omega
        exact hdec N n le_rfl hNn
    · rw [hm]
      by_cases hn : n ≤ N - 1
      · rw [heq_peak]
        exact hinc n (N - 1) hn le_rfl
      · have hNn : N ≤ n := by omega
        exact hdec N n le_rfl hNn

/-! ### Strict Monotonicity on $[1, k]$ (Kwon–Philippou Lemma 1, Section 2 Item 3) -/

/-- Adjacent step identity on $[1, k]$: for $2 \le n \le k$,
$$n(n - 1)\bigl(h_k(n; \lambda) - h_k(n - 1; \lambda)\bigr) =
\lambda (n - 1) h_k(n - 1; \lambda) + \lambda \sum_{m=1}^{n-2} m \, h_k(m; \lambda).$$ -/
theorem orderPoissonScaledPmf_sub_prev_Icc {k n : ℕ} (hn2 : 2 ≤ n) (hnk : n ≤ k) (lam : ℝ) :
    (n : ℝ) * ((n : ℝ) - 1) *
      (orderPoissonScaledPmf k lam n - orderPoissonScaledPmf k lam (n - 1)) =
      lam * ((n : ℝ) - 1) * orderPoissonScaledPmf k lam (n - 1) +
        lam * ∑ m ∈ Finset.Icc 1 (n - 2), (m : ℝ) * orderPoissonScaledPmf k lam m := by
  have hk1 : 1 ≤ k := by omega
  have h1 := orderPoissonScaledPmf_recurrence hk1 (by omega : 1 ≤ n) lam
  have h2 := orderPoissonScaledPmf_recurrence hk1 (by omega : 1 ≤ n - 1) lam
  rw [Nat.min_eq_right hnk] at h1
  rw [Nat.min_eq_right (by omega : n - 1 ≤ k)] at h2
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast1] at h2
  have hsplit1 : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * orderPoissonScaledPmf k lam (n - j) =
      (∑ m ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (m : ℝ)) * orderPoissonScaledPmf k lam m) +
        (n : ℝ) := by
    have hsucc : n - 1 + 1 = n := by omega
    conv_lhs => rw [← hsucc, Finset.sum_Icc_succ_top (by omega), hsucc]
    simp only [Nat.sub_self, orderPoissonScaledPmf_zero_arg, mul_one]
    congr 1
    refine Finset.sum_nbij (fun j ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨n - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hcastj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega : j ≤ n)
      rw [hcastj]
      ring
  have hsplit2 : ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * orderPoissonScaledPmf k lam (n - 1 - j) =
      (∑ m ∈ Finset.Icc 1 (n - 2), ((n : ℝ) - 1 - (m : ℝ)) * orderPoissonScaledPmf k lam m) +
        ((n : ℝ) - 1) := by
    have hsucc2 : n - 2 + 1 = n - 1 := by omega
    conv_lhs => rw [← hsucc2, Finset.sum_Icc_succ_top (by omega), hsucc2]
    simp only [Nat.sub_self, orderPoissonScaledPmf_zero_arg, mul_one, hcast1]
    congr 1
    refine Finset.sum_nbij (fun j ↦ n - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨n - 1 - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hcastj : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
        have := Nat.cast_sub (R := ℝ) (show j ≤ n - 1 by omega)
        rw [hcast1] at this
        exact this
      rw [hcastj]
      ring
  have hsplit1' : ∑ m ∈ Finset.Icc 1 (n - 1),
      ((n : ℝ) - (m : ℝ)) * orderPoissonScaledPmf k lam m =
      (∑ m ∈ Finset.Icc 1 (n - 2), ((n : ℝ) - (m : ℝ)) * orderPoissonScaledPmf k lam m) +
        1 * orderPoissonScaledPmf k lam (n - 1) := by
    have hsucc : n - 2 + 1 = n - 1 := by omega
    conv_lhs => rw [← hsucc, Finset.sum_Icc_succ_top (by omega), hsucc]
    rw [hcast1]
    ring
  rw [hsplit1, hsplit1'] at h1
  rw [hsplit2] at h2
  have hcomb : ((n : ℝ) - 1) * ((n : ℝ) * orderPoissonScaledPmf k lam n) -
      (n : ℝ) * (((n : ℝ) - 1) * orderPoissonScaledPmf k lam (n - 1)) =
      (n : ℝ) * ((n : ℝ) - 1) *
        (orderPoissonScaledPmf k lam n - orderPoissonScaledPmf k lam (n - 1)) := by ring
  rw [← hcomb, h1, h2]
  have hsum_combine :
      ((n : ℝ) - 1) * (lam * ((∑ m ∈ Finset.Icc 1 (n - 2),
        ((n : ℝ) - (m : ℝ)) * orderPoissonScaledPmf k lam m) +
        1 * orderPoissonScaledPmf k lam (n - 1) + (n : ℝ))) -
      (n : ℝ) * (lam * ((∑ m ∈ Finset.Icc 1 (n - 2),
        ((n : ℝ) - 1 - (m : ℝ)) * orderPoissonScaledPmf k lam m) + ((n : ℝ) - 1))) =
      lam * ((n : ℝ) - 1) * orderPoissonScaledPmf k lam (n - 1) +
        lam * ∑ m ∈ Finset.Icc 1 (n - 2),
          (((n : ℝ) - 1) * (((n : ℝ) - (m : ℝ)) * orderPoissonScaledPmf k lam m) -
            (n : ℝ) * (((n : ℝ) - 1 - (m : ℝ)) * orderPoissonScaledPmf k lam m)) := by
    simp only [mul_add, Finset.mul_sum]
    have hsub_s :
        (∑ x ∈ Finset.Icc 1 (n - 2),
          ((n : ℝ) - 1) * (lam * (((n : ℝ) - (x : ℝ)) * orderPoissonScaledPmf k lam x))) -
        (∑ x ∈ Finset.Icc 1 (n - 2),
          (n : ℝ) * (lam * (((n : ℝ) - 1 - (x : ℝ)) * orderPoissonScaledPmf k lam x))) =
        ∑ x ∈ Finset.Icc 1 (n - 2),
          lam * (((n : ℝ) - 1) * (((n : ℝ) - (x : ℝ)) * orderPoissonScaledPmf k lam x) -
            (n : ℝ) * (((n : ℝ) - 1 - (x : ℝ)) * orderPoissonScaledPmf k lam x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    linarith [hsub_s]
  rw [hsum_combine]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Kwon–Philippou Lemma 1 (Section 2, Item 3)**: for fixed $k \ge 2$ and $\lambda > 0$,
$h_k(n - 1; \lambda) < h_k(n; \lambda)$ for all $2 \le n \le k$. -/
theorem orderPoissonScaledPmf_lt_of_Icc {k n : ℕ} (hn2 : 2 ≤ n) (hnk : n ≤ k) {lam : ℝ}
    (hlam : 0 < lam) :
    orderPoissonScaledPmf k lam (n - 1) < orderPoissonScaledPmf k lam n := by
  have hk1 : 1 ≤ k := by omega
  have hdiff := orderPoissonScaledPmf_sub_prev_Icc hn2 hnk lam
  have hpos1 : 0 < lam * ((n : ℝ) - 1) * orderPoissonScaledPmf k lam (n - 1) := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      linarith
    exact mul_pos (mul_pos hlam hn1) (orderPoissonScaledPmf_pos hk1 hlam (n - 1))
  have hnonneg2 : 0 ≤ lam * ∑ m ∈ Finset.Icc 1 (n - 2),
      (m : ℝ) * orderPoissonScaledPmf k lam m := by
    refine mul_nonneg hlam.le (Finset.sum_nonneg fun m _ ↦ ?_)
    exact mul_nonneg (Nat.cast_nonneg m) (orderPoissonScaledPmf_nonneg k hlam.le m)
  have hprod_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) *
      (orderPoissonScaledPmf k lam n - orderPoissonScaledPmf k lam (n - 1)) := by linarith
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    nlinarith
  have hsub_pos : 0 < orderPoissonScaledPmf k lam n - orderPoissonScaledPmf k lam (n - 1) := by
    nlinarith
  linarith

/-- For $k \ge 2$ and $\lambda > 0$, $n \mapsto h_k(n; \lambda)$ is strictly increasing on
$\{1, \dots, k\}$. -/
theorem orderPoissonScaledPmf_strictMonoOn_Icc {k : ℕ} (_hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (orderPoissonScaledPmf k lam) (Finset.Icc 1 k) := by
  intro a ha b hb hab
  rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
  induction b, hab using Nat.le_induction with
  | base =>
      have hlt := orderPoissonScaledPmf_lt_of_Icc (by omega : 2 ≤ a + 1) hb.2 hlam
      simpa using hlt
  | succ m _hm ih =>
      have hlt := orderPoissonScaledPmf_lt_of_Icc (by omega : 2 ≤ m + 1) hb.2 hlam
      exact (ih (by omega)).trans (by simpa using hlt)

/-- **Section 2, Item 3 Corollary**: an integer $n \in [1, k - 1]$ can never be a mode of the
Poisson distribution of order $k \ge 2$. -/
theorem not_isOrderPoissonMode_of_mem_Icc_pred {k n : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (hn1 : 1 ≤ n) (hnk : n ≤ k - 1) :
    ¬ IsOrderPoissonMode k lam n := by
  intro hm
  rw [isOrderPoissonMode_iff_scaled] at hm
  have hlt := orderPoissonScaledPmf_lt_of_Icc (by omega : 2 ≤ n + 1) (by omega : n + 1 ≤ k) hlam
  exact not_le_of_gt (by simpa using hlt) (hm (n + 1))

/-! ### Threshold Parameter $r_k \in (0, 1)$ and Local Maximum at $n = k$
(Section 2, Items 2 & 4) -/

/-- For $k \ge 2$, $h_k(k; 1) \ge 1 + 1 / k! > 1$. -/
theorem one_add_inv_fact_le_orderPoissonScaledPmf_self_one {k : ℕ} (hk : 2 ≤ k) :
    1 + 1 / ((k ! : ℕ) : ℝ) ≤ orderPoissonScaledPmf k 1 k := by
  rw [orderPoissonScaledPmf_def]
  let c₁ : Fin k → ℕ := Pi.single ⟨k - 1, by omega⟩ 1
  let c₂ : Fin k → ℕ := Pi.single ⟨0, by omega⟩ k
  have hc₁_mem : c₁ ∈ weightTuples k k := by
    rw [mem_weightTuples_iff]
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp only [c₁, Pi.single_eq_same, mul_one]
      omega
    · intro j _ hj; simp [c₁, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc₂_mem : c₂ ∈ weightTuples k k := single_zero_mem_weightTuples (by omega) k
  have hne : c₁ ≠ c₂ := by
    intro heq
    have hval := congr_fun heq ⟨k - 1, by omega⟩
    have hidx : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by
      intro h
      have := congr_arg Fin.val h
      dsimp at this
      omega
    simp [c₁, c₂, Pi.single_eq_of_ne hidx] at hval
  have hsub : ({c₁, c₂} : Finset (Fin k → ℕ)) ⊆ weightTuples k k := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun c : Fin k → ℕ ↦ (1 : ℝ) ^ (∑ i : Fin k, c i) / ∏ i : Fin k, ((c i)! : ℝ))
    hsub fun c _ _ ↦ div_nonneg (pow_nonneg zero_le_one _)
      (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
  rw [Finset.sum_pair hne] at hle
  have ht₁ : (1 : ℝ) ^ (∑ i : Fin k, c₁ i) / ∏ i : Fin k, ((c₁ i)! : ℝ) = 1 := by
    have hp : ∏ i : Fin k, ((c₁ i)! : ℝ) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hj : j = ⟨k - 1, by omega⟩
      · subst hj; simp [c₁]
      · simp [c₁, Pi.single_eq_of_ne hj]
    simp [hp]
  have ht₂ : (1 : ℝ) ^ (∑ i : Fin k, c₂ i) / ∏ i : Fin k, ((c₂ i)! : ℝ) =
      1 / ((k ! : ℕ) : ℝ) := by
    have hp : ∏ i : Fin k, ((c₂ i)! : ℝ) = ((k ! : ℕ) : ℝ) := by
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · simp [c₂]
      · intro j _ hj; simp [c₂, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hp]
  rw [ht₁, ht₂] at hle
  exact hle

/-- Existence and uniqueness of $r_k \in (0, 1)$ solving $h_k(k; r_k) = 1$ for $k \ge 2$
(Section 2, Item 2). -/
theorem existsUnique_orderPoissonRk {k : ℕ} (hk : 2 ≤ k) :
    ∃! r : ℝ, 0 < r ∧ r < 1 ∧ orderPoissonScaledPmf k r k = 1 := by
  have h0 : orderPoissonScaledPmf k 0 k ≤ 1 := by
    rw [orderPoissonScaledPmf_at_zero k (by omega : 1 ≤ k)]
    exact zero_le_one
  have h1_gt : 1 < orderPoissonScaledPmf k 1 k := by
    have h := one_add_inv_fact_le_orderPoissonScaledPmf_self_one hk
    have hpos : 0 < 1 / ((k ! : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_orderPoissonScaledPmf k k).continuousOn ⟨h0, h1_gt.le⟩
  dsimp only at hr_eq
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_mem.1 fun h ↦ ?_
    rw [← h, orderPoissonScaledPmf_at_zero k (by omega : 1 ≤ k)] at hr_eq
    norm_num at hr_eq
  have hr_lt : r < 1 := by
    refine lt_of_le_of_ne hr_mem.2 fun h ↦ ?_
    rw [h] at hr_eq
    linarith
  refine ⟨r, ⟨hr_pos, hr_lt, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'_pos, _, hr'_eq⟩
  exact (strictMonoOn_orderPoissonScaledPmf (by omega : 1 ≤ k) (by omega : 1 ≤ k)).injOn
    hr'_pos.le hr_pos.le (hr'_eq.trans hr_eq.symm)

/-- The parameter $r_k \in (0, 1)$ defined as the unique positive root of $h_k(k; \lambda) = 1$
for $k \ge 2$ (Section 2, Item 2; Kwon and Philippou 2023). -/
def orderPoissonRk (k : ℕ) (hk : 2 ≤ k) : ℝ :=
  Classical.choose (existsUnique_orderPoissonRk hk)

/-- Defining equation $h_k(k; r_k) = 1$. -/
@[simp]
theorem orderPoissonScaledPmf_orderPoissonRk (k : ℕ) (hk : 2 ≤ k) :
    orderPoissonScaledPmf k (orderPoissonRk k hk) k = 1 :=
  (Classical.choose_spec (existsUnique_orderPoissonRk hk)).1.2.2

/-- Positivity $0 < r_k$. -/
theorem orderPoissonRk_pos (k : ℕ) (hk : 2 ≤ k) : 0 < orderPoissonRk k hk :=
  (Classical.choose_spec (existsUnique_orderPoissonRk hk)).1.1

/-- Upper bound $r_k < 1$. -/
theorem orderPoissonRk_lt_one (k : ℕ) (hk : 2 ≤ k) : orderPoissonRk k hk < 1 :=
  (Classical.choose_spec (existsUnique_orderPoissonRk hk)).1.2.1

/-- Uniqueness characterization of $r_k$. -/
theorem orderPoissonRk_unique {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    (heq : orderPoissonScaledPmf k r k = 1) :
    r = orderPoissonRk k hk :=
  (strictMonoOn_orderPoissonScaledPmf (by omega : 1 ≤ k) (by omega : 1 ≤ k)).injOn
    hr.le (orderPoissonRk_pos k hk).le (heq.trans (orderPoissonScaledPmf_orderPoissonRk k hk).symm)

/-- For $0 \le \lambda$, $h_k(k; \lambda) \le 1 \iff \lambda \le r_k$. -/
theorem orderPoissonScaledPmf_k_le_one_iff {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) :
    orderPoissonScaledPmf k lam k ≤ 1 ↔ lam ≤ orderPoissonRk k hk := by
  rw [← orderPoissonScaledPmf_orderPoissonRk k hk]
  exact (strictMonoOn_orderPoissonScaledPmf (by omega : 1 ≤ k) (by omega : 1 ≤ k)).le_iff_le
    hlam (orderPoissonRk_pos k hk).le

/-- For $0 \le \lambda$, $h_k(k; \lambda) < 1 \iff \lambda < r_k$. -/
theorem orderPoissonScaledPmf_k_lt_one_iff {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) :
    orderPoissonScaledPmf k lam k < 1 ↔ lam < orderPoissonRk k hk := by
  rw [← orderPoissonScaledPmf_orderPoissonRk k hk]
  exact (strictMonoOn_orderPoissonScaledPmf (by omega : 1 ≤ k) (by omega : 1 ≤ k)).lt_iff_lt
    hlam (orderPoissonRk_pos k hk).le

/-- Algebraic recurrence identity relating $h_k(k; \lambda)$ and $h_k(k + 1; \lambda)$ for
$k \ge 2$:
$$(k + 1)\bigl(h_k(k; \lambda) - h_k(k + 1; \lambda)\bigr) =
(1 - \lambda) h_k(k; \lambda) + \lambda \Bigl(k - \sum_{m=1}^{k-1} h_k(m; \lambda)\Bigr).$$ -/
theorem orderPoissonScaledPmf_k_sub_succ {k : ℕ} (hk : 2 ≤ k) (lam : ℝ) :
    ((k : ℝ) + 1) * (orderPoissonScaledPmf k lam k - orderPoissonScaledPmf k lam (k + 1)) =
      (1 - lam) * orderPoissonScaledPmf k lam k +
        lam * ((k : ℝ) - ∑ m ∈ Finset.Icc 1 (k - 1), orderPoissonScaledPmf k lam m) := by
  have hk1 : 1 ≤ k := by omega
  have h1 := orderPoissonScaledPmf_recurrence hk1 (by omega : 1 ≤ k + 1) lam
  have h2 := orderPoissonScaledPmf_recurrence hk1 hk1 lam
  rw [Nat.min_eq_left (by omega : k ≤ k + 1)] at h1
  rw [Nat.min_eq_left le_rfl] at h2
  have h1_mem : 1 ∈ Finset.Icc 1 k := Finset.left_mem_Icc.mpr hk1
  have herase1 : (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hshift1 : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * orderPoissonScaledPmf k lam (k + 1 - j) =
      (∑ m ∈ Finset.Icc 1 (k - 1), ((k : ℝ) + 1 - (m : ℝ)) * orderPoissonScaledPmf k lam m) +
        1 * orderPoissonScaledPmf k lam k := by
    rw [← Finset.add_sum_erase (Finset.Icc 1 k) _ h1_mem, herase1, add_comm]
    simp only [Nat.cast_one, Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_nbij (fun j ↦ k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨k + 1 - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hcast : ((k + 1 - j : ℕ) : ℝ) = (k : ℝ) + 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ k + 1)]
        push_cast; ring
      rw [hcast]
      ring
  have hshift2 : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * orderPoissonScaledPmf k lam (k - j) =
      (∑ m ∈ Finset.Icc 1 (k - 1), ((k : ℝ) - (m : ℝ)) * orderPoissonScaledPmf k lam m) +
        (k : ℝ) := by
    have hsucc : k - 1 + 1 = k := by omega
    conv_lhs => rw [← hsucc, Finset.sum_Icc_succ_top (by omega), hsucc]
    simp only [Nat.sub_self, orderPoissonScaledPmf_zero_arg, mul_one]
    congr 1
    refine Finset.sum_nbij (fun j ↦ k - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨k - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub (by omega : j ≤ k)
      rw [hcast]
      ring
  rw [hshift1] at h1
  rw [hshift2] at h2
  push_cast at h1
  have hdiff : ((k : ℝ) + 1) * orderPoissonScaledPmf k lam (k + 1) -
      (k : ℝ) * orderPoissonScaledPmf k lam k =
      lam * ((∑ m ∈ Finset.Icc 1 (k - 1), orderPoissonScaledPmf k lam m) +
        orderPoissonScaledPmf k lam k - (k : ℝ)) := by
    rw [h1, h2]
    have hsub_sums :
        (∑ m ∈ Finset.Icc 1 (k - 1), ((k : ℝ) + 1 - (m : ℝ)) * orderPoissonScaledPmf k lam m) -
        (∑ m ∈ Finset.Icc 1 (k - 1), ((k : ℝ) - (m : ℝ)) * orderPoissonScaledPmf k lam m) =
        ∑ m ∈ Finset.Icc 1 (k - 1), orderPoissonScaledPmf k lam m := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hlin : lam * ((∑ m ∈ Finset.Icc 1 (k - 1), ((k : ℝ) + 1 - (m : ℝ)) *
          orderPoissonScaledPmf k lam m) + 1 * orderPoissonScaledPmf k lam k) -
        lam * ((∑ m ∈ Finset.Icc 1 (k - 1), ((k : ℝ) - (m : ℝ)) *
          orderPoissonScaledPmf k lam m) + (k : ℝ)) =
        lam * (((∑ m ∈ Finset.Icc 1 (k - 1), ((k : ℝ) + 1 - (m : ℝ)) *
          orderPoissonScaledPmf k lam m) -
          (∑ m ∈ Finset.Icc 1 (k - 1), ((k : ℝ) - (m : ℝ)) *
          orderPoissonScaledPmf k lam m)) + orderPoissonScaledPmf k lam k - (k : ℝ)) := by ring
    rw [hlin, hsub_sums]
  linarith

/-- **Kwon–Philippou Lemma 3 (Section 2, Item 4)**: for fixed $k \ge 2$ and $0 < \lambda \le r_k$,
$h_k(k + 1; \lambda) < h_k(k; \lambda)$. -/
theorem orderPoissonScaledPmf_k_gt_succ {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam_le : lam ≤ orderPoissonRk k hk) :
    orderPoissonScaledPmf k lam (k + 1) < orderPoissonScaledPmf k lam k := by
  have hlam_lt1 : lam < 1 := hlam_le.trans_lt (orderPoissonRk_lt_one k hk)
  have hhk_le1 : orderPoissonScaledPmf k lam k ≤ 1 :=
    (orderPoissonScaledPmf_k_le_one_iff hk hlam0.le).mpr hlam_le
  have hsum_lt : ∑ m ∈ Finset.Icc 1 (k - 1), orderPoissonScaledPmf k lam m < (k : ℝ) - 1 := by
    have hlt_each : ∀ m ∈ Finset.Icc 1 (k - 1), orderPoissonScaledPmf k lam m < 1 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hlt_k : orderPoissonScaledPmf k lam m < orderPoissonScaledPmf k lam k := by
        refine (orderPoissonScaledPmf_strictMonoOn_Icc hk hlam0) ?_ ?_ (by omega)
        · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
        · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      exact hlt_k.trans_le hhk_le1
    have hsum_lt' := Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_Icc.mpr (by omega : 1 ≤ k - 1)) hlt_each
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at hsum_lt'
    have hsub : k - 1 + 1 - 1 = k - 1 := by omega
    rw [hsub, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hsum_lt'
    exact hsum_lt'
  have hrec := orderPoissonScaledPmf_k_sub_succ hk lam
  have hterm1 : 0 < (1 - lam) * orderPoissonScaledPmf k lam k :=
    mul_pos (by linarith) (orderPoissonScaledPmf_pos (by omega) hlam0 k)
  have hterm2 : 0 < lam * ((k : ℝ) - ∑ m ∈ Finset.Icc 1 (k - 1), orderPoissonScaledPmf k lam m) :=
    mul_pos hlam0 (by linarith)
  have hprod_pos : 0 < ((k : ℝ) + 1) *
      (orderPoissonScaledPmf k lam k - orderPoissonScaledPmf k lam (k + 1)) := by linarith
  nlinarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]

/-- For $k \ge 2$ and $0 < \lambda \le r_k$, $n = k$ is a strict local maximum of
$h_k(\cdot; \lambda)$ (Section 2, Item 4). -/
theorem isStrictLocalMaxScaledPmf_self {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam_le : lam ≤ orderPoissonRk k hk) :
    IsStrictLocalMaxScaledPmf k lam k :=
  ⟨fun _ ↦ orderPoissonScaledPmf_lt_of_Icc hk le_rfl hlam0,
    orderPoissonScaledPmf_k_gt_succ hk hlam0 hlam_le⟩

/-! ### Explicit Low-Order Evaluations and Lower Bounds -/

/-- For $k \ge 2$, $h_k(2; \lambda) = \lambda + \lambda^2 / 2$. -/
theorem orderPoissonScaledPmf_two_arg {k : ℕ} (hk : 2 ≤ k) (lam : ℝ) :
    orderPoissonScaledPmf k lam 2 = lam + lam ^ 2 / 2 := by
  have hrec := orderPoissonScaledPmf_recurrence (by omega : 1 ≤ k) (by omega : 1 ≤ 2) lam
  rw [Nat.min_eq_right hk] at hrec
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 2, (j : ℝ) * orderPoissonScaledPmf k lam (2 - j) =
      (1 : ℝ) * orderPoissonScaledPmf k lam (2 - 1) +
        (2 : ℝ) * orderPoissonScaledPmf k lam (2 - 2) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.sum_Icc_succ_top (by omega : 1 ≤ 1)]
    simp
  simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, orderPoissonScaledPmf_zero_arg,
    orderPoissonScaledPmf_one_arg (by omega : 1 ≤ k)] at hsum
  rw [hsum] at hrec
  push_cast at hrec
  linarith

/-- For $k = 2$, $h_2(3; \lambda) = \lambda^2 + \lambda^3 / 6$. -/
theorem orderPoissonScaledPmf_two_three (lam : ℝ) :
    orderPoissonScaledPmf 2 lam 3 = lam ^ 2 + lam ^ 3 / 6 := by
  have hrec := orderPoissonScaledPmf_recurrence (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) lam
  rw [Nat.min_eq_left (by omega : 2 ≤ 3)] at hrec
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 2, (j : ℝ) * orderPoissonScaledPmf 2 lam (3 - j) =
      (1 : ℝ) * orderPoissonScaledPmf 2 lam (3 - 1) +
        (2 : ℝ) * orderPoissonScaledPmf 2 lam (3 - 2) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.sum_Icc_succ_top (by omega : 1 ≤ 1)]
    simp
  simp only [show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    orderPoissonScaledPmf_two_arg le_rfl, orderPoissonScaledPmf_one_arg (by omega : 1 ≤ 2)] at hsum
  rw [hsum] at hrec
  push_cast at hrec
  linarith

/-- For $k = 2$, $h_2(4; \lambda) = \lambda^2 / 2 + \lambda^3 / 2 + \lambda^4 / 24$. -/
theorem orderPoissonScaledPmf_two_four (lam : ℝ) :
    orderPoissonScaledPmf 2 lam 4 = lam ^ 2 / 2 + lam ^ 3 / 2 + lam ^ 4 / 24 := by
  have hrec := orderPoissonScaledPmf_recurrence (by omega : 1 ≤ 2) (by omega : 1 ≤ 4) lam
  rw [Nat.min_eq_left (by omega : 2 ≤ 4)] at hrec
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 2, (j : ℝ) * orderPoissonScaledPmf 2 lam (4 - j) =
      (1 : ℝ) * orderPoissonScaledPmf 2 lam (4 - 1) +
        (2 : ℝ) * orderPoissonScaledPmf 2 lam (4 - 2) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.sum_Icc_succ_top (by omega : 1 ≤ 1)]
    simp
  simp only [show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    orderPoissonScaledPmf_two_three, orderPoissonScaledPmf_two_arg le_rfl] at hsum
  rw [hsum] at hrec
  push_cast at hrec
  linarith

/-- For $3 \le m \le k$ and $\lambda \ge 0$, $h_k(m; \lambda) \ge \lambda + \lambda^2$. -/
theorem add_sq_le_orderPoissonScaledPmf_of_mem_Icc {k m : ℕ} (hm3 : 3 ≤ m) (hmk : m ≤ k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    lam + lam ^ 2 ≤ orderPoissonScaledPmf k lam m := by
  rw [orderPoissonScaledPmf_def]
  let c₁ : Fin k → ℕ := Pi.single ⟨m - 1, by omega⟩ 1
  let c₂ : Fin k → ℕ := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨m - 2, by omega⟩ 1
  have hc₁_mem : c₁ ∈ weightTuples k m := by
    rw [mem_weightTuples_iff]
    rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · simp only [c₁, Pi.single_eq_same, mul_one]; omega
    · intro j _ hj; simp [c₁, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc₂_mem : c₂ ∈ weightTuples k m := by
    rw [mem_weightTuples_iff]
    simp only [c₂, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨m - 2, by omega⟩]
    · simp only [Pi.single_eq_same]; omega
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hne : c₁ ≠ c₂ := by
    intro heq
    have h0 := congr_fun heq ⟨0, by omega⟩
    have hidx : (⟨0, by omega⟩ : Fin k) ≠ ⟨m - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hidx2 : (⟨0, by omega⟩ : Fin k) ≠ ⟨m - 2, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    simp [c₁, c₂, Pi.single_eq_of_ne hidx, Pi.single_eq_of_ne hidx2] at h0
  have hsub : ({c₁, c₂} : Finset (Fin k → ℕ)) ⊆ weightTuples k m := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun c : Fin k → ℕ ↦ lam ^ (∑ i : Fin k, c i) / ∏ i : Fin k, ((c i)! : ℝ))
    hsub fun c _ _ ↦ div_nonneg (pow_nonneg hlam _)
      (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
  rw [Finset.sum_pair hne] at hle
  have ht₁ : lam ^ (∑ i : Fin k, c₁ i) / ∏ i : Fin k, ((c₁ i)! : ℝ) = lam := by
    have hs : ∑ i : Fin k, c₁ i = 1 := by
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · simp [c₁]
      · intro j _ hj; simp [c₁, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hp : ∏ i : Fin k, ((c₁ i)! : ℝ) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hj : j = ⟨m - 1, by omega⟩
      · subst hj; simp [c₁]
      · simp [c₁, Pi.single_eq_of_ne hj]
    rw [hs, hp, pow_one, div_one]
  have ht₂ : lam ^ (∑ i : Fin k, c₂ i) / ∏ i : Fin k, ((c₂ i)! : ℝ) = lam ^ 2 := by
    have h0m : (⟨0, by omega⟩ : Fin k) ≠ ⟨m - 2, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hs : ∑ i : Fin k, c₂ i = 2 := by
      simp only [c₂, Pi.add_apply, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨m - 2, by omega⟩]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hp : ∏ i : Fin k, ((c₂ i)! : ℝ) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0; simp [c₂, Pi.single_eq_of_ne h0m]
      · by_cases hjm : j = ⟨m - 2, by omega⟩
        · subst hjm; simp [c₂, Pi.single_eq_of_ne (Ne.symm h0m)]
        · simp [c₂, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hjm]
    rw [hs, hp, div_one]
  rw [ht₁, ht₂] at hle
  exact hle

/-- For $3 \le k$ and $\lambda > 0$, $h_k(k; \lambda) > \lambda + \lambda^2$. -/
theorem add_sq_lt_orderPoissonScaledPmf_self {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    lam + lam ^ 2 < orderPoissonScaledPmf k lam k := by
  rw [orderPoissonScaledPmf_def]
  let c₁ : Fin k → ℕ := Pi.single ⟨k - 1, by omega⟩ 1
  let c₂ : Fin k → ℕ := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨k - 2, by omega⟩ 1
  let c₃ : Fin k → ℕ := Pi.single ⟨0, by omega⟩ k
  have h12 : c₁ ≠ c₂ := by
    intro heq
    have h0 := congr_fun heq ⟨0, by omega⟩
    have hidx : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hidx2 : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 2, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    simp [c₁, c₂, Pi.single_eq_of_ne hidx, Pi.single_eq_of_ne hidx2] at h0
  have h13 : c₁ ≠ c₃ := by
    intro heq
    have h0 := congr_fun heq ⟨0, by omega⟩
    have hidx : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    simp only [c₁, c₃, Pi.single_eq_of_ne hidx, Pi.single_eq_same] at h0
    omega
  have h23 : c₂ ≠ c₃ := by
    intro heq
    have h0 := congr_fun heq ⟨0, by omega⟩
    have h0k : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 2, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    simp only [c₂, c₃, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0k, add_zero] at h0
    omega
  have hc₁_mem : c₁ ∈ weightTuples k k := by
    rw [mem_weightTuples_iff, Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp only [c₁, Pi.single_eq_same, mul_one]; omega
    · intro j _ hj; simp [c₁, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc₂_mem : c₂ ∈ weightTuples k k := by
    rw [mem_weightTuples_iff]
    simp only [c₂, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨k - 2, by omega⟩]
    · simp only [Pi.single_eq_same]; omega
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc₃_mem : c₃ ∈ weightTuples k k := single_zero_mem_weightTuples (by omega) k
  have hsub : ({c₁, c₂, c₃} : Finset (Fin k → ℕ)) ⊆ weightTuples k k := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun c : Fin k → ℕ ↦ lam ^ (∑ i : Fin k, c i) / ∏ i : Fin k, ((c i)! : ℝ))
    hsub fun c _ _ ↦ div_nonneg (pow_nonneg hlam.le _)
      (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
  have hnot1 : c₁ ∉ ({c₂, c₃} : Finset (Fin k → ℕ)) := by simp [h12, h13]
  have hnot2 : c₂ ∉ ({c₃} : Finset (Fin k → ℕ)) := by simp [h23]
  rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton] at hle
  have ht₁ : lam ^ (∑ i : Fin k, c₁ i) / ∏ i : Fin k, ((c₁ i)! : ℝ) = lam := by
    have hs : ∑ i : Fin k, c₁ i = 1 := by
      rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
      · simp [c₁]
      · intro j _ hj; simp [c₁, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hp : ∏ i : Fin k, ((c₁ i)! : ℝ) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hj : j = ⟨k - 1, by omega⟩
      · subst hj; simp [c₁]
      · simp [c₁, Pi.single_eq_of_ne hj]
    rw [hs, hp, pow_one, div_one]
  have ht₂ : lam ^ (∑ i : Fin k, c₂ i) / ∏ i : Fin k, ((c₂ i)! : ℝ) = lam ^ 2 := by
    have h0k : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 2, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hs : ∑ i : Fin k, c₂ i = 2 := by
      simp only [c₂, Pi.add_apply, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨k - 2, by omega⟩]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hp : ∏ i : Fin k, ((c₂ i)! : ℝ) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0; simp [c₂, Pi.single_eq_of_ne h0k]
      · by_cases hjk : j = ⟨k - 2, by omega⟩
        · subst hjk; simp [c₂, Pi.single_eq_of_ne (Ne.symm h0k)]
        · simp [c₂, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hjk]
    rw [hs, hp, div_one]
  have ht₃ : 0 < lam ^ (∑ i : Fin k, c₃ i) / ∏ i : Fin k, ((c₃ i)! : ℝ) :=
    div_pos (pow_pos hlam _) (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [ht₁, ht₂] at hle
  linarith

/-! ### Excluded Mode Values $1$ and $k + 1$ (Section 3.6, `\label{sec:excluded}`) -/

/-- **Section 3.6 (`\label{sec:excluded}`)**: for $k \ge 2$ and $\lambda > 0$, $1$ is never a
mode of the Poisson distribution of order $k$. -/
theorem not_isOrderPoissonMode_one {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsOrderPoissonMode k lam 1 :=
  not_isOrderPoissonMode_of_mem_Icc_pred hk hlam le_rfl (by omega)

/-- Quadratic lower bound at $n = k$: for $k \ge 2$ and $\lambda \ge 0$,
$\lambda + \frac{k - 1}{2}\lambda^2 \le h_k(k; \lambda)$. -/
theorem self_quadratic_le_orderPoissonScaledPmf_self {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    lam + ((k : ℝ) - 1) / 2 * lam ^ 2 ≤ orderPoissonScaledPmf k lam k := by
  have hrec := orderPoissonScaledPmf_recurrence (by omega : 1 ≤ k) (by omega : 1 ≤ k) lam
  rw [Nat.min_eq_left le_rfl] at hrec
  have hsucc : k - 1 + 1 = k := by omega
  have hsplit : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * orderPoissonScaledPmf k lam (k - j) =
      (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) * orderPoissonScaledPmf k lam (k - j)) +
        (k : ℝ) * orderPoissonScaledPmf k lam 0 := by
    conv_lhs => rw [← hsucc, Finset.sum_Icc_succ_top (by omega), hsucc]
    rw [Nat.sub_self]
  rw [hsplit, orderPoissonScaledPmf_zero_arg, mul_one] at hrec
  have hterm_ge : ∀ j ∈ Finset.Icc 1 (k - 1),
      (j : ℝ) * lam ≤ (j : ℝ) * orderPoissonScaledPmf k lam (k - j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j)
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · exact orderPoissonScaledPmf_nonneg k le_rfl (k - j)
    · by_cases hkj : k - j = 1
      · rw [hkj, orderPoissonScaledPmf_one_arg (by omega : 1 ≤ k)]
      · have hlt := (orderPoissonScaledPmf_strictMonoOn_Icc hk hlam_pos)
          (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
          (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (by omega : 1 < k - j)
        rw [orderPoissonScaledPmf_one_arg (by omega : 1 ≤ k)] at hlt
        exact hlt.le
  have hsum_ge : (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ)) * lam ≤
      ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) * orderPoissonScaledPmf k lam (k - j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm_ge
  have hsum_id : (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat : (∑ j ∈ Finset.Icc 1 (k - 1), j) = kappa (k - 1) := sum_Icc_eq_kappa (k - 1)
    have h2 : 2 * (∑ j ∈ Finset.Icc 1 (k - 1), j) = k * (k - 1) := by
      rw [hnat, two_mul_kappa, hsucc, Nat.mul_comm]
    have h2r : (2 : ℝ) * (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ)) =
        ((k * (k - 1) : ℕ) : ℝ) := by
      simpa [Nat.cast_sum] using congr_arg (Nat.cast : ℕ → ℝ) h2
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h2r
    linarith
  rw [hsum_id] at hsum_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  nlinarith

/-- **Section 3.6 (`\label{sec:excluded}`)**: for $k \ge 2$ and $\lambda > 0$, $k + 1$ is never a
mode of the Poisson distribution of order $k$. -/
theorem not_isOrderPoissonMode_succ_order {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsOrderPoissonMode k lam (k + 1) := by
  intro hm
  rw [isOrderPoissonMode_iff_scaled] at hm
  have hk_le : orderPoissonScaledPmf k lam k ≤ orderPoissonScaledPmf k lam (k + 1) := hm k
  have hk2_le : orderPoissonScaledPmf k lam (k + 2) ≤ orderPoissonScaledPmf k lam (k + 1) :=
    hm (k + 2)
  by_cases hk2 : k = 2
  · subst hk2
    rw [orderPoissonScaledPmf_two_arg le_rfl, orderPoissonScaledPmf_two_three] at hk_le
    rw [orderPoissonScaledPmf_two_four, orderPoissonScaledPmf_two_three] at hk2_le
    have hsq : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have h1 : 6 ≤ 3 * lam + lam ^ 2 := by nlinarith
    have h2 : lam ^ 2 + 8 * lam ≤ 12 := by nlinarith
    nlinarith
  · have hk3 : 3 ≤ k := by omega
    have h3 := orderPoissonScaledPmf_three_term_recurrence (by omega : 1 ≤ k)
      (by omega : k + 1 ≤ k + 2) lam
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    have hsub2 : k + 2 - 2 = k := by omega
    have hsub3 : k + 1 - k = 1 := by omega
    have hsub4 : k - k = 0 := by omega
    rw [hsub1, hsub2] at h3
    rw [hsub3, hsub4, ite_eq_left le_rfl,
      orderPoissonScaledPmf_one_arg (by omega : 1 ≤ k), orderPoissonScaledPmf_zero_arg] at h3
    push_cast at h3
    have hkp1_le : orderPoissonScaledPmf k lam (k + 1) ≤ ((k : ℝ) + 1) * lam - (k : ℝ) := by
      have h1 : ((k : ℝ) + 2) * orderPoissonScaledPmf k lam (k + 2) ≤
          ((k : ℝ) + 2) * orderPoissonScaledPmf k lam (k + 1) :=
        mul_le_mul_of_nonneg_left hk2_le (by positivity)
      have h2 : (k : ℝ) * orderPoissonScaledPmf k lam k ≤
          (k : ℝ) * orderPoissonScaledPmf k lam (k + 1) :=
        mul_le_mul_of_nonneg_left hk_le (by positivity)
      have h3' : lam * orderPoissonScaledPmf k lam (k + 1) ≤
          lam * (((k : ℝ) + 1) * lam - (k : ℝ)) := by nlinarith
      exact (mul_le_mul_iff_of_pos_left hlam).mp h3'
    have hkk_ge := self_quadratic_le_orderPoissonScaledPmf_self hk hlam.le
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk3
    have hquad_pos : 0 < ((k : ℝ) - 1) * ((lam + ((k : ℝ) - 1) / 2 * lam ^ 2) -
        (((k : ℝ) + 1) * lam - (k : ℝ))) := by
      have hid : 2 * (((k : ℝ) - 1) * ((lam + ((k : ℝ) - 1) / 2 * lam ^ 2) -
          (((k : ℝ) + 1) * lam - (k : ℝ)))) =
          (((k : ℝ) - 1) * lam - (k : ℝ)) ^ 2 + (k : ℝ) * ((k : ℝ) - 2) := by ring
      have hsq_nonneg : 0 ≤ (((k : ℝ) - 1) * lam - (k : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith

end Papers.arxiv_2309_13493
