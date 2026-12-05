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

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Poisson Distribution of Order $k$: Core Definitions, PMF, and Probability Measure

This module formalizes the core definitions and normalization properties of the Poisson
distribution of order $k$ (`arXiv:2309.13493`, Sections 1 and 2):

1. **Triangular parameter $\kappa(k) = k(k+1)/2$ (Section 2)**: `kappa` and basic arithmetic
   identities.
2. **Definition 1.1 (`def:pmf_Poisson_order_k`, eq. `eq:pmf_Poisson_order_k`)**: the probability
   mass function $f_k(n; \lambda)$ (`orderPoissonPmfReal`) and scaled PMF
   $h_k(n; \lambda) = e^{k\lambda} f_k(n; \lambda)$ (`orderPoissonScaledPmf`) defined via weighted
   compositions `weightTuples k n`.
3. **Canonical probability carriers & standard Poisson specialization**:
   `orderPoissonPMF` (`PMF ℕ`), `orderPoissonMeasure` (`Measure ℕ`), normalization
   `hasSum_orderPoissonPmfReal`, and identification with `ProbabilityTheory.poissonMeasure`
   at $k = 1$.

## Main declarations

- `Papers.arxiv_2309_13493.kappa`: triangular parameter $\kappa(k) = k(k+1)/2$.
- `Papers.arxiv_2309_13493.weightTuples`: finite set of compositions
  $(n_1, \dots, n_k) \in \mathbb{N}^k$ with $\sum_{j=1}^k j n_j = n$.
- `Papers.arxiv_2309_13493.orderPoissonScaledPmf`,
  `Papers.arxiv_2309_13493.orderPoissonPmfReal`: scaled and unscaled PMFs from Definition 1.1.
- `Papers.arxiv_2309_13493.orderPoissonPMF`, `Papers.arxiv_2309_13493.orderPoissonMeasure`:
  canonical `PMF ℕ` and `Measure ℕ` representations.
- `Papers.arxiv_2309_13493.hasSum_orderPoissonPmfReal`,
  `Papers.arxiv_2309_13493.orderPoissonMeasure_one_eq_poissonMeasure`: normalization and $k = 1$
  specialization.

## Source correspondence

- `CC23_6.tex`, `\label{def:pmf_Poisson_order_k}` and
  `\label{eq:pmf_Poisson_order_k}`: `weightTuples`, `orderPoissonScaledPmf`,
  `orderPoissonPmfReal`, `orderPoissonPMF`, `orderPoissonMeasure`, `hasSum_orderPoissonPmfReal`.
- `CC23_6.tex`, Section 1 ($k = 1$ standard Poisson remark) and
  Section 2 ($\kappa = k(k+1)/2$): `kappa`, `orderPoissonMeasure_one_eq_poissonMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Nat MeasureTheory

namespace Papers.arxiv_2309_13493

/-! ### Triangular Parameter $\kappa = k(k+1)/2$ -/

/-- The triangular number $\kappa(k) = k(k+1)/2$ associated with order $k$. -/
def kappa (k : ℕ) : ℕ := k * (k + 1) / 2

/-- Unfolding formula for `kappa`. -/
theorem kappa_def (k : ℕ) : kappa k = k * (k + 1) / 2 := rfl

/-- Twice `kappa k` equals `k * (k + 1)`. -/
theorem two_mul_kappa (k : ℕ) : 2 * kappa k = k * (k + 1) :=
  Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_succ_self k))

/-- Real cast of `kappa k`. -/
theorem kappa_cast (k : ℕ) : (kappa k : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have h : (2 : ℝ) * (kappa k : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast two_mul_kappa k
  linarith

/-- `kappa k` is positive whenever `1 ≤ k`. -/
theorem kappa_pos {k : ℕ} (hk : 1 ≤ k) : 0 < kappa k := by
  have h2 := two_mul_kappa k; nlinarith

/-- `kappa 1 = 1` and `kappa 2 = 3`. -/
@[simp] theorem kappa_one : kappa 1 = 1 := rfl
@[simp] theorem kappa_two : kappa 2 = 3 := rfl

/-- Sum of `1 + 2 + ... + k` equals `kappa k`. -/
theorem sum_Icc_eq_kappa (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, j = kappa k := by
  induction k with
  | zero => simp [kappa_def]
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have h2 := two_mul_kappa k; have h2' := two_mul_kappa (k + 1); nlinarith

/-! ### Weighted Compositions and Scaled/Unscaled PMFs (Definition 1.1) -/

/-- Finite set of $k$-tuples $(n_1, \dots, n_k) \in \mathbb{N}^k$ satisfying
$n_1 + 2 n_2 + \dots + k n_k = n$. -/
def weightTuples (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
    fun c ↦ ∑ i : Fin k, (i.1 + 1) * c i = n

/-- Membership in `weightTuples k n` is equivalent to the weighted-sum constraint
$\sum_{i=0}^{k-1} (i + 1) c_i = n$. -/
@[simp]
theorem mem_weightTuples_iff {k n : ℕ} {c : Fin k → ℕ} :
    c ∈ weightTuples k n ↔ ∑ i : Fin k, (i.1 + 1) * c i = n := by
  simp only [weightTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : (i.1 + 1) * c i ≤ ∑ j : Fin k, (j.1 + 1) * c j :=
    Finset.single_le_sum (f := fun j : Fin k ↦ (j.1 + 1) * c j)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hci : c i ≤ (i.1 + 1) * c i := Nat.le_mul_of_pos_left (c i) (Nat.succ_pos i.1)
  omega

/-- For order $0$, `weightTuples 0 n` is `{Fin.elim0}` if $n = 0$ and empty otherwise. -/
theorem weightTuples_zero_order (n : ℕ) :
    weightTuples 0 n = if n = 0 then {Fin.elim0} else ∅ := by
  ext c
  rw [mem_weightTuples_iff]
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  split_ifs with hn
  · subst hn
    simp only [Finset.mem_singleton, true_iff]
    ext i
    exact Fin.elim0 i
  · simp [Ne.symm hn]

/-- At $n = 0$, the only weighted composition is the zero tuple. -/
@[simp]
theorem weightTuples_zero_arg (k : ℕ) : weightTuples k 0 = {0} := by
  ext c
  rw [mem_weightTuples_iff, Finset.mem_singleton]
  constructor
  · intro hsum
    ext i
    have h0 : (i.1 + 1) * c i = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    simp only [Pi.zero_apply]
    nlinarith
  · intro hc
    subst hc
    simp

/-- For order $1$, `weightTuples 1 n` consists solely of the constant tuple `fun _ ↦ n`. -/
@[simp]
theorem weightTuples_one_order (n : ℕ) : weightTuples 1 n = {fun _ ↦ n} := by
  ext c
  rw [mem_weightTuples_iff, Finset.mem_singleton, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, one_mul]
  constructor
  · intro hc
    ext i
    rw [Fin.eq_zero i]
    exact hc
  · intro hc
    rw [hc]

/-- For $k \ge 1$ and $n = 1$, the single-weight tuple `Pi.single ⟨0, hk⟩ 1` belongs to
`weightTuples k 1`. -/
theorem single_zero_one_mem_weightTuples {k : ℕ} (hk : 1 ≤ k) :
    (Pi.single ⟨0, hk⟩ 1 : Fin k → ℕ) ∈ weightTuples k 1 := by
  rw [mem_weightTuples_iff]
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For $k \ge 1$ and any $n \in \mathbb{N}$, `Pi.single ⟨0, hk⟩ n` belongs to
`weightTuples k n`. -/
theorem single_zero_mem_weightTuples {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Pi.single ⟨0, hk⟩ n : Fin k → ℕ) ∈ weightTuples k n := by
  rw [mem_weightTuples_iff]
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- At $n = 1$ with $1 \le k$, `weightTuples k 1` is the singleton `{Pi.single ⟨0, hk⟩ 1}`. -/
theorem weightTuples_one_arg {k : ℕ} (hk : 1 ≤ k) :
    weightTuples k 1 = {Pi.single ⟨0, hk⟩ 1} := by
  ext c
  rw [Finset.mem_singleton]
  constructor
  · intro hc
    rw [mem_weightTuples_iff] at hc
    have h0 : c ⟨0, hk⟩ = 1 := by
      have hle : 1 * c ⟨0, hk⟩ ≤ 1 := by
        calc 1 * c ⟨0, hk⟩
            ≤ ∑ j : Fin k, (j.1 + 1) * c j :=
              Finset.single_le_sum (f := fun j : Fin k ↦ (j.1 + 1) * c j)
                (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hk⟩)
          _ = 1 := hc
      by_contra hne
      have hc0 : c ⟨0, hk⟩ = 0 := by omega
      have hge2 : ∀ j : Fin k, (j.1 + 1) * c j = 0 ∨ 2 ≤ (j.1 + 1) * c j := by
        intro j
        by_cases hj : j = ⟨0, hk⟩
        · subst hj; simp [hc0]
        · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
          by_cases hcj : c j = 0
          · left; simp [hcj]
          · right
            have h1 : 2 ≤ j.1 + 1 := by omega
            have h2 : 1 ≤ c j := Nat.pos_of_ne_zero hcj
            exact Nat.mul_le_mul h1 h2
      have hsum0 : ∑ j : Fin k, (j.1 + 1) * c j = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases hge2 j with h0' | h2
        · exact h0'
        · have hle' : (j.1 + 1) * c j ≤ 1 := by
            calc (j.1 + 1) * c j
                ≤ ∑ l : Fin k, (l.1 + 1) * c l :=
                  Finset.single_le_sum (f := fun l : Fin k ↦ (l.1 + 1) * c l)
                    (fun l _ ↦ Nat.zero_le _) (Finset.mem_univ j)
              _ = 1 := hc
          omega
      omega
    ext j
    by_cases hj : j = ⟨0, hk⟩
    · subst hj; simp [h0]
    · simp only [Pi.single_eq_of_ne hj]
      have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      have hle' : (j.1 + 1) * c j ≤ 1 := by
        calc (j.1 + 1) * c j
            ≤ ∑ l : Fin k, (l.1 + 1) * c l :=
              Finset.single_le_sum (f := fun l : Fin k ↦ (l.1 + 1) * c l)
                (fun l _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          _ = 1 := hc
      nlinarith
  · intro hc
    subst hc
    exact single_zero_one_mem_weightTuples hk

/-- The scaled probability mass function $h_k(n; \lambda) = e^{k\lambda} f_k(n; \lambda)$ of the
Poisson distribution of order $k$ (Section 2, Item 1). -/
def orderPoissonScaledPmf (k : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  ∑ c ∈ weightTuples k n, lam ^ (∑ i : Fin k, c i) / ∏ i : Fin k, ((c i)! : ℝ)

/-- Unfolding formula for `orderPoissonScaledPmf`. -/
theorem orderPoissonScaledPmf_def (k : ℕ) (lam : ℝ) (n : ℕ) :
    orderPoissonScaledPmf k lam n =
      ∑ c ∈ weightTuples k n, lam ^ (∑ i : Fin k, c i) / ∏ i : Fin k, ((c i)! : ℝ) := rfl

/-- The probability mass function $f_k(n; \lambda)$ of the Poisson distribution of order $k$
and rate parameter $\lambda$ (`Definition 1.1`, eq. `eq:pmf_Poisson_order_k`). -/
def orderPoissonPmfReal (k : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-((k : ℝ) * lam)) * orderPoissonScaledPmf k lam n

/-- Unfolding formula for `orderPoissonPmfReal`. -/
theorem orderPoissonPmfReal_def (k : ℕ) (lam : ℝ) (n : ℕ) :
    orderPoissonPmfReal k lam n =
      Real.exp (-((k : ℝ) * lam)) * orderPoissonScaledPmf k lam n := rfl

/-- Relation $h_k(n; \lambda) = e^{k\lambda} f_k(n; \lambda)$. -/
theorem orderPoissonScaledPmf_eq_exp_mul (k : ℕ) (lam : ℝ) (n : ℕ) :
    orderPoissonScaledPmf k lam n =
      Real.exp ((k : ℝ) * lam) * orderPoissonPmfReal k lam n := by
  rw [orderPoissonPmfReal_def, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- For order $0$, $h_0(n; \lambda)$ is $1$ at $n = 0$ and $0$ otherwise. -/
theorem orderPoissonScaledPmf_zero_order (lam : ℝ) (n : ℕ) :
    orderPoissonScaledPmf 0 lam n = if n = 0 then 1 else 0 := by
  rw [orderPoissonScaledPmf_def, weightTuples_zero_order]
  split_ifs <;> simp

/-- For all $k$ and $\lambda$, $h_k(0; \lambda) = 1$. -/
@[simp]
theorem orderPoissonScaledPmf_zero_arg (k : ℕ) (lam : ℝ) :
    orderPoissonScaledPmf k lam 0 = 1 := by
  simp [orderPoissonScaledPmf_def]

/-- For all $k \ge 1$ and $\lambda$, $h_k(1; \lambda) = \lambda$. -/
@[simp]
theorem orderPoissonScaledPmf_one_arg {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    orderPoissonScaledPmf k lam 1 = lam := by
  rw [orderPoissonScaledPmf_def, weightTuples_one_arg hk, Finset.sum_singleton]
  have hsum : ∑ i : Fin k, (Pi.single ⟨0, hk⟩ 1 : Fin k → ℕ) i = 1 := by
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprod : ∏ i : Fin k, (((Pi.single ⟨0, hk⟩ 1 : Fin k → ℕ) i)! : ℝ) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hj : j = ⟨0, hk⟩
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hsum, hprod, pow_one, div_one]

/-- For $k = 1$, $h_1(n; \lambda) = \lambda^n / n!$. -/
theorem orderPoissonScaledPmf_one_order (lam : ℝ) (n : ℕ) :
    orderPoissonScaledPmf 1 lam n = lam ^ n / (n ! : ℝ) := by
  rw [orderPoissonScaledPmf_def, weightTuples_one_order]
  simp

/-- At $\lambda = 0$ and $n \ge 1$, $h_k(n; 0) = 0$. -/
theorem orderPoissonScaledPmf_at_zero (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    orderPoissonScaledPmf k 0 n = 0 := by
  rw [orderPoissonScaledPmf_def]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [mem_weightTuples_iff] at hc
  have hsum_pos : ∑ i : Fin k, c i ≠ 0 := by
    intro h0
    have hci : ∀ i : Fin k, c i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    have hn0 : n = 0 := by
      rw [← hc]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hci i]
    omega
  simp [zero_pow hsum_pos]

/-- For $\lambda \ge 0$, $h_k(n; \lambda) \ge 0$. -/
theorem orderPoissonScaledPmf_nonneg (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    0 ≤ orderPoissonScaledPmf k lam n := by
  rw [orderPoissonScaledPmf_def]
  refine Finset.sum_nonneg fun c _ ↦ div_nonneg (pow_nonneg hlam _) ?_
  exact Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _

/-- For $1 \le k$ and $\lambda > 0$, $h_k(n; \lambda) > 0$ for all $n \in \mathbb{N}$. -/
theorem orderPoissonScaledPmf_pos {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < orderPoissonScaledPmf k lam n := by
  rw [orderPoissonScaledPmf_def]
  refine Finset.sum_pos' (fun c _ ↦ div_nonneg (pow_nonneg hlam.le _)
    (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)) ?_
  refine ⟨Pi.single ⟨0, hk⟩ n, single_zero_mem_weightTuples hk n, div_pos (pow_pos hlam _) ?_⟩
  exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- For $\lambda \ge 0$, $f_k(n; \lambda) \ge 0$. -/
theorem orderPoissonPmfReal_nonneg (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    0 ≤ orderPoissonPmfReal k lam n :=
  mul_nonneg (Real.exp_pos _).le (orderPoissonScaledPmf_nonneg k hlam n)

/-- For $1 \le k$ and $\lambda > 0$, $f_k(n; \lambda) > 0$. -/
theorem orderPoissonPmfReal_pos {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < orderPoissonPmfReal k lam n :=
  mul_pos (Real.exp_pos _) (orderPoissonScaledPmf_pos hk hlam n)

/-- At $n = 0$, $f_k(0; \lambda) = e^{-k\lambda}$. -/
@[simp]
theorem orderPoissonPmfReal_zero_arg (k : ℕ) (lam : ℝ) :
    orderPoissonPmfReal k lam 0 = Real.exp (-((k : ℝ) * lam)) := by
  simp [orderPoissonPmfReal_def]

/-- For $k = 1$, $f_1(n; \lambda) = e^{-\lambda} \lambda^n / n!$. -/
theorem orderPoissonPmfReal_one_order (lam : ℝ) (n : ℕ) :
    orderPoissonPmfReal 1 lam n = Real.exp (-lam) * (lam ^ n / (n ! : ℝ)) := by
  simp [orderPoissonPmfReal_def, orderPoissonScaledPmf_one_order]

/-! ### Order-Step Convolution Identity -/

/-- Step identity decomposing `weightTuples (k + 1) n` by the last coordinate $m = c_k$. -/
theorem orderPoissonScaledPmf_succ_order (k n : ℕ) (lam : ℝ) :
    orderPoissonScaledPmf (k + 1) lam n =
      ∑ m ∈ Finset.range (n / (k + 1) + 1),
        orderPoissonScaledPmf k lam (n - (k + 1) * m) * (lam ^ m / (m ! : ℝ)) := by
  rw [orderPoissonScaledPmf_def]
  have hsnoc_inj : ∀ m : ℕ,
      Function.Injective (fun c : Fin k → ℕ ↦ (Fin.snoc c m : Fin (k + 1) → ℕ)) := by
    intro m c₁ c₂ h
    ext i
    have hi := congr_fun h i.castSucc
    simpa only [Fin.snoc_castSucc] using hi
  have hpart : weightTuples (k + 1) n =
      (Finset.range (n / (k + 1) + 1)).biUnion fun m ↦
        (weightTuples k (n - (k + 1) * m)).map
          ⟨fun c ↦ (Fin.snoc c m : Fin (k + 1) → ℕ), hsnoc_inj m⟩ := by
    ext c
    simp only [mem_weightTuples_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hc
      refine ⟨c (Fin.last k), ?_, Fin.init c, ?_, Fin.snoc_init_self c⟩
      · have hle : (k + 1) * c (Fin.last k) ≤ n := by
          rw [← hc]
          have hsingle := Finset.single_le_sum
            (f := fun j : Fin (k + 1) ↦ (j.1 + 1) * c j)
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last k))
          simpa [Fin.val_last] using hsingle
        exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
          (by simpa [mul_comm] using hle))
      · rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.val_castSucc, Fin.val_last] at hc
        change (∑ i : Fin k, (i.1 + 1) * Fin.init c i) + (k + 1) * c (Fin.last k) = n at hc
        omega
    · rintro ⟨m, hm, c', hc', rfl⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
      have hmul : (k + 1) * m ≤ n := by
        have hlt : m ≤ n / (k + 1) := Nat.lt_succ_iff.mp hm
        calc (k + 1) * m ≤ (k + 1) * (n / (k + 1)) := Nat.mul_le_mul_left _ hlt
          _ ≤ n := Nat.mul_div_le n (k + 1)
      omega
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_map]
    simp only [orderPoissonScaledPmf_def, Finset.sum_mul, Function.Embedding.coeFn_mk]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [pow_add, mul_div_mul_comm]
  · intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro _ hc₁ hc₂
    rw [Finset.mem_map] at hc₁ hc₂
    rcases hc₁ with ⟨c₁, _, rfl⟩
    rcases hc₂ with ⟨c₂, _, heq⟩
    simp only [Function.Embedding.coeFn_mk] at heq
    have hlast := congr_fun heq (Fin.last k)
    simp only [Fin.snoc_last] at hlast
    exact hne hlast.symm

/-! ### Normalization, Canonical `PMF ℕ`, and Canonical `Measure ℕ` -/

private lemma hasSum_pow_div_factorial_real (lam : ℝ) :
    HasSum (fun n : ℕ ↦ lam ^ n / (n ! : ℝ)) (Real.exp lam) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  convert (Real.summable_pow_div_factorial lam).hasSum using 1
  refine tsum_congr fun n ↦ by ring

/-- For all $k \ge 1$ and $\lambda \ge 0$, $\sum_{n=0}^\infty h_k(n; \lambda) = e^{k\lambda}$. -/
theorem hasSum_orderPoissonScaledPmf {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasSum (orderPoissonScaledPmf k lam) (Real.exp ((k : ℝ) * lam)) := by
  induction k, hk using Nat.le_induction with
  | base =>
      convert hasSum_pow_div_factorial_real lam using 1
      · ext n; exact orderPoissonScaledPmf_one_order lam n
      · simp
  | succ k hk ih =>
      have hs1 : Summable (fun a : ℕ ↦ ‖orderPoissonScaledPmf k lam a‖) := by
        simp_rw [Real.norm_of_nonneg (orderPoissonScaledPmf_nonneg k hlam _)]; exact ih.summable
      have hs2 : Summable (fun m : ℕ ↦ ‖lam ^ m / (m ! : ℝ)‖) := by
        simp_rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hlam _) (Nat.cast_nonneg _))]
        exact (hasSum_pow_div_factorial_real lam).summable
      have hs_prod : Summable
          (fun p : ℕ × ℕ ↦ orderPoissonScaledPmf k lam p.1 * (lam ^ p.2 / (p.2 ! : ℝ))) :=
        Summable.of_norm (by
          simpa only [norm_mul] using
            hs1.mul_of_nonneg hs2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      have hprod : HasSum
          (fun p : ℕ × ℕ ↦ orderPoissonScaledPmf k lam p.1 * (lam ^ p.2 / (p.2 ! : ℝ)))
          (Real.exp ((k : ℝ) * lam) * Real.exp lam) :=
        HasSum.mul ih (hasSum_pow_div_factorial_real lam) hs_prod
      let fiberMap : ℕ × ℕ → ℕ := fun p ↦ p.1 + (k + 1) * p.2
      have hfib := HasSum.tsum_fiberwise hprod fiberMap
      have hexp : Real.exp ((k : ℝ) * lam) * Real.exp lam =
          Real.exp (((k + 1 : ℕ) : ℝ) * lam) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp] at hfib
      convert hfib using 1
      ext n
      rw [orderPoissonScaledPmf_succ_order]
      let f : Finset.range (n / (k + 1) + 1) → (fiberMap ⁻¹' {n}) :=
        fun m ↦ ⟨(n - (k + 1) * m.1, m.1), by
          simp only [fiberMap, Set.mem_preimage, Set.mem_singleton_iff]
          have hlt : m.1 ≤ n / (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2)
          have hmul : (k + 1) * m.1 ≤ n :=
            le_trans (Nat.mul_le_mul_left _ hlt) (Nat.mul_div_le n (k + 1))
          omega⟩
      have hbij : Function.Bijective f := by
        refine ⟨fun m₁ m₂ h ↦ Subtype.ext (congr_arg (fun x ↦ x.1.2) h), ?_⟩
        rintro ⟨⟨a, m⟩, hp⟩
        simp only [fiberMap, Set.mem_preimage, Set.mem_singleton_iff] at hp
        have hm_range : m ∈ Finset.range (n / (k + 1) + 1) := by
          rw [Finset.mem_range]
          have hmul : (k + 1) * m ≤ n := by omega
          exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
            (by simpa [mul_comm] using hmul))
        exact ⟨⟨m, hm_range⟩, Subtype.ext (Prod.ext (by dsimp [f]; omega) rfl)⟩
      rw [← Equiv.tsum_eq (Equiv.ofBijective f hbij), tsum_fintype,
        Finset.univ_eq_attach]
      simp only [Equiv.ofBijective_apply, f]
      exact (Finset.sum_attach _ _).symm

/-- For all $k \ge 1$ and $\lambda \ge 0$, $\sum_{n=0}^\infty f_k(n; \lambda) = 1$. -/
theorem hasSum_orderPoissonPmfReal {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasSum (orderPoissonPmfReal k lam) 1 := by
  have h := (hasSum_orderPoissonScaledPmf hk hlam).mul_left (Real.exp (-((k : ℝ) * lam)))
  have hexp : Real.exp (-((k : ℝ) * lam)) * Real.exp ((k : ℝ) * lam) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hexp] at h
  convert h using 1
  ext n; exact (orderPoissonPmfReal_def k lam n).symm

/-- The Poisson distribution of order $k$ ($k \ge 1$) with rate parameter $\lambda > 0$ as a
canonical `PMF ℕ` (`Definition 1.1`). -/
def orderPoissonPMF (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (orderPoissonPmfReal k lam n), by
    have hcont : Filter.Tendsto
        (fun s : Finset ℕ ↦ ENNReal.ofReal (∑ n ∈ s, orderPoissonPmfReal k lam n))
        Filter.atTop (nhds (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp (hasSum_orderPoissonPmfReal hk hlam.le)
    rw [ENNReal.ofReal_one] at hcont
    simp_rw [ENNReal.ofReal_sum_of_nonneg
      (fun n _ ↦ orderPoissonPmfReal_nonneg k hlam.le n)] at hcont
    exact hcont⟩

@[simp]
theorem orderPoissonPMF_apply (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    orderPoissonPMF k hk lam hlam n = ENNReal.ofReal (orderPoissonPmfReal k lam n) := rfl

/-- Real value of `orderPoissonPMF` at `n` equals `orderPoissonPmfReal k lam n`. -/
theorem toReal_orderPoissonPMF_apply (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    (orderPoissonPMF k hk lam hlam n).toReal = orderPoissonPmfReal k lam n := by
  rw [orderPoissonPMF_apply, ENNReal.toReal_ofReal (orderPoissonPmfReal_nonneg k hlam.le n)]

/-- The Poisson distribution of order $k$ ($k \ge 1$) with rate parameter $\lambda > 0$ as a
canonical probability measure on $\mathbb{N}$ (`Definition 1.1`). -/
def orderPoissonMeasure (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) : Measure ℕ :=
  (orderPoissonPMF k hk lam hlam).toMeasure

@[simp]
theorem toMeasure_orderPoissonPMF (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    (orderPoissonPMF k hk lam hlam).toMeasure = orderPoissonMeasure k hk lam hlam := rfl

instance instIsProbabilityMeasureOrderPoisson (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    IsProbabilityMeasure (orderPoissonMeasure k hk lam hlam) := by
  rw [orderPoissonMeasure]; infer_instance

@[simp]
theorem orderPoissonMeasure_singleton (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    orderPoissonMeasure k hk lam hlam {n} = ENNReal.ofReal (orderPoissonPmfReal k lam n) := by
  rw [orderPoissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    orderPoissonPMF_apply]

@[simp]
theorem orderPoissonMeasure_real_singleton (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam)
    (n : ℕ) :
    (orderPoissonMeasure k hk lam hlam).real {n} = orderPoissonPmfReal k lam n := by
  rw [Measure.real, orderPoissonMeasure_singleton,
    ENNReal.toReal_ofReal (orderPoissonPmfReal_nonneg k hlam.le n)]

/-- For $k = 1$, `orderPoissonMeasure` coincides with
`ProbabilityTheory.poissonMeasure`. -/
theorem orderPoissonMeasure_one_eq_poissonMeasure (lam : ℝ) (hlam : 0 < lam) :
    orderPoissonMeasure 1 le_rfl lam hlam =
      ProbabilityTheory.poissonMeasure ⟨lam, hlam.le⟩ := by
  let r : ℝ≥0 := ⟨lam, hlam.le⟩
  have hr : (r : ℝ) = lam := rfl
  apply Measure.ext_of_singleton
  intro n
  rw [orderPoissonMeasure_singleton, ProbabilityTheory.poissonMeasure_singleton (r := r),
    orderPoissonPmfReal_one_order, hr]
  congr 1; ring

end Papers.arxiv_2309_13493
