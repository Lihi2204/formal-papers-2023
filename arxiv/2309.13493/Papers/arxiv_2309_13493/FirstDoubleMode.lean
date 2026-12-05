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

public import Papers.arxiv_2309_13493.ModesAndFirstDoubleMode

/-!
# First Double Mode $(\hat\lambda_k, \hat m_k)$ and Improved Mode Bounds

This module formalizes the existence, characterization, and bounds for the first double mode
$(\hat\lambda_k, \hat m_k)$ of the Poisson distribution of order $k \ge 2$ (`arXiv:2309.13493`,
Section 2, eqs. `eq:hatm_ineq_klamk`–`eq:newboundmodezero`):

1. **Finite-window reduction for $0 \le \lambda \le 1$**: using the recurrence
   $n h_k(n; \lambda) = \lambda \sum_{j=1}^{\min(k, n)} j h_k(n - j; \lambda)$,
   for $0 \le \lambda \le 1$ and $n > \kappa(k)$ the scaled PMF $h_k(n; \lambda)$ is bounded above
   by $\max_{1 \le m \le \kappa(k)} h_k(m; \lambda)$ (`scaledPmfMaxPos`), strictly so when
   $0 < \lambda \le 1$.
2. **First double mode $(\hat\lambda_k, \hat m_k)$ (Section 2)**: existence and uniqueness of the
   smallest rate $\hat\lambda_k \in (0, r_k]$ at which $0$ ceases to be the unique mode
   (`firstDoubleModeRate`), together with the positive joint mode location $\hat m_k \ge 1$
   (`firstDoubleModeLoc`) satisfying `IsDoubleOrderPoissonMode k \hat\lambda_k 0 \hat m_k`.
3. **Propositions 2.1 & 2.2 and Remarks 2.3 & 2.4**:
   - $\hat m_k \le \kappa \hat\lambda_k$ (eq. `eq:hatm_ineq_klamk`,
     `firstDoubleModeLoc_le_kappa_mul`).
   - **Proposition 2.1 (`prop:upbound_hatmk`)**: $k \le \hat m_k < \kappa$
     (`firstDoubleModeLoc_bounds`).
   - **Proposition 2.2 (`prop:lowbound_hatlam`)**: $\hat\lambda_k \ge k / \kappa = 2 / (k + 1)$
     (`firstDoubleModeRate_ge_two_div_succ`).
   - **Remark 2.3 (`eq:ineq_hatlam_rk1`)**: $2 / (k + 1) \le \hat\lambda_k \le r_k < 1$
     (`firstDoubleModeRate_bounds`).
   - **Remark 2.4 (`eq:newboundmodezero`)**: for $0 < \lambda < 2 / (k + 1)$, the unique mode is
     $0$ (`isUniqueOrderPoissonMode_zero_of_lt_two_div_succ`).
   - **Exact $k = 2$ specialization**: $\hat m_2 = 2$ and $\hat\lambda_2 = r_2$
     (`firstDoubleModeLoc_two`, `firstDoubleModeRate_two`).

## Main declarations

- `Papers.arxiv_2309_13493.scaledPmfMaxPos`: finite-window maximum
  $\max_{1 \le m \le \kappa(k)} h_k(m; \lambda)$.
- `Papers.arxiv_2309_13493.firstDoubleModeRate`: the first double mode rate $\hat\lambda_k$.
- `Papers.arxiv_2309_13493.firstDoubleModeLoc`: the nonzero first double mode location $\hat m_k$.
- `Papers.arxiv_2309_13493.firstDoubleModeLoc_bounds`: Proposition 2.1
  ($k \le \hat m_k < \kappa$).
- `Papers.arxiv_2309_13493.firstDoubleModeRate_ge_two_div_succ`: Proposition 2.2
  ($\hat\lambda_k \ge 2 / (k + 1)$).
- `Papers.arxiv_2309_13493.firstDoubleModeRate_bounds`: Remark 2.3
  ($2 / (k + 1) \le \hat\lambda_k \le r_k < 1$).
- `Papers.arxiv_2309_13493.isUniqueOrderPoissonMode_zero_of_lt_two_div_succ`: Remark 2.4
  ($0 < \lambda < 2 / (k + 1) \implies$ unique mode $0$).

## Source correspondence

- `CC23_6.tex`, Section 2, eq. `eq:hatm_ineq_klamk`:
  `firstDoubleModeLoc_le_kappa_mul`.
- `CC23_6.tex`, Section 2, Proposition 2.1 (`prop:upbound_hatmk`):
  `firstDoubleModeLoc_bounds`.
- `CC23_6.tex`, Section 2, Proposition 2.2 (`prop:lowbound_hatlam`):
  `firstDoubleModeRate_ge_two_div_succ`.
- `CC23_6.tex`, Section 2, Remark 2.3 (`eq:ineq_hatlam_rk1`):
  `firstDoubleModeRate_bounds`.
- `CC23_6.tex`, Section 2, Remark 2.4 (`eq:newboundmodezero`):
  `isUniqueOrderPoissonMode_zero_of_lt_two_div_succ`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2309_13493

/-! ### Finite-Window Maximum on $[1, \kappa(k)]$ -/

/-- For $1 \le k$, $k \le \kappa(k)$. -/
theorem order_le_kappa {k : ℕ} (hk : 1 ≤ k) : k ≤ kappa k := by
  have h2 := two_mul_kappa k
  nlinarith

/-- For $2 \le k$, $k < \kappa(k)$. -/
theorem order_lt_kappa {k : ℕ} (hk : 2 ≤ k) : k < kappa k := by
  have h2 := two_mul_kappa k
  nlinarith

/-- Maximum of the scaled PMF $h_k(m; \lambda)$ over the finite window $1 \le m \le \kappa(k)$. -/
def scaledPmfMaxPos (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) : ℝ :=
  (Finset.Icc 1 (kappa k)).sup' (Finset.nonempty_Icc.mpr (kappa_pos hk))
    (fun m ↦ orderPoissonScaledPmf k lam m)

/-- Every $m \in [1, \kappa(k)]$ satisfies
$h_k(m; \lambda) \le \text{scaledPmfMaxPos}_k(\lambda)$. -/
theorem le_scaledPmfMaxPos {k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ kappa k) (lam : ℝ) :
    orderPoissonScaledPmf k lam m ≤ scaledPmfMaxPos k hk lam :=
  Finset.le_sup' (fun j ↦ orderPoissonScaledPmf k lam j) (Finset.mem_Icc.mpr ⟨hm1, hmk⟩)

/-- The finite-window maximum is attained at some $m \in [1, \kappa(k)]$. -/
theorem exists_eq_scaledPmfMaxPos (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) :
    ∃ m ∈ Finset.Icc 1 (kappa k), orderPoissonScaledPmf k lam m = scaledPmfMaxPos k hk lam := by
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (kappa_pos hk))
    (fun m ↦ orderPoissonScaledPmf k lam m)
  exact ⟨m, hm, heq.symm⟩

/-- At $\lambda = 0$, $\text{scaledPmfMaxPos}_k(0) = 0$. -/
@[simp]
theorem scaledPmfMaxPos_zero (k : ℕ) (hk : 1 ≤ k) : scaledPmfMaxPos k hk 0 = 0 := by
  obtain ⟨m, hm, heq⟩ := exists_eq_scaledPmfMaxPos k hk 0
  rw [Finset.mem_Icc] at hm
  rw [← heq, orderPoissonScaledPmf_at_zero k hm.1]

/-- For $\lambda \ge 0$, $0 \le \text{scaledPmfMaxPos}_k(\lambda)$. -/
theorem scaledPmfMaxPos_nonneg {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ scaledPmfMaxPos k hk lam :=
  (orderPoissonScaledPmf_nonneg k hlam 1).trans (le_scaledPmfMaxPos hk le_rfl (kappa_pos hk) lam)

/-- For $\lambda > 0$, $0 < \text{scaledPmfMaxPos}_k(\lambda)$. -/
theorem scaledPmfMaxPos_pos {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    0 < scaledPmfMaxPos k hk lam :=
  (orderPoissonScaledPmf_pos hk hlam 1).trans_le (le_scaledPmfMaxPos hk le_rfl (kappa_pos hk) lam)

private theorem continuous_finset_sup' {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ S.sup' hS (fun i ↦ f i x)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
      simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
      have hcongr :
          (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
          (fun x ↦ max (f a x) (s.sup' hs (fun i ↦ f i x))) := by
        ext x
        exact Finset.sup'_cons (f := fun i ↦ f i x) (H := hs)
      rw [hcongr]
      exact (hf a (Finset.mem_cons_self a s)).max
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of $\lambda \mapsto \text{scaledPmfMaxPos}_k(\lambda)$. -/
theorem continuous_scaledPmfMaxPos (k : ℕ) (hk : 1 ≤ k) :
    Continuous (scaledPmfMaxPos k hk) :=
  continuous_finset_sup' _ _ _ fun m _ ↦ continuous_orderPoissonScaledPmf k m

/-- Strict monotonicity of $\lambda \mapsto \text{scaledPmfMaxPos}_k(\lambda)$ on $[0, \infty)$. -/
theorem strictMonoOn_scaledPmfMaxPos (k : ℕ) (hk : 1 ≤ k) :
    StrictMonoOn (scaledPmfMaxPos k hk) (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  obtain ⟨m, hm, heq⟩ := exists_eq_scaledPmfMaxPos k hk lam₁
  rw [Finset.mem_Icc] at hm
  calc scaledPmfMaxPos k hk lam₁
      = orderPoissonScaledPmf k lam₁ m := heq.symm
    _ < orderPoissonScaledPmf k lam₂ m :=
        strictMonoOn_orderPoissonScaledPmf hk hm.1 hlam₁ hlam₂ hlt
    _ ≤ scaledPmfMaxPos k hk lam₂ := le_scaledPmfMaxPos hk hm.1 hm.2 lam₂

/-- Tail bound for $0 \le \lambda \le 1$: for all $n \ge 1$,
$h_k(n; \lambda) \le \text{scaledPmfMaxPos}_k(\lambda)$. -/
theorem orderPoissonScaledPmf_le_scaledPmfMaxPos {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → orderPoissonScaledPmf k lam n ≤ scaledPmfMaxPos k hk lam := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    by_cases hnk : n ≤ kappa k
    · exact le_scaledPmfMaxPos hk hn1 hnk lam
    · push Not at hnk
      have hk_le_kappa : k ≤ kappa k := order_le_kappa hk
      have hrec := orderPoissonScaledPmf_recurrence hk hn1 lam
      have hsum_le : ∑ j ∈ Finset.Icc 1 (min k n), (j : ℝ) * orderPoissonScaledPmf k lam (n - j) ≤
          (kappa k : ℝ) * scaledPmfMaxPos k hk lam := by
        calc ∑ j ∈ Finset.Icc 1 (min k n), (j : ℝ) * orderPoissonScaledPmf k lam (n - j)
            ≤ ∑ j ∈ Finset.Icc 1 (min k n), (j : ℝ) * scaledPmfMaxPos k hk lam := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [Finset.mem_Icc] at hj
              have hj_le_k : j ≤ k := hj.2.trans (Nat.min_le_left k n)
              have hsub_lt : n - j < n := by omega
              have hsub_ge1 : 1 ≤ n - j := by omega
              exact mul_le_mul_of_nonneg_left (ih (n - j) hsub_lt hsub_ge1) (Nat.cast_nonneg j)
          _ = (∑ j ∈ Finset.Icc 1 (min k n), (j : ℝ)) * scaledPmfMaxPos k hk lam := by
              rw [Finset.sum_mul]
          _ ≤ (∑ j ∈ Finset.Icc 1 k, (j : ℝ)) * scaledPmfMaxPos k hk lam := by
              refine mul_le_mul_of_nonneg_right ?_ (scaledPmfMaxPos_nonneg hk hlam0)
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (Nat.min_le_left k n)) fun j _ _ ↦ ?_
              exact Nat.cast_nonneg j
          _ = (kappa k : ℝ) * scaledPmfMaxPos k hk lam := by
              have hcast : ((∑ j ∈ Finset.Icc 1 k, j : ℕ) : ℝ) = (kappa k : ℝ) := by
                exact_mod_cast sum_Icc_eq_kappa k
              push_cast at hcast
              rw [hcast]
      have hM_nonneg : 0 ≤ scaledPmfMaxPos k hk lam := scaledPmfMaxPos_nonneg hk hlam0
      have hprod_le : (n : ℝ) * orderPoissonScaledPmf k lam n ≤
          (n : ℝ) * scaledPmfMaxPos k hk lam := by
        have h1 : lam * ∑ j ∈ Finset.Icc 1 (min k n),
            (j : ℝ) * orderPoissonScaledPmf k lam (n - j) ≤
            1 * ((kappa k : ℝ) * scaledPmfMaxPos k hk lam) := by
          refine mul_le_mul hlam1 hsum_le ?_ zero_le_one
          refine Finset.sum_nonneg fun j _ ↦ ?_
          exact mul_nonneg (Nat.cast_nonneg j) (orderPoissonScaledPmf_nonneg k hlam0 (n - j))
        have h2 : (kappa k : ℝ) * scaledPmfMaxPos k hk lam ≤ (n : ℝ) * scaledPmfMaxPos k hk lam :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnk.le) hM_nonneg
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      exact (mul_le_mul_iff_of_pos_left hn_pos).mp hprod_le

/-! ### Existence and Uniqueness of the First Double Mode $(\hat\lambda_k, \hat m_k)$ -/

/-- For $k \ge 2$, there exists a unique rate $\hat\lambda_k \in (0, r_k]$ such that
$\max_{1 \le m \le \kappa(k)} h_k(m; \hat\lambda_k) = 1$ (Section 2). -/
theorem existsUnique_firstDoubleModeRate {k : ℕ} (hk : 2 ≤ k) :
    ∃! lam : ℝ, 0 < lam ∧ lam ≤ orderPoissonRk k hk ∧
      scaledPmfMaxPos k (by omega) lam = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hr_pos : 0 < orderPoissonRk k hk := orderPoissonRk_pos k hk
  have h0 : scaledPmfMaxPos k hk1 0 ≤ 1 := by
    rw [scaledPmfMaxPos_zero]
    exact zero_le_one
  have hr_ge : 1 ≤ scaledPmfMaxPos k hk1 (orderPoissonRk k hk) := by
    rw [← orderPoissonScaledPmf_orderPoissonRk k hk]
    exact le_scaledPmfMaxPos hk1 hk1 (order_le_kappa hk1) (orderPoissonRk k hk)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc hr_pos.le
    (continuous_scaledPmfMaxPos k hk1).continuousOn ⟨h0, hr_ge⟩
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam_mem.1 fun h ↦ ?_
    rw [← h, scaledPmfMaxPos_zero] at hlam_eq
    norm_num at hlam_eq
  refine ⟨lam, ⟨hlam_pos, hlam_mem.2, hlam_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, _, hlam'_eq⟩
  exact (strictMonoOn_scaledPmfMaxPos k hk1).injOn hlam'_pos.le hlam_pos.le
    (hlam'_eq.trans hlam_eq.symm)

/-- The first double mode rate $\hat\lambda_k \in (0, r_k]$ for $k \ge 2$ (`CC23_6.tex`,
Section 2): the smallest rate $\lambda > 0$ at which the Poisson distribution of order $k$ has a
double mode. -/
def firstDoubleModeRate (k : ℕ) (hk : 2 ≤ k) : ℝ :=
  Classical.choose (existsUnique_firstDoubleModeRate hk)

/-- Positivity $0 < \hat\lambda_k$. -/
theorem firstDoubleModeRate_pos (k : ℕ) (hk : 2 ≤ k) : 0 < firstDoubleModeRate k hk :=
  (Classical.choose_spec (existsUnique_firstDoubleModeRate hk)).1.1

/-- Upper bound $\hat\lambda_k \le r_k$. -/
theorem firstDoubleModeRate_le_rk (k : ℕ) (hk : 2 ≤ k) :
    firstDoubleModeRate k hk ≤ orderPoissonRk k hk :=
  (Classical.choose_spec (existsUnique_firstDoubleModeRate hk)).1.2.1

/-- Strict upper bound $\hat\lambda_k < 1$. -/
theorem firstDoubleModeRate_lt_one (k : ℕ) (hk : 2 ≤ k) : firstDoubleModeRate k hk < 1 :=
  (firstDoubleModeRate_le_rk k hk).trans_lt (orderPoissonRk_lt_one k hk)

/-- Defining equation $\max_{1 \le m \le \kappa(k)} h_k(m; \hat\lambda_k) = 1$. -/
@[simp]
theorem scaledPmfMaxPos_firstDoubleModeRate (k : ℕ) (hk : 2 ≤ k) :
    scaledPmfMaxPos k (by omega) (firstDoubleModeRate k hk) = 1 :=
  (Classical.choose_spec (existsUnique_firstDoubleModeRate hk)).1.2.2

/-- Uniqueness characterization of $\hat\lambda_k$. -/
theorem firstDoubleModeRate_unique {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (heq : scaledPmfMaxPos k (by omega) lam = 1) :
    lam = firstDoubleModeRate k hk :=
  (strictMonoOn_scaledPmfMaxPos k (by omega)).injOn hlam.le (firstDoubleModeRate_pos k hk).le
    (heq.trans (scaledPmfMaxPos_firstDoubleModeRate k hk).symm)

/-- For $0 < \lambda < \hat\lambda_k$, $0$ is the unique mode of the Poisson distribution of
order $k$. -/
theorem isUniqueOrderPoissonMode_zero_of_lt_firstDoubleModeRate {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam_lt : lam < firstDoubleModeRate k hk) :
    IsUniqueOrderPoissonMode k lam 0 := by
  have hk1 : 1 ≤ k := by omega
  have hmax_lt : scaledPmfMaxPos k hk1 lam < 1 := by
    rw [← scaledPmfMaxPos_firstDoubleModeRate k hk]
    exact strictMonoOn_scaledPmfMaxPos k hk1 hlam0.le (firstDoubleModeRate_pos k hk).le hlam_lt
  have hlam1 : lam ≤ 1 := (hlam_lt.trans (firstDoubleModeRate_lt_one k hk)).le
  intro n
  rw [isOrderPoissonMode_iff_scaled]
  constructor
  · intro hn
    by_contra hn0
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hle := hn 0
    rw [orderPoissonScaledPmf_zero_arg] at hle
    have hlt := (orderPoissonScaledPmf_le_scaledPmfMaxPos hk1 hlam0.le hlam1 n hn1).trans_lt hmax_lt
    linarith
  · rintro rfl m
    rcases eq_or_ne m 0 with rfl | hm0
    · exact le_rfl
    · rw [orderPoissonScaledPmf_zero_arg]
      exact ((orderPoissonScaledPmf_le_scaledPmfMaxPos hk1 hlam0.le hlam1 m
        (Nat.pos_of_ne_zero hm0)).trans_lt hmax_lt).le

/-- At $\lambda = \hat\lambda_k$, $0$ is a mode of the Poisson distribution of order $k$. -/
theorem isOrderPoissonMode_zero_firstDoubleModeRate (k : ℕ) (hk : 2 ≤ k) :
    IsOrderPoissonMode k (firstDoubleModeRate k hk) 0 := by
  have hk1 : 1 ≤ k := by omega
  rw [isOrderPoissonMode_iff_scaled]
  intro n
  rcases eq_or_ne n 0 with rfl | hn0
  · exact le_rfl
  · rw [orderPoissonScaledPmf_zero_arg]
    have hle := orderPoissonScaledPmf_le_scaledPmfMaxPos hk1 (firstDoubleModeRate_pos k hk).le
      (firstDoubleModeRate_lt_one k hk).le n (Nat.pos_of_ne_zero hn0)
    rwa [scaledPmfMaxPos_firstDoubleModeRate k hk] at hle

/-- At $\lambda = \hat\lambda_k$, there exists a positive mode $m \ge 1$ with
$h_k(m; \hat\lambda_k) = 1$. -/
theorem exists_pos_mode_firstDoubleModeRate {k : ℕ} (hk : 2 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ IsOrderPoissonMode k (firstDoubleModeRate k hk) m := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨m, hm, heq⟩ := exists_eq_scaledPmfMaxPos k hk1 (firstDoubleModeRate k hk)
  rw [Finset.mem_Icc] at hm
  rw [scaledPmfMaxPos_firstDoubleModeRate k hk] at heq
  refine ⟨m, hm.1, ?_⟩
  rw [isOrderPoissonMode_iff_scaled]
  intro n
  rw [heq]
  have h0 := (isOrderPoissonMode_iff_scaled k (firstDoubleModeRate k hk) 0).mp
    (isOrderPoissonMode_zero_firstDoubleModeRate k hk) n
  rwa [orderPoissonScaledPmf_zero_arg] at h0

/-- Classical decidability for positive modes at $\hat\lambda_k$. -/
local instance instDecidablePredPosMode (k : ℕ) (hk : 2 ≤ k) :
    DecidablePred (fun n ↦ 1 ≤ n ∧ IsOrderPoissonMode k (firstDoubleModeRate k hk) n) :=
  Classical.decPred _

/-- The nonzero first double mode location $\hat m_k$ for $k \ge 2$ (`CC23_6.tex`, Section 2),
defined as the least positive mode at $\lambda = \hat\lambda_k$. -/
def firstDoubleModeLoc (k : ℕ) (hk : 2 ≤ k) : ℕ :=
  Nat.find (exists_pos_mode_firstDoubleModeRate hk)

/-- Positivity $1 \le \hat m_k$. -/
theorem firstDoubleModeLoc_pos (k : ℕ) (hk : 2 ≤ k) : 1 ≤ firstDoubleModeLoc k hk :=
  (Nat.find_spec (exists_pos_mode_firstDoubleModeRate hk)).1

/-- $\hat m_k$ is a mode at $\lambda = \hat\lambda_k$. -/
theorem firstDoubleModeLoc_isMode (k : ℕ) (hk : 2 ≤ k) :
    IsOrderPoissonMode k (firstDoubleModeRate k hk) (firstDoubleModeLoc k hk) :=
  (Nat.find_spec (exists_pos_mode_firstDoubleModeRate hk)).2

/-- Scaled PMF value $h_k(\hat m_k; \hat\lambda_k) = 1$. -/
@[simp]
theorem orderPoissonScaledPmf_firstDoubleModeLoc (k : ℕ) (hk : 2 ≤ k) :
    orderPoissonScaledPmf k (firstDoubleModeRate k hk) (firstDoubleModeLoc k hk) = 1 := by
  have h1 := (isOrderPoissonMode_iff_scaled _ _ _).mp (firstDoubleModeLoc_isMode k hk) 0
  have h2 := (isOrderPoissonMode_iff_scaled _ _ _).mp
    (isOrderPoissonMode_zero_firstDoubleModeRate k hk) (firstDoubleModeLoc k hk)
  rw [orderPoissonScaledPmf_zero_arg] at h1 h2
  linarith

/-- At $\lambda = \hat\lambda_k$, the Poisson distribution of order $k$ has a double mode at $0$
and $\hat m_k$. -/
theorem isDoubleOrderPoissonMode_firstDoubleMode (k : ℕ) (hk : 2 ≤ k) :
    IsDoubleOrderPoissonMode k (firstDoubleModeRate k hk) 0 (firstDoubleModeLoc k hk) :=
  ⟨by have := firstDoubleModeLoc_pos k hk; omega,
    isOrderPoissonMode_zero_firstDoubleModeRate k hk, firstDoubleModeLoc_isMode k hk⟩

/-! ### Propositions 2.1 & 2.2 and Remarks 2.3 & 2.4 -/

/-- Lower bound $\hat m_k \ge k$ for all $k \ge 2$ (`CC23_6.tex`, Section 2): since
$n \mapsto h_k(n; \hat\lambda_k)$ is strictly increasing on $[1, k]$, no integer in $[1, k - 1]$
can be a mode. -/
theorem firstDoubleModeLoc_ge_order (k : ℕ) (hk : 2 ≤ k) : k ≤ firstDoubleModeLoc k hk := by
  by_contra hlt
  push Not at hlt
  exact not_isOrderPoissonMode_of_mem_Icc_pred hk (firstDoubleModeRate_pos k hk)
    (firstDoubleModeLoc_pos k hk) (by omega) (firstDoubleModeLoc_isMode k hk)

/-- **Equation `eq:hatm_ineq_klamk`**: $\hat m_k \le \kappa \hat\lambda_k$ for all $k \ge 2$. -/
theorem firstDoubleModeLoc_le_kappa_mul (k : ℕ) (hk : 2 ≤ k) :
    (firstDoubleModeLoc k hk : ℝ) ≤ (kappa k : ℝ) * firstDoubleModeRate k hk := by
  have hle := isOrderPoissonMode_le_floor_mean (by omega : 1 ≤ k) (firstDoubleModeRate_pos k hk)
    (firstDoubleModeLoc_isMode k hk)
  rw [Int.le_floor, orderPoissonMean_def] at hle
  exact_mod_cast hle

/-- **Proposition 2.1 (`\label{prop:upbound_hatmk}`)**: for all $k \ge 2$,
$$k \le \hat m_k < \kappa \,.$$ -/
theorem firstDoubleModeLoc_bounds (k : ℕ) (hk : 2 ≤ k) :
    k ≤ firstDoubleModeLoc k hk ∧ firstDoubleModeLoc k hk < kappa k := by
  refine ⟨firstDoubleModeLoc_ge_order k hk, ?_⟩
  have h1 := firstDoubleModeLoc_le_kappa_mul k hk
  have h2 : (kappa k : ℝ) * firstDoubleModeRate k hk < (kappa k : ℝ) * 1 :=
    mul_lt_mul_of_pos_left (firstDoubleModeRate_lt_one k hk)
      (Nat.cast_pos.mpr (kappa_pos (by omega)))
  have h3 : ((firstDoubleModeLoc k hk : ℕ) : ℝ) < (kappa k : ℝ) := by linarith
  exact Nat.cast_lt.mp h3

/-- **Proposition 2.2 (`\label{prop:lowbound_hatlam}`, ratio form)**: for all $k \ge 2$,
$\hat\lambda_k \ge k / \kappa$. -/
theorem firstDoubleModeRate_ge_order_div_kappa (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) / (kappa k : ℝ) ≤ firstDoubleModeRate k hk := by
  have hk_pos : (0 : ℝ) < (kappa k : ℝ) := Nat.cast_pos.mpr (kappa_pos (by omega))
  rw [div_le_iff₀ hk_pos]
  have h1 : (k : ℝ) ≤ (firstDoubleModeLoc k hk : ℝ) :=
    Nat.cast_le.mpr (firstDoubleModeLoc_ge_order k hk)
  have h2 := firstDoubleModeLoc_le_kappa_mul k hk
  linarith

/-- **Proposition 2.2 (`\label{prop:lowbound_hatlam}`)**: for all $k \ge 2$,
$$\hat\lambda_k \ge \frac{k}{\kappa} = \frac{2}{k + 1} \,.$$ -/
theorem firstDoubleModeRate_ge_two_div_succ (k : ℕ) (hk : 2 ≤ k) :
    2 / ((k : ℝ) + 1) ≤ firstDoubleModeRate k hk := by
  have h1 := firstDoubleModeRate_ge_order_div_kappa k hk
  have h2k : 2 * (kappa k : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
    have hnat : 2 * kappa k = k * (k + 1) := two_mul_kappa k
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkappa_pos : (0 : ℝ) < (kappa k : ℝ) := Nat.cast_pos.mpr (kappa_pos (by omega))
  have heq : (2 : ℝ) / ((k : ℝ) + 1) = (k : ℝ) / (kappa k : ℝ) := by
    rw [div_eq_div_iff hkp1_pos.ne' hkappa_pos.ne']
    linarith
  linarith

/-- **Remark 2.3 (`\label{eq:ineq_hatlam_rk1}`)**: for all $k \ge 2$,
$$\frac{2}{k + 1} \le \hat\lambda_k \le r_k < 1 \,.$$ -/
theorem firstDoubleModeRate_bounds (k : ℕ) (hk : 2 ≤ k) :
    2 / ((k : ℝ) + 1) ≤ firstDoubleModeRate k hk ∧
      firstDoubleModeRate k hk ≤ orderPoissonRk k hk ∧
      orderPoissonRk k hk < 1 :=
  ⟨firstDoubleModeRate_ge_two_div_succ k hk, firstDoubleModeRate_le_rk k hk,
    orderPoissonRk_lt_one k hk⟩

/-- **Remark 2.4 (`\label{eq:newboundmodezero}`)**: for all $k \ge 2$, if
$0 < \lambda < \frac{2}{k + 1}$, then the Poisson distribution of order $k$ has a unique mode
at $0$ (improving Philippou's $1/\kappa$ bound). -/
theorem isUniqueOrderPoissonMode_zero_of_lt_two_div_succ {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam_lt : lam < 2 / ((k : ℝ) + 1)) :
    IsUniqueOrderPoissonMode k lam 0 :=
  isUniqueOrderPoissonMode_zero_of_lt_firstDoubleModeRate hk hlam0
    (hlam_lt.trans_le (firstDoubleModeRate_ge_two_div_succ k hk))

/-! ### Exact $k = 2$ First Double Mode -/

/-- At $k = 2$, $\hat m_2 = 2$ (Section 2 and Section 3.2, Item 1(b)). -/
theorem firstDoubleModeLoc_two : firstDoubleModeLoc 2 le_rfl = 2 := by
  have ⟨hge, hlt⟩ := firstDoubleModeLoc_bounds 2 le_rfl
  rw [kappa_two] at hlt
  omega

/-- At $k = 2$, $\hat\lambda_2 = r_2$ (Section 2 and Section 3.2, Item 1(b)). -/
theorem firstDoubleModeRate_two : firstDoubleModeRate 2 le_rfl = orderPoissonRk 2 le_rfl := by
  refine orderPoissonRk_unique le_rfl (firstDoubleModeRate_pos 2 le_rfl) ?_
  have heq := orderPoissonScaledPmf_firstDoubleModeLoc 2 le_rfl
  rwa [firstDoubleModeLoc_two] at heq

end Papers.arxiv_2309_13493
