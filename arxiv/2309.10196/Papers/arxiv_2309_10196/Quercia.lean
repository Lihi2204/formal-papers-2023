module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir R. Ghorpade, Rati Ludhani, "On the
   Minimum Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller
   Codes", arXiv:2309.10196 (v1), https://arxiv.org/abs/2309.10196, DOI:
   https://doi.org/10.3934/amc.2023035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2309_10196.Dimension

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quercia's Transfer-Operator Proof of Equivalence of Dimension Formulas

This module formalizes the Appendix of Sudhir R. Ghorpade and Rati Ludhani, *"On the Minimum
Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller Codes"*
(`arXiv:2309.10196v1`), reproducing Michel Quercia's functional and transfer-operator proof of the
equivalence $\alpha_q(d, m) = \beta_q(d, m)$ between Sørensen's and Mercier-Rolland's dimension
formulas for projective Reed-Muller codes, proved unconditionally under standard Lean axioms.

## Main declarations

- **Left-bounded integer sequences $\mathcal{E}$**:
  `Papers.«arxiv-2309.10196».LeftBoundedSeq`,
  `Papers.«arxiv-2309.10196».mem_leftBoundedSeq_iff`.
- **Transfer operator $T$ and integer powers $T^k$**:
  `Papers.«arxiv-2309.10196».transferPow`,
  `Papers.«arxiv-2309.10196».transferOp`,
  `Papers.«arxiv-2309.10196».transferPow_zero`,
  `Papers.«arxiv-2309.10196».transferPow_one`,
  `Papers.«arxiv-2309.10196».transferPow_add`.
- **Binomial sequences $u^{(m)}$ and Kronecker sequence $u^{(-1)}$**:
  `Papers.«arxiv-2309.10196».binomSeq`,
  `Papers.«arxiv-2309.10196».deltaZeroSeq`,
  `Papers.«arxiv-2309.10196».one_sub_transferPow_neg_one_binomSeq_succ`,
  `Papers.«arxiv-2309.10196».one_sub_transferPow_neg_one_binomSeq_zero`,
  `Papers.«arxiv-2309.10196».one_sub_transferPow_neg_one_pow_binomSeq`.
- **Locally-finite series operators $\Delta$ and $L$**:
  `Papers.«arxiv-2309.10196».finite_support_shift`,
  `Papers.«arxiv-2309.10196».deltaOp`,
  `Papers.«arxiv-2309.10196».one_sub_transferPow_mul_deltaOp`,
  `Papers.«arxiv-2309.10196».deltaOp_mul_one_sub_transferPow`,
  `Papers.«arxiv-2309.10196».congrShiftOp`,
  `Papers.«arxiv-2309.10196».querciaOp`,
  `Papers.«arxiv-2309.10196».querciaOp_eq_factorization`.
- **Evaluation of $L u^{(m)}$ and Quercia's Proposition**:
  `Papers.«arxiv-2309.10196».querciaOp_binomSeq_apply`,
  `Papers.«arxiv-2309.10196».querciaOp_binomSeq_apply_zero`,
  `Papers.«arxiv-2309.10196».querciaConst`,
  `Papers.«arxiv-2309.10196».quercia_sorensenAlpha_eq_mercierRollandBeta_of_two_le`,
  `Papers.«arxiv-2309.10196».quercia_sorensenAlpha_eq_mercierRollandBeta`.
-/

public section

namespace Papers.arxiv_2309_10196

open scoped BigOperators

/-! ### 1. The $\mathbb{Z}$-module of left-bounded integer sequences -/

/-- The $\mathbb{Z}$-submodule $\mathcal{E} \subseteq \mathbb{Z}^{\mathbb{Z}}$ of integer-valued
sequences $u = (u_n)_{n \in \mathbb{Z}}$ that vanish near $-\infty$, i.e., for which there exists
$n_0 \in \mathbb{Z}$ with $u_n = 0$ for all $n < n_0$. -/
def LeftBoundedSeq : Submodule ℤ (ℤ → ℤ) where
  carrier := {u : ℤ → ℤ | ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → u n = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro u v ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    refine ⟨min n₁ n₂, fun n hn ↦ ?_⟩
    simp [h₁ n (lt_of_lt_of_le hn (min_le_left _ _)),
      h₂ n (lt_of_lt_of_le hn (min_le_right _ _))]
  smul_mem' := by
    rintro c u ⟨n₀, h₀⟩
    exact ⟨n₀, fun n hn ↦ by simp [h₀ n hn]⟩

/-- Unfolding equation for the carrier of `LeftBoundedSeq`. -/
theorem LeftBoundedSeq_def :
    (LeftBoundedSeq : Set (ℤ → ℤ)) = {u : ℤ → ℤ | ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → u n = 0} := by
  rfl

/-- Membership criterion for `LeftBoundedSeq`. -/
@[simp]
theorem mem_leftBoundedSeq_iff {u : ℤ → ℤ} :
    u ∈ LeftBoundedSeq ↔ ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → u n = 0 := by
  rfl

private theorem leftBoundedSeq_ext {u v : LeftBoundedSeq} (h : ∀ n : ℤ, u.1 n = v.1 n) :
    u = v :=
  Subtype.ext (funext h)

/-! ### 2. The transfer operator $T$ and integer shift powers $T^k$ -/

/-- The integer-shift endomorphism $T^k \in \mathrm{End}_{\mathbb{Z}}(\mathcal{E})$ sending a
left-bounded sequence $u$ to $(u_{n + k})_{n \in \mathbb{Z}}$. -/
def transferPow (k : ℤ) : Module.End ℤ LeftBoundedSeq where
  toFun u :=
    ⟨fun n ↦ u.1 (n + k), by
      obtain ⟨n₀, hn₀⟩ := u.2
      exact ⟨n₀ - k, fun n hn ↦ hn₀ (n + k) (by linarith)⟩⟩
  map_add' _ _ := leftBoundedSeq_ext fun _ ↦ rfl
  map_smul' _ _ := leftBoundedSeq_ext fun _ ↦ rfl

/-- Unapplied coordinate equation for `transferPow`. -/
theorem transferPow_def (k : ℤ) (u : LeftBoundedSeq) :
    (transferPow k u).1 = fun n ↦ u.1 (n + k) := by
  rfl

/-- Pointwise evaluation of `transferPow`. -/
@[simp]
theorem transferPow_apply (k : ℤ) (u : LeftBoundedSeq) (n : ℤ) :
    (transferPow k u).1 n = u.1 (n + k) := by
  rfl

/-- The unit-shift transfer operator $T \in \mathrm{End}_{\mathbb{Z}}(\mathcal{E})$ given by
$(T u)_n = u_{n + 1}$. -/
def transferOp : Module.End ℤ LeftBoundedSeq :=
  transferPow 1

/-- Unfolding equation relating `transferOp` to `transferPow 1`. -/
theorem transferOp_def : transferOp = transferPow 1 := by
  rfl

/-- Pointwise evaluation of `transferOp`. -/
@[simp]
theorem transferOp_apply (u : LeftBoundedSeq) (n : ℤ) :
    (transferOp u).1 n = u.1 (n + 1) := by
  rfl

/-- Shifting by $0$ is the identity endomorphism of $\mathcal{E}$. -/
@[simp]
theorem transferPow_zero : transferPow 0 = 1 := by
  ext u : 1
  exact leftBoundedSeq_ext fun n ↦ by simp

/-- Shifting by $1$ equals `transferOp`. -/
theorem transferPow_one : transferPow 1 = transferOp := by
  rfl

/-- Addition of shift exponents corresponds to composition of transfer operators:
$T^{k_1 + k_2} = T^{k_1} T^{k_2}$. -/
theorem transferPow_add (k₁ k₂ : ℤ) :
    transferPow (k₁ + k₂) = transferPow k₁ * transferPow k₂ := by
  ext u : 1
  exact leftBoundedSeq_ext fun n ↦ by simp [add_assoc]

/-- Any two integer shift operators commute in $\mathrm{End}_{\mathbb{Z}}(\mathcal{E})$. -/
theorem transferPow_comm (k₁ k₂ : ℤ) : Commute (transferPow k₁) (transferPow k₂) := by
  rw [Commute, SemiconjBy, ← transferPow_add, ← transferPow_add, add_comm]

/-- For every natural number $j$, $(T^{-1})^j = T^{-j}$. -/
theorem transferPow_neg_one_pow (j : ℕ) :
    (transferPow (-1)) ^ j = transferPow (-(j : ℤ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, ← transferPow_add]
    congr 1
    push_cast
    ring

/-! ### 3. Binomial sequences $u^{(m)}$ and Kronecker sequence $u^{(-1)}$ -/

/-- The binomial sequence $u^{(m)} \in \mathcal{E}$ given by $(u^{(m)})_n = \binom{n + m}{n}$ for
all $n \in \mathbb{Z}$, vanishing on $n < 0$. -/
def binomSeq (m : ℕ) : LeftBoundedSeq :=
  ⟨fun n ↦ Combinatorics.intChoose (n + (m : ℤ)) n,
    ⟨0, fun n hn ↦ Combinatorics.intChoose_of_neg (n + (m : ℤ)) hn⟩⟩

/-- Unapplied coordinate equation for `binomSeq`. -/
theorem binomSeq_def (m : ℕ) :
    (binomSeq m).1 = fun n ↦ Combinatorics.intChoose (n + (m : ℤ)) n := by
  rfl

/-- Pointwise evaluation of `binomSeq`. -/
@[simp]
theorem binomSeq_apply (m : ℕ) (n : ℤ) :
    (binomSeq m).1 n = Combinatorics.intChoose (n + (m : ℤ)) n := by
  rfl

/-- The Kronecker sequence $u^{(-1)} \in \mathcal{E}$ equal to $1$ at $n = 0$ and $0$ at every
$n \ne 0$. -/
def deltaZeroSeq : LeftBoundedSeq :=
  ⟨fun n ↦ if n = 0 then 1 else 0,
    ⟨0, fun _ hn ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hn)⟩⟩

/-- Unapplied coordinate equation for `deltaZeroSeq`. -/
theorem deltaZeroSeq_def : deltaZeroSeq.1 = fun n ↦ if n = 0 then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `deltaZeroSeq`. -/
@[simp]
theorem deltaZeroSeq_apply (n : ℤ) :
    deltaZeroSeq.1 n = if n = 0 then 1 else 0 := by
  rfl

private theorem binomSeq_zero_apply (n : ℤ) :
    (binomSeq 0).1 n = if 0 ≤ n then 1 else 0 := by
  rw [binomSeq_apply, Nat.cast_zero, add_zero]
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← hcast, Combinatorics.intChoose_natCast, Nat.choose_self, Nat.cast_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact Combinatorics.intChoose_of_neg n (lt_of_not_ge hn)

/-- Backward difference identity $(I - T^{-1}) u^{(m + 1)} = u^{(m)}$ for all
$m \in \mathbb{N}$. -/
theorem one_sub_transferPow_neg_one_binomSeq_succ (m : ℕ) :
    (1 - transferPow (-1)) (binomSeq (m + 1)) = binomSeq m := by
  refine leftBoundedSeq_ext fun n ↦ ?_
  change (binomSeq (m + 1)).1 n - (transferPow (-1) (binomSeq (m + 1))).1 n = (binomSeq m).1 n
  rw [transferPow_apply, binomSeq_apply, binomSeq_apply, binomSeq_apply]
  have hpas := binom_pascal_int (n + (m : ℤ)) n
  have h1 : n + ((m + 1 : ℕ) : ℤ) = n + (m : ℤ) + 1 := by push_cast; ring
  have h2 : n + (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = n + (m : ℤ) := by push_cast; ring
  have h3 : n + (-1 : ℤ) = n - 1 := by ring
  rw [h1, h2, h3]
  linarith

/-- Base backward difference identity $(I - T^{-1}) u^{(0)} = u^{(-1)}$. -/
theorem one_sub_transferPow_neg_one_binomSeq_zero :
    (1 - transferPow (-1)) (binomSeq 0) = deltaZeroSeq := by
  refine leftBoundedSeq_ext fun n ↦ ?_
  change (binomSeq 0).1 n - (transferPow (-1) (binomSeq 0)).1 n = deltaZeroSeq.1 n
  rw [transferPow_apply, binomSeq_zero_apply, binomSeq_zero_apply, deltaZeroSeq_apply]
  rcases lt_trichotomy n 0 with hlt | rfl | hgt
  · have h1 : ¬ 0 ≤ n := not_le_of_gt hlt
    have h2 : ¬ 0 ≤ n + (-1 : ℤ) := by omega
    have h3 : n ≠ 0 := ne_of_lt hlt
    simp [h1, h2, h3]
  · simp
  · have h1 : 0 ≤ n := le_of_lt hgt
    have h2 : 0 ≤ n + (-1 : ℤ) := by omega
    have h3 : n ≠ 0 := ne_of_gt hgt
    simp [h1, h2, h3]

/-- Iterated backward difference identity $(I - T^{-1})^{m + 1} u^{(m)} = u^{(-1)}$ for all
$m \in \mathbb{N}$. -/
theorem one_sub_transferPow_neg_one_pow_binomSeq (m : ℕ) :
    ((1 - transferPow (-1)) ^ (m + 1)) (binomSeq m) = deltaZeroSeq := by
  induction m with
  | zero =>
    rw [zero_add, pow_one]
    exact one_sub_transferPow_neg_one_binomSeq_zero
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, one_sub_transferPow_neg_one_binomSeq_succ, ih]

/-! ### 4. Locally-finite series operators $\Delta$ and $L$ -/

private theorem shift_eq_zero_of_lt {q : ℕ} (hq : 2 ≤ q) {u : LeftBoundedSeq} {n₀ : ℤ}
    (hu : ∀ m < n₀, u.1 m = 0) {n : ℤ} {N k : ℕ} (hN : n - n₀ < (N : ℤ)) (hk : N ≤ k) :
    u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ)) = 0 := by
  apply hu
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hN ⊢
    linarith
  · have hq1 : (1 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by omega
    have hk_le : (k : ℤ) ≤ (k : ℤ) * ((q - 1 : ℕ) : ℤ) := by nlinarith
    have hNk : (N : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hk
    linarith

/-- For $q \ge 2$, any left-bounded sequence $u \in \mathcal{E}$, and any $n \in \mathbb{Z}$,
the shifted sequence $k \mapsto u_{n - k(q - 1)}$ has finite support in $\mathbb{N}$. -/
theorem finite_support_shift {q : ℕ} (hq : 2 ≤ q) (u : LeftBoundedSeq) (n : ℤ) :
    (Function.support fun k : ℕ ↦ u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ))).Finite := by
  obtain ⟨n₀, hu⟩ := u.2
  let N : ℕ := (max 0 (n - n₀ + 1)).toNat
  have hN : n - n₀ < (N : ℤ) := by
    have hle : 0 ≤ max 0 (n - n₀ + 1) := le_max_left _ _
    have hcast : (N : ℤ) = max 0 (n - n₀ + 1) := Int.toNat_of_nonneg hle
    have hlt : n - n₀ < max 0 (n - n₀ + 1) := lt_of_lt_of_le (by omega) (le_max_right _ _)
    linarith
  refine (Finset.range N).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hk (shift_eq_zero_of_lt hq hu hN (Nat.le_of_not_lt hge))

private theorem tsum_shift_eq_sum_range {q : ℕ} (hq : 2 ≤ q) {u : LeftBoundedSeq} {n₀ : ℤ}
    (hu : ∀ m < n₀, u.1 m = 0) (n : ℤ) {N : ℕ} (hN : n - n₀ < (N : ℤ)) :
    (∑' k : ℕ, u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ))) =
      ∑ k ∈ Finset.range N, u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ)) :=
  tsum_eq_sum fun _ hk ↦
    shift_eq_zero_of_lt hq hu hN (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))

/-- For $q \ge 2$, the locally-finite geometric-series operator
$\Delta = \sum_{k \le 0} T^{k(q - 1)} \in \mathrm{End}_{\mathbb{Z}}(\mathcal{E})$ acting by
$(\Delta u)_n = \sum_{k = 0}^\infty u_{n - k(q - 1)}$. -/
noncomputable def deltaOp (q : ℕ) (hq : 2 ≤ q) : Module.End ℤ LeftBoundedSeq where
  toFun u :=
    ⟨fun n ↦ ∑' k : ℕ, u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ)), by
      obtain ⟨n₀, hu⟩ := u.2
      refine ⟨n₀, fun n hn ↦ ?_⟩
      have hzero : ∀ k : ℕ, u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ)) = 0 := fun k ↦ by
        apply hu
        have hnonneg : (0 : ℤ) ≤ (k : ℤ) * ((q - 1 : ℕ) : ℤ) :=
          mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg (q - 1))
        linarith
      simp [hzero]⟩
  map_add' u v := by
    obtain ⟨n₁, hu⟩ := u.2
    obtain ⟨n₂, hv⟩ := v.2
    refine leftBoundedSeq_ext fun n ↦ ?_
    let n₀ : ℤ := min n₁ n₂
    have hu₀ : ∀ m < n₀, u.1 m = 0 := fun m hm ↦ hu m (lt_of_lt_of_le hm (min_le_left _ _))
    have hv₀ : ∀ m < n₀, v.1 m = 0 := fun m hm ↦ hv m (lt_of_lt_of_le hm (min_le_right _ _))
    have huv₀ : ∀ m < n₀, (u + v).1 m = 0 := fun m hm ↦ by simp [hu₀ m hm, hv₀ m hm]
    let N : ℕ := (max 0 (n - n₀ + 1)).toNat
    have hN : n - n₀ < (N : ℤ) := by
      have hcast : (N : ℤ) = max 0 (n - n₀ + 1) := Int.toNat_of_nonneg (le_max_left _ _)
      have hlt : n - n₀ < max 0 (n - n₀ + 1) := lt_of_lt_of_le (by omega) (le_max_right _ _)
      linarith
    change (∑' k : ℕ, (u + v).1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ))) =
      (∑' k : ℕ, u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ))) +
        ∑' k : ℕ, v.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ))
    rw [tsum_shift_eq_sum_range hq huv₀ n hN, tsum_shift_eq_sum_range hq hu₀ n hN,
      tsum_shift_eq_sum_range hq hv₀ n hN, ← Finset.sum_add_distrib]
    rfl
  map_smul' c u := by
    obtain ⟨n₀, hu⟩ := u.2
    refine leftBoundedSeq_ext fun n ↦ ?_
    have hcu : ∀ m < n₀, (c • u).1 m = 0 := fun m hm ↦ by simp [hu m hm]
    let N : ℕ := (max 0 (n - n₀ + 1)).toNat
    have hN : n - n₀ < (N : ℤ) := by
      have hcast : (N : ℤ) = max 0 (n - n₀ + 1) := Int.toNat_of_nonneg (le_max_left _ _)
      have hlt : n - n₀ < max 0 (n - n₀ + 1) := lt_of_lt_of_le (by omega) (le_max_right _ _)
      linarith
    change (∑' k : ℕ, (c • u).1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ))) =
      c * ∑' k : ℕ, u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ))
    rw [tsum_shift_eq_sum_range hq hcu n hN, tsum_shift_eq_sum_range hq hu n hN, Finset.mul_sum]
    rfl

/-- Unapplied coordinate equation for `deltaOp`. -/
theorem deltaOp_def (q : ℕ) (hq : 2 ≤ q) (u : LeftBoundedSeq) :
    (deltaOp q hq u).1 = fun n ↦ ∑' k : ℕ, u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ)) := by
  rfl

/-- Pointwise evaluation of `deltaOp`. -/
@[simp]
theorem deltaOp_apply (q : ℕ) (hq : 2 ≤ q) (u : LeftBoundedSeq) (n : ℤ) :
    (deltaOp q hq u).1 n = ∑' k : ℕ, u.1 (n - (k : ℤ) * ((q - 1 : ℕ) : ℤ)) := by
  rfl

/-- Every integer shift operator $T^s$ commutes with $\Delta$. -/
theorem transferPow_comm_deltaOp {q : ℕ} (hq : 2 ≤ q) (s : ℤ) :
    Commute (transferPow s) (deltaOp q hq) := by
  ext u : 1
  refine leftBoundedSeq_ext fun n ↦ ?_
  simp only [mul_apply_eq_comp, transferPow_apply, deltaOp_apply]
  exact tsum_congr fun k ↦ congr_arg u.1 (by ring)

/-- Left-inverse relation $(I - T^{-(q - 1)}) \Delta = I$ in
$\mathrm{End}_{\mathbb{Z}}(\mathcal{E})$ for $q \ge 2$. -/
theorem one_sub_transferPow_mul_deltaOp {q : ℕ} (hq : 2 ≤ q) :
    (1 - transferPow (-((q - 1 : ℕ) : ℤ))) * deltaOp q hq = 1 := by
  ext u : 1
  obtain ⟨n₀, hu⟩ := u.2
  refine leftBoundedSeq_ext fun n ↦ ?_
  set r : ℤ := ((q - 1 : ℕ) : ℤ)
  have hr : 1 ≤ r := by omega
  let N : ℕ := (max 0 (n - n₀ + 1)).toNat
  have hN : n - n₀ < (N : ℤ) := by
    have hcast : (N : ℤ) = max 0 (n - n₀ + 1) := Int.toNat_of_nonneg (le_max_left _ _)
    have hlt : n - n₀ < max 0 (n - n₀ + 1) := lt_of_lt_of_le (by omega) (le_max_right _ _)
    linarith
  have hN1 : n - n₀ < ((N + 1 : ℕ) : ℤ) := by push_cast; linarith
  have hNr : (n + (-r)) - n₀ < (N : ℤ) := by linarith
  change (deltaOp q hq u).1 n - (deltaOp q hq u).1 (n + (-r)) = u.1 n
  rw [deltaOp_apply, deltaOp_apply, tsum_shift_eq_sum_range hq hu n hN1,
    tsum_shift_eq_sum_range hq hu (n + (-r)) hNr, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  have htail :
      (∑ k ∈ Finset.range N, u.1 (n - ((k + 1 : ℕ) : ℤ) * r)) =
        ∑ k ∈ Finset.range N, u.1 (n + (-r) - (k : ℤ) * r) :=
    Finset.sum_congr rfl fun k _ ↦ congr_arg u.1 (by push_cast; ring)
  change (∑ k ∈ Finset.range N, u.1 (n - ((k + 1 : ℕ) : ℤ) * r)) + u.1 n -
      (∑ k ∈ Finset.range N, u.1 (n + (-r) - (k : ℤ) * r)) = u.1 n
  rw [htail]
  ring

/-- Right-inverse relation $\Delta (I - T^{-(q - 1)}) = I$ in
$\mathrm{End}_{\mathbb{Z}}(\mathcal{E})$ for $q \ge 2$. -/
theorem deltaOp_mul_one_sub_transferPow {q : ℕ} (hq : 2 ≤ q) :
    deltaOp q hq * (1 - transferPow (-((q - 1 : ℕ) : ℤ))) = 1 := by
  have hcomm : Commute (1 - transferPow (-((q - 1 : ℕ) : ℤ))) (deltaOp q hq) :=
    (Commute.one_left (deltaOp q hq)).sub_left (transferPow_comm_deltaOp hq _)
  rw [← hcomm.eq, one_sub_transferPow_mul_deltaOp hq]

private theorem congrShift_term_eq_zero_of_notMem_Icc {q d j : ℕ} {u : LeftBoundedSeq} {n₀ : ℤ}
    (hu : ∀ m < n₀, u.1 m = 0) (n : ℤ) {e : ℤ}
    (he : e ∉ Finset.Icc (n₀ + (j : ℤ) * (q : ℤ) - n)
      ((d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ))) :
    (if e ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ∧
        ((q - 1 : ℕ) : ℤ) ∣ (e - (d : ℤ)) then
      (transferPow (e - (j : ℤ) * (q : ℤ)) u).1 n
    else 0) = 0 := by
  split_ifs with hcond
  · have hlt : e < n₀ + (j : ℤ) * (q : ℤ) - n := by
      by_contra hge
      exact he (Finset.mem_Icc.mpr ⟨le_of_not_gt hge, hcond.1⟩)
    rw [transferPow_apply]
    exact hu _ (by linarith)
  · rfl

/-- For $q \ge 2$, the locally-finite congruence-slice shift operator
$\sum_{e \equiv d \pmod{q - 1},\; e \le d + (j - 1)(q - 1)} T^{e - j q}$ in
$\mathrm{End}_{\mathbb{Z}}(\mathcal{E})$. -/
noncomputable def congrShiftOp (q d j : ℕ) (hq : 2 ≤ q) : Module.End ℤ LeftBoundedSeq where
  toFun u :=
    ⟨fun n ↦
      ∑' e : ℤ,
        if e ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ∧
            ((q - 1 : ℕ) : ℤ) ∣ (e - (d : ℤ)) then
          (transferPow (e - (j : ℤ) * (q : ℤ)) u).1 n
        else 0, by
      obtain ⟨n₀, hu⟩ := u.2
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      refine ⟨n₀ - (d : ℤ) + (j : ℤ) + (q : ℤ) - 1, fun n hn ↦ ?_⟩
      have hzero : ∀ e : ℤ,
          (if e ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ∧
              ((q - 1 : ℕ) : ℤ) ∣ (e - (d : ℤ)) then
            (transferPow (e - (j : ℤ) * (q : ℤ)) u).1 n
          else 0) = 0 := fun e ↦ by
        split_ifs with hcond
        · rw [transferPow_apply]
          have he_bound := hcond.1
          rw [hq1] at he_bound
          exact hu _ (by nlinarith)
        · rfl
      dsimp only
      rw [tsum_congr hzero, tsum_zero]⟩
  map_add' u v := by
    obtain ⟨n₁, hu⟩ := u.2
    obtain ⟨n₂, hv⟩ := v.2
    refine leftBoundedSeq_ext fun n ↦ ?_
    let n₀ : ℤ := min n₁ n₂
    have hu₀ : ∀ m < n₀, u.1 m = 0 := fun m hm ↦ hu m (lt_of_lt_of_le hm (min_le_left _ _))
    have hv₀ : ∀ m < n₀, v.1 m = 0 := fun m hm ↦ hv m (lt_of_lt_of_le hm (min_le_right _ _))
    have huv₀ : ∀ m < n₀, (u + v).1 m = 0 := fun m hm ↦ by simp [hu₀ m hm, hv₀ m hm]
    let S : Finset ℤ := Finset.Icc (n₀ + (j : ℤ) * (q : ℤ) - n)
      ((d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ))
    change (∑' e : ℤ, (_ : ℤ)) = (∑' e : ℤ, (_ : ℤ)) + (∑' e : ℤ, (_ : ℤ))
    rw [tsum_eq_sum (s := S) (fun e he ↦ congrShift_term_eq_zero_of_notMem_Icc huv₀ n he),
      tsum_eq_sum (s := S) (fun e he ↦ congrShift_term_eq_zero_of_notMem_Icc hu₀ n he),
      tsum_eq_sum (s := S) (fun e he ↦ congrShift_term_eq_zero_of_notMem_Icc hv₀ n he),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  map_smul' c u := by
    obtain ⟨n₀, hu⟩ := u.2
    refine leftBoundedSeq_ext fun n ↦ ?_
    have hcu : ∀ m < n₀, (c • u).1 m = 0 := fun m hm ↦ by simp [hu m hm]
    let S : Finset ℤ := Finset.Icc (n₀ + (j : ℤ) * (q : ℤ) - n)
      ((d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ))
    change (∑' e : ℤ, (_ : ℤ)) = c * (∑' e : ℤ, (_ : ℤ))
    rw [tsum_eq_sum (s := S) (fun e he ↦ congrShift_term_eq_zero_of_notMem_Icc hcu n he),
      tsum_eq_sum (s := S) (fun e he ↦ congrShift_term_eq_zero_of_notMem_Icc hu n he),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp

/-- Unapplied coordinate equation for `congrShiftOp`. -/
theorem congrShiftOp_def (q d j : ℕ) (hq : 2 ≤ q) (u : LeftBoundedSeq) :
    (congrShiftOp q d j hq u).1 = fun n ↦
      ∑' e : ℤ,
        if e ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ∧
            ((q - 1 : ℕ) : ℤ) ∣ (e - (d : ℤ)) then
          (transferPow (e - (j : ℤ) * (q : ℤ)) u).1 n
        else 0 := by
  rfl

/-- Pointwise evaluation of `congrShiftOp`. -/
@[simp]
theorem congrShiftOp_apply (q d j : ℕ) (hq : 2 ≤ q) (u : LeftBoundedSeq) (n : ℤ) :
    (congrShiftOp q d j hq u).1 n =
      ∑' e : ℤ,
        if e ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ∧
            ((q - 1 : ℕ) : ℤ) ∣ (e - (d : ℤ)) then
          (transferPow (e - (j : ℤ) * (q : ℤ)) u).1 n
        else 0 := by
  rfl

/-- Reindexing identity factoring each congruence-slice series as
$T^{d - j - q + 1} \Delta$. -/
theorem congrShiftOp_eq_transferPow_mul_deltaOp {q : ℕ} (hq : 2 ≤ q) (d j : ℕ) :
    congrShiftOp q d j hq =
      transferPow ((d : ℤ) - (j : ℤ) - (q : ℤ) + 1) * deltaOp q hq := by
  ext u : 1
  refine leftBoundedSeq_ext fun n ↦ ?_
  rw [congrShiftOp_apply, mul_apply_eq_comp, transferPow_apply, deltaOp_apply]
  set r : ℤ := ((q - 1 : ℕ) : ℤ)
  have hr_eq : r = (q : ℤ) - 1 := by omega
  have hr_pos : 1 ≤ r := by omega
  let E : ℤ := (d : ℤ) + ((j : ℤ) - 1) * r
  let g : ℕ → ℤ := fun k ↦ E - (k : ℤ) * r
  let F : ℤ → ℤ := fun e ↦
    if e ≤ E ∧ r ∣ (e - (d : ℤ)) then (transferPow (e - (j : ℤ) * (q : ℤ)) u).1 n else 0
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have hmul : ((k₂ : ℤ) - (k₁ : ℤ)) * r = 0 := by dsimp only [g] at h; linarith
    have hr_ne : r ≠ 0 := by omega
    exact Int.ofNat.inj (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hr_ne)).symm
  have hsupp : Function.support F ⊆ Set.range g := by
    intro e he
    have hcond : e ≤ E ∧ r ∣ (e - (d : ℤ)) := by
      by_contra hnot
      exact he (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    rcases hcond with ⟨he_le, s, hs⟩
    have he_eq : e = (d : ℤ) + s * r := by linarith
    have hs_le : s ≤ (j : ℤ) - 1 := by
      dsimp only [E] at he_le
      nlinarith
    let k : ℕ := ((j : ℤ) - 1 - s).toNat
    have hk_cast : (k : ℤ) = (j : ℤ) - 1 - s := Int.toNat_of_nonneg (by omega)
    refine ⟨k, ?_⟩
    dsimp only [g, E]
    rw [hk_cast, he_eq]
    ring
  change (∑' e : ℤ, F e) = ∑' k : ℕ, u.1 (n + ((d : ℤ) - (j : ℤ) - (q : ℤ) + 1) - (k : ℤ) * r)
  rw [← hg_inj.tsum_eq hsupp]
  refine tsum_congr fun k ↦ ?_
  have hgk_cond : g k ≤ E ∧ r ∣ (g k - (d : ℤ)) := by
    refine ⟨?_, ⟨((j : ℤ) - 1) - (k : ℤ), ?_⟩⟩
    · dsimp only [g]
      have hkr : 0 ≤ (k : ℤ) * r := mul_nonneg (Int.natCast_nonneg k) (by omega)
      linarith
    · dsimp only [g, E]; ring
  dsimp only [F]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hgk_cond h, transferPow_apply]
  exact congr_arg u.1 (by dsimp only [g, E]; rw [hr_eq]; ring)

/-- Quercia's operator $L \in \mathrm{End}_{\mathbb{Z}}(\mathcal{E})$ defined by
$L = \sum_{j = 0}^{m + 1} (-1)^j \binom{m + 1}{j}
\sum_{e \equiv d \pmod{q - 1},\; e \le d + (j - 1)(q - 1)} T^{e - j q}$. -/
noncomputable def querciaOp (q d m : ℕ) (hq : 2 ≤ q) : Module.End ℤ LeftBoundedSeq :=
  ∑ j ∈ Finset.range (m + 2),
    ((-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)) • congrShiftOp q d j hq

/-- Unfolding equation for `querciaOp`. -/
theorem querciaOp_def (q d m : ℕ) (hq : 2 ≤ q) :
    querciaOp q d m hq =
      ∑ j ∈ Finset.range (m + 2),
        ((-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)) • congrShiftOp q d j hq := by
  rfl

private theorem end_sum_apply {ι : Type*} (s : Finset ι)
    (F : ι → Module.End ℤ LeftBoundedSeq) (u : LeftBoundedSeq) (n : ℤ) :
    ((∑ i ∈ s, F i) u).1 n = ∑ i ∈ s, (F i u).1 n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
      Finset.sum_insert ha, ih]

/-- Pointwise evaluation of `querciaOp`. -/
@[simp]
theorem querciaOp_apply (q d m : ℕ) (hq : 2 ≤ q) (u : LeftBoundedSeq) (n : ℤ) :
    (querciaOp q d m hq u).1 n =
      ∑ j ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) * (congrShiftOp q d j hq u).1 n := by
  rw [querciaOp_def, end_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem one_sub_pow_eq_sum (A : Module.End ℤ LeftBoundedSeq) (N : ℕ) :
    (1 - A) ^ N =
      ∑ j ∈ Finset.range (N + 1), ((-1 : ℤ) ^ j * (N.choose j : ℤ)) • A ^ j := by
  have hcomm : Commute (-A) (1 : Module.End ℤ LeftBoundedSeq) := Commute.one_right (-A)
  rw [sub_eq_neg_add, hcomm.add_pow N]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one]
  ext u : 1
  refine leftBoundedSeq_ext fun n ↦ ?_
  have hneg : (-A) ^ j = ((-1 : ℤ) ^ j) • A ^ j := by
    have hsmul : -A = (-1 : ℤ) • A := by simp
    rw [hsmul, smul_pow]
  rw [hneg]
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  have hnat : ((N.choose j : Module.End ℤ LeftBoundedSeq) u) = (N.choose j : ℤ) • u :=
    leftBoundedSeq_ext fun _ ↦ by simp
  rw [hnat, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Quercia's operator factorization $L = T^{d - q + 1} \Delta (I - T^{-1})^{m + 1}$ in
$\mathrm{End}_{\mathbb{Z}}(\mathcal{E})$. -/
theorem querciaOp_eq_factorization {q : ℕ} (hq : 2 ≤ q) (d m : ℕ) :
    querciaOp q d m hq =
      transferPow ((d : ℤ) - (q : ℤ) + 1) * deltaOp q hq *
        (1 - transferPow (-1)) ^ (m + 1) := by
  rw [querciaOp_def, one_sub_pow_eq_sum (transferPow (-1)) (m + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm]
  congr 1
  rw [congrShiftOp_eq_transferPow_mul_deltaOp hq d j, transferPow_neg_one_pow j]
  have hexp : (d : ℤ) - (j : ℤ) - (q : ℤ) + 1 = ((d : ℤ) - (q : ℤ) + 1) + (-(j : ℤ)) := by ring
  rw [hexp, transferPow_add, mul_assoc, (transferPow_comm_deltaOp hq (-(j : ℤ))).eq, ← mul_assoc]

/-! ### 5. Evaluation of $x = L u^{(m)}$ and Quercia's Proposition -/

/-- Pointwise evaluation of $\Delta u^{(-1)}$: equal to $1$ on nonnegative multiples of $q - 1$,
and $0$ everywhere else. -/
theorem deltaOp_deltaZeroSeq_apply {q : ℕ} (hq : 2 ≤ q) (n : ℤ) :
    (deltaOp q hq deltaZeroSeq).1 n =
      if ((q - 1 : ℕ) : ℤ) ∣ n ∧ 0 ≤ n then 1 else 0 := by
  rw [deltaOp_apply]
  set r : ℤ := ((q - 1 : ℕ) : ℤ)
  have hr_pos : 1 ≤ r := by omega
  by_cases hcond : r ∣ n ∧ 0 ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    rcases hcond with ⟨⟨s, hs⟩, hn_nonneg⟩
    have hs_nonneg : 0 ≤ s := by nlinarith
    let k₀ : ℕ := s.toNat
    have hk₀ : (k₀ : ℤ) = s := Int.toNat_of_nonneg hs_nonneg
    rw [tsum_eq_single k₀]
    · rw [deltaZeroSeq_apply, hs, hk₀]
      have hzero : r * s - s * r = 0 := by ring
      rw [hzero]
      simp
    · intro k hk
      rw [deltaZeroSeq_apply, ite_eq_right_iff]
      intro heq
      have hmul : ((k : ℤ) - (k₀ : ℤ)) * r = 0 := by
        rw [hk₀]
        rw [hs] at heq
        linarith
      have hr_ne : r ≠ 0 := by omega
      have hkeq : k = k₀ :=
        Int.ofNat.inj (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hr_ne))
      exact absurd hkeq hk
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    have hzero : ∀ k : ℕ, deltaZeroSeq.1 (n - (k : ℤ) * r) = 0 := fun k ↦ by
      rw [deltaZeroSeq_apply, ite_eq_right_iff]
      intro heq
      have hn_eq : n = r * (k : ℤ) := by linarith
      have hdvd : r ∣ n := ⟨(k : ℤ), hn_eq⟩
      have hn_ge : 0 ≤ n := by
        rw [hn_eq]
        exact mul_nonneg (by omega) (Int.natCast_nonneg k)
      exact absurd ⟨hdvd, hn_ge⟩ hcond
    rw [tsum_congr hzero, tsum_zero]

/-- Action of Quercia's operator $L$ on the binomial sequence $u^{(m)}$:
$L u^{(m)} = T^{d - q + 1} \Delta u^{(-1)}$. -/
theorem querciaOp_binomSeq {q : ℕ} (hq : 2 ≤ q) (d m : ℕ) :
    querciaOp q d m hq (binomSeq m) =
      transferPow ((d : ℤ) - (q : ℤ) + 1) (deltaOp q hq deltaZeroSeq) := by
  rw [querciaOp_eq_factorization hq d m, mul_apply_eq_comp,
    one_sub_transferPow_neg_one_pow_binomSeq m, mul_apply_eq_comp]

/-- Explicit coordinate formula for $x = L u^{(m)}$: $(L u^{(m)})_n = 1$ if
$n \equiv -d \pmod{q - 1}$ and $n > -d$, and $(L u^{(m)})_n = 0$ otherwise. -/
theorem querciaOp_binomSeq_apply {q : ℕ} (hq : 2 ≤ q) (d m : ℕ) (n : ℤ) :
    (querciaOp q d m hq (binomSeq m)).1 n =
      if ((q - 1 : ℕ) : ℤ) ∣ (n + (d : ℤ)) ∧ -(d : ℤ) < n then 1 else 0 := by
  rw [querciaOp_binomSeq hq d m, transferPow_apply, deltaOp_deltaZeroSeq_apply hq]
  set r : ℤ := ((q - 1 : ℕ) : ℤ)
  have hr_eq : r = (q : ℤ) - 1 := by omega
  have hr_pos : 1 ≤ r := by omega
  have harg : n + ((d : ℤ) - (q : ℤ) + 1) = (n + (d : ℤ)) - r := by rw [hr_eq]; ring
  rw [harg]
  have hiff : (r ∣ ((n + (d : ℤ)) - r) ∧ 0 ≤ (n + (d : ℤ)) - r) ↔
      (r ∣ (n + (d : ℤ)) ∧ -(d : ℤ) < n) := by
    have hdvd_iff : r ∣ ((n + (d : ℤ)) - r) ↔ r ∣ (n + (d : ℤ)) := dvd_sub_self_right
    rw [hdvd_iff]
    refine ⟨fun ⟨hdvd, hge⟩ ↦ ⟨hdvd, by linarith⟩, fun ⟨⟨s, hs⟩, hgt⟩ ↦ ⟨⟨s, hs⟩, ?_⟩⟩
    have hpos : 0 < r * s := by linarith
    have hs1 : 1 ≤ s := by nlinarith
    nlinarith
  by_cases h : r ∣ (n + (d : ℤ)) ∧ -(d : ℤ) < n
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr h) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mp hp) h,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- At index $n = 0$ for $d \ge 1$, $(L u^{(m)})_0$ equals $1$ if $(q - 1) \mid d$ and $0$
otherwise. -/
theorem querciaOp_binomSeq_apply_zero {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (m : ℕ) :
    (querciaOp q d m hq (binomSeq m)).1 0 = if (q - 1) ∣ d then 1 else 0 := by
  rw [querciaOp_binomSeq_apply hq d m 0, zero_add]
  have hdvd_iff : (((q - 1 : ℕ) : ℤ) ∣ (d : ℤ) ∧ -(d : ℤ) < 0) ↔ (q - 1) ∣ d := by
    rw [Int.ofNat_dvd]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  by_cases hdvd : (q - 1) ∣ d
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hdvd_iff.mpr hdvd) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd hdvd hn]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hdvd_iff.mp hp) hdvd,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp hdvd]

/-- Quercia's auxiliary series constant
$c = \sum_{j = 0}^{m + 1} (-1)^j \binom{m + 1}{j}
\sum_{e \equiv d \pmod{q - 1},\; -\infty < e \le d + (j - 1)(q - 1)}
\binom{e - j q + m}{e - j q}$. -/
noncomputable def querciaConst (q d m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 2),
    (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
      ∑' e : ℤ,
        if e ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ∧
            ((q - 1 : ℕ) : ℤ) ∣ (e - (d : ℤ)) then
          Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ))
            (e - (j : ℤ) * (q : ℤ))
        else 0

/-- Unfolding equation for `querciaConst`. -/
theorem querciaConst_def (q d m : ℕ) :
    querciaConst q d m =
      ∑ j ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
          ∑' e : ℤ,
            if e ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ∧
                ((q - 1 : ℕ) : ℤ) ∣ (e - (d : ℤ)) then
              Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ))
                (e - (j : ℤ) * (q : ℤ))
            else 0 := by
  rfl

/-- The constant `querciaConst q d m` equals the index-$0$ coordinate of $L u^{(m)}$. -/
theorem querciaConst_eq_querciaOp_binomSeq_zero {q : ℕ} (hq : 2 ≤ q) (d m : ℕ) :
    querciaConst q d m = (querciaOp q d m hq (binomSeq m)).1 0 := by
  rw [querciaConst_def, querciaOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [congrShiftOp_apply]
  congr 1
  refine tsum_congr fun e ↦ ?_
  split_ifs
  · rw [transferPow_apply, zero_add, binomSeq_apply]
  · rfl

/-- The truncated $e \ge 1$ congruence sum equals `querciaConst q d m - 1` when $(q - 1) \mid d$
and equals `querciaConst q d m` otherwise. -/
theorem sum_equivDimPRM_eq_querciaConst_sub_ite {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
        ∑ e ∈ (Finset.Icc (1 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
            (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ))),
          Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ))
            (e - (j : ℤ) * (q : ℤ))) =
      querciaConst q d m - (if (q - 1) ∣ d then 1 else 0) := by
  have hadd := sum_equivDimPRM_add_ite_dvd hq hd m
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hc_eq :
      (∑ j ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) *
          ∑ e ∈ (Finset.Icc (0 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
              (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ))),
            Combinatorics.intChoose (e - (j : ℤ) * (q : ℤ) + (m : ℤ))
              (e - (j : ℤ) * (q : ℤ))) =
        querciaConst q d m := by
    rw [querciaConst_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    let C₀ : Finset ℤ :=
      (Finset.Icc (0 : ℤ) ((d : ℤ) + ((j : ℤ) - 1) * ((q : ℤ) - 1))).filter
        (fun e ↦ ((q : ℤ) - 1) ∣ (e - (d : ℤ)))
    symm
    rw [tsum_eq_sum (s := C₀)]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rcases Finset.mem_filter.mp he with ⟨heIcc, hdvd⟩
      have hcond : e ≤ (d : ℤ) + ((j : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ∧
          ((q - 1 : ℕ) : ℤ) ∣ (e - (d : ℤ)) := by
        rw [hq1]
        exact ⟨(Finset.mem_Icc.mp heIcc).2, hdvd⟩
      exact ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn
    · intro e he
      split_ifs with hcond
      · have he_neg : e < 0 := by
          by_contra hge
          apply he
          rw [hq1] at hcond
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨le_of_not_gt hge, hcond.1⟩, hcond.2⟩
        have hjq : 0 ≤ (j : ℤ) * (q : ℤ) :=
          mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg q)
        exact Combinatorics.intChoose_of_neg _ (by linarith)
      · rfl
  linarith

/-- Quercia's transfer-operator proof of $\alpha_q(d, m) = \beta_q(d, m)$ for every integer
$q \ge 2$, positive order $d \ge 1$, and $m \in \mathbb{N}$. -/
theorem quercia_sorensenAlpha_eq_mercierRollandBeta_of_two_le {q d : ℕ} (hq : 2 ≤ q)
    (hd : 1 ≤ d) (m : ℕ) :
    sorensenAlpha q d m = mercierRollandBeta q d m := by
  rw [sorensenAlpha_eq_mercierRollandBeta_iff_sum_eq_zero hq hd m,
    sum_equivDimPRM_eq_querciaConst_sub_ite hq hd m,
    querciaConst_eq_querciaOp_binomSeq_zero hq d m,
    querciaOp_binomSeq_apply_zero hq hd m, sub_self]

/-- Quercia's Proposition: for any prime power $q$, positive order $d \ge 1$, and ambient
dimension $m \in \mathbb{N}$, Sørensen's formula $\alpha_q(d, m)$ and Mercier-Rolland's formula
$\beta_q(d, m)$ coincide. -/
theorem quercia_sorensenAlpha_eq_mercierRollandBeta {q d : ℕ} (hq : IsPrimePow q) (hd : 1 ≤ d)
    (m : ℕ) :
    sorensenAlpha q d m = mercierRollandBeta q d m :=
  quercia_sorensenAlpha_eq_mercierRollandBeta_of_two_le hq.two_le hd m

end Papers.arxiv_2309_10196
