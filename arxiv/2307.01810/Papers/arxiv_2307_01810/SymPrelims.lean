module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2307_01810.Model

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric LBT Model: Distributions, Permutations, Proposition 4, and Proposition 5

This module formalizes the symmetric Locks, Bombs, and Testing (`S-LBT`) model distributions,
coordinate-permutation symmetries, and Propositions 4 and 5 of Isaac M. Sonin's
*"Symmetric Case of Locks, Bombs and Testing Model"* (`arXiv:2307.01810v1`):

- **Symmetric joint law and coordinate permutations**: `symJointPMF` with uniform lock prior
  $\pi_*$, permutation actions `permLock` and `permSignal`, transitivity on fixed-weight signals
  (`exists_permSignal_eq`) and lock placements (`exists_permLock_eq`), and invariance of
  `signalProbReal` and `priorSignalProb`.
- **Binomial and Poisson–binomial distributions**: `binomProb` linked to Mathlib's canonical
  `ProbabilityTheory.binomial`, joint distribution `jointN1NProb` ($s(t, x)$ in `\ref{stx}`), and
  Poisson–binomial marginal `poissonBinomProb` ($g_{n,k}(x)$ in `\ref{con}`).
- **Proposition 4**: marginal lock probabilities $P(T_i = 1) = k / n$,
  $P(T_i = 0) = (n - k) / n$ (`\ref{pti}`), and conditional uniformity $P(S = s \mid N = x) =
  1 / \binom{n}{x}$ (`\ref{psx}`).
- **Proposition 5**: partition of $\Omega = \Gamma_{n,k} \times \Sigma_n$ into
  cells `cellG n k t x` ($G(t, x)$) and prior-independent joint law $P_\pi((\gamma, s) \in G(t, x))
  = s(t, x)$ (`\ref{gtx}`).

## Main declarations

- `Papers.arxiv_2307_01810.symJointPMF`, `Papers.arxiv_2307_01810.binomProb`,
  `Papers.arxiv_2307_01810.jointN1NProb`, `Papers.arxiv_2307_01810.poissonBinomProb`,
  `Papers.arxiv_2307_01810.symSignalWeight`, `Papers.arxiv_2307_01810.cellG`.
- `Papers.arxiv_2307_01810.permLock`, `Papers.arxiv_2307_01810.permSignal`,
  `Papers.arxiv_2307_01810.exists_permSignal_eq`, `Papers.arxiv_2307_01810.exists_permLock_eq`.
- `Papers.arxiv_2307_01810.prop4_lockMarginal_true`,
  `Papers.arxiv_2307_01810.prop4_lockMarginal_false`,
  `Papers.arxiv_2307_01810.prop4_signal_inter_minusCount`,
  `Papers.arxiv_2307_01810.prop4_cond_signal_given_minusCount`.
- `Papers.arxiv_2307_01810.prop5_pairwiseDisjoint_cellG`,
  `Papers.arxiv_2307_01810.prop5_iUnion_cellG`,
  `Papers.arxiv_2307_01810.prop5_prob_cellG`,
  `Papers.arxiv_2307_01810.prop5_prob_minusCount`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Section 3.1: `binomProb`, `jointN1NProb`,
  `poissonBinomProb`.
- Proposition 4: `prop4_lockMarginal_true`,
  `prop4_lockMarginal_false`, `prop4_signal_inter_minusCount`,
  `prop4_cond_signal_given_minusCount`.
- Proposition 5: `cellG`, `prop5_pairwiseDisjoint_cellG`,
  `prop5_iUnion_cellG`, `prop5_prob_cellG`, `prop5_prob_minusCount`.

## Formalization Notes

None for the results in this module.
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2307_01810

section DistributionsAndSymmetry

/-- Symmetric joint distribution on $\Gamma_{n,k} \times \Sigma_n$ under uniform lock prior
$\pi_*$ and common testing parameters $a, b \in [0, 1]$. -/
noncomputable def symJointPMF {n k : ℕ} (hk : k ≤ n) (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) : PMF (LockConfig n k × Signal n) :=
  jointPMF (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)

lemma symJointPMF_def {n k : ℕ} (hk : k ≤ n) (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) :
    symJointPMF hk a b ha hb =
      jointPMF (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb) := by
  rw [symJointPMF]

/-- Binomial point mass $\binom{r}{j} p^j (1 - p)^{r - j}$. -/
def binomProb (r : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)

lemma binomProb_def (r : ℕ) (p : ℝ) (j : ℕ) :
    binomProb r p j = (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j) := by
  rw [binomProb]

lemma binomProb_nonneg {r : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (j : ℕ) :
    0 ≤ binomProb r p j := by
  rw [binomProb_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 j))
    (pow_nonneg (by linarith [hp.2]) (r - j))

lemma binomProb_pos {r : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {j : ℕ} (hj : j ≤ r) :
    0 < binomProb r p j := by
  rw [binomProb_def]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (pow_pos hp.1 j))
    (pow_pos (by linarith [hp.2]) (r - j))

lemma binomProb_eq_zero_of_lt {r j : ℕ} (p : ℝ) (h : r < j) : binomProb r p j = 0 := by
  rw [binomProb_def, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]

/-- Match between `binomProb` and Mathlib's `ProbabilityTheory.binomial`. -/
theorem binomProb_eq_binomial_real (r j : ℕ) (p : I) :
    (ProbabilityTheory.binomial r p).real {j} = binomProb r (p : ℝ) j := by
  rw [ProbabilityTheory.binomial_real_singleton, binomProb_def]

lemma sum_binomProb_eq_one (r : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (r + 1), binomProb r p j = 1 := by
  have hpow := (add_pow p (1 - p) r).symm
  rw [add_sub_cancel, one_pow] at hpow
  rw [← hpow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [binomProb_def]
  ring

/-- Joint distribution $s(t, x) = p_1(t) p_2(x - t)$ of $(N_1, N)$ (`\ref{stx}`), guarded by
`t ≤ x` so natural-number subtraction matches $N_2 = x - t \ge 0$. -/
def jointN1NProb (n k : ℕ) (a b : ℝ) (t x : ℕ) : ℝ :=
  if t ≤ x then binomProb k (1 - a) t * binomProb (n - k) b (x - t) else 0

lemma jointN1NProb_def (n k : ℕ) (a b : ℝ) (t x : ℕ) :
    jointN1NProb n k a b t x =
      if t ≤ x then binomProb k (1 - a) t * binomProb (n - k) b (x - t) else 0 := by
  rw [jointN1NProb]

lemma jointN1NProb_of_le {n k : ℕ} (a b : ℝ) {t x : ℕ} (h : t ≤ x) :
    jointN1NProb n k a b t x = binomProb k (1 - a) t * binomProb (n - k) b (x - t) := by
  simp [jointN1NProb_def, h]

lemma jointN1NProb_of_lt {n k : ℕ} (a b : ℝ) {t x : ℕ} (h : x < t) :
    jointN1NProb n k a b t x = 0 := by
  simp [jointN1NProb_def, Nat.not_le_of_gt h]

lemma jointN1NProb_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (t x : ℕ) : 0 ≤ jointN1NProb n k a b t x := by
  rw [jointN1NProb_def]
  split_ifs
  · have ha' : 1 - a ∈ Set.Icc 0 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    exact mul_nonneg (binomProb_nonneg ha' t) (binomProb_nonneg hb (x - t))
  · exact le_rfl

/-- Marginal Poisson–binomial distribution $g_{n,k}(x) = P(N = x)$ (`\ref{con}`). -/
def poissonBinomProb (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (x + 1), jointN1NProb n k a b t x

lemma poissonBinomProb_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    poissonBinomProb n k a b x = ∑ t ∈ Finset.range (x + 1), jointN1NProb n k a b t x := by
  rw [poissonBinomProb]

lemma poissonBinomProb_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (x : ℕ) : 0 ≤ poissonBinomProb n k a b x := by
  rw [poissonBinomProb_def]
  exact Finset.sum_nonneg fun t _ ↦ jointN1NProb_nonneg n k ha hb t x

lemma poissonBinomProb_eq_conv_symm (n k : ℕ) (a b : ℝ) (x : ℕ) :
    poissonBinomProb n k a b x =
      ∑ t ∈ Finset.range (x + 1), binomProb k (1 - a) (x - t) * binomProb (n - k) b t := by
  rw [poissonBinomProb_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htx : t ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [show x + 1 - 1 - t = x - t by omega,
    jointN1NProb_of_le a b (Nat.sub_le x t), Nat.sub_sub_self htx]

lemma poissonBinomProb_eq_zero_of_lt {n k x : ℕ} (hk : k ≤ n) (hx : n < x) (a b : ℝ) :
    poissonBinomProb n k a b x = 0 := by
  rw [poissonBinomProb_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [jointN1NProb_def]
  split_ifs with htx
  · by_cases htk : t ≤ k
    · rw [binomProb_eq_zero_of_lt b (by omega), mul_zero]
    · rw [binomProb_eq_zero_of_lt (1 - a) (Nat.lt_of_not_ge htk), zero_mul]
  · rfl

lemma poissonBinomProb_pos {n k x : ℕ} (hk : k ≤ n) (hx : x ≤ n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    0 < poissonBinomProb n k a b x := by
  let t0 := min x k
  have ht0_mem : t0 ∈ Finset.range (x + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left x k))
  have ha' : 1 - a ∈ Set.Ioo 0 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hpos : 0 < jointN1NProb n k a b t0 x := by
    rw [jointN1NProb_of_le a b (min_le_left x k)]
    exact mul_pos (binomProb_pos ha' (min_le_right x k)) (binomProb_pos hb (by omega))
  rw [poissonBinomProb_def]
  exact Finset.sum_pos' (fun t _ ↦ jointN1NProb_nonneg n k
    ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ t x) ⟨t0, ht0_mem, hpos⟩

lemma sum_poissonBinomProb_eq_one {n k : ℕ} (hk : k ≤ n) (a b : ℝ) :
    ∑ x ∈ Finset.range (n + 1), poissonBinomProb n k a b x = 1 := by
  have hterm : ∀ x, poissonBinomProb n k a b x =
      ∑ t ∈ Finset.range (k + 1),
        if t ≤ x ∧ x - t ≤ n - k then
          binomProb k (1 - a) t * binomProb (n - k) b (x - t)
        else 0 := by
    intro x
    rw [poissonBinomProb_def]
    let f : ℕ → ℝ := fun t ↦
      if t ≤ x ∧ x - t ≤ n - k then
        binomProb k (1 - a) t * binomProb (n - k) b (x - t)
      else 0
    have h1 : ∑ t ∈ Finset.range (x + 1), jointN1NProb n k a b t x =
        ∑ t ∈ Finset.range (x + 1), f t := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htx : t ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [jointN1NProb_of_le a b htx]
      dsimp [f]
      by_cases hsub : x - t ≤ n - k
      · simp [htx, hsub]
      · simp [htx, hsub, binomProb_eq_zero_of_lt b (Nat.lt_of_not_ge hsub)]
    have h2 : ∑ t ∈ Finset.range (x + 1), f t = ∑ t ∈ Finset.range (min x k + 1), f t := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left x k)))
        fun t _ hnot ↦ ?_
      simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hnot
      dsimp [f]
      split_ifs with hcond
      · rcases min_lt_iff.mp hnot with hxt | hkt
        · exfalso; omega
        · rw [binomProb_eq_zero_of_lt (1 - a) hkt, zero_mul]
      · rfl
    have h3 : ∑ t ∈ Finset.range (k + 1), f t = ∑ t ∈ Finset.range (min x k + 1), f t := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right x k)))
        fun t ht hnot ↦ ?_
      have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hnot
      dsimp [f]
      split_ifs with hcond
      · rcases min_lt_iff.mp hnot with hxt | hkt
        · exfalso; omega
        · exfalso; omega
      · rfl
    exact h1.trans (h2.trans h3.symm)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc ∑ t ∈ Finset.range (k + 1), ∑ x ∈ Finset.range (n + 1),
        (if t ≤ x ∧ x - t ≤ n - k then
          binomProb k (1 - a) t * binomProb (n - k) b (x - t) else 0)
      = ∑ t ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n - k + 1),
          binomProb k (1 - a) t * binomProb (n - k) b j := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun x _ ↦ x - t) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2.2)
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_filter] at hx₁ hx₂; omega
        · intro j hj
          have hjn : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact ⟨t + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega,
            by omega⟩, by omega⟩
        · intro x _; rfl
    _ = (∑ t ∈ Finset.range (k + 1), binomProb k (1 - a) t) *
          ∑ j ∈ Finset.range (n - k + 1), binomProb (n - k) b j := by
        rw [Finset.sum_mul_sum]
    _ = 1 := by rw [sum_binomProb_eq_one k (1 - a), sum_binomProb_eq_one (n - k) b, one_mul]

/-- Likelihood value $p(t, x) = a^{k - t} (1 - a)^t b^{x - t} (1 - b)^{n - k - (x - t)}$
for any pair $(\gamma, s) \in G(t, x)$ (`\ref{ptx}`). -/
def symSignalWeight (n k : ℕ) (a b : ℝ) (t x : ℕ) : ℝ :=
  a ^ (k - t) * (1 - a) ^ t * b ^ (x - t) * (1 - b) ^ (n - k - (x - t))

lemma symSignalWeight_def (n k : ℕ) (a b : ℝ) (t x : ℕ) :
    symSignalWeight n k a b t x =
      a ^ (k - t) * (1 - a) ^ t * b ^ (x - t) * (1 - b) ^ (n - k - (x - t)) := by
  rw [symSignalWeight]

lemma symSignalWeight_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (t x : ℕ) : 0 ≤ symSignalWeight n k a b t x := by
  rw [symSignalWeight_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ha.1 _)
    (pow_nonneg (by linarith [ha.2]) _)) (pow_nonneg hb.1 _)) (pow_nonneg (by linarith [hb.2]) _)

lemma symSignalWeight_pos (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (t x : ℕ) : 0 < symSignalWeight n k a b t x := by
  rw [symSignalWeight_def]
  exact mul_pos (mul_pos (mul_pos (pow_pos ha.1 _) (pow_pos (by linarith [ha.2]) _))
    (pow_pos hb.1 _)) (pow_pos (by linarith [hb.2]) _)

/-- Partition cell $G(t, x) = \{(\gamma, s) : N_1(\gamma, s) = t, N(s) = x\}$ (`\ref{gtx}`). -/
def cellG (n k t x : ℕ) : Set (LockConfig n k × Signal n) :=
  {ω | falseMinuses ω.1 ω.2 = t ∧ minusCount ω.2 = x}

lemma cellG_def (n k t x : ℕ) :
    cellG n k t x = {ω | falseMinuses ω.1 ω.2 = t ∧ minusCount ω.2 = x} := by
  rw [cellG]

@[simp]
lemma mem_cellG_iff {n k t x : ℕ} {ω : LockConfig n k × Signal n} :
    ω ∈ cellG n k t x ↔ falseMinuses ω.1 ω.2 = t ∧ minusCount ω.2 = x := by
  rw [cellG_def, Set.mem_ofPred_eq]

/-- Coordinate permutation acting on lock configurations $\Gamma_{n,k}$. -/
def permLock {n k : ℕ} (τ : Equiv.Perm (Fin n)) (γ : LockConfig n k) : LockConfig n k :=
  ⟨fun i ↦ γ.1 (τ.symm i), by
    have hbij : (Finset.univ.filter fun i ↦ γ.1 (τ.symm i) = true) =
        (Finset.univ.filter fun j ↦ γ.1 j = true).map τ.toEmbedding := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ ⟨τ.symm i, h, τ.apply_symm_apply i⟩,
        fun ⟨j, hj, hij⟩ ↦ by subst hij; simpa using hj⟩
    rw [hbij, Finset.card_map, γ.2]⟩

@[simp]
lemma permLock_apply {n k : ℕ} (τ : Equiv.Perm (Fin n)) (γ : LockConfig n k) (i : Fin n) :
    (permLock τ γ).1 i = γ.1 (τ.symm i) := by
  rw [permLock]

@[simp]
lemma permLock_one {n k : ℕ} (γ : LockConfig n k) : permLock 1 γ = γ := by
  ext i; simp [Equiv.Perm.one_def]

@[simp]
lemma permLock_mul {n k : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (γ : LockConfig n k) :
    permLock (τ₁ * τ₂) γ = permLock τ₁ (permLock τ₂ γ) := by
  ext i
  change γ.1 ((τ₁ * τ₂)⁻¹ i) = γ.1 (τ₂⁻¹ (τ₁⁻¹ i))
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Equivalence `LockConfig n k ≃ LockConfig n k` induced by `τ : Equiv.Perm (Fin n)`. -/
def permLockEquiv {n k : ℕ} (τ : Equiv.Perm (Fin n)) : LockConfig n k ≃ LockConfig n k where
  toFun := permLock τ
  invFun := permLock τ⁻¹
  left_inv γ := by ext i; simp [Equiv.Perm.inv_def]
  right_inv γ := by ext i; simp [Equiv.Perm.inv_def]

/-- Coordinate permutation acting on signals $\Sigma_n$. -/
def permSignal {n : ℕ} (τ : Equiv.Perm (Fin n)) (s : Signal n) : Signal n :=
  fun i ↦ s (τ.symm i)

@[simp]
lemma permSignal_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (s : Signal n) (i : Fin n) :
    permSignal τ s i = s (τ.symm i) := by
  rw [permSignal]

@[simp]
lemma permSignal_one {n : ℕ} (s : Signal n) : permSignal 1 s = s := by
  ext i; simp [Equiv.Perm.one_def]

@[simp]
lemma permSignal_mul {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (s : Signal n) :
    permSignal (τ₁ * τ₂) s = permSignal τ₁ (permSignal τ₂ s) := by
  ext i
  change s ((τ₁ * τ₂)⁻¹ i) = s (τ₂⁻¹ (τ₁⁻¹ i))
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Equivalence `Signal n ≃ Signal n` induced by `τ : Equiv.Perm (Fin n)`. -/
def permSignalEquiv {n : ℕ} (τ : Equiv.Perm (Fin n)) : Signal n ≃ Signal n where
  toFun := permSignal τ
  invFun := permSignal τ⁻¹
  left_inv s := by ext i; simp [Equiv.Perm.inv_def]
  right_inv s := by ext i; simp [Equiv.Perm.inv_def]

lemma minusCount_permSignal {n : ℕ} (τ : Equiv.Perm (Fin n)) (s : Signal n) :
    minusCount (permSignal τ s) = minusCount s := by
  rw [minusCount_def, minusCount_def]
  have hbij : (Finset.univ.filter fun i ↦ permSignal τ s i = false) =
      (Finset.univ.filter fun j ↦ s j = false).map τ.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, permSignal_apply, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨fun h ↦ ⟨τ.symm i, h, τ.apply_symm_apply i⟩,
      fun ⟨j, hj, hij⟩ ↦ by subst hij; simpa using hj⟩
  rw [hbij, Finset.card_map]

lemma falseMinuses_perm {n k : ℕ} (τ : Equiv.Perm (Fin n)) (γ : LockConfig n k) (s : Signal n) :
    falseMinuses (permLock τ γ) (permSignal τ s) = falseMinuses γ s := by
  rw [falseMinuses_def, falseMinuses_def]
  have hbij : (Finset.univ.filter fun i ↦ (permLock τ γ).1 i = true ∧ permSignal τ s i = false) =
      (Finset.univ.filter fun j ↦ γ.1 j = true ∧ s j = false).map τ.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, permLock_apply, permSignal_apply,
      Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun h ↦ ⟨τ.symm i, h, τ.apply_symm_apply i⟩,
      fun ⟨j, hj, hij⟩ ↦ by subst hij; simpa using hj⟩
  rw [hbij, Finset.card_map]

lemma signalProbReal_perm {n k : ℕ} (a b : ℝ) (τ : Equiv.Perm (Fin n))
    (γ : LockConfig n k) (s : Signal n) :
    signalProbReal (fun _ ↦ a) (fun _ ↦ b) (permLock τ γ) (permSignal τ s) =
      signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s := by
  rw [signalProbReal_def, signalProbReal_def]
  exact Fintype.prod_equiv τ.symm _ _ fun i ↦ by simp

lemma priorSignalProb_uniform_perm {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (τ : Equiv.Perm (Fin n)) (s : Signal n) :
    priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (permSignal τ s) =
      priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s := by
  rw [priorSignalProb_def, priorSignalProb_def]
  refine Fintype.sum_equiv (permLockEquiv τ⁻¹) _ _ fun γ ↦ ?_
  simp only [uniformPrior_toReal, permLockEquiv, Equiv.coe_fn_mk]
  congr 1
  have h := signalProbReal_perm a b τ⁻¹ γ (permSignal τ s)
  have hs : permSignal τ⁻¹ (permSignal τ s) = s := by ext i; simp [Equiv.Perm.inv_def]
  rw [hs] at h
  exact h.symm

lemma priorUnlocked_uniform_perm {n k : ℕ} (hk : k ≤ n) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    priorUnlocked (uniformPrior hk) (τ i) = priorUnlocked (uniformPrior hk) i := by
  rw [priorUnlocked_def, priorUnlocked_def, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (permLockEquiv τ⁻¹) _ _ fun γ ↦ ?_
  simp [permLockEquiv, Equiv.Perm.inv_def]

private lemma exists_perm_subset_eq {n : ℕ} (A B : Finset (Fin n)) (h : A.card = B.card) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, τ.symm i ∈ A ↔ i ∈ B := by
  have hcA : Aᶜ.card = Bᶜ.card := by rw [Finset.card_compl, Finset.card_compl, h]
  rw [Finset.card_compl, Finset.card_compl] at hcA
  have eA : {i : Fin n // i ∈ A} ≃ {i : Fin n // i ∈ B} :=
    Fintype.equivOfCardEq (by simpa using h)
  have eAc : {i : Fin n // i ∉ A} ≃ {i : Fin n // i ∉ B} :=
    Fintype.equivOfCardEq (by simpa using hcA)
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr eA eAc).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨τ, fun i ↦ ?_⟩
  by_cases hiB : i ∈ B
  · have hτ : τ.symm i = (eA.symm ⟨i, hiB⟩).1 := by simp [τ, hiB]
    rw [hτ]
    exact ⟨fun _ ↦ hiB, fun _ ↦ (eA.symm ⟨i, hiB⟩).2⟩
  · have hτ : τ.symm i = (eAc.symm ⟨i, hiB⟩).1 := by simp [τ, hiB]
    rw [hτ]
    exact ⟨fun hmem ↦ False.elim ((eAc.symm ⟨i, hiB⟩).2 hmem), fun hmem ↦ False.elim (hiB hmem)⟩

/-- Any two signals with equal minus counts differ by a coordinate permutation. -/
theorem exists_permSignal_eq {n : ℕ} {s₁ s₂ : Signal n} (h : minusCount s₁ = minusCount s₂) :
    ∃ τ : Equiv.Perm (Fin n), permSignal τ s₁ = s₂ := by
  rw [minusCount_def, minusCount_def] at h
  obtain ⟨τ, hτ⟩ := exists_perm_subset_eq _ _ h
  refine ⟨τ, ?_⟩
  ext i
  have hi := hτ i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, permSignal_apply] at hi ⊢
  cases hs1 : s₁ (τ.symm i) <;> cases hs2 : s₂ i <;> simp_all

/-- Coordinate permutations act transitively on `LockConfig n k`. -/
theorem exists_permLock_eq {n k : ℕ} (γ₁ γ₂ : LockConfig n k) :
    ∃ τ : Equiv.Perm (Fin n), permLock τ γ₁ = γ₂ := by
  have h : (Finset.univ.filter fun i ↦ γ₁.1 i = true).card =
      (Finset.univ.filter fun i ↦ γ₂.1 i = true).card := γ₁.2.trans γ₂.2.symm
  obtain ⟨τ, hτ⟩ := exists_perm_subset_eq _ _ h
  refine ⟨τ, ?_⟩
  ext i
  have hi := hτ i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, permLock_apply] at hi ⊢
  cases hg1 : γ₁.1 (τ.symm i) <;> cases hg2 : γ₂.1 i <;> simp_all

end DistributionsAndSymmetry

section Prop4AndProp5

/-- **Proposition 5(a)**: distinct cells $G(t, x)$ are pairwise disjoint. -/
theorem prop5_pairwiseDisjoint_cellG (n k : ℕ) :
    Pairwise fun p₁ p₂ : ℕ × ℕ ↦ Disjoint (cellG n k p₁.1 p₁.2) (cellG n k p₂.1 p₂.2) := by
  rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ hne
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [mem_cellG_iff] at h₁ h₂
  apply hne
  ext <;> dsimp
  · exact h₁.1.symm.trans h₂.1
  · exact h₁.2.symm.trans h₂.2

/-- **Proposition 5(a)**: cells $G(t, x)$ with $0 \le x \le n$ and
$0 \le t \le \min(x, k)$ cover $\Omega = \Gamma_{n,k} \times \Sigma_n$. -/
theorem prop5_iUnion_cellG (n k : ℕ) :
    (⋃ x ≤ n, ⋃ t ≤ min x k, cellG n k t x) = Set.univ := by
  ext ⟨γ, s⟩
  simp only [Set.mem_iUnion, mem_cellG_iff, Set.mem_univ, iff_true]
  exact ⟨minusCount s, minusCount_le s, falseMinuses γ s, falseMinuses_le_min γ s, rfl, rfl⟩

/-- Cell signal probability formula: on $(\gamma, s) \in G(t, x)$, `signalProbReal` equals
`symSignalWeight n k a b t x`. -/
theorem signalProbReal_mem_cellG {n k : ℕ} (a b : ℝ) {t x : ℕ}
    {γ : LockConfig n k} {s : Signal n} (hω : (γ, s) ∈ cellG n k t x) :
    signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s = symSignalWeight n k a b t x := by
  rw [mem_cellG_iff] at hω
  obtain ⟨ht, hx⟩ := hω
  dsimp only at ht hx
  rw [signalProbReal_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ γ.1 i = true)]
  have hf1 : (∏ i : Fin n with γ.1 i = true, siteSignalWeight a b (γ.1 i) (s i)) =
      (∏ i : Fin n with γ.1 i = true, if s i then a else 1 - a) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [siteSignalWeight_def, hi]
  have hf2 : (∏ i : Fin n with ¬ γ.1 i = true, siteSignalWeight a b (γ.1 i) (s i)) =
      (∏ i : Fin n with γ.1 i = false, if s i then 1 - b else b) :=
    Finset.prod_congr (by ext i; simp [Bool.not_eq_true]) fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [siteSignalWeight_def, hi]
  rw [hf1, hf2]
  have hdisj1 : Disjoint (Finset.univ.filter fun i : Fin n ↦ γ.1 i = true ∧ s i = true)
      (Finset.univ.filter fun i : Fin n ↦ γ.1 i = true ∧ s i = false) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1.2] at h2
  have hdisj2 : Disjoint (Finset.univ.filter fun i : Fin n ↦ γ.1 i = false ∧ s i = false)
      (Finset.univ.filter fun i : Fin n ↦ γ.1 i = false ∧ s i = true) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1.2] at h2
  have hf_u : (Finset.univ.filter fun i : Fin n ↦ γ.1 i = true) =
      (Finset.univ.filter fun i : Fin n ↦ γ.1 i = true ∧ s i = true) ∪
      (Finset.univ.filter fun i : Fin n ↦ γ.1 i = true ∧ s i = false) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases s i <;> simp
  have hu_u : (Finset.univ.filter fun i : Fin n ↦ γ.1 i = false) =
      (Finset.univ.filter fun i : Fin n ↦ γ.1 i = false ∧ s i = false) ∪
      (Finset.univ.filter fun i : Fin n ↦ γ.1 i = false ∧ s i = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases s i <;> simp
  have hp1 : (∏ i : Fin n with γ.1 i = true, if s i then a else 1 - a) =
      a ^ correctPluses γ s * (1 - a) ^ falseMinuses γ s := by
    rw [hf_u, Finset.prod_union hdisj1]
    congr 1
    · rw [correctPluses_def, ← Finset.prod_const a]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi.2]
    · rw [falseMinuses_def, ← Finset.prod_const (1 - a)]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi.2]
  have hp2 : (∏ i : Fin n with γ.1 i = false, if s i then 1 - b else b) =
      b ^ correctMinuses γ s * (1 - b) ^ falsePluses γ s := by
    rw [hu_u, Finset.prod_union hdisj2]
    congr 1
    · rw [correctMinuses_def, ← Finset.prod_const b]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi.2]
    · rw [falsePluses_def, ← Finset.prod_const (1 - b)]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi.2]
  have hcp : correctPluses γ s = k - t := by have := falseMinuses_add_correctPluses γ s; omega
  have hcm : correctMinuses γ s = x - t := by have := falseMinuses_add_correctMinuses γ s; omega
  have hfp : falsePluses γ s = n - k - (x - t) := by
    have := correctMinuses_add_falsePluses γ s; omega
  rw [hp1, hp2, ht, hcp, hcm, hfp, symSignalWeight_def]
  ring

private def cellFiberEquiv {n k t x : ℕ} (htx : t ≤ x) (γ : LockConfig n k) :
    {s : Signal n // falseMinuses γ s = t ∧ minusCount s = x} ≃
      (Finset.univ.filter fun i : Fin n ↦ γ.1 i = true).powersetCard t ×
      (Finset.univ.filter fun i : Fin n ↦ γ.1 i = false).powersetCard (x - t) where
  toFun s :=
    (⟨Finset.univ.filter fun i ↦ γ.1 i = true ∧ s.1 i = false, Finset.mem_powersetCard.mpr
        ⟨fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1,
          by rw [← falseMinuses_def]; exact s.2.1⟩⟩,
      ⟨Finset.univ.filter fun i ↦ γ.1 i = false ∧ s.1 i = false, Finset.mem_powersetCard.mpr
        ⟨fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1,
          by
            rw [← correctMinuses_def]
            have h := falseMinuses_add_correctMinuses γ s.1
            have hm1 : falseMinuses γ s.1 = t := s.2.1
            have hm2 : minusCount s.1 = x := s.2.2
            omega⟩⟩)
  invFun p :=
    ⟨fun i ↦ decide (i ∉ p.1.1 ∪ p.2.1), by
      have hp1 := Finset.mem_powersetCard.mp p.1.2
      have hp2 := Finset.mem_powersetCard.mp p.2.2
      have hdisj : Disjoint p.1.1 p.2.1 := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hg1 := (Finset.mem_filter.mp (hp1.1 hi1)).2
        have hg2 := (Finset.mem_filter.mp (hp2.1 hi2)).2
        simp [hg1] at hg2
      constructor
      · rw [falseMinuses_def]
        have heq : (Finset.univ.filter fun i ↦ γ.1 i = true ∧ decide (i ∉ p.1.1 ∪ p.2.1) = false) =
            p.1.1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_not,
            Finset.mem_union]
          constructor
          · rintro ⟨hg, hi | hi⟩
            · exact hi
            · exact absurd hg (by have h := (Finset.mem_filter.mp (hp2.1 hi)).2; simp [h])
          · intro hi
            exact ⟨(Finset.mem_filter.mp (hp1.1 hi)).2, Or.inl hi⟩
        rw [heq, hp1.2]
      · rw [minusCount_def]
        have heq : (Finset.univ.filter fun i ↦ decide (i ∉ p.1.1 ∪ p.2.1) = false) =
            p.1.1 ∪ p.2.1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_not]
        rw [heq, Finset.card_union_of_disjoint hdisj, hp1.2, hp2.2]
        omega⟩
  left_inv s := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
    cases γ.1 i <;> cases s.1 i <;> simp
  right_inv p := by
    have hp1 := Finset.mem_powersetCard.mp p.1.2
    have hp2 := Finset.mem_powersetCard.mp p.2.2
    ext i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_not,
        Finset.mem_union]
      constructor
      · rintro ⟨hg, hi | hi⟩
        · exact hi
        · exact absurd hg (by have h := (Finset.mem_filter.mp (hp2.1 hi)).2; simp [h])
      · intro hi
        exact ⟨(Finset.mem_filter.mp (hp1.1 hi)).2, Or.inl hi⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_not,
        Finset.mem_union]
      constructor
      · rintro ⟨hg, hi | hi⟩
        · exact absurd hg (by have h := (Finset.mem_filter.mp (hp1.1 hi)).2; simp [h])
        · exact hi
      · intro hi
        exact ⟨(Finset.mem_filter.mp (hp2.1 hi)).2, Or.inr hi⟩

theorem card_fiber_cellG {n k t x : ℕ} (htx : t ≤ x) (γ : LockConfig n k) :
    (Finset.univ.filter fun s : Signal n ↦ falseMinuses γ s = t ∧ minusCount s = x).card =
      k.choose t * (n - k).choose (x - t) := by
  rw [← Fintype.card_coe]
  have hc := Fintype.card_congr (cellFiberEquiv htx γ)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_powersetCard, γ.2, card_unlocked_eq] at hc
  simpa using hc

/-- **Proposition 5(b)** (`\label{Prop5}`, `\ref{gtx}`): for **any** prior distribution $\pi$,
the probability of cell $G(t, x)$ equals $s(t, x) = p_1(t) p_2(x - t)$, independently of $\pi$. -/
theorem prop5_prob_cellG {n k : ℕ} (π : PMF (LockConfig n k)) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (t x : ℕ) :
    (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure.real
        (cellG n k t x) = jointN1NProb n k a b t x := by
  classical
  let F : Finset (LockConfig n k × Signal n) :=
    Finset.univ.filter fun ω ↦ falseMinuses ω.1 ω.2 = t ∧ minusCount ω.2 = x
  have hset : cellG n k t x = (F : Set (LockConfig n k × Signal n)) := by
    ext ω; simp [F, mem_cellG_iff]
  rw [MeasureTheory.Measure.real_def, hset, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun ω _ ↦ (jointPMF _ _ _ _ _).apply_ne_top ω)]
  have hterm : ∀ ω ∈ F,
      (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb) ω).toReal =
        (π ω.1).toReal * symSignalWeight n k a b t x := by
    rintro ⟨γ, s⟩ hω
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [jointPMF_apply, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (signalProbReal_nonneg (fun _ ↦ ha) (fun _ ↦ hb) γ s),
      signalProbReal_mem_cellG a b (mem_cellG_iff.mpr hω)]
  rw [Finset.sum_congr rfl hterm]
  have hsum_pi : ∑ γ : LockConfig n k, (π γ).toReal = 1 := by
    have htsum : ∑' γ : LockConfig n k, π γ = 1 := π.tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun γ _ ↦ π.apply_ne_top γ), htsum, ENNReal.toReal_one]
  by_cases htx : t ≤ x
  · rw [jointN1NProb_of_le a b htx]
    have hF_split : ∑ ω ∈ F, (π ω.1).toReal * symSignalWeight n k a b t x =
        ∑ γ : LockConfig n k,
          ∑ _s ∈ (Finset.univ.filter fun s : Signal n ↦ falseMinuses γ s = t ∧ minusCount s = x),
            (π γ).toReal * symSignalWeight n k a b t x := by
      dsimp only [F]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.sum_filter]
    rw [hF_split]
    simp_rw [Finset.sum_const, nsmul_eq_mul, card_fiber_cellG htx]
    by_cases hcond : t ≤ k ∧ x - t ≤ n - k
    · have hfactor : ∀ γ : LockConfig n k,
          ((k.choose t * (n - k).choose (x - t) : ℕ) : ℝ) *
            ((π γ).toReal * symSignalWeight n k a b t x) =
            (π γ).toReal * (binomProb k (1 - a) t * binomProb (n - k) b (x - t)) := by
        intro γ
        rw [Nat.cast_mul, binomProb_def, binomProb_def, symSignalWeight_def]
        ring
      simp_rw [hfactor, ← Finset.sum_mul, hsum_pi, one_mul]
    · rw [not_and_or] at hcond
      have hch0 : k.choose t * (n - k).choose (x - t) = 0 := by
        rcases hcond with htk | hsub
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge htk), zero_mul]
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsub), mul_zero]
      have hbp0 : binomProb k (1 - a) t * binomProb (n - k) b (x - t) = 0 := by
        rcases hcond with htk | hsub
        · rw [binomProb_eq_zero_of_lt (1 - a) (Nat.lt_of_not_ge htk), zero_mul]
        · rw [binomProb_eq_zero_of_lt b (Nat.lt_of_not_ge hsub), mul_zero]
      simp [hch0, hbp0]
  · have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨γ, s⟩ hω
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hle : falseMinuses γ s ≤ minusCount s :=
        Nat.le.intro (falseMinuses_add_correctMinuses γ s)
      omega
    rw [hF_empty, Finset.sum_empty, jointN1NProb_of_lt a b (Nat.lt_of_not_ge htx)]

/-- **Proposition 5(c)** (`\label{Prop5}`, `\ref{gtx}`): for **any** prior $\pi$,
$P_\pi(N = x) = \sum_{t=0}^x s(t, x) = g_{n,k}(x)$. -/
theorem prop5_prob_minusCount {n k : ℕ} (π : PMF (LockConfig n k)) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (x : ℕ) :
    (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure.real
        {ω | minusCount ω.2 = x} = poissonBinomProb n k a b x := by
  have hunion : ({ω : LockConfig n k × Signal n | minusCount ω.2 = x}) =
      ⋃ t ∈ Finset.range (x + 1), cellG n k t x := by
    ext ⟨γ, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, mem_cellG_iff, exists_prop]
    constructor
    · intro hx
      refine ⟨falseMinuses γ s, ?_, rfl, hx⟩
      have hle := Nat.le.intro (falseMinuses_add_correctMinuses γ s)
      omega
    · rintro ⟨t, _, _, hx⟩; exact hx
  rw [hunion]
  have hmeas : ∀ t ∈ Finset.range (x + 1), MeasurableSet (cellG n k t x) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  have hdisj : (Finset.range (x + 1) : Set ℕ).PairwiseDisjoint (fun t ↦ cellG n k t x) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    exact prop5_pairwiseDisjoint_cellG n k fun heq ↦ hne (Prod.mk.inj heq).1
  rw [MeasureTheory.measureReal_biUnion_finset hdisj hmeas, poissonBinomProb_def]
  refine Finset.sum_congr rfl fun t _ ↦ prop5_prob_cellG π a b ha hb t x

/-- **Proposition 4(a)** (`\label{Prop4}`, `\ref{pti}`): under uniform prior $\pi_*$,
$P(T_i = 0) = (n - k) / n$. -/
theorem prop4_lockMarginal_false {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    (symJointPMF hk a b ha hb).toMeasure.real {ω | lockInd i ω = false} =
      ((n - k : ℕ) : ℝ) / n := by
  have hn : 0 < n := i.pos
  have heq_prior : (symJointPMF hk a b ha hb).toMeasure.real {ω | lockInd i ω = false} =
      priorUnlocked (uniformPrior hk) i := by
    let F : Finset (LockConfig n k × Signal n) :=
      Finset.univ.filter fun ω ↦ lockInd i ω = false
    have hset : ({ω : LockConfig n k × Signal n | lockInd i ω = false}) = (F : Set _) := by
      ext ω; simp [F]
    rw [symJointPMF_def, MeasureTheory.Measure.real_def, hset, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun ω _ ↦ (jointPMF _ _ _ _ _).apply_ne_top ω)]
    have hF_split : ∑ ω ∈ F, (jointPMF (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
          (fun _ ↦ ha) (fun _ ↦ hb) ω).toReal =
        ∑ γ : LockConfig n k with γ.1 i = false,
          ∑ s : Signal n, (uniformPrior hk γ).toReal *
            signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s := by
      dsimp only [F]
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      by_cases hgi : γ.1 i = false
      · simp only [lockInd_apply, hgi, ↓reduceIte]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [jointPMF_apply, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (signalProbReal_nonneg (fun _ ↦ ha) (fun _ ↦ hb) γ s)]
      · simp [lockInd_apply, hgi]
    rw [hF_split, priorUnlocked_def]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Finset.mul_sum, sum_signalProbReal, mul_one]
  rw [heq_prior]
  have hconst : ∀ j : Fin n,
      priorUnlocked (uniformPrior hk) j = priorUnlocked (uniformPrior hk) i := by
    intro j
    simpa [Equiv.swap_apply_left] using priorUnlocked_uniform_perm hk (Equiv.swap i j) i
  have hsum := sum_priorUnlocked (uniformPrior hk) hk
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [eq_div_iff hn_ne, mul_comm, hcast, hsum]

/-- **Proposition 4(a)** (`\label{Prop4}`, `\ref{pti}`): under uniform prior $\pi_*$,
$P(T_i = 1) = k / n$. -/
theorem prop4_lockMarginal_true {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    (symJointPMF hk a b ha hb).toMeasure.real {ω | lockInd i ω = true} = (k : ℝ) / n := by
  let μ := (symJointPMF hk a b ha hb).toMeasure
  have hcompl : ({ω : LockConfig n k × Signal n | lockInd i ω = true}ᶜ) =
      {ω | lockInd i ω = false} := by ext ω; simp [Bool.not_eq_true]
  have hc := MeasureTheory.measureReal_compl (μ := μ)
    (MeasurableSet.of_discrete : MeasurableSet {ω : LockConfig n k × Signal n | lockInd i ω = true})
  rw [hcompl] at hc
  have huniv : μ.real Set.univ = 1 := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
  have hfalse := prop4_lockMarginal_false hk a b ha hb i
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hsub : μ.real {ω | lockInd i ω = true} = 1 - ((n - k : ℕ) : ℝ) / n := by linarith
  rw [hsub, hcast]
  field_simp
  ring

/-- **Proposition 4(b), joint equality** (`\ref{psx}`): under uniform prior $\pi_*$, for any
signal $s$ with $N(s) = x$, $P(S = s, N = x) = g_{n,k}(x) / \binom{n}{x}$. -/
theorem prop4_signal_inter_minusCount {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (s : Signal n) :
    (symJointPMF hk a b ha hb).toMeasure.real {ω | ω.2 = s} =
      poissonBinomProb n k a b (minusCount s) / (n.choose (minusCount s) : ℝ) := by
  let μ := (symJointPMF hk a b ha hb).toMeasure
  let x := minusCount s
  let S_x : Finset (Signal n) := Finset.univ.filter fun s' ↦ minusCount s' = x
  have hcard : S_x.card = n.choose x := by
    let P := (Finset.univ : Finset (Fin n)).powersetCard x
    have heqv : S_x ≃ P :=
      { toFun := fun s' ↦ ⟨Finset.univ.filter fun i ↦ s'.1 i = false,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [← minusCount_def]
            exact (Finset.mem_filter.mp s'.2).2⟩⟩
        invFun := fun A ↦ ⟨fun i ↦ decide (i ∉ A.1), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            rw [minusCount_def]
            have hf : (Finset.univ.filter fun i ↦ decide (i ∉ A.1) = false) = A.1 := by
              ext i; simp
            rw [hf]
            exact (Finset.mem_powersetCard.mp A.2).2⟩⟩
        left_inv := fun s' ↦ by ext i; cases hs : s'.1 i <;> simp [hs]
        right_inv := fun A ↦ by ext i; simp }
    rw [← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hconst : ∀ s' ∈ S_x, μ.real {ω | ω.2 = s'} = μ.real {ω | ω.2 = s} := by
    intro s' hs'
    simp only [S_x, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
    obtain ⟨τ, hτ⟩ := exists_permSignal_eq hs'.symm
    have hs'_eq : μ.real {ω | ω.2 = s'} =
        priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s' := by
      dsimp only [μ]
      rw [symJointPMF_def]
      exact (prop1_priorSignalProb (uniformPrior hk) _ _ _ _ s').trans
        (priorSignalProb_def _ _ _ s').symm
    have hs_eq : μ.real {ω | ω.2 = s} =
        priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s := by
      dsimp only [μ]
      rw [symJointPMF_def]
      exact (prop1_priorSignalProb (uniformPrior hk) _ _ _ _ s).trans
        (priorSignalProb_def _ _ _ s).symm
    rw [hs'_eq, hs_eq, ← hτ, priorSignalProb_uniform_perm]
  have hunion : ({ω : LockConfig n k × Signal n | minusCount ω.2 = x}) =
      ⋃ s' ∈ S_x, {ω : LockConfig n k × Signal n | ω.2 = s'} := by
    ext ⟨γ, s'⟩; simp [S_x]
  have hdisj : (S_x : Set (Signal n)).PairwiseDisjoint
      (fun s' ↦ {ω : LockConfig n k × Signal n | ω.2 = s'}) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ s' ∈ S_x, MeasurableSet {ω : LockConfig n k × Signal n | ω.2 = s'} :=
    fun _ _ ↦ MeasurableSet.of_discrete
  have htot := prop5_prob_minusCount (uniformPrior hk) a b ha hb x
  rw [← symJointPMF_def hk a b ha hb, hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
    at htot
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard] at htot
  have hch_ne : (n.choose x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (minusCount_le s)).ne'
  rw [eq_div_iff hch_ne, mul_comm, htot]

/-- **Proposition 4(b), conditional equality** (`\label{Prop4}`, `\ref{psx}`): under uniform
prior $\pi_*$, conditional on $N = x$ (with $g_{n,k}(x) > 0$), all signals $s$ with $N(s) = x$ are
equally likely with probability $1 / \binom{n}{x}$. -/
theorem prop4_cond_signal_given_minusCount {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (s : Signal n)
    (hg : 0 < poissonBinomProb n k a b (minusCount s)) :
    ((symJointPMF hk a b ha hb).toMeasure)[|{ω | minusCount ω.2 = minusCount s}].real
        {ω | ω.2 = s} = (n.choose (minusCount s) : ℝ)⁻¹ := by
  have hsub : {ω : LockConfig n k × Signal n | ω.2 = s} ⊆
      {ω | minusCount ω.2 = minusCount s} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω]
  rw [ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete hsub,
    prop4_signal_inter_minusCount, symJointPMF_def, prop5_prob_minusCount]
  rw [div_div_cancel_left₀ hg.ne']

end Prop4AndProp5

end Papers.arxiv_2307_01810
