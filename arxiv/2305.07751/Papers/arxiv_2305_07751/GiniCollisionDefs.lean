module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.Renyi.Entropy
public import PaperLib.InformationTheory.DifferentialPrivacy.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Private and Communication-Efficient Gini and Collision Entropy Estimators: Definitions

This module formalizes the discrete Gini entropy ($T_2$) and collision entropy ($R_2$), their
Cauchy–Schwarz lower bound $1 - G(p) \ge 1 / k$, the $2^b$-ary randomized-response channel and its
$\alpha$-local differential privacy guarantee, the joint pair-sampling probability space under
uniform random $b$-bit hashing, the exact expected collision indicator identity, and the
bias-corrected Gini and collision entropy estimators.

## Main declarations

- `Papers.arxiv_2305_07751.finiteGiniEntropy`, `Papers.arxiv_2305_07751.finiteCollisionEntropy`,
  `Papers.arxiv_2305_07751.finiteCollisionEntropy_eq_toReal_pmfRenyiEntropy`,
  `Papers.arxiv_2305_07751.one_sub_finiteGiniEntropy_ge_inv_card_support`: discrete Gini and
  collision entropies, bridge to `InformationTheory.tsallisEntropy` and
  `InformationTheory.pmfRenyiEntropy`, and Cauchy–Schwarz lower bound $1 - G(p) \ge 1 / k$.
- `Papers.arxiv_2305_07751.hashRRParam`, `Papers.arxiv_2305_07751.hashRRKernel`,
  `Papers.arxiv_2305_07751.hashRRKernel_isDiscreteMarkovKernel`,
  `Papers.arxiv_2305_07751.hashRRKernel_isPureDP`: $2^b$-ary randomized-response channel,
  Markov kernel validity, and $\alpha$-local differential privacy.
- `Papers.arxiv_2305_07751.PairSample`, `Papers.arxiv_2305_07751.hashPairPMF`,
  `Papers.arxiv_2305_07751.map_uniformHash_eq_hashPairPMF`,
  `Papers.arxiv_2305_07751.pairPMF`, `Papers.arxiv_2305_07751.pairSampleSpace`,
  `Papers.arxiv_2305_07751.expected_collision_indicator_eq`,
  `Papers.arxiv_2305_07751.giniEst`, `Papers.arxiv_2305_07751.collisionEst`,
  `Papers.arxiv_2305_07751.giniCollisionEstimator`: joint pair-sampling space with uniform
  random $b$-bit hashing, exact expected collision indicator identity, and bias-corrected Gini and
  collision entropy estimators.

## Source correspondence

In `arxiv.tex` (`arXiv:2305.07751v1`):
- Section `\label{sec:entropy}`: `finiteGiniEntropy`, `finiteCollisionEntropy`,
  `finiteCollisionEntropy_eq_toReal_pmfRenyiEntropy`.
- Section `\label{sec:ginicollision}`, Algorithm `\ref{alg:ginicollision}`:
  `hashRRParam`, `hashRRKernel`, `PairSample`, `hashPairPMF`, `map_uniformHash_eq_hashPairPMF`,
  `pairPMF`, `pairSampleSpace`, `giniEstRaw`, `giniEst`, `collisionEst`, `giniCollisionEstimator`.
- Section `\label{sec:ginicollision}`, Theorem `\ref{thm:ginicollision}` and Appendix
  `\label{sec:ginicollisionproof}`: `hashRRKernel_isDiscreteMarkovKernel`,
  `hashRRKernel_isPureDP`, `expected_collision_indicator_eq`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal ProbabilityTheory
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2305_07751

/-! ### 1. Gini and Collision Entropies and Cauchy–Schwarz Lower Bound -/

section EntropyPreliminaries

variable {X : Type*}

/-- Gini entropy $G(p) = T_2(p) = 1 - \sum_{x \in X} p(x)^2$ of $p : X \to \mathbb{R}$. -/
def finiteGiniEntropy [Fintype X] (p : X → ℝ) : ℝ := tsallisEntropy 2 p

/-- Definitional unfolding of `finiteGiniEntropy`. -/
lemma finiteGiniEntropy_def [Fintype X] (p : X → ℝ) :
    finiteGiniEntropy p = tsallisEntropy 2 p := rfl

/-- Explicit sum-of-squares formula $G(p) = 1 - \sum_{x \in X} p(x)^2$ for `finiteGiniEntropy`. -/
@[simp, grind =]
lemma finiteGiniEntropy_eq_one_sub_sum_sq [Fintype X] (p : X → ℝ) :
    finiteGiniEntropy p = 1 - ∑ x : X, p x ^ 2 := by
  rw [finiteGiniEntropy_def, tsallisEntropy_of_ne_one (by norm_num)]; simp_rw [Real.rpow_two]; ring

/-- Second frequency moment identity $1 - G(p) = \sum_{x \in X} p(x)^2$. -/
lemma one_sub_finiteGiniEntropy_eq_sum_sq [Fintype X] (p : X → ℝ) :
    1 - finiteGiniEntropy p = ∑ x : X, p x ^ 2 := by rw [finiteGiniEntropy_eq_one_sub_sum_sq]; ring

/-- Collision entropy $C(p) = -\log(\sum_{x \in X} p(x)^2)$ of $p : X \to \mathbb{R}$. -/
def finiteCollisionEntropy [Fintype X] (p : X → ℝ) : ℝ := -Real.log (∑ x : X, p x ^ 2)

/-- Definitional unfolding of `finiteCollisionEntropy`. -/
lemma finiteCollisionEntropy_def [Fintype X] (p : X → ℝ) :
    finiteCollisionEntropy p = -Real.log (∑ x : X, p x ^ 2) := rfl

/-- Identity $C(p) = -\log(1 - G(p))$ relating collision entropy and Gini entropy. -/
lemma finiteCollisionEntropy_eq_neg_log_one_sub_finiteGiniEntropy [Fintype X] (p : X → ℝ) :
    finiteCollisionEntropy p = -Real.log (1 - finiteGiniEntropy p) := by
  rw [finiteCollisionEntropy_def, one_sub_finiteGiniEntropy_eq_sum_sq]

/-- Bridge between `finiteCollisionEntropy p` and order-$2$ Rényi entropy
`InformationTheory.pmfRenyiEntropy 2 hp.toPMF` for any finite probability distribution. -/
theorem finiteCollisionEntropy_eq_toReal_pmfRenyiEntropy [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) :
    finiteCollisionEntropy p = (pmfRenyiEntropy 2 hp.toPMF).toReal := by
  rw [pmfRenyiEntropy_fintype (by norm_num) (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, IsProbDist.toReal_toPMF_apply, Real.rpow_two,
    show ((1 - (2 : ℝ))⁻¹ * Real.log (∑ x : X, p x ^ 2)) = -Real.log (∑ x : X, p x ^ 2) by ring]
  have hsum_pos : 0 < ∑ x : X, p x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := hp.exists_pos
    exact (sq_pos_of_pos hx₀).trans_le
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (p x)) (Finset.mem_univ x₀))
  have hsum_le : ∑ x : X, p x ^ 2 ≤ 1 := by
    calc ∑ x : X, p x ^ 2
        ≤ ∑ x : X, p x := Finset.sum_le_sum fun x _ ↦ by
            rw [sq]; exact mul_le_of_le_one_left (hp.nonneg x) (hp.le_one x)
      _ = 1 := hp.sum_eq_one
  rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hsum_pos.le hsum_le)),
    finiteCollisionEntropy_def]

/-- For any finite function $p : X \to \mathbb{R}$, $0 \le 1 - G(p)$. -/
lemma one_sub_finiteGiniEntropy_nonneg [Fintype X] (p : X → ℝ) :
    0 ≤ 1 - finiteGiniEntropy p := by
  rw [one_sub_finiteGiniEntropy_eq_sum_sq]; exact Finset.sum_nonneg fun x _ ↦ sq_nonneg (p x)

/-- For any finite probability distribution $p$, $1 - G(p) \le 1$. -/
lemma one_sub_finiteGiniEntropy_le_one [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    1 - finiteGiniEntropy p ≤ 1 := by
  rw [one_sub_finiteGiniEntropy_eq_sum_sq]
  calc ∑ x : X, p x ^ 2
      ≤ ∑ x : X, p x := Finset.sum_le_sum fun x _ ↦ by
          rw [sq]; exact mul_le_of_le_one_left (hp.nonneg x) (hp.le_one x)
    _ = 1 := hp.sum_eq_one

/-- For any finite probability distribution $p$, $G(p) \in [0, 1]$. -/
lemma finiteGiniEntropy_mem_Icc [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    finiteGiniEntropy p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [one_sub_finiteGiniEntropy_le_one hp],
    by linarith [one_sub_finiteGiniEntropy_nonneg p]⟩

/-- **Cauchy–Schwarz lower bound on collision probability**: if $p$ is a finite probability
distribution whose active support $\{x \mid p(x) \ne 0\}$ has cardinality at most $k \ge 1$, then
$1 / k \le 1 - G(p)$. -/
theorem one_sub_finiteGiniEntropy_ge_inv_card_support [Fintype X]
    {p : X → ℝ} (hp : IsProbDist p) {k : ℕ}
    (hsupp : (Finset.univ.filter fun x ↦ p x ≠ 0).card ≤ k) (hk : 1 ≤ k) :
    1 / (k : ℝ) ≤ 1 - finiteGiniEntropy p := by
  let s : Finset X := Finset.univ.filter fun x ↦ p x ≠ 0
  have hsum_s : ∑ x ∈ s, p x = 1 :=
    (Finset.sum_filter_of_ne fun x _ hx ↦ hx).trans hp.sum_eq_one
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) p
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_s] at hcs
  have hsum_sq_eq : ∑ x ∈ s, p x ^ 2 = 1 - finiteGiniEntropy p := by
    rw [one_sub_finiteGiniEntropy_eq_sum_sq]
    exact Finset.sum_filter_of_ne fun x _ hsq hx ↦ hsq (by rw [hx]; norm_num)
  rw [hsum_sq_eq] at hcs
  have hmul : (1 : ℝ) ≤ (k : ℝ) * (1 - finiteGiniEntropy p) := calc
    (1 : ℝ) ≤ (s.card : ℝ) * (1 - finiteGiniEntropy p) := hcs
    _ ≤ (k : ℝ) * (1 - finiteGiniEntropy p) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsupp) (one_sub_finiteGiniEntropy_nonneg p)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]; linarith

/-- **Cauchy–Schwarz lower bound in terms of ambient cardinality**: for any finite probability
distribution $p$ on $X$, $1 / |X| \le 1 - G(p)$. -/
theorem one_sub_finiteGiniEntropy_ge_inv_card [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    1 / (Fintype.card X : ℝ) ≤ 1 - finiteGiniEntropy p :=
  one_sub_finiteGiniEntropy_ge_inv_card_support hp (Finset.card_filter_le Finset.univ _)
    (@Fintype.card_pos X _ hp.nonempty)

end EntropyPreliminaries

/-! ### 2. $2^b$-ary Randomized Response Channel and Local Differential Privacy -/

section RandomizedResponseChannel

/-- Randomized-response retention probability
$\lambda = \frac{e^\alpha - 1}{2^b + e^\alpha - 1}$ for $b$ hash bits and privacy parameter
$\alpha$. -/
def hashRRParam (b : ℕ) (α : ℝ) : ℝ :=
  (Real.exp α - 1) / ((2 : ℝ) ^ b + Real.exp α - 1)

/-- Definitional unfolding of `hashRRParam`. -/
lemma hashRRParam_def (b : ℕ) (α : ℝ) :
    hashRRParam b α = (Real.exp α - 1) / ((2 : ℝ) ^ b + Real.exp α - 1) := rfl

private lemma hashRRParam_denom_pos (b : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    0 < (2 : ℝ) ^ b + Real.exp α - 1 := by
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := b), Real.one_le_exp hα]

/-- For any $b : \mathbb{N}$ and $\alpha \ge 0$, `0 ≤ hashRRParam b α`. -/
lemma hashRRParam_nonneg (b : ℕ) {α : ℝ} (hα : 0 ≤ α) : 0 ≤ hashRRParam b α :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp hα)) (hashRRParam_denom_pos b hα).le

/-- For any $b : \mathbb{N}$ and $\alpha > 0$, `0 < hashRRParam b α`. -/
lemma hashRRParam_pos (b : ℕ) {α : ℝ} (hα : 0 < α) : 0 < hashRRParam b α :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)) (hashRRParam_denom_pos b hα.le)

/-- For any $b : \mathbb{N}$ and $\alpha \ge 0$, `hashRRParam b α < 1`. -/
lemma hashRRParam_lt_one (b : ℕ) {α : ℝ} (hα : 0 ≤ α) : hashRRParam b α < 1 := by
  rw [hashRRParam_def, div_lt_one (hashRRParam_denom_pos b hα)]
  linarith [show (0 : ℝ) < (2 : ℝ) ^ b by positivity]

/-- Closed-form complement $1 - \lambda = \frac{2^b}{2^b + e^\alpha - 1}$ for $\alpha \ge 0$. -/
lemma one_sub_hashRRParam_eq (b : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    1 - hashRRParam b α = (2 : ℝ) ^ b / ((2 : ℝ) ^ b + Real.exp α - 1) := by
  have hden : (2 : ℝ) ^ b + Real.exp α - 1 ≠ 0 := (hashRRParam_denom_pos b hα).ne'
  rw [hashRRParam_def]; field_simp [hden]; ring

/-- The $2^b$-ary randomized-response Markov kernel on `Fin (2 ^ b)`, sending $v$ to $\hat{v}$
with probability $\lambda \cdot \mathbf{1}_{\hat{v} = v} + \frac{1 - \lambda}{2^b}$. -/
def hashRRKernel (b : ℕ) (α : ℝ) (v v' : Fin (2 ^ b)) : ℝ :=
  (if v' = v then hashRRParam b α else 0) + (1 - hashRRParam b α) / (2 : ℝ) ^ b

/-- Definitional unfolding of `hashRRKernel`. -/
lemma hashRRKernel_def (b : ℕ) (α : ℝ) :
    hashRRKernel b α = fun v v' ↦
      (if v' = v then hashRRParam b α else 0) + (1 - hashRRParam b α) / (2 : ℝ) ^ b := rfl

/-- Pointwise evaluation of `hashRRKernel`. -/
@[simp, grind =]
lemma hashRRKernel_apply (b : ℕ) (α : ℝ) (v v' : Fin (2 ^ b)) :
    hashRRKernel b α v v' =
      (if v' = v then hashRRParam b α else 0) + (1 - hashRRParam b α) / (2 : ℝ) ^ b := rfl

/-- Nonnegativity of `hashRRKernel b α v v'` for any $b : \mathbb{N}$ and $\alpha \ge 0$. -/
lemma hashRRKernel_nonneg (b : ℕ) {α : ℝ} (hα : 0 ≤ α) (v v' : Fin (2 ^ b)) :
    0 ≤ hashRRKernel b α v v' := by
  rw [hashRRKernel_apply]
  have h1 : 0 ≤ if v' = v then hashRRParam b α else 0 := by
    split_ifs <;> [exact hashRRParam_nonneg b hα; exact le_rfl]
  exact add_nonneg h1 (div_nonneg (sub_nonneg.mpr (hashRRParam_lt_one b hα).le) (by positivity))

/-- Row sum of `hashRRKernel b α v` equals $1$ for every $v \in \mathrm{Fin}(2^b)$. -/
lemma hashRRKernel_sum_eq_one (b : ℕ) (α : ℝ) (v : Fin (2 ^ b)) :
    ∑ v' : Fin (2 ^ b), hashRRKernel b α v v' = 1 := by
  simp_rw [hashRRKernel_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ b ≠ 0 := by positivity
  simp; field_simp [h2]; ring

/-- For any $b : \mathbb{N}$ and $\alpha \ge 0$, `hashRRKernel b α` is a valid discrete Markov
transition kernel (`InformationTheory.IsDiscreteMarkovKernel`). -/
theorem hashRRKernel_isDiscreteMarkovKernel (b : ℕ) (α : ℝ) (hα : 0 ≤ α) :
    IsDiscreteMarkovKernel (hashRRKernel b α) :=
  isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr
    ⟨hashRRKernel_nonneg b hα, hashRRKernel_sum_eq_one b α⟩

private lemma hashRRKernel_diag_eq_exp_mul_offDiag (b : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    hashRRParam b α + (1 - hashRRParam b α) / (2 : ℝ) ^ b =
      Real.exp α * ((1 - hashRRParam b α) / (2 : ℝ) ^ b) := by
  rw [one_sub_hashRRParam_eq b hα, hashRRParam_def]
  have hden : (2 : ℝ) ^ b + Real.exp α - 1 ≠ 0 := (hashRRParam_denom_pos b hα).ne'
  have h2 : (2 : ℝ) ^ b ≠ 0 := by positivity
  field_simp [hden, h2]; ring

/-- For any $b : \mathbb{N}$ and $\alpha > 0$, `hashRRKernel b α` satisfies $\alpha$-pure local
differential privacy (`InformationTheory.IsPureDP`) across all pairs of hash values
$v, v' \in \mathrm{Fin}(2^b)$, while transmitting $b$ bits
(`Fintype.card (Fin (2 ^ b)) = 2 ^ b`). -/
theorem hashRRKernel_isPureDP (b : ℕ) {α : ℝ} (hα : 0 < α) :
    IsPureDP (fun _ _ : Fin (2 ^ b) ↦ True) (hashRRKernel b α) α := by
  rw [isPureDP_iff_pointwise]; intro v v' _ vhat
  have hnonneg : 0 ≤ hashRRParam b α := hashRRParam_nonneg b hα.le
  calc hashRRKernel b α v vhat
      ≤ hashRRParam b α + (1 - hashRRParam b α) / (2 : ℝ) ^ b := by
        rw [hashRRKernel_apply]; split_ifs <;> linarith
    _ = Real.exp α * ((1 - hashRRParam b α) / (2 : ℝ) ^ b) :=
        hashRRKernel_diag_eq_exp_mul_offDiag b hα.le
    _ ≤ Real.exp α * hashRRKernel b α v' vhat :=
        mul_le_mul_of_nonneg_left (by rw [hashRRKernel_apply]; split_ifs <;> linarith)
          (Real.exp_nonneg α)

/-- Precomposing `hashRRKernel b α` with any deterministic hash map $h : X \to \mathrm{Fin}(2^b)$
yields an $\alpha$-pure locally differentially private mechanism on user samples $x \in X$. -/
theorem hashRRKernel_comp_isPureDP {X : Type*} (b : ℕ) {α : ℝ} (hα : 0 < α)
    (h : X → Fin (2 ^ b)) :
    IsPureDP (fun _ _ : X ↦ True) (fun x ↦ hashRRKernel b α (h x)) α := by
  rw [isPureDP_iff_pointwise]; intro x _ _ vhat
  exact (hashRRKernel_isPureDP b hα).pointwise trivial vhat

end RandomizedResponseChannel

/-! ### 3. Joint Probability Space and Expected Collision Frequency -/

section PairProbabilitySpace

variable {X : Type*}

/-- Outcome of a single user pair $q$ in the hash-collision protocol: true samples
$(x_1, x_2) \in X^2$, ideal $b$-bit hash values $(v_1, v_2) \in \mathrm{Fin}(2^b)^2$, and
randomized-response outputs $(\hat{v}_1, \hat{v}_2) \in \mathrm{Fin}(2^b)^2$. -/
@[ext]
structure PairSample (X : Type*) (b : ℕ) where
  /-- First user's sample in the pair. -/
  x₁ : X
  /-- Second user's sample in the pair. -/
  x₂ : X
  /-- First user's $b$-bit hash value. -/
  v₁ : Fin (2 ^ b)
  /-- Second user's $b$-bit hash value. -/
  v₂ : Fin (2 ^ b)
  /-- First user's randomized-response output. -/
  vhat₁ : Fin (2 ^ b)
  /-- Second user's randomized-response output. -/
  vhat₂ : Fin (2 ^ b)
  deriving DecidableEq

/-- Canonical equivalence between `PairSample X b` and nested binary products. -/
def pairSampleEquiv (X : Type*) (b : ℕ) :
    PairSample X b ≃ (X × X) × (Fin (2 ^ b) × Fin (2 ^ b)) × (Fin (2 ^ b) × Fin (2 ^ b)) where
  toFun s := ((s.x₁, s.x₂), (s.v₁, s.v₂), (s.vhat₁, s.vhat₂))
  invFun t := ⟨t.1.1, t.1.2, t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl

instance [Fintype X] (b : ℕ) : Fintype (PairSample X b) :=
  Fintype.ofEquiv ((X × X) × (Fin (2 ^ b) × Fin (2 ^ b)) × (Fin (2 ^ b) × Fin (2 ^ b)))
    (pairSampleEquiv X b).symm

instance (b : ℕ) : MeasurableSpace (PairSample X b) := ⊤

instance (b : ℕ) : MeasurableSingletonClass (PairSample X b) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability mass function on a nonempty finite type $\alpha$. -/
def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

/-- Conditional distribution of the pair $(v_1, v_2) = (h_q(x_1), h_q(x_2))$ under an ideal
uniform random hash $h_q : X \to \mathrm{Fin}(2^b)$: when $x_1 = x_2$, $v_1 = v_2$ is uniform on
$\mathrm{Fin}(2^b)$; when $x_1 \ne x_2$, $(v_1, v_2)$ is uniform on
$\mathrm{Fin}(2^b) \times \mathrm{Fin}(2^b)$. -/
def hashPairPMF (b : ℕ) [DecidableEq X] (x₁ x₂ : X) :
    PMF (Fin (2 ^ b) × Fin (2 ^ b)) :=
  if x₁ = x₂ then (uniformFintypePMF (Fin (2 ^ b))).map (fun v ↦ (v, v))
  else (uniformFintypePMF (Fin (2 ^ b))).prod (uniformFintypePMF (Fin (2 ^ b)))

/-- Definitional unfolding of `hashPairPMF`. -/
lemma hashPairPMF_def (b : ℕ) [DecidableEq X] (x₁ x₂ : X) :
    hashPairPMF b x₁ x₂ =
      if x₁ = x₂ then (uniformFintypePMF (Fin (2 ^ b))).map (fun v ↦ (v, v))
      else (uniformFintypePMF (Fin (2 ^ b))).prod (uniformFintypePMF (Fin (2 ^ b))) := rfl

/-- Evaluation of `hashPairPMF b x₁ x₂` when `x₁ = x₂`. -/
lemma hashPairPMF_apply_of_eq (b : ℕ) [DecidableEq X] {x₁ x₂ : X} (hx : x₁ = x₂)
    (v₁ v₂ : Fin (2 ^ b)) :
    hashPairPMF b x₁ x₂ (v₁, v₂) = if v₁ = v₂ then ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  simp only [hashPairPMF_def, hx, ↓reduceIte, uniformFintypePMF, PMF.map_ofFintype,
    PMF.ofFintype_apply]
  by_cases hv : v₁ = v₂
  · subst hv; simp only [↓reduceIte]; rw [Finset.sum_eq_single v₁] <;> simp +contextual [eq_comm]
  · simp only [hv, ↓reduceIte]
    exact Finset.sum_eq_zero fun v hvmem ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hvmem
      exact False.elim (hv (hvmem.1.symm.trans hvmem.2))

/-- Evaluation of `hashPairPMF b x₁ x₂` when `x₁ ≠ x₂`. -/
lemma hashPairPMF_apply_of_ne (b : ℕ) [DecidableEq X] {x₁ x₂ : X} (hx : x₁ ≠ x₂)
    (v₁ v₂ : Fin (2 ^ b)) :
    hashPairPMF b x₁ x₂ (v₁, v₂) = ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [hashPairPMF_def, hx, ↓reduceIte, PMF.prod_apply, uniformFintypePMF]
  simp

private def funAtEquiv {Y : Type*} [DecidableEq X] (x₁ : X) (u₁ : Y) :
    {h : X → Y // h x₁ = u₁} ≃ ({x : X // x ≠ x₁} → Y) where
  toFun h x := h.1 x.1
  invFun g := ⟨fun x ↦ if hx : x = x₁ then u₁ else g ⟨x, hx⟩, by simp⟩
  left_inv h := by ext x; dsimp; split_ifs with hx <;> simp [hx, h.2]
  right_inv g := by ext ⟨x, hx⟩; simp [hx]

private def funAtTwoEquiv {Y : Type*} [DecidableEq X] {x₁ x₂ : X} (hne : x₁ ≠ x₂) (u₁ u₂ : Y) :
    {h : X → Y // h x₁ = u₁ ∧ h x₂ = u₂} ≃ ({x : X // x ≠ x₁ ∧ x ≠ x₂} → Y) where
  toFun h x := h.1 x.1
  invFun g :=
    ⟨fun x ↦ if hx₁ : x = x₁ then u₁ else if hx₂ : x = x₂ then u₂ else g ⟨x, hx₁, hx₂⟩,
      by simp [hne.symm]⟩
  left_inv h := by
    ext x; dsimp
    split_ifs with hx₁ hx₂
    · simp [hx₁, h.2.1]
    · simp [hx₂, h.2.2]
    · rfl
  right_inv g := by ext ⟨x, hx₁, hx₂⟩; simp [hx₁, hx₂]

/-- **Ideal random hash equivalence**: pushing forward the uniform distribution on all hash
functions $h : X \to \mathrm{Fin}(2^b)$ along $h \mapsto (h(x_1), h(x_2))$ yields
`hashPairPMF b x₁ x₂`. -/
theorem map_uniformHash_eq_hashPairPMF [Fintype X] [DecidableEq X]
    (b : ℕ) (x₁ x₂ : X) :
    let _ : Nonempty (X → Fin (2 ^ b)) := ⟨fun _ ↦ 0⟩
    (uniformFintypePMF (X → Fin (2 ^ b))).map (fun h ↦ (h x₁, h x₂)) =
      hashPairPMF b x₁ x₂ := by
  let _ : Nonempty (X → Fin (2 ^ b)) := ⟨fun _ ↦ 0⟩
  ext ⟨u₁, u₂⟩
  rw [uniformFintypePMF, PMF.map_ofFintype, PMF.ofFintype_apply, Finset.sum_const, nsmul_eq_mul]
  simp only [Prod.ext_iff, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have h2b_ne0 : (2 ^ b : ℝ≥0∞) ≠ 0 := by positivity
  have h2b_neTop : (2 ^ b : ℝ≥0∞) ≠ ∞ := by finiteness
  by_cases hx : x₁ = x₂
  · subst hx; rw [hashPairPMF_apply_of_eq b rfl]
    by_cases hu : u₁ = u₂
    · subst hu; simp only [↓reduceIte]
      have hcard_eq : (Finset.univ.filter fun h : X → Fin (2 ^ b) ↦ h x₁ = u₁ ∧ h x₁ = u₁).card =
          (2 ^ b) ^ (Fintype.card X - 1) := by
        rw [show (Finset.univ.filter fun h : X → Fin (2 ^ b) ↦ h x₁ = u₁ ∧ h x₁ = u₁).card =
          Fintype.card {h : X → Fin (2 ^ b) // h x₁ = u₁} by rw [Fintype.card_subtype]; simp]
        rw [Fintype.card_congr (funAtEquiv x₁ u₁), Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl]; simp
      rw [hcard_eq]
      push_cast
      rw [show (2 ^ b : ℝ≥0∞) ^ Fintype.card X =
          (2 ^ b : ℝ≥0∞) ^ (Fintype.card X - 1) * (2 ^ b : ℝ≥0∞) by
          conv_lhs =>
            rw [← Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨x₁⟩), pow_add, pow_one],
        ENNReal.mul_inv (Or.inl (pow_ne_zero _ h2b_ne0)) (Or.inl (ENNReal.pow_ne_top h2b_neTop)),
        ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ h2b_ne0) (ENNReal.pow_ne_top h2b_neTop),
        one_mul]
    · simp only [hu, ↓reduceIte]
      rw [show (Finset.univ.filter fun h : X → Fin (2 ^ b) ↦ h x₁ = u₁ ∧ h x₁ = u₂) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun h _ ⟨h1, h2⟩ ↦ hu (h1.symm.trans h2)]
      simp
  · rw [hashPairPMF_apply_of_ne b hx]
    have hcard_eq : (Finset.univ.filter fun h : X → Fin (2 ^ b) ↦ h x₁ = u₁ ∧ h x₂ = u₂).card =
        (2 ^ b) ^ (Fintype.card X - 2) := by
      rw [show (Finset.univ.filter fun h : X → Fin (2 ^ b) ↦ h x₁ = u₁ ∧ h x₂ = u₂).card =
        Fintype.card {h : X → Fin (2 ^ b) // h x₁ = u₁ ∧ h x₂ = u₂} from
        (Fintype.card_subtype _).symm]
      rw [Fintype.card_congr (funAtTwoEquiv hx u₁ u₂), Fintype.card_fun, Fintype.card_fin]
      have heq_sub :
          {x : X // x ≠ x₁ ∧ x ≠ x₂} ≃ {y : {x : X // x ≠ x₁} // y ≠ ⟨x₂, Ne.symm hx⟩} :=
        { toFun := fun ⟨x, h1, h2⟩ ↦ ⟨⟨x, h1⟩, fun heq ↦ h2 (congrArg Subtype.val heq)⟩
          invFun := fun ⟨⟨x, h1⟩, h2⟩ ↦ ⟨x, h1, fun heq ↦ h2 (Subtype.ext heq)⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [Fintype.card_congr heq_sub, Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      simp [Nat.sub_sub]
    rw [hcard_eq]
    push_cast
    rw [show (2 ^ b : ℝ≥0∞) ^ Fintype.card X =
        (2 ^ b : ℝ≥0∞) ^ (Fintype.card X - 2) * ((2 ^ b : ℝ≥0∞) * (2 ^ b : ℝ≥0∞)) by
        conv_lhs =>
          rw [← Nat.sub_add_cancel (Fintype.one_lt_card_iff.mpr ⟨x₁, x₂, hx⟩), pow_add, pow_two],
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ h2b_ne0)) (Or.inl (ENNReal.pow_ne_top h2b_neTop)),
      ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ h2b_ne0) (ENNReal.pow_ne_top h2b_neTop),
      one_mul, ENNReal.mul_inv (Or.inl h2b_ne0) (Or.inl h2b_neTop)]

/-- Single-pair probability mass function on `PairSample X b`: draws $(x_1, x_2) \sim p \times p$,
draws $(v_1, v_2)$ from `hashPairPMF b x₁ x₂`, and applies `hashRRKernel b α` independently to
$v_1$ and $v_2$. -/
def pairPMF [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) (b : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    PMF (PairSample X b) :=
  (hp.toPMF.prod hp.toPMF).bind fun x ↦
    (hashPairPMF b x.1 x.2).bind fun v ↦
      ((hashRRKernel_isDiscreteMarkovKernel b α hα v.1).toPMF.prod
        (hashRRKernel_isDiscreteMarkovKernel b α hα v.2).toPMF).map fun vh ↦
          ⟨x.1, x.2, v.1, v.2, vh.1, vh.2⟩

/-- Pointwise real mass formula for `pairPMF`. -/
lemma pairPMF_toReal_apply [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) (b : ℕ) {α : ℝ} (hα : 0 ≤ α) (s : PairSample X b) :
    (pairPMF hp b hα s).toReal =
      p s.x₁ * p s.x₂ * (hashPairPMF b s.x₁ s.x₂ (s.v₁, s.v₂)).toReal *
        hashRRKernel b α s.v₁ s.vhat₁ * hashRRKernel b α s.v₂ s.vhat₂ := by
  have hpmf : pairPMF hp b hα s =
      hp.toPMF s.x₁ * hp.toPMF s.x₂ * hashPairPMF b s.x₁ s.x₂ (s.v₁, s.v₂) *
        (hashRRKernel_isDiscreteMarkovKernel b α hα s.v₁).toPMF s.vhat₁ *
        (hashRRKernel_isDiscreteMarkovKernel b α hα s.v₂).toPMF s.vhat₂ := by
    rw [pairPMF, PMF.bind_apply, tsum_eq_single (s.x₁, s.x₂)]
    · rw [PMF.bind_apply, tsum_eq_single (s.v₁, s.v₂)]
      · rw [PMF.map_apply, tsum_eq_single (s.vhat₁, s.vhat₂)]
        · simp [PMF.prod_apply, mul_assoc]
        · intro vh hne
          simp [show s ≠ ⟨s.x₁, s.x₂, s.v₁, s.v₂, vh.1, vh.2⟩ from
            fun h ↦ hne (by rcases s with ⟨_, _, _, _, _, _⟩; cases h; rfl)]
      · intro v hne; rw [PMF.map_apply]
        exact mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun vh ↦ by
          simp [show s ≠ ⟨s.x₁, s.x₂, v.1, v.2, vh.1, vh.2⟩ from
            fun h ↦ hne (by rcases s with ⟨_, _, _, _, _, _⟩; cases h; rfl)])
    · intro x hne; rw [PMF.bind_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun v ↦ ?_)
      rw [PMF.map_apply]
      exact mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun vh ↦ by
        simp [show s ≠ ⟨x.1, x.2, v.1, v.2, vh.1, vh.2⟩ from
          fun h ↦ hne (by rcases s with ⟨_, _, _, _, _, _⟩; cases h; rfl)])
  rw [hpmf]; simp only [ENNReal.toReal_mul, IsProbDist.toReal_toPMF_apply]

/-- Joint product probability measure across $m$ independent user pairs on
`Fin m → PairSample X b`. -/
def pairSampleSpace [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) (b : ℕ) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    Measure (Fin m → PairSample X b) :=
  Measure.pi fun _ : Fin m ↦ (pairPMF hp b hα).toMeasure

/-- Definitional unfolding of `pairSampleSpace`. -/
lemma pairSampleSpace_def [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) (b : ℕ) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    pairSampleSpace hp b hα m = Measure.pi fun _ : Fin m ↦ (pairPMF hp b hα).toMeasure := rfl

instance [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) (b : ℕ) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    IsProbabilityMeasure (pairSampleSpace hp b hα m) := by rw [pairSampleSpace_def]; infer_instance

/-- Hash-collision indicator $c(s) = \mathbf{1}_{\hat{v}_1 = \hat{v}_2} \in \{0, 1\}$ for a single
pair outcome $s$. -/
def pairCollisionInd (b : ℕ) (s : PairSample X b) : ℝ :=
  if s.vhat₁ = s.vhat₂ then 1 else 0

/-- Definitional unfolding of `pairCollisionInd`. -/
lemma pairCollisionInd_def (b : ℕ) (s : PairSample X b) :
    pairCollisionInd b s = if s.vhat₁ = s.vhat₂ then 1 else 0 := rfl

/-- Hash-collision indicator $c_q(\omega) = \mathbf{1}_{\hat{v}_{q,1} = \hat{v}_{q,2}}$ for pair
$q \in \mathrm{Fin}\,m$. -/
def collisionInd (b m : ℕ) (q : Fin m) (ω : Fin m → PairSample X b) : ℝ :=
  pairCollisionInd b (ω q)

/-- Definitional unfolding of `collisionInd`. -/
lemma collisionInd_def (b m : ℕ) (q : Fin m) (ω : Fin m → PairSample X b) :
    collisionInd b m q ω = if (ω q).vhat₁ = (ω q).vhat₂ then 1 else 0 := rfl

/-- Each pair collision indicator takes values in $[0, 1]$. -/
lemma collisionInd_mem_Icc (b m : ℕ) (q : Fin m) (ω : Fin m → PairSample X b) :
    collisionInd b m q ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [collisionInd_def]; split_ifs <;> norm_num

/-- Empirical collision frequency
$\bar{c} = \frac{1}{m} \sum_{q \in \mathrm{Fin}\,m} c_q$ across $m$ pairs. -/
def collisionFreq {b m : ℕ} (ω : Fin m → PairSample X b) : ℝ :=
  (∑ q : Fin m, collisionInd b m q ω) / (m : ℝ)

/-- Definitional unfolding of `collisionFreq`. -/
lemma collisionFreq_def {b m : ℕ} (ω : Fin m → PairSample X b) :
    collisionFreq ω = (∑ q : Fin m, collisionInd b m q ω) / (m : ℝ) := rfl

/-- Un-subtracted collision-moment formula
$\hat{G}_{\mathrm{raw}}(\bar{c}) = \frac{2^b \bar{c} - 1}{\lambda^2 (2^b - 1)}$, which estimates
$\bar{G}(p) = 1 - G(p)$. -/
def giniEstRaw (b : ℕ) (α cbar : ℝ) : ℝ :=
  ((2 : ℝ) ^ b * cbar - 1) / (hashRRParam b α ^ 2 * ((2 : ℝ) ^ b - 1))

/-- Definitional unfolding of `giniEstRaw`. -/
lemma giniEstRaw_def (b : ℕ) (α cbar : ℝ) :
    giniEstRaw b α cbar =
      ((2 : ℝ) ^ b * cbar - 1) / (hashRRParam b α ^ 2 * ((2 : ℝ) ^ b - 1)) := rfl

/-- Repaired bias-corrected Gini entropy estimator
$\hat{G} = 1 - \frac{2^b \bar{c} - 1}{\lambda^2 (2^b - 1)}$. -/
def giniEst (b : ℕ) (α cbar : ℝ) : ℝ := 1 - giniEstRaw b α cbar

/-- Definitional unfolding of `giniEst`. -/
lemma giniEst_def (b : ℕ) (α cbar : ℝ) :
    giniEst b α cbar =
      1 - ((2 : ℝ) ^ b * cbar - 1) / (hashRRParam b α ^ 2 * ((2 : ℝ) ^ b - 1)) := rfl

/-- Complement identity $1 - \hat{G} = \hat{G}_{\mathrm{raw}}$. -/
@[simp, grind =]
lemma one_sub_giniEst (b : ℕ) (α cbar : ℝ) : 1 - giniEst b α cbar = giniEstRaw b α cbar := by
  simp [giniEst, giniEstRaw]

/-- Repaired collision entropy estimator $\hat{C} = -\log(\max(1 - \hat{G}, \eta_0))$ with positive
floor $\eta_0 > 0$ (agreeing with $-\log(1 - \hat{G})$ on the concentration event). -/
def collisionEst (b : ℕ) (α η₀ cbar : ℝ) : ℝ := -Real.log (max (1 - giniEst b α cbar) η₀)

/-- Definitional unfolding of `collisionEst`. -/
lemma collisionEst_def (b : ℕ) (α η₀ cbar : ℝ) :
    collisionEst b α η₀ cbar = -Real.log (max (1 - giniEst b α cbar) η₀) := rfl

/-- Joint Gini and collision entropy estimator returning $(\hat{G}, \hat{C})$. -/
def giniCollisionEstimator {b m : ℕ} (α η₀ : ℝ)
    (ω : Fin m → PairSample X b) : ℝ × ℝ :=
  (giniEst b α (collisionFreq ω), collisionEst b α η₀ (collisionFreq ω))

/-- Definitional unfolding of `giniCollisionEstimator`. -/
lemma giniCollisionEstimator_def {b m : ℕ} (α η₀ : ℝ)
    (ω : Fin m → PairSample X b) :
    giniCollisionEstimator α η₀ ω =
      (giniEst b α (collisionFreq ω), collisionEst b α η₀ (collisionFreq ω)) := rfl

private lemma sum_hashRRKernel_mul_eq (b : ℕ) (α : ℝ) (v₁ v₂ : Fin (2 ^ b)) :
    ∑ vh : Fin (2 ^ b), hashRRKernel b α v₁ vh * hashRRKernel b α v₂ vh =
      (if v₁ = v₂ then hashRRParam b α ^ 2 else 0) +
        (1 - hashRRParam b α ^ 2) / (2 : ℝ) ^ b := by
  have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
  have hexpand : ∀ vh : Fin (2 ^ b),
      hashRRKernel b α v₁ vh * hashRRKernel b α v₂ vh =
        (if vh = v₁ ∧ vh = v₂ then hashRRParam b α ^ 2 else 0) +
        (if vh = v₁ then hashRRParam b α * (1 - hashRRParam b α) / (2 : ℝ) ^ b else 0) +
        (if vh = v₂ then hashRRParam b α * (1 - hashRRParam b α) / (2 : ℝ) ^ b else 0) +
        (1 - hashRRParam b α) ^ 2 / ((2 : ℝ) ^ b) ^ 2 := by
    intro vh; simp only [hashRRKernel_apply]
    rcases eq_or_ne vh v₁ with rfl | h1 <;> rcases eq_or_ne vh v₂ with rfl | h2
    · simp; ring
    · simp [h2]; ring
    · simp [h1]; ring
    · simp [h1, h2]; ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hs1 : ∑ vh : Fin (2 ^ b), (if vh = v₁ ∧ vh = v₂ then hashRRParam b α ^ 2 else 0) =
      if v₁ = v₂ then hashRRParam b α ^ 2 else 0 := by
    by_cases h12 : v₁ = v₂
    · subst h12; simp
    · simp only [h12, ↓reduceIte]
      exact Finset.sum_eq_zero fun vh _ ↦ by
        simp [show ¬ (vh = v₁ ∧ vh = v₂) from fun ⟨a, c⟩ ↦ h12 (a.symm.trans c)]
  have hs4 : ∑ _ : Fin (2 ^ b), (1 - hashRRParam b α) ^ 2 / ((2 : ℝ) ^ b) ^ 2 =
      (1 - hashRRParam b α) ^ 2 / (2 : ℝ) ^ b := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]; field_simp [h2b]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hs1, hs4]
  field_simp [h2b]; ring

private lemma sum_hashPairPMF_collision_eq (b : ℕ) [DecidableEq X] (α : ℝ)
    (x₁ x₂ : X) :
    ∑ v₁ : Fin (2 ^ b), ∑ v₂ : Fin (2 ^ b),
        (hashPairPMF b x₁ x₂ (v₁, v₂)).toReal *
          ((if v₁ = v₂ then hashRRParam b α ^ 2 else 0) +
            (1 - hashRRParam b α ^ 2) / (2 : ℝ) ^ b) =
      if x₁ = x₂ then hashRRParam b α ^ 2 + (1 - hashRRParam b α ^ 2) / (2 : ℝ) ^ b
      else 1 / (2 : ℝ) ^ b := by
  have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
  by_cases hx : x₁ = x₂
  · subst hx; simp only [↓reduceIte]; simp_rw [hashPairPMF_apply_of_eq b rfl]
    have hinner : ∀ v₁ : Fin (2 ^ b),
        ∑ v₂ : Fin (2 ^ b),
          (if v₁ = v₂ then ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ else (0 : ℝ≥0∞)).toReal *
            ((if v₁ = v₂ then hashRRParam b α ^ 2 else 0) +
              (1 - hashRRParam b α ^ 2) / (2 : ℝ) ^ b) =
        ((2 : ℝ) ^ b)⁻¹ * (hashRRParam b α ^ 2 + (1 - hashRRParam b α ^ 2) / (2 : ℝ) ^ b) :=
      fun v₁ ↦ by rw [Finset.sum_eq_single v₁] <;> simp +contextual [eq_comm]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]; field_simp [h2b]
  · split_ifs
    simp_rw [hashPairPMF_apply_of_ne b hx]
    have hprob : (((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹).toReal =
        ((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ b)⁻¹ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv]; simp
    simp_rw [hprob, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hdiag : ∀ v₁ : Fin (2 ^ b),
        (∑ v₂ : Fin (2 ^ b), if v₁ = v₂ then hashRRParam b α ^ 2 else 0) =
          hashRRParam b α ^ 2 := fun v₁ ↦ by
      rw [Finset.sum_eq_single v₁]
      · simp
      · intro v₂ _ hv2; simp [hv2.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ v₁))
    have hconst : ∀ _ : Fin (2 ^ b),
        (∑ _ : Fin (2 ^ b), (1 - hashRRParam b α ^ 2) / (2 : ℝ) ^ b) =
          1 - hashRRParam b α ^ 2 := fun _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]; field_simp [h2b]
    rw [Finset.sum_congr rfl fun v₁ _ ↦ hdiag v₁, Finset.sum_congr rfl fun v₁ _ ↦ hconst v₁,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [h2b]; ring

private lemma integral_pairPMF_pairCollisionInd [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) (b : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (∫ s : PairSample X b, pairCollisionInd b s ∂(pairPMF hp b hα).toMeasure) =
      hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b) * (1 - finiteGiniEntropy p) +
        1 / (2 : ℝ) ^ b := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    pairPMF_toReal_apply hp b hα, pairCollisionInd_def]
  rw [Fintype.sum_equiv (pairSampleEquiv X b)
    (fun s : PairSample X b ↦
      (p s.x₁ * p s.x₂ * (hashPairPMF b s.x₁ s.x₂ (s.v₁, s.v₂)).toReal *
        hashRRKernel b α s.v₁ s.vhat₁ * hashRRKernel b α s.v₂ s.vhat₂) *
        (if s.vhat₁ = s.vhat₂ then 1 else 0))
    (fun t ↦
      (p t.1.1 * p t.1.2 * (hashPairPMF b t.1.1 t.1.2 (t.2.1.1, t.2.1.2)).toReal *
        hashRRKernel b α t.2.1.1 t.2.2.1 * hashRRKernel b α t.2.1.2 t.2.2.2) *
        (if t.2.2.1 = t.2.2.2 then 1 else 0))
    (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type]
  have hvh_sum : ∀ (x₁ x₂ : X) (v₁ v₂ : Fin (2 ^ b)),
      (∑ vh₁ : Fin (2 ^ b), ∑ vh₂ : Fin (2 ^ b),
        (p x₁ * p x₂ * (hashPairPMF b x₁ x₂ (v₁, v₂)).toReal *
          hashRRKernel b α v₁ vh₁ * hashRRKernel b α v₂ vh₂) *
          (if vh₁ = vh₂ then (1 : ℝ) else 0)) =
      (p x₁ * p x₂) * ((hashPairPMF b x₁ x₂ (v₁, v₂)).toReal *
        ((if v₁ = v₂ then hashRRParam b α ^ 2 else 0) +
          (1 - hashRRParam b α ^ 2) / (2 : ℝ) ^ b)) := by
    intro x₁ x₂ v₁ v₂
    have hinner : ∀ vh₁ : Fin (2 ^ b),
        (∑ vh₂ : Fin (2 ^ b),
          (p x₁ * p x₂ * (hashPairPMF b x₁ x₂ (v₁, v₂)).toReal *
            hashRRKernel b α v₁ vh₁ * hashRRKernel b α v₂ vh₂) *
            (if vh₁ = vh₂ then (1 : ℝ) else 0)) =
        p x₁ * p x₂ * (hashPairPMF b x₁ x₂ (v₁, v₂)).toReal *
          (hashRRKernel b α v₁ vh₁ * hashRRKernel b α v₂ vh₁) := fun vh₁ ↦ by
      rw [Finset.sum_eq_single vh₁]
      · simp [mul_assoc]
      · intro vh₂ _ hvh2; simp [hvh2.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ vh₁))
    simp_rw [hinner, ← Finset.mul_sum, sum_hashRRKernel_mul_eq, mul_assoc]
  simp_rw [hvh_sum, ← Finset.mul_sum, sum_hashPairPMF_collision_eq]
  have hsplit : ∀ x₁ x₂ : X,
      p x₁ * p x₂ *
        (if x₁ = x₂ then hashRRParam b α ^ 2 + (1 - hashRRParam b α ^ 2) / (2 : ℝ) ^ b
          else 1 / (2 : ℝ) ^ b) =
      (if x₁ = x₂ then p x₁ ^ 2 * (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b)) else 0) +
        p x₁ * p x₂ * (1 / (2 : ℝ) ^ b) := fun x₁ x₂ ↦ by
    split_ifs with h12
    · subst h12; ring
    · ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ x₁ : X, ∑ x₂ : X,
      if x₁ = x₂ then p x₁ ^ 2 * (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b)) else 0) =
      hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b) * ∑ x : X, p x ^ 2 := by
    have hinner : ∀ x₁ : X, (∑ x₂ : X,
        if x₁ = x₂ then p x₁ ^ 2 * (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b)) else 0) =
        p x₁ ^ 2 * (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b)) := fun x₁ ↦ by
      rw [Finset.sum_eq_single x₁] <;> simp +contextual [eq_comm]
    simp_rw [hinner, ← Finset.sum_mul]; ring
  have h2 : (∑ x₁ : X, ∑ x₂ : X, p x₁ * p x₂ * (1 / (2 : ℝ) ^ b)) = 1 / (2 : ℝ) ^ b := by
    have hinner : ∀ x₁ : X,
        ∑ x₂ : X, p x₁ * p x₂ * (1 / (2 : ℝ) ^ b) = p x₁ * (1 / (2 : ℝ) ^ b) := fun x₁ ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hp.sum_eq_one, mul_one]
    rw [Finset.sum_congr rfl fun x₁ _ ↦ hinner x₁, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  rw [h1, h2, one_sub_finiteGiniEntropy_eq_sum_sq]

/-- **Expected hash-collision indicator identity**: for every pair $q \in \mathrm{Fin}\,m$,
$\mathbb{E}[c_q] = \lambda^2 \left(1 - \frac{1}{2^b}\right) (1 - G(p)) + \frac{1}{2^b}$. -/
theorem expected_collision_indicator_eq [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) (b : ℕ) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) (q : Fin m) :
    (∫ ω, collisionInd b m q ω ∂(pairSampleSpace hp b hα m)) =
      hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b) * (1 - finiteGiniEntropy p) +
        1 / (2 : ℝ) ^ b := by
  let μ : Measure (Fin m → PairSample X b) :=
    Measure.pi fun _ : Fin m ↦ (pairPMF hp b hα).toMeasure
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ (pairPMF hp b hα).toMeasure) q
  have hmeas : StronglyMeasurable (pairCollisionInd (X := X) b) :=
    (by intro _ _; trivial : Measurable (pairCollisionInd (X := X) b)).stronglyMeasurable
  have hmeas_map : AEStronglyMeasurable (pairCollisionInd (X := X) b)
      (Measure.map (Function.eval q) μ) := by
    rw [hmp.map_eq]; exact hmeas.aestronglyMeasurable
  have h := (integral_map (μ := μ) (measurable_pi_apply q).aemeasurable hmeas_map).symm
  rw [hmp.map_eq] at h
  rw [pairSampleSpace_def]
  exact h.trans (integral_pairPMF_pairCollisionInd hp b hα)

/-- Mutual independence of the pair collision indicators $(c_q)_{q \in \mathrm{Fin}\,m}$ under
`pairSampleSpace hp b hα m`. -/
lemma iIndepFun_collisionInd [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) (b : ℕ) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    iIndepFun (collisionInd b m) (pairSampleSpace hp b hα m) :=
  (iIndepFun_pi (μ := fun _ : Fin m ↦ (pairPMF hp b hα).toMeasure) fun _ ↦
    aemeasurable_id).comp (fun _ ↦ pairCollisionInd b) fun _ _ _ ↦ trivial

/-- Each pair collision indicator `collisionInd b m q` is measurable on `pairSampleSpace`. -/
lemma measurable_collisionInd (b m : ℕ) (q : Fin m) :
    Measurable (collisionInd (X := X) b m q) :=
  (by intro _ _; trivial : Measurable (pairCollisionInd (X := X) b)).comp (measurable_pi_apply q)

end PairProbabilitySpace

end Papers.arxiv_2305_07751
