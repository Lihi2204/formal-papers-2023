module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2309_03986.Basic
public import Papers.arxiv_2309_03986.Defs
public import Papers.arxiv_2309_03986.SequentialPolicy

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Information-Theoretic Lower Bound for Noisy $\mathsf{OR}$

This module formalizes Section 3.1 and Theorem 2.1 (the non-asymptotic minimax error probability
lower bound, sample complexity lower bound, and asymptotic $(1 - o(1))$ query lower bound for the
noisy $\mathsf{OR}$ problem) from Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao, and Lele
Wang, *"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions"* (`arXiv:2309.03986v1`),
under standard Lean axioms.

## Main declarations

- **Hard Instances**:
  - `orZeroVec`, `orUnitVec`, `noisyOrFun_orZeroVec`, `noisyOrFun_orUnitVec`,
    `noisyOrFun_orZeroVec_ne_orUnitVec`, `binaryKLDiv_orQueryEnv_orZeroVec_orUnitVec`.
- **Divergence Decomposition & Per-Coordinate Le Cam Bound**:
  - `QueryTree.transcriptKL_orZeroVec_orUnitVec`,
    `RandQueryPolicy.transcriptKL_orZeroVec_orUnitVec`,
    `RandSeqPolicy.transcriptKL_orZeroVec_orUnitVec`.
  - `QueryTree.noisyOr_coord_errorProb_lower_bound`,
    `RandQueryPolicy.noisyOr_coord_errorProb_lower_bound`,
    `RandSeqPolicy.noisyOr_coord_errorProb_lower_bound`.
  - `QueryTree.exists_coord_expectedQueryCount_le_div`,
    `RandQueryPolicy.exists_coord_expectedQueryCount_le_div`,
    `RandSeqPolicy.exists_coord_expectedQueryCount_le_div`.
- **Theorem 2.1**:
  - `noisyOr_lower_bound_tree`, `noisyOr_lower_bound`, `noisyOr_lower_bound_of_all`,
    `noisyOr_lower_bound_seq`, `noisyOr_lower_bound_seq_of_all`,
    `noisyOr_minimax_lower_bound_tree`, `noisyOr_minimax_lower_bound_seq`,
    `noisyOr_query_complexity_lower_bound_tree`, `noisyOr_query_complexity_lower_bound`,
    `noisyOr_query_complexity_lower_bound_seq`,
    `noisyOr_ennreal_query_complexity_lower_bound_seq`,
    `noisyOr_lower_bound_asymptotic_ratio`, `thm_or_lower_policy_uniform`.
- **`RandSeqPolicy` Non-Vacuity Witness**:
  - `singleBitSeq`, `singleBitSeq_expectedTotalQueries`, `singleBitSeq_errorProb`,
    `twoBitOrSeq`, `exists_randSeqPolicy_thm_or_lower_witness`.

## Source correspondence

- `journal_paper.tex`:
  - Section 2.3 (lines 231–242).
  - Section 3.1 (lines 274–307).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Section 3.1: Hard Instances and Lower Bound for Noisy $\mathsf{OR}$ -/

/-- The length-$n$ all-zero bit sequence $\mathbf{x}_0 = (0, \ldots, 0)$. -/
def orZeroVec (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Definitional unfolding of `orZeroVec`. -/
theorem orZeroVec_def (n : ℕ) : orZeroVec n = fun _ ↦ false := by
  unfold orZeroVec; rfl

/-- Pointwise evaluation of `orZeroVec`. -/
@[simp, grind =]
theorem orZeroVec_apply (n : ℕ) (i : Fin n) : orZeroVec n i = false := by
  unfold orZeroVec; rfl

/-- The $j$-th unit bit sequence $\mathbf{x}_j \in \{0, 1\}^n$ with $x_{j,j} = 1$ and
$x_{j,i} = 0$ for $i \neq j$. -/
def orUnitVec {n : ℕ} (j : Fin n) : Fin n → Bool := fun i ↦ decide (i = j)

/-- Definitional unfolding of `orUnitVec`. -/
theorem orUnitVec_def {n : ℕ} (j : Fin n) :
    orUnitVec j = fun i ↦ decide (i = j) := by
  unfold orUnitVec; rfl

/-- Pointwise evaluation of `orUnitVec`. -/
@[simp, grind =]
theorem orUnitVec_apply {n : ℕ} (j i : Fin n) :
    orUnitVec j i = decide (i = j) := by
  unfold orUnitVec; rfl

/-- At coordinate $j$, `orUnitVec j j = true`. -/
theorem orUnitVec_self {n : ℕ} (j : Fin n) : orUnitVec j j = true := by
  simp [orUnitVec]

/-- At any coordinate $i \neq j$, `orUnitVec j i = false`. -/
theorem orUnitVec_of_ne {n : ℕ} {j i : Fin n} (h : i ≠ j) :
    orUnitVec j i = false := by
  simp [orUnitVec, h]

/-- On the all-zero bit sequence $\mathbf{x}_0$, `noisyOrFun (orZeroVec n) = false`. -/
@[simp, grind =]
theorem noisyOrFun_orZeroVec (n : ℕ) : noisyOrFun (orZeroVec n) = false := by
  simp [noisyOrFun_eq_false_iff, orZeroVec]

/-- On the $j$-th unit bit sequence $\mathbf{x}_j$, `noisyOrFun (orUnitVec j) = true`. -/
@[simp, grind =]
theorem noisyOrFun_orUnitVec {n : ℕ} (j : Fin n) :
    noisyOrFun (orUnitVec j) = true := by
  rw [noisyOrFun_eq_true_iff]
  exact ⟨j, by simp⟩

/-- The target $\mathsf{OR}$ values on $\mathbf{x}_0$ and $\mathbf{x}_j$ are distinct. -/
theorem noisyOrFun_orZeroVec_ne_orUnitVec {n : ℕ} (j : Fin n) :
    noisyOrFun (orZeroVec n) ≠ noisyOrFun (orUnitVec j) := by
  simp

/-- Coordinatewise binary KL divergence between `orQueryEnv p (orZeroVec n)` and
`orQueryEnv p (orUnitVec j)`: equal to `bscKL p` at coordinate $j$ and `0` at all other
coordinates. -/
theorem binaryKLDiv_orQueryEnv_orZeroVec_orUnitVec {n : ℕ} (p : ℝ) (j i : Fin n) :
    InformationTheory.binaryKLDiv
        (orQueryEnv p (orZeroVec n) i) (orQueryEnv p (orUnitVec j) i) =
      if i = j then bscKL p else 0 := by
  rw [orQueryEnv_def, orQueryEnv_def, binaryKLDiv_bscBitParam]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Divergence decomposition between $\mathbf{x}_0$ and $\mathbf{x}_j$ for `QueryTree`**
(line 293 of `.tex`): for any adaptive binary query tree `T`, $p \in (0, 1)$, and $j \in [n]$,
$$D_{\mathsf{KL}}(\mathbb{P}_{\mathbf{x}_0}^T \| \mathbb{P}_{\mathbf{x}_j}^T) =
  \mathbb{E}_{\mathbf{x}_0}^T[M_j] \cdot D_{\mathsf{KL}}(p \| 1-p).$$ -/
theorem QueryTree.transcriptKL_orZeroVec_orUnitVec {n : ℕ} {α : Type*}
    (T : QueryTree (Fin n) α) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : Fin n) :
    T.transcriptKL (orQueryEnv p (orZeroVec n)) (orQueryEnv p (orUnitVec j)) =
      T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p := by
  have hν : ∀ i : Fin n, orQueryEnv p (orZeroVec n) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hμ : ∀ i : Fin n, orQueryEnv p (orUnitVec j) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  rw [T.transcriptKL_eq_sum_expectedQueryCount_mul hν hμ]
  simp_rw [binaryKLDiv_orQueryEnv_orZeroVec_orUnitVec]
  simp

/-- **Divergence decomposition between $\mathbf{x}_0$ and $\mathbf{x}_j$ for `RandQueryPolicy`**
(line 293 of `.tex`): for any randomized adaptive query policy `pol`, $p \in (0, 1)$, and
$j \in [n]$,
$$D_{\mathsf{KL}}(\mathbb{P}_{\mathbf{x}_0}^{\mathrm{pol}} \|
    \mathbb{P}_{\mathbf{x}_j}^{\mathrm{pol}}) =
  \mathbb{E}_{\mathbf{x}_0}^{\mathrm{pol}}[M_j] \cdot D_{\mathsf{KL}}(p \| 1-p).$$ -/
theorem RandQueryPolicy.transcriptKL_orZeroVec_orUnitVec {ι : Type*} [Fintype ι]
    {n : ℕ} {α : Type*} (pol : RandQueryPolicy ι (Fin n) α) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (j : Fin n) :
    pol.transcriptKL (orQueryEnv p (orZeroVec n)) (orQueryEnv p (orUnitVec j)) =
      pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p := by
  have hν : ∀ i : Fin n, orQueryEnv p (orZeroVec n) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hμ : ∀ i : Fin n, orQueryEnv p (orUnitVec j) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  rw [pol.transcriptKL_eq_sum_expectedQueryCount_mul hν hμ]
  simp_rw [binaryKLDiv_orQueryEnv_orZeroVec_orUnitVec]
  simp

/-- **Per-coordinate Le Cam + Bretagnolle–Huber lower bound for `QueryTree`**
(line 297 of `.tex`): for any `T : QueryTree (Fin n) Bool`, $p \in (0, 1)$, and $j \in [n]$,
$$\frac{1}{4}\exp\left(-\mathbb{E}_{\mathbf{x}_0}^T[M_j] \cdot D_{\mathsf{KL}}(p \| 1-p)\right)
  \le \max\left(\mathbb{P}_{\mathbf{x}_0}^T(\hat{\mu} \neq \mathsf{OR}(\mathbf{x}_0)),
    \mathbb{P}_{\mathbf{x}_j}^T(\hat{\mu} \neq \mathsf{OR}(\mathbf{x}_j))\right).$$ -/
theorem QueryTree.noisyOr_coord_errorProb_lower_bound {n : ℕ}
    (T : QueryTree (Fin n) Bool) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : Fin n) :
    (1 / 4) * Real.exp (-T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p) ≤
      max (T.errorProb (orQueryEnv p (orZeroVec n)) (noisyOrFun (orZeroVec n)))
        (T.errorProb (orQueryEnv p (orUnitVec j)) (noisyOrFun (orUnitVec j))) := by
  have hν : ∀ i : Fin n, orQueryEnv p (orZeroVec n) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hμ : ∀ i : Fin n, orQueryEnv p (orUnitVec j) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hbh := T.leCam_bretagnolle_huber_errorProb hν hμ (noisyOrFun_orZeroVec_ne_orUnitVec j)
  have hkl := T.transcriptKL_orZeroVec_orUnitVec hp0 hp1 j
  have hneg : -T.transcriptKL (orQueryEnv p (orZeroVec n)) (orQueryEnv p (orUnitVec j)) =
      -T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p := by
    rw [hkl]; ring
  rw [← hneg]
  exact hbh.left.trans hbh.right

/-- **Per-coordinate Le Cam + Bretagnolle–Huber lower bound for `RandQueryPolicy`**
(line 297 of `.tex`): for any `pol : RandQueryPolicy ι (Fin n) Bool`, $p \in (0, 1)$, and
$j \in [n]$,
$$\frac{1}{4}\exp\left(-\mathbb{E}_{\mathbf{x}_0}^{\mathrm{pol}}[M_j] \cdot
    D_{\mathsf{KL}}(p \| 1-p)\right)
  \le \max\left(\mathbb{P}_{\mathbf{x}_0}^{\mathrm{pol}}(\hat{\mu} \neq \mathsf{OR}(\mathbf{x}_0)),
    \mathbb{P}_{\mathbf{x}_j}^{\mathrm{pol}}(\hat{\mu} \neq \mathsf{OR}(\mathbf{x}_j))\right).$$ -/
theorem RandQueryPolicy.noisyOr_coord_errorProb_lower_bound {ι : Type*} [Fintype ι]
    {n : ℕ} (pol : RandQueryPolicy ι (Fin n) Bool) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (j : Fin n) :
    (1 / 4) * Real.exp (-pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p) ≤
      max (pol.errorProb (orQueryEnv p (orZeroVec n)) (noisyOrFun (orZeroVec n)))
        (pol.errorProb (orQueryEnv p (orUnitVec j)) (noisyOrFun (orUnitVec j))) := by
  have hν : ∀ i : Fin n, orQueryEnv p (orZeroVec n) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hμ : ∀ i : Fin n, orQueryEnv p (orUnitVec j) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hbh := pol.leCam_two_point_errorProb hν hμ (noisyOrFun_orZeroVec_ne_orUnitVec j)
  have hkl := pol.transcriptKL_orZeroVec_orUnitVec hp0 hp1 j
  have hneg : -pol.transcriptKL (orQueryEnv p (orZeroVec n)) (orQueryEnv p (orUnitVec j)) =
      -pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p := by
    rw [hkl]; ring
  rw [← hneg]
  exact hbh.left.trans hbh.right

private lemma exists_le_div_of_sum_le {n : ℕ} [NeZero n] (f : Fin n → ℝ) {m : ℝ}
    (hm : ∑ j : Fin n, f j ≤ m) :
    ∃ j : Fin n, f j ≤ m / (n : ℝ) := by
  by_contra h
  push Not at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_gt : ∑ _j : Fin n, (m / (n : ℝ)) < ∑ j : Fin n, f j :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ h j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ m hn_pos.ne'] at hsum_gt
  linarith

/-- **Pigeonhole coordinate existence for `QueryTree`** (line 299 of `.tex`): if $n \ge 1$ and
$\mathbb{E}_\nu^T[M] \le m$, there exists a coordinate $j \in \mathrm{Fin}\ n$ such that
$\mathbb{E}_\nu^T[M_j] \le m / n$. -/
theorem QueryTree.exists_coord_expectedQueryCount_le_div {n : ℕ} [NeZero n] {α : Type*}
    (T : QueryTree (Fin n) α) (ν : Fin n → ℝ) {m : ℝ}
    (hm : T.expectedTotalQueries ν ≤ m) :
    ∃ j : Fin n, T.expectedQueryCount ν j ≤ m / (n : ℝ) := by
  apply exists_le_div_of_sum_le
  rwa [T.sum_expectedQueryCount_eq_expectedTotalQueries ν]

/-- **Pigeonhole coordinate existence for `RandQueryPolicy`** (line 299 of `.tex`): if $n \ge 1$
and $\mathbb{E}_\nu^{\mathrm{pol}}[M] \le m$, there exists a coordinate $j \in \mathrm{Fin}\ n$
such that $\mathbb{E}_\nu^{\mathrm{pol}}[M_j] \le m / n$. -/
theorem RandQueryPolicy.exists_coord_expectedQueryCount_le_div {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] {α : Type*} (pol : RandQueryPolicy ι (Fin n) α) (ν : Fin n → ℝ)
    {m : ℝ} (hm : pol.expectedTotalQueries ν ≤ m) :
    ∃ j : Fin n, pol.expectedQueryCount ν j ≤ m / (n : ℝ) := by
  apply exists_le_div_of_sum_le
  rwa [pol.sum_expectedQueryCount_eq_expectedTotalQueries ν]

/-- **Theorem 2.1 for Deterministic Adaptive Query Trees**:
for any $n \ge 1$, $p \in (0, 1/2)$, and adaptive binary query tree `T : QueryTree (Fin n) Bool`
whose expected total query count under $\mathbf{x}_0$ is at most $m$, there exists an input
sequence $\mathbf{x} \in \{0, 1\}^n$ such that
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{n}\right)
  \le \mathbb{P}_{\mathbf{x}}^T(\hat{\mu} \neq \mathsf{OR}(\mathbf{x})).$$ -/
theorem noisyOr_lower_bound_tree {n : ℕ} [NeZero n] (T : QueryTree (Fin n) Bool)
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hm : T.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ≤ m) :
    ∃ x : Fin n → Bool,
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤
        T.errorProb (orQueryEnv p x) (noisyOrFun x) := by
  have hp1 : p < 1 := by linarith
  have hkl : 0 ≤ bscKL p := (bscKL_pos hp0 hp12).le
  rcases T.exists_coord_expectedQueryCount_le_div (orQueryEnv p (orZeroVec n)) hm with ⟨j, hj⟩
  have hcoord := T.noisyOr_coord_errorProb_lower_bound hp0 hp1 j
  have hexp_le :
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤
        (1 / 4) * Real.exp (-T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p) := by
    have hmul : T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p ≤
        m * bscKL p / (n : ℝ) := by
      calc T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p
        _ ≤ (m / (n : ℝ)) * bscKL p := mul_le_mul_of_nonneg_right hj hkl
        _ = m * bscKL p / (n : ℝ) := by ring
    have hneg : -(m * bscKL p / (n : ℝ)) ≤
        -T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p := by linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by norm_num)
  have hmax := hexp_le.trans hcoord
  rcases le_max_iff.mp hmax with h0 | hj'
  · exact ⟨orZeroVec n, h0⟩
  · exact ⟨orUnitVec j, hj'⟩

/-- **Theorem 2.1 for Randomized Adaptive Query Policies**:
for any $n \ge 1$, $p \in (0, 1/2)$, and randomized adaptive query policy
`pol : RandQueryPolicy ι (Fin n) Bool` whose expected total query count under $\mathbf{x}_0$ is at
most $m$, there exists an input sequence $\mathbf{x} \in \{0, 1\}^n$ such that
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{n}\right)
  \le \mathbb{P}_{\mathbf{x}}^{\mathrm{pol}}(\hat{\mu} \neq \mathsf{OR}(\mathbf{x})).$$ -/
theorem noisyOr_lower_bound {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    (pol : RandQueryPolicy ι (Fin n) Bool) {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hm : pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ≤ m) :
    ∃ x : Fin n → Bool,
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤
        pol.errorProb (orQueryEnv p x) (noisyOrFun x) := by
  have hp1 : p < 1 := by linarith
  have hkl : 0 ≤ bscKL p := (bscKL_pos hp0 hp12).le
  rcases pol.exists_coord_expectedQueryCount_le_div (orQueryEnv p (orZeroVec n)) hm with ⟨j, hj⟩
  have hcoord := pol.noisyOr_coord_errorProb_lower_bound hp0 hp1 j
  have hexp_le :
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤
        (1 / 4) *
          Real.exp (-pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p) := by
    have hmul : pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p ≤
        m * bscKL p / (n : ℝ) := by
      calc pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p
        _ ≤ (m / (n : ℝ)) * bscKL p := mul_le_mul_of_nonneg_right hj hkl
        _ = m * bscKL p / (n : ℝ) := by ring
    have hneg : -(m * bscKL p / (n : ℝ)) ≤
        -pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p := by linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by norm_num)
  have hmax := hexp_le.trans hcoord
  rcases le_max_iff.mp hmax with h0 | hj'
  · exact ⟨orZeroVec n, h0⟩
  · exact ⟨orUnitVec j, hj'⟩

/-- **Theorem 2.1 under worst-case query budget $m = \sup_{\mathbf{x}}
\mathbb{E}_{\mathbf{x}}[M]$**: if `pol` makes at most $m$ queries in expectation on every input
$\mathbf{x} \in \{0, 1\}^n$, there exists $\mathbf{x} \in \{0, 1\}^n$ with error probability at
least $\frac{1}{4}\exp(-m D_{\mathsf{KL}}(p \| 1-p) / n)$. -/
theorem noisyOr_lower_bound_of_all {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    (pol : RandQueryPolicy ι (Fin n) Bool) {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hm : ∀ x : Fin n → Bool, pol.expectedTotalQueries (orQueryEnv p x) ≤ m) :
    ∃ x : Fin n → Bool,
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤
        pol.errorProb (orQueryEnv p x) (noisyOrFun x) :=
  noisyOr_lower_bound pol hp0 hp12 (hm (orZeroVec n))

private lemma noisyOr_query_complexity_of_lower_bound {n : ℕ} [NeZero n] {p δ m : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (hlow : ∃ _ : Fin n → Bool, (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤ δ) :
    (n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p ≤ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have _h4δ : 0 < 4 * δ := mul_pos (by norm_num) hδ0
  rcases hlow with ⟨_, hx⟩
  have hexp_le : Real.exp (-(m * bscKL p / (n : ℝ))) ≤ 4 * δ := by linarith
  have hlog_le : -(m * bscKL p / (n : ℝ)) ≤ Real.log (4 * δ) := by
    rw [← Real.log_exp (-(m * bscKL p / (n : ℝ)))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog_inv : Real.log (1 / (4 * δ)) = -Real.log (4 * δ) := by
    rw [one_div, Real.log_inv]
  have hdiv_le : Real.log (1 / (4 * δ)) ≤ m * bscKL p / (n : ℝ) := by linarith
  rw [div_le_iff₀ hkl_pos]
  have hmul := (le_div_iff₀ hn_pos).mp hdiv_le
  linarith

/-- **Sample-complexity lower bound corollary for `QueryTree`** (line 305 of `.tex`):
if `T` achieves error probability at most $\delta > 0$ on all inputs $\mathbf{x} \in \{0, 1\}^n$
and makes at most $m$ expected queries under $\mathbf{x}_0$, then
$$\frac{n \log(1 / (4\delta))}{D_{\mathsf{KL}}(p \| 1-p)} \le m.$$ -/
theorem noisyOr_query_complexity_lower_bound_tree {n : ℕ} [NeZero n]
    (T : QueryTree (Fin n) Bool) {p δ m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hδ0 : 0 < δ)
    (herr : ∀ x : Fin n → Bool, T.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ)
    (hm : T.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ≤ m) :
    (n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p ≤ m :=
  noisyOr_query_complexity_of_lower_bound hp0 hp12 hδ0 <|
    let ⟨x, hx⟩ := noisyOr_lower_bound_tree T hp0 hp12 hm
    ⟨x, hx.trans (herr x)⟩

/-- **Sample-complexity lower bound corollary for `RandQueryPolicy`** (line 305 of `.tex`):
if `pol` achieves error probability at most $\delta > 0$ on all inputs $\mathbf{x} \in \{0, 1\}^n$
and makes at most $m$ expected queries under $\mathbf{x}_0$, then
$$\frac{n \log(1 / (4\delta))}{D_{\mathsf{KL}}(p \| 1-p)} \le m.$$ -/
theorem noisyOr_query_complexity_lower_bound {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    (pol : RandQueryPolicy ι (Fin n) Bool) {p δ m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hδ0 : 0 < δ)
    (herr : ∀ x : Fin n → Bool, pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ)
    (hm : pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ≤ m) :
    (n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p ≤ m :=
  noisyOr_query_complexity_of_lower_bound hp0 hp12 hδ0 <|
    let ⟨x, hx⟩ := noisyOr_lower_bound pol hp0 hp12 hm
    ⟨x, hx.trans (herr x)⟩

private lemma tendsto_log_one_div_atTop {δ : ℕ → ℝ} (hδ0 : ∀ᶠ k in atTop, 0 < δ k)
    (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k ↦ Real.log (1 / δ k)) atTop atTop := by
  have hpos : Tendsto δ atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, hδ0⟩
  have hinv : Tendsto (fun k ↦ (δ k)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hpos
  have heq : (fun k ↦ Real.log (1 / δ k)) = fun k ↦ Real.log (δ k)⁻¹ := by
    ext k; rw [one_div]
  rw [heq]
  exact Real.tendsto_log_atTop.comp hinv

/-- **Asymptotic $(1 - o(1))$ form of the Theorem 2.1 lower bound** (line 305 of `.tex`):
for any sequences $n_k \ge 1$, $p_k \in (0, 1/2)$, and $\delta_k > 0$ with $\delta_k \to 0$,
$$\lim_{k \to \infty}
  \frac{(n_k \log(1 / (4\delta_k))) / D_{\mathsf{KL}}(p_k \| 1-p_k)}
       {(n_k \log(1 / \delta_k)) / D_{\mathsf{KL}}(p_k \| 1-p_k)} = 1.$$ -/
theorem noisyOr_lower_bound_asymptotic_ratio {n : ℕ → ℕ} {p δ : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hδ0 : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto
      (fun k ↦
        ((n k : ℝ) * Real.log (1 / (4 * δ k)) / bscKL (p k)) /
          ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)))
      atTop (nhds 1) := by
  have hlog_top := tendsto_log_one_div_atTop (Eventually.of_forall hδ0) hδ_lim
  have hdiv_zero : Tendsto (fun k ↦ Real.log 4 / Real.log (1 / δ k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hsub : Tendsto (fun k ↦ 1 - Real.log 4 / Real.log (1 / δ k)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_zero
  refine hsub.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop 0] with k hk_log
  have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn k; omega)
  have hkl_ne : bscKL (p k) ≠ 0 := (bscKL_pos (hp0 k) (hp12 k)).ne'
  have hlog_ne : Real.log (1 / δ k) ≠ 0 := hk_log.ne'
  have hlog4 : Real.log (1 / (4 * δ k)) = Real.log (1 / δ k) - Real.log 4 := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (hδ0 k).ne', one_div, Real.log_inv]
    ring
  rw [hlog4]
  field_simp [hn_ne, hkl_ne, hlog_ne]

/-! ### Theorem 2.1 for Unbounded Randomized Sequential Policies (`RandSeqPolicy`) -/

/-- **Divergence decomposition between $\mathbf{x}_0$ and $\mathbf{x}_j$ for `RandSeqPolicy`**
(line 293 of `.tex`): for any unbounded randomized adaptive sequential policy `pol`,
$p \in \mathbb{R}$, and $j \in [n]$,
$$\sum_{i \in \mathrm{Fin}\ n} \mathbb{E}_{\mathbf{x}_0}^{\mathrm{pol}}[M_i] \cdot
    D_{\mathsf{KL}}(\nu_{\mathbf{x}_0}(i) \| \nu_{\mathbf{x}_j}(i)) =
  \mathbb{E}_{\mathbf{x}_0}^{\mathrm{pol}}[M_j] \cdot D_{\mathsf{KL}}(p \| 1-p).$$ -/
theorem RandSeqPolicy.transcriptKL_orZeroVec_orUnitVec {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (pol : RandSeqPolicy Ω (Fin n) Bool) (p : ℝ) (j : Fin n) :
    (∑ i : Fin n,
        pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) i *
          InformationTheory.binaryKLDiv (orQueryEnv p (orZeroVec n) i)
            (orQueryEnv p (orUnitVec j) i)) =
      pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p := by
  simp_rw [binaryKLDiv_orQueryEnv_orZeroVec_orUnitVec]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [pol.expectedQueryCount_def]

/-- **Per-coordinate Le Cam + Bretagnolle–Huber lower bound for `RandSeqPolicy`** (line 297):
for any `pol : RandSeqPolicy Ω (Fin n) Bool` with finite expected query count under $\mathbf{x}_0$,
$p \in (0, 1)$, and $j \in [n]$,
$$\frac{1}{4}\exp\left(-\mathbb{E}_{\mathbf{x}_0}^{\mathrm{pol}}[M_j] \cdot
    D_{\mathsf{KL}}(p \| 1-p)\right)
  \le \max\left(\mathbb{P}_{\mathbf{x}_0}^{\mathrm{pol}}(\hat{\mu} \neq \mathsf{OR}(\mathbf{x}_0)),
    \mathbb{P}_{\mathbf{x}_j}^{\mathrm{pol}}(\hat{\mu} \neq \mathsf{OR}(\mathbf{x}_j))\right).$$ -/
theorem RandSeqPolicy.noisyOr_coord_errorProb_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (pol : RandSeqPolicy Ω (Fin n) Bool) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hfin : pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) ≠ ⊤) (j : Fin n) :
    (1 / 4) * Real.exp (-pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p) ≤
      max (pol.errorProb (orQueryEnv p (orZeroVec n)) (noisyOrFun (orZeroVec n)))
        (pol.errorProb (orQueryEnv p (orUnitVec j)) (noisyOrFun (orUnitVec j))) := by
  have hν : ∀ i : Fin n, orQueryEnv p (orZeroVec n) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hμ : ∀ i : Fin n, orQueryEnv p (orUnitVec j) i ∈ Set.Ioo 0 1 := fun i ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hbh := pol.leCam_bretagnolle_huber_errorProb hν hμ
    (noisyOrFun_orZeroVec_ne_orUnitVec j) hfin
  have hkl := pol.transcriptKL_orZeroVec_orUnitVec p j
  have hneg :
      -(∑ i : Fin n,
          pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) i *
            InformationTheory.binaryKLDiv (orQueryEnv p (orZeroVec n) i)
              (orQueryEnv p (orUnitVec j) i)) =
        -pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p := by
    rw [hkl]; ring
  rw [← hneg]
  exact hbh.left.trans hbh.right

/-- **Pigeonhole coordinate existence for `RandSeqPolicy`** (line 299 of `.tex`): if $n \ge 1$,
$\nu : \mathrm{Fin}\ n \to [0, 1]$, `pol.ennrealExpectedTotalQueries ν ≠ ⊤`, and
$\mathbb{E}_\nu^{\mathrm{pol}}[M] \le m$, there exists $j \in \mathrm{Fin}\ n$ with
$\mathbb{E}_\nu^{\mathrm{pol}}[M_j] \le m / n$. -/
theorem RandSeqPolicy.exists_coord_expectedQueryCount_le_div {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] {α : Type*} [Countable α] (pol : RandSeqPolicy Ω (Fin n) α)
    {ν : Fin n → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hfin : pol.ennrealExpectedTotalQueries ν ≠ ⊤) {m : ℝ}
    (hm : pol.expectedTotalQueries ν ≤ m) :
    ∃ j : Fin n, pol.expectedQueryCount ν j ≤ m / (n : ℝ) := by
  apply exists_le_div_of_sum_le
  rwa [pol.sum_expectedQueryCount_eq_expectedTotalQueries hν hfin]

/-- **Theorem 2.1 for Unbounded Randomized Sequential Policies**:
for any $n \ge 1$, $p \in (0, 1/2)$, and `pol : RandSeqPolicy Ω (Fin n) Bool` whose expected query
count under $\mathbf{x}_0$ is finite and at most $m$, there exists $\mathbf{x} \in \{0, 1\}^n$
such that
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{n}\right)
  \le \mathbb{P}_{\mathbf{x}}^{\mathrm{pol}}(\hat{\mu} \neq \mathsf{OR}(\mathbf{x})).$$ -/
theorem noisyOr_lower_bound_seq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (pol : RandSeqPolicy Ω (Fin n) Bool) {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hfin : pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) ≠ ⊤)
    (hm : pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ≤ m) :
    ∃ x : Fin n → Bool,
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤
        pol.errorProb (orQueryEnv p x) (noisyOrFun x) := by
  have hp1 : p < 1 := by linarith
  have hν : ∀ q : Fin n, orQueryEnv p (orZeroVec n) q ∈ Set.Icc 0 1 := fun _ ↦ by
    rw [orQueryEnv_def]; exact bscBitParam_mem_Icc hp0.le hp1.le _
  have hkl : 0 ≤ bscKL p := (bscKL_pos hp0 hp12).le
  rcases pol.exists_coord_expectedQueryCount_le_div hν hfin hm with ⟨j, hj⟩
  have hcoord := pol.noisyOr_coord_errorProb_lower_bound hp0 hp1 hfin j
  have hexp_le :
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤
        (1 / 4) *
          Real.exp (-pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p) := by
    have hmul : pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p ≤
        m * bscKL p / (n : ℝ) := by
      calc pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p
        _ ≤ (m / (n : ℝ)) * bscKL p := mul_le_mul_of_nonneg_right hj hkl
        _ = m * bscKL p / (n : ℝ) := by ring
    have hneg : -(m * bscKL p / (n : ℝ)) ≤
        -pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j * bscKL p := by linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by norm_num)
  have hmax := hexp_le.trans hcoord
  rcases le_max_iff.mp hmax with h0 | hj'
  · exact ⟨orZeroVec n, h0⟩
  · exact ⟨orUnitVec j, hj'⟩

/-- **Theorem 2.1 under worst-case query budget for `RandSeqPolicy`**:
if `pol` makes at most $m$ queries in expectation on every input $\mathbf{x} \in \{0, 1\}^n$ (with
finite `ennrealExpectedTotalQueries`), there exists $\mathbf{x}$ with error probability at least
$\frac{1}{4}\exp(-m D_{\mathsf{KL}}(p \| 1-p) / n)$. -/
theorem noisyOr_lower_bound_seq_of_all {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (pol : RandSeqPolicy Ω (Fin n) Bool) {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hfin : ∀ x : Fin n → Bool, pol.ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤)
    (hm : ∀ x : Fin n → Bool, pol.expectedTotalQueries (orQueryEnv p x) ≤ m) :
    ∃ x : Fin n → Bool,
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤
        pol.errorProb (orQueryEnv p x) (noisyOrFun x) :=
  noisyOr_lower_bound_seq pol hp0 hp12 (hfin _) (hm _)

/-- **Sample-complexity lower bound corollary for `RandSeqPolicy`** (line 305 of `.tex`):
if `pol` achieves error probability at most $\delta > 0$ on all inputs $\mathbf{x} \in \{0, 1\}^n$
and has finite expected query count at most $m$ under $\mathbf{x}_0$, then
$$\frac{n \log(1 / (4\delta))}{D_{\mathsf{KL}}(p \| 1-p)} \le m.$$ -/
theorem noisyOr_query_complexity_lower_bound_seq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (pol : RandSeqPolicy Ω (Fin n) Bool) {p δ m : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (herr : ∀ x : Fin n → Bool, pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ)
    (hfin : pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) ≠ ⊤)
    (hm : pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ≤ m) :
    (n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p ≤ m :=
  noisyOr_query_complexity_of_lower_bound hp0 hp12 hδ0 <|
    let ⟨x, hx⟩ := noisyOr_lower_bound_seq pol hp0 hp12 hfin hm
    ⟨x, hx.trans (herr x)⟩

/-- **Unconditional `ℝ≥0∞` sample-complexity lower bound for `RandSeqPolicy`** (no finiteness
assumption needed on `pol`): if `pol` achieves error probability at most $\delta > 0$ on all
inputs $\mathbf{x} \in \{0, 1\}^n$, then
$$\mathrm{ENNReal.ofReal}\left(\frac{n \log(1 / (4\delta))}{D_{\mathsf{KL}}(p \| 1-p)}\right)
  \le \mathrm{pol}.\mathrm{ennrealExpectedTotalQueries}\
    (\mathrm{orQueryEnv}\ p\ \mathbf{x}_0).$$ -/
theorem noisyOr_ennreal_query_complexity_lower_bound_seq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (pol : RandSeqPolicy Ω (Fin n) Bool) {p δ : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (herr : ∀ x : Fin n → Bool, pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ) :
    ENNReal.ofReal ((n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p) ≤
      pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) := by
  by_cases hfin : pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) = ⊤
  · simp [hfin]
  · have hreal := noisyOr_query_complexity_lower_bound_seq pol hp0 hp12 hδ0 herr hfin le_rfl
    rw [pol.expectedTotalQueries_def] at hreal
    exact ENNReal.ofReal_le_of_le_toReal hreal

/-- **Uniform $(1 - \varepsilon)$ Theorem 2.1 Asymptotic Lower Bound on `RandSeqPolicy`**
(Section 2.3 line 241 & Section 3.1 line 305):
for any fixed $p \in (0, 1/2)$, sequence $n_k \ge 1$, eventually positive sequence
$\delta_k \to 0^+$, and $\varepsilon > 0$, eventually as $k \to \infty$ every unbounded
randomized sequential policy `pol : RandSeqPolicy Ω (Fin (n k)) Bool` with worst-case error
at most $\delta_k$ requires expected total queries at least
$(1 - \varepsilon) \frac{n_k \log(1 / \delta_k)}{D_{\mathsf{KL}}(p \| 1-p)}$ under
$\mathbf{x}_0$ (and hence in $\sup_{\mathbf{x}}$). -/
theorem thm_or_lower_policy_uniform {Ω : Type*} {p : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {n : ℕ → ℕ} (hn : ∀ᶠ k in atTop, 1 ≤ n k)
    {δ : ℕ → ℝ} (hδ0 : ∀ᶠ k in atTop, 0 < δ k)
    (hδ_lim : Tendsto δ atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [NeZero (n k)] [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k)) Bool),
      (∀ x : Fin (n k) → Bool,
        pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ k) →
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) ≤
          pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec (n k))) ∧
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) ≤
          (⨆ x : Fin (n k) → Bool,
            pol.ennrealExpectedTotalQueries (orQueryEnv p x)) ∧
      (pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec (n k))) ≠ ⊤ →
        (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p) ≤
          pol.expectedTotalQueries (orQueryEnv p (orZeroVec (n k)))) := by
  have hlog_top : Tendsto (fun k ↦ Real.log (1 / δ k)) atTop atTop :=
    tendsto_log_one_div_atTop hδ0 hδ_lim
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  filter_upwards [hδ0, hn, hlog_top.eventually_ge_atTop (Real.log 4 / ε)]
    with k hkδ hkn hklog
  intro _ _ pol herr
  have hlog4 : Real.log (1 / (4 * δ k)) = Real.log (1 / δ k) - Real.log 4 := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hkδ.ne', one_div, Real.log_inv]
    ring
  have hεlog : Real.log 4 ≤ ε * Real.log (1 / δ k) := by
    have h := (div_le_iff₀ hε).mp hklog
    linarith
  have hlog_le : (1 - ε) * Real.log (1 / δ k) ≤ Real.log (1 / (4 * δ k)) := by
    linarith [hlog4, hεlog]
  have hn_nonneg : (0 : ℝ) ≤ n k := by exact_mod_cast le_trans zero_le_one hkn
  have hfac_nonneg : 0 ≤ (n k : ℝ) / bscKL p := div_nonneg hn_nonneg hkl_pos.le
  have hreal_le :
      (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p) ≤
        (n k : ℝ) * Real.log (1 / (4 * δ k)) / bscKL p := by
    calc
      (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)
          = ((n k : ℝ) / bscKL p) * ((1 - ε) * Real.log (1 / δ k)) := by ring
      _ ≤ ((n k : ℝ) / bscKL p) * Real.log (1 / (4 * δ k)) :=
          mul_le_mul_of_nonneg_left hlog_le hfac_nonneg
      _ = (n k : ℝ) * Real.log (1 / (4 * δ k)) / bscKL p := by ring
  have h_enn :
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) ≤
        pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec (n k))) :=
    (ENNReal.ofReal_le_ofReal hreal_le).trans
      (noisyOr_ennreal_query_complexity_lower_bound_seq pol hp0 hp12 hkδ herr)
  refine ⟨h_enn, h_enn.trans (le_iSup
    (fun x : Fin (n k) → Bool ↦ pol.ennrealExpectedTotalQueries (orQueryEnv p x))
    (orZeroVec (n k))), fun hfin ↦ ?_⟩
  rw [pol.expectedTotalQueries_def, ← ENNReal.ofReal_le_iff_le_toReal hfin]
  exact h_enn

/-! ### Explicit Minimax `sInf`/`iSup` Formulations of Theorem 2.1 and Non-Vacuity Witness -/

private lemma orQueryEnv_mem_Icc {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → Bool) (q : Fin n) : orQueryEnv p x q ∈ Set.Icc 0 1 := by
  rw [orQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

private lemma or_minimax_sInf_lower_of_set {α : Type*} (x₀ : α) {S : Set ℝ} {lb : ℝ}
    (hS_ne : S.Nonempty)
    (hS_mem : ∀ r ∈ S, ∃ f : α → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∃ x, lb ≤ f x) ∧ r = ⨆ x, f x) :
    S.Nonempty ∧ BddBelow S ∧ lb ≤ sInf S := by
  have hS_bdd : BddBelow S := by
    refine ⟨0, fun r hr ↦ ?_⟩
    rcases hS_mem r hr with ⟨f, hnn, hle, _, rfl⟩
    have hbdd : BddAbove (Set.range f) := ⟨1, by rintro _ ⟨x, rfl⟩; exact hle x⟩
    exact (hnn x₀).trans (le_ciSup hbdd x₀)
  refine ⟨hS_ne, hS_bdd, le_csInf hS_ne fun r hr ↦ ?_⟩
  rcases hS_mem r hr with ⟨f, _, hle, ⟨x, hx⟩, rfl⟩
  have hbdd : BddAbove (Set.range f) := ⟨1, by rintro _ ⟨y, rfl⟩; exact hle y⟩
  exact hx.trans (le_ciSup hbdd x)

private lemma or_constSeqStrategy_expectedTotalQueries {Q α : Type*} (a : α) (ν : Q → ℝ)
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    (RandSeqPolicy.deterministic ⟨fun _ ↦ Sum.inr a⟩).ennrealExpectedTotalQueries ν = 0 ∧
      (RandSeqPolicy.deterministic ⟨fun _ ↦ Sum.inr a⟩).expectedTotalQueries ν = 0 := by
  let s : SeqStrategy Q α := ⟨fun _ ↦ Sum.inr a⟩
  have htend :
      Tendsto (fun k : ℕ ↦ (s.evalTree k).expectedTotalQueries ν) atTop (nhds 0) := by
    have heq : (fun k : ℕ ↦ (s.evalTree k).expectedTotalQueries ν) = fun _ ↦ 0 := by
      ext k
      cases k with
      | zero => simp [SeqStrategy.evalTree_def]
      | succ k => rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ]; simp [s]
    rw [heq]
    exact tendsto_const_nhds
  rw [RandSeqPolicy.deterministic_ennrealExpectedTotalQueries,
    RandSeqPolicy.deterministic_expectedTotalQueries,
    s.ennrealExpectedTotalQueries_eq_of_tendsto hν htend,
    s.expectedTotalQueries_eq_of_tendsto hν le_rfl htend]
  simp

/-- **Theorem 2.1 (Explicit Minimax Formulation for `QueryTree`)**:
for $n \ge 1$, $p \in (0, 1/2)$, and query budget $m \ge 0$, letting $S$ be the set of worst-case
error probabilities
$\sup_{\mathbf{x} \in \{0, 1\}^n} \mathbb{P}_{\mathbf{x}}^T(\hat{\mu} \neq \mathsf{OR}(\mathbf{x}))$
over all deterministic adaptive query trees `T` satisfying $\mathbb{E}_{\mathbf{x}}^T[M] \le m$
for every $\mathbf{x} \in \{0, 1\}^n$, $S$ is nonempty and bounded below, and
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{n}\right) \le \inf S.$$ -/
theorem noisyOr_minimax_lower_bound_tree {n : ℕ} [NeZero n] {p m : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hm0 : 0 ≤ m) :
    let S : Set ℝ :=
      {r : ℝ | ∃ T : QueryTree (Fin n) Bool,
        (∀ x : Fin n → Bool, T.expectedTotalQueries (orQueryEnv p x) ≤ m) ∧
          r = ⨆ x : Fin n → Bool, T.errorProb (orQueryEnv p x) (noisyOrFun x)}
    S.Nonempty ∧ BddBelow S ∧
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤ sInf S := by
  intro S
  have hp1 : p < 1 := by linarith
  refine or_minimax_sInf_lower_of_set (orZeroVec n) ?_ fun r hr ↦ ?_
  · refine ⟨⨆ x : Fin n → Bool,
        (QueryTree.leaf false : QueryTree (Fin n) Bool).errorProb
          (orQueryEnv p x) (noisyOrFun x),
      QueryTree.leaf false, fun _ ↦ by simpa using hm0, rfl⟩
  · rcases hr with ⟨T, hT, rfl⟩
    exact ⟨fun x ↦ T.errorProb (orQueryEnv p x) (noisyOrFun x),
      fun x ↦ T.errorProb_nonneg (orQueryEnv_mem_Icc hp0.le hp1.le x) _,
      fun x ↦ T.errorProb_le_one (orQueryEnv_mem_Icc hp0.le hp1.le x) _,
      noisyOr_lower_bound_tree T hp0 hp12 (hT (orZeroVec n)), rfl⟩

/-- **Theorem 2.1 (Explicit Minimax Formulation for `RandSeqPolicy`)**:
for $n \ge 1$, $p \in (0, 1/2)$, and query budget $m \ge 0$, letting $S$ be the set of worst-case
error probabilities
$\sup_{\mathbf{x} \in \{0, 1\}^n} \mathbb{P}_{\mathbf{x}}^{\mathrm{pol}}(\hat{\mu} \neq
\mathsf{OR}(\mathbf{x}))$
over all unbounded randomized adaptive sequential policies `pol` with finite expected query count
at most $m$ on every $\mathbf{x} \in \{0, 1\}^n$, $S$ is nonempty and bounded below, and
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{n}\right) \le \inf S.$$ -/
theorem noisyOr_minimax_lower_bound_seq {n : ℕ} [NeZero n] {p m : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hm0 : 0 ≤ m) :
    let S : Set ℝ :=
      {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (pol : RandSeqPolicy Ω (Fin n) Bool),
        (∀ x : Fin n → Bool,
          pol.ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
          pol.expectedTotalQueries (orQueryEnv p x) ≤ m) ∧
          r = ⨆ x : Fin n → Bool, pol.errorProb (orQueryEnv p x) (noisyOrFun x)}
    S.Nonempty ∧ BddBelow S ∧
      (1 / 4) * Real.exp (-(m * bscKL p / (n : ℝ))) ≤ sInf S := by
  intro S
  have hp1 : p < 1 := by linarith
  refine or_minimax_sInf_lower_of_set (orZeroVec n) ?_ fun r hr ↦ ?_
  · let s0 : SeqStrategy (Fin n) Bool := ⟨fun _ ↦ Sum.inr false⟩
    let pol0 : RandSeqPolicy (Fin 2) (Fin n) Bool :=
      { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
          (by simp [ENNReal.mul_inv_cancel])).toMeasure
        isProb := PMF.toMeasure.isProbabilityMeasure _
        strategy := fun _ ↦ s0
        measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
    refine ⟨⨆ x : Fin n → Bool, pol0.errorProb (orQueryEnv p x) (noisyOrFun x),
      Fin 2, inferInstance, pol0, fun x ↦ ?_, rfl⟩
    have henn : pol0.ennrealExpectedTotalQueries (orQueryEnv p x) =
        (RandSeqPolicy.deterministic s0).ennrealExpectedTotalQueries (orQueryEnv p x) := by
      rw [RandSeqPolicy.ennrealExpectedTotalQueries_def]
      dsimp only [pol0]
      rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one,
        RandSeqPolicy.deterministic_ennrealExpectedTotalQueries]
    have hq := or_constSeqStrategy_expectedTotalQueries (Q := Fin n) false (orQueryEnv p x)
      (orQueryEnv_mem_Icc hp0.le hp1.le x)
    refine ⟨by rw [henn, hq.left]; exact ENNReal.zero_ne_top, ?_⟩
    rw [RandSeqPolicy.expectedTotalQueries_def, henn,
      ← RandSeqPolicy.expectedTotalQueries_def, hq.right]
    exact hm0
  · rcases hr with ⟨Ω, _, pol, hpol, rfl⟩
    exact ⟨fun x ↦ pol.errorProb (orQueryEnv p x) (noisyOrFun x),
      fun x ↦ pol.errorProb_nonneg (orQueryEnv_mem_Icc hp0.le hp1.le x) _,
      fun x ↦ pol.errorProb_le_one (orQueryEnv p x) _,
      noisyOr_lower_bound_seq_of_all pol hp0 hp12 (fun x ↦ (hpol x).left)
        (fun x ↦ (hpol x).right),
      rfl⟩

/-- Deterministic sequential strategy for $n = 1$ noisy $\mathsf{OR}$: queries bit $0$ once and
outputs the observed bit (`true` or `false`). -/
def singleBitSeq : SeqStrategy (Fin 1) Bool where
  step
    | [] => Sum.inl 0
    | (_, false) :: _ => Sum.inr false
    | (_, true) :: _ => Sum.inr true

/-- Definitional unfolding of `singleBitSeq.step` at the empty history. -/
@[simp, grind =]
theorem singleBitSeq_step_nil :
    singleBitSeq.step [] = Sum.inl 0 := (rfl)

/-- Definitional unfolding of `singleBitSeq.step` after a `false` response. -/
@[simp, grind =]
theorem singleBitSeq_step_cons_false (q : Fin 1) (hist : List (Fin 1 × Bool)) :
    singleBitSeq.step ((q, false) :: hist) = Sum.inr false := (rfl)

/-- Definitional unfolding of `singleBitSeq.step` after a `true` response. -/
@[simp, grind =]
theorem singleBitSeq_step_cons_true (q : Fin 1) (hist : List (Fin 1 × Bool)) :
    singleBitSeq.step ((q, true) :: hist) = Sum.inr true := (rfl)

/-- For every horizon $k + 2 \ge 2$, `singleBitSeq.evalTree (k + 2)` stabilizes to the
single-query tree `node 0 (leaf (some false)) (leaf (some true))`. -/
theorem singleBitSeq_evalTree_succ_succ (k : ℕ) :
    singleBitSeq.evalTree (k + 2) =
      QueryTree.node 0 (QueryTree.leaf (some false)) (QueryTree.leaf (some true)) := by
  rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ, singleBitSeq_step_nil]
  simp only [List.nil_append, SeqStrategy.evalTreeAux_succ, singleBitSeq_step_cons_false,
    singleBitSeq_step_cons_true]

/-- `RandSeqPolicy.deterministic singleBitSeq` makes finite expected total queries equal to $1$
under every query environment $\nu : \mathrm{Fin}\ 1 \to [0, 1]$. -/
theorem singleBitSeq_expectedTotalQueries {ν : Fin 1 → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    (RandSeqPolicy.deterministic singleBitSeq).ennrealExpectedTotalQueries ν = 1 ∧
    (RandSeqPolicy.deterministic singleBitSeq).expectedTotalQueries ν = 1 := by
  have htend :
      Tendsto (fun k : ℕ ↦ (singleBitSeq.evalTree k).expectedTotalQueries ν)
        atTop (nhds 1) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [singleBitSeq_evalTree_succ_succ, QueryTree.expectedTotalQueries_node,
      QueryTree.expectedTotalQueries_leaf, QueryTree.expectedTotalQueries_leaf]
    ring
  rw [RandSeqPolicy.deterministic_ennrealExpectedTotalQueries,
    RandSeqPolicy.deterministic_expectedTotalQueries,
    singleBitSeq.ennrealExpectedTotalQueries_eq_of_tendsto hν htend,
    singleBitSeq.expectedTotalQueries_eq_of_tendsto hν zero_le_one htend]
  norm_num

/-- On every length-$1$ bit vector $x : \mathrm{Fin}\ 1 \to \mathrm{Bool}$ and $p \in [0, 1]$,
`RandSeqPolicy.deterministic singleBitSeq` has exact error probability $p$ against
`noisyOrFun x`. -/
theorem singleBitSeq_errorProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin 1 → Bool) :
    (RandSeqPolicy.deterministic singleBitSeq).errorProb (orQueryEnv p x) (noisyOrFun x) = p := by
  have hν : ∀ q : Fin 1, orQueryEnv p x q ∈ Set.Icc 0 1 := orQueryEnv_mem_Icc hp0 hp1 x
  have htree :
      Tendsto
        (fun k : ℕ ↦
          (singleBitSeq.evalTree k).errorProb (orQueryEnv p x) (some (noisyOrFun x)))
        atTop (nhds p) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [singleBitSeq_evalTree_succ_succ, QueryTree.errorProb_node, QueryTree.errorProb_leaf,
      QueryTree.errorProb_leaf, orQueryEnv_apply]
    have hor : noisyOrFun x = x 0 := by
      cases hx0 : x 0
      · rw [noisyOrFun_eq_false_iff]; intro i; fin_cases i; exact hx0
      · rw [noisyOrFun_eq_true_iff]; exact ⟨0, hx0⟩
    rw [hor]
    by_cases hx0 : x 0 = true <;> simp [hx0]
  have heq := tendsto_nhds_unique (singleBitSeq.tendsto_evalTree_errorProb hν (noisyOrFun x)) htree
  rw [RandSeqPolicy.deterministic_errorProb, heq]

/-- Deterministic sequential strategy for $n = 2$ noisy $\mathsf{OR}$: queries bit $0$; if `true`,
immediately outputs `true`, otherwise queries bit $1$ and outputs its observed response. -/
def twoBitOrSeq : SeqStrategy (Fin 2) Bool where
  step
    | [] => Sum.inl 0
    | [(0, false)] => Sum.inl 1
    | [(0, true)] => Sum.inr true
    | [_, (_, b)] => Sum.inr b
    | _ => Sum.inr false

private lemma twoBitOrSeq_evalTree_add_three (k : ℕ) :
    twoBitOrSeq.evalTree (k + 3) =
      QueryTree.node 0
        (QueryTree.node 1 (QueryTree.leaf (some false)) (QueryTree.leaf (some true)))
        (QueryTree.leaf (some true)) := by
  rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ]
  have h0 : twoBitOrSeq.step [] = Sum.inl 0 := rfl
  have h1 : twoBitOrSeq.step [(0, false)] = Sum.inl 1 := rfl
  have h2 : twoBitOrSeq.step [(0, true)] = Sum.inr true := rfl
  have h3 : twoBitOrSeq.step [(0, false), (1, false)] = Sum.inr false := rfl
  have h4 : twoBitOrSeq.step [(0, false), (1, true)] = Sum.inr true := rfl
  rw [h0]
  simp only [List.nil_append, SeqStrategy.evalTreeAux_succ, h1, h2, List.cons_append, h3, h4]

private lemma twoBitOrSeq_expectedTotalQueries {ν : Fin 2 → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    (RandSeqPolicy.deterministic twoBitOrSeq).ennrealExpectedTotalQueries ν ≠ ⊤ ∧
    (RandSeqPolicy.deterministic twoBitOrSeq).expectedTotalQueries ν ≤ 2 := by
  have htend :
      Tendsto (fun k : ℕ ↦ (twoBitOrSeq.evalTree k).expectedTotalQueries ν)
        atTop (nhds (2 - ν 0)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 3) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [twoBitOrSeq_evalTree_add_three, QueryTree.expectedTotalQueries_node,
      QueryTree.expectedTotalQueries_node, QueryTree.expectedTotalQueries_leaf,
      QueryTree.expectedTotalQueries_leaf]
    ring
  rw [RandSeqPolicy.deterministic_ennrealExpectedTotalQueries,
    RandSeqPolicy.deterministic_expectedTotalQueries,
    twoBitOrSeq.ennrealExpectedTotalQueries_eq_of_tendsto hν htend,
    twoBitOrSeq.expectedTotalQueries_eq_of_tendsto hν (sub_nonneg.mpr (by linarith [(hν 0).right]))
      htend]
  exact ⟨ENNReal.ofReal_ne_top, by linarith [(hν 0).left]⟩

private lemma twoBitOrSeq_errorProb_le {x : Fin 2 → Bool} :
    (RandSeqPolicy.deterministic twoBitOrSeq).errorProb (orQueryEnv (1 / 16) x) (noisyOrFun x) ≤
      1 / 8 ∧
    (x = orZeroVec 2 →
      (RandSeqPolicy.deterministic twoBitOrSeq).errorProb (orQueryEnv (1 / 16) x) (noisyOrFun x) =
        31 / 256) := by
  have hp0 : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have hp1 : (1 / 16 : ℝ) ≤ 1 := by norm_num
  have hν : ∀ q : Fin 2, orQueryEnv (1 / 16) x q ∈ Set.Icc 0 1 :=
    orQueryEnv_mem_Icc hp0 hp1 x
  set e : ℝ :=
    1 - (((if x 0 then (15 / 16 : ℝ) else 1 / 16) *
        (if noisyOrFun x = true then 1 else 0)) +
      (1 - (if x 0 then (15 / 16 : ℝ) else 1 / 16)) *
        ((if x 1 then (15 / 16 : ℝ) else 1 / 16) * (if noisyOrFun x = true then 1 else 0) +
          (1 - (if x 1 then (15 / 16 : ℝ) else 1 / 16)) *
            (if noisyOrFun x = false then 1 else 0)))
  have htree :
      Tendsto
        (fun k : ℕ ↦
          (twoBitOrSeq.evalTree k).errorProb (orQueryEnv (1 / 16) x) (some (noisyOrFun x)))
        atTop (nhds e) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 3) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [twoBitOrSeq_evalTree_add_three, QueryTree.errorProb_node, QueryTree.errorProb_node,
      QueryTree.errorProb_leaf, QueryTree.errorProb_leaf,
      orQueryEnv_apply, orQueryEnv_apply]
    by_cases hx0 : x 0 = true <;> by_cases hx1 : x 1 = true <;> cases hor : noisyOrFun x <;>
      · simp only [e, hx0, hx1, hor, Bool.false_eq_true, ↓reduceIte]; norm_num
  have heq := tendsto_nhds_unique (twoBitOrSeq.tendsto_evalTree_errorProb hν (noisyOrFun x)) htree
  rw [RandSeqPolicy.deterministic_errorProb, heq]
  cases hx0 : x 0 <;> cases hx1 : x 1
  · have hor : noisyOrFun x = false := by
      rw [noisyOrFun_eq_false_iff]; intro i; fin_cases i <;> simp [hx0, hx1]
    simp only [e, hx0, hx1, hor, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by norm_num, fun _ ↦ by norm_num⟩
  · have hor : noisyOrFun x = true := by rw [noisyOrFun_eq_true_iff]; exact ⟨1, hx1⟩
    simp only [e, hx0, hx1, hor, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by norm_num, fun h0 ↦ by have := congrFun h0 1; simp [hx1] at this⟩
  · have hor : noisyOrFun x = true := by rw [noisyOrFun_eq_true_iff]; exact ⟨0, hx0⟩
    simp only [e, hx0, hx1, hor, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by norm_num, fun h0 ↦ by have := congrFun h0 0; simp [hx0] at this⟩
  · have hor : noisyOrFun x = true := by rw [noisyOrFun_eq_true_iff]; exact ⟨0, hx0⟩
    simp only [e, hx0, hx1, hor, ↓reduceIte]
    exact ⟨by norm_num, fun h0 ↦ by have := congrFun h0 0; simp [hx0] at this⟩

/-- **Intended-domain non-vacuity witness for `RandSeqPolicy` Theorem 2.1 bounds**:
at $n = 2$, $p = 1/16$, $\delta = 1/8$, $m = 2$, a uniform `Fin 2` `RandSeqPolicy` executing
`twoBitOrSeq` simultaneously inhabits all hypotheses of `noisyOr_lower_bound_seq_of_all`,
`noisyOr_query_complexity_lower_bound_seq`, `noisyOr_ennreal_query_complexity_lower_bound_seq`,
and `noisyOr_minimax_lower_bound_seq`, satisfying both Theorem 2.1 bounds strictly. -/
theorem exists_randSeqPolicy_thm_or_lower_witness :
    let n : ℕ := 2
    let pol : RandSeqPolicy (Fin 2) (Fin n) Bool :=
      { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
          (by simp [ENNReal.mul_inv_cancel])).toMeasure
        isProb := PMF.toMeasure.isProbabilityMeasure _
        strategy := fun _ ↦ twoBitOrSeq
        measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
    let p : ℝ := 1 / 16
    let δ : ℝ := 1 / 8
    let m : ℝ := 2
    1 ≤ n ∧ 0 < p ∧ p < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (∀ x : Fin n → Bool,
        pol.ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
        pol.expectedTotalQueries (orQueryEnv p x) ≤ m ∧
        pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ) ∧
      ((1 / 4 : ℝ) * Real.exp (-(m * bscKL p / (n : ℝ))) <
        pol.errorProb (orQueryEnv p (orZeroVec n)) (noisyOrFun (orZeroVec n))) ∧
      ((n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p < m) := by
  dsimp only
  set pol : RandSeqPolicy (Fin 2) (Fin 2) Bool :=
    { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
        (by simp [ENNReal.mul_inv_cancel])).toMeasure
      isProb := PMF.toMeasure.isProbabilityMeasure _
      strategy := fun _ ↦ twoBitOrSeq
      measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
  have henn (ν : Fin 2 → ℝ) : pol.ennrealExpectedTotalQueries ν =
      (RandSeqPolicy.deterministic twoBitOrSeq).ennrealExpectedTotalQueries ν := by
    rw [RandSeqPolicy.ennrealExpectedTotalQueries_def]
    dsimp only [pol]
    rw [lintegral_const, measure_univ, mul_one,
      RandSeqPolicy.deterministic_ennrealExpectedTotalQueries]
  have herr_eq (ν : Fin 2 → ℝ) (a : Bool) : pol.errorProb ν a =
      (RandSeqPolicy.deterministic twoBitOrSeq).errorProb ν a := by
    rw [RandSeqPolicy.errorProb_def, RandSeqPolicy.outputProb_def,
      RandSeqPolicy.ennrealOutputProb_def]
    dsimp only [pol]
    rw [lintegral_const, measure_univ, mul_one, ← RandSeqPolicy.deterministic_ennrealOutputProb,
      ← RandSeqPolicy.outputProb_def, ← RandSeqPolicy.errorProb_def]
  have hp0 : (0 : ℝ) < 1 / 16 := by norm_num
  have hp12 : (1 / 16 : ℝ) < 1 / 2 := by norm_num
  have hkl_val : bscKL (1 / 16) = (7 / 8) * Real.log 15 := by rw [bscKL_def]; norm_num
  have hpow4 : Real.log ((4 : ℝ) ^ (8 : ℕ)) < Real.log ((15 : ℝ) ^ (7 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow4
  have hneg_lt : -(2 * bscKL (1 / 16) / (2 : ℝ)) < Real.log (1 / 4 : ℝ) := by
    rw [one_div (4 : ℝ), Real.log_inv, hkl_val]
    push_cast at hpow4
    linarith
  have hexp_lt : (1 / 4 : ℝ) * Real.exp (-(2 * bscKL (1 / 16) / (2 : ℝ))) < 31 / 256 := by
    have hexp : Real.exp (-(2 * bscKL (1 / 16) / (2 : ℝ))) < 1 / 4 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
      exact Real.exp_lt_exp.mpr hneg_lt
    linarith
  have hpow2 : Real.log ((2 : ℝ) ^ (8 : ℕ)) < Real.log ((15 : ℝ) ^ (7 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow2
  have hlog2_lt : Real.log (1 / (4 * (1 / 8 : ℝ))) < bscKL (1 / 16) := by
    rw [show (1 / (4 * (1 / 8 : ℝ))) = (2 : ℝ) by norm_num, hkl_val]
    push_cast at hpow2
    linarith
  refine ⟨by decide, hp0, hp12, by norm_num, by norm_num, fun x ↦ ?_, ?_, ?_⟩
  · have hq := twoBitOrSeq_expectedTotalQueries (orQueryEnv_mem_Icc hp0.le (by linarith) x)
    refine ⟨?_, ?_, ?_⟩
    · rw [henn]; exact hq.left
    · rw [RandSeqPolicy.expectedTotalQueries_def, henn, ← RandSeqPolicy.expectedTotalQueries_def]
      exact hq.right
    · rw [herr_eq]; exact (twoBitOrSeq_errorProb_le (x := x)).left
  · rw [herr_eq, (twoBitOrSeq_errorProb_le (x := orZeroVec 2)).right rfl]
    exact hexp_lt
  · rw [div_lt_iff₀ (bscKL_pos hp0 hp12)]
    linarith

end Papers.arxiv_2309_03986
