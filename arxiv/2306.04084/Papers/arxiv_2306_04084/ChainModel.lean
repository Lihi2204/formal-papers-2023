module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v1),
https://arxiv.org/abs/2306.04084v1. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_04084.DagProblem
public import Papers.arxiv_2306_04084.WishartModel

/-!
# Chain Log-Determinant Model `(3)` and Equivalence with Rooted DAG Problem `(4)`

Formalization of the chain log-determinant optimization problem `\eqref{form2}` (Section 2.2,
lines 329–338) and its complete equivalence with the rooted DAG problem `\eqref{prob:form1}`
specialized to the chain digraph `0 → 1 → ⋯ → n` (Section 3, line 364) of Naoki Marumo, Takeru
Matsuda, and Yuto Miyatake, *Modelling the discretization error of initial value problems using the
Wishart distribution* (`arXiv:2306.04084v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

- **Chain digraph**: `chainDigraph`, `chainDigraph_adj`, `isRootedDag_chainDigraph`.
- **Chain optimization problem `(3)` & `Sigma`-model equivalence**: `chainPrimalFeasible`,
  `chainPrimalFeasible_iff_succ`, `posDef_of_chainPrimalFeasible`, `chainPrimalObj`,
  `chainPrimalObj_eq_log_det_add_trace_inv`,
  `chainPrimalObj_add_eq_sum_log_det_add_errorAwareQmlObjective`,
  `exp_neg_half_chainPrimalSummand_eq_wishartLikelihoodFactor`, `chainPrimalFeasible_add_iff`,
  `chainPrimal_iff_sigmaModel`, `isLeast_chainPrimalObj_iff_sigmaModel`.
- **`(3) ↔ (4)` specialization bridge & uniqueness**: `dagPrimalFeasible_chainDigraph_iff`,
  `dagPrimalFeasible_chainDigraph_finCases_iff`, `dagPrimalObj_chainDigraph_eq`,
  `isMinOn_chainPrimalObj_iff_dagPrimalObj`, `isLeast_chainPrimalObj_iff_dagPrimalObj`,
  `chainPrimal_iff_dagPrimal`, `eq_of_isMinOn_chainPrimalObj`, `chainPrimal_finTwo_witness`.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2306.04084v1`):
  - Lines 329–338: `chainPrimalFeasible`, `posDef_of_chainPrimalFeasible`,
    `chainPrimalObj`, `exp_neg_half_chainPrimalSummand_eq_wishartLikelihoodFactor`,
    `chainPrimal_iff_sigmaModel`, `isLeast_chainPrimalObj_iff_sigmaModel`.
  - Lines 343–364 ( generalizing `\eqref{form2}`): `chainDigraph`,
    `isRootedDag_chainDigraph`, `dagPrimalFeasible_chainDigraph_iff`,
    `isMinOn_chainPrimalObj_iff_dagPrimalObj`, `isLeast_chainPrimalObj_iff_dagPrimalObj`,
    `chainPrimal_iff_dagPrimal`, `eq_of_isMinOn_chainPrimalObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open Finset
open scoped MatrixOrder

/-! ### Chain Digraph `0 → 1 → ⋯ → n` -/

section ChainDigraph

/-- The directed chain digraph `0 → 1 → ⋯ → n` on `Fin (n + 1)`. -/
def chainDigraph (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj u v := u.1 + 1 = v.1

/-- Definitional unfolding of `chainDigraph`. -/
theorem chainDigraph_def (n : ℕ) :
    chainDigraph n = ⟨fun u v ↦ u.1 + 1 = v.1⟩ :=
  (rfl)

/-- Adjacency characterization for `chainDigraph`. -/
@[simp, grind =]
theorem chainDigraph_adj (n : ℕ) (u v : Fin (n + 1)) :
    (chainDigraph n).Adj u v ↔ u.1 + 1 = v.1 :=
  .rfl

/-- The chain digraph `0 → 1 → ⋯ → n` is a rooted DAG on `Fin (n + 1)`. -/
theorem isRootedDag_chainDigraph (n : ℕ) : IsRootedDag (chainDigraph n) := by
  rw [isRootedDag_iff]
  refine ⟨?_, ?_⟩
  · exact Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v h ↦ Fin.lt_def.mpr (by rw [chainDigraph_adj] at h; omega)⟩
  · intro v
    induction v using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail (by simp)

end ChainDigraph

/-! ### Chain Log-Determinant Optimization Problem `(3)` -/

section ChainOptimization

/-- Feasibility predicate for the chain covariance optimization problem `(3)`: each `Q i` is
positive semidefinite and `Γ ⪯ Q₀ ⪯ Q₁ ⪯ ⋯ ⪯ Q_{n-1}`. -/
def chainPrimalFeasible {p n : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin n → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∀ i, (Q i).PosSemidef) ∧ (∀ i : Fin n, Γ ≤ Q i) ∧ (∀ i j : Fin n, i ≤ j → Q i ≤ Q j)

/-- Definitional unfolding of `chainPrimalFeasible`. -/
theorem chainPrimalFeasible_def {p n : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    chainPrimalFeasible Γ Q =
      ((∀ i, (Q i).PosSemidef) ∧ (∀ i : Fin n, Γ ≤ Q i) ∧ (∀ i j : Fin n, i ≤ j → Q i ≤ Q j)) :=
  (rfl)

/-- Characterization of `chainPrimalFeasible`. -/
@[simp, grind =]
theorem chainPrimalFeasible_iff {p n : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    chainPrimalFeasible Γ Q ↔
      (∀ i, (Q i).PosSemidef) ∧ (∀ i : Fin n, Γ ≤ Q i) ∧ (∀ i j : Fin n, i ≤ j → Q i ≤ Q j) :=
  Iff.rfl

private lemma le_of_val_add_eq {p n : ℕ} {Q : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hsucc : ∀ (i : Fin n) (hi : i.1 + 1 < n), Q i ≤ Q ⟨i.1 + 1, hi⟩) :
    ∀ (d : ℕ) (i j : Fin n), j.1 = i.1 + d → Q i ≤ Q j
  | 0, i, j, hij => by
    have hij' : i = j := Fin.ext (by omega)
    subst hij'
    exact le_rfl
  | d + 1, i, j, hij => by
    have hm_lt : i.1 + d < n := by omega
    have hmj_lt : (Fin.mk (i.1 + d) hm_lt : Fin n).1 + 1 < n := by
      simpa using (by omega : i.1 + d + 1 < n)
    have him : Q i ≤ Q (Fin.mk (i.1 + d) hm_lt) :=
      le_of_val_add_eq hsucc d i (Fin.mk (i.1 + d) hm_lt) rfl
    have hmj : Q (Fin.mk (i.1 + d) hm_lt) ≤ Q j := by
      have h := hsucc (Fin.mk (i.1 + d) hm_lt) hmj_lt
      have heq : (Fin.mk ((Fin.mk (i.1 + d) hm_lt : Fin n).1 + 1) hmj_lt : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      rwa [heq] at h
    exact him.trans hmj

/-- Adjacent-step characterization of `chainPrimalFeasible`: `Γ ⪯ Q₀ ⪯ Q₁ ⪯ ⋯ ⪯ Q_{n-1}` is
equivalent to `Γ ⪯ Q₀` (when `0 < n`) together with `Qᵢ ⪯ Q_{i+1}` for all `i + 1 < n`. -/
theorem chainPrimalFeasible_iff_succ {p n : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    chainPrimalFeasible Γ Q ↔
      (∀ i, (Q i).PosSemidef) ∧ (∀ hn : 0 < n, Γ ≤ Q (Fin.mk 0 hn)) ∧
        ∀ (i : Fin n) (hi : i.1 + 1 < n), Q i ≤ Q ⟨i.1 + 1, hi⟩ := by
  constructor
  · rintro ⟨hpsd, hΓ, hmono⟩
    exact ⟨hpsd, fun hn ↦ hΓ (Fin.mk 0 hn), fun i hi ↦ hmono i ⟨i.1 + 1, hi⟩ (Nat.le_succ i.1)⟩
  · rintro ⟨hpsd, h0, hsucc⟩
    have hmono : ∀ i j : Fin n, i ≤ j → Q i ≤ Q j := fun i j hij ↦
      le_of_val_add_eq hsucc (j.1 - i.1) i j (by omega)
    refine ⟨hpsd, fun i ↦ ?_, hmono⟩
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    exact (h0 hn).trans (hmono (Fin.mk 0 hn) i (Nat.zero_le i.1))

/-- If `Γ` is positive definite and `Q` is chain-feasible (`Γ ⪯ Q₀ ⪯ ⋯ ⪯ Q_{n-1}`), then every
matrix `Q i` is positive definite (and hence invertible). -/
theorem posDef_of_chainPrimalFeasible {p n : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    {Q : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (hQ : chainPrimalFeasible Γ Q) (i : Fin n) :
    (Q i).PosDef := by
  have hle : (Q i - Γ).PosSemidef := Matrix.le_iff.mp (hQ.2.1 i)
  simpa only [add_sub_cancel] using hΓ.add_posSemidef hle

/-- Objective function of the chain covariance optimization problem `(3)`:
`∑ i, k i * (-Real.log (Q i)⁻¹.det + (S i * (Q i)⁻¹).trace)`. -/
def chainPrimalObj {p n : ℕ} (k : Fin n → ℕ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin n → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, (k i : ℝ) * (-Real.log (Q i)⁻¹.det + (S i * (Q i)⁻¹).trace)

/-- Definitional unfolding of `chainPrimalObj`. -/
theorem chainPrimalObj_def {p n : ℕ} (k : Fin n → ℕ)
    (S Q : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    chainPrimalObj k S Q =
      ∑ i : Fin n, (k i : ℝ) * (-Real.log (Q i)⁻¹.det + (S i * (Q i)⁻¹).trace) :=
  (rfl)

/-- Since `-Real.log (Q i)⁻¹.det = Real.log (Q i).det`, `chainPrimalObj k S Q` equals
`∑ i, k i * (Real.log (Q i).det + (S i * (Q i)⁻¹).trace)`. -/
theorem chainPrimalObj_eq_log_det_add_trace_inv {p n : ℕ} (k : Fin n → ℕ)
    (S Q : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    chainPrimalObj k S Q =
      ∑ i : Fin n, (k i : ℝ) * (Real.log (Q i).det + (S i * (Q i)⁻¹).trace) := by
  rw [chainPrimalObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, neg_neg]

/-- Link between the chain primal objective at `Q i = Γ + SigmaBlock i` and the error-aware QML
objective when `S i` is the block sample second moment of the model residuals. -/
theorem chainPrimalObj_add_eq_sum_log_det_add_errorAwareQmlObjective {V Θ : Type*} {n p : ℕ}
    [AddCommGroup V] [Module ℝ V] (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (y : Fin (∑ i, k i) → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin (∑ i, k i) → V) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    chainPrimalObj k
        (fun i : Fin n ↦ blockSampleSecondMoment (fun j : Fin (k i) ↦
          y (finSigmaFinEquiv ⟨i, j⟩) - O (approxS θ (finSigmaFinEquiv ⟨i, j⟩))))
        (fun i ↦ Γ + SigmaBlock i) =
      (∑ i : Fin n, (k i : ℝ) * Real.log (Γ + SigmaBlock i).det) +
        errorAwareQmlObjective y O approxS Γ
          (fun r ↦ SigmaBlock (finSigmaFinEquiv.symm r).1) θ := by
  rw [chainPrimalObj_eq_log_det_add_trace_inv,
    errorAwareQmlObjective_eq_sum_trace_blockSampleSecondMoment k hk]
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- For positive definite `Q` and nonempty block `ξ` of size `m`, the exponential of `-m / 2`
times the block summand `-Real.log Q⁻¹.det + (S * Q⁻¹).trace` equals the Gaussian/Wishart
likelihood factor `Real.exp (-Matrix.trace (Q⁻¹ * blockGramSum ξ) / 2) / Q.det ^ (m / 2)`. -/
theorem exp_neg_half_chainPrimalSummand_eq_wishartLikelihoodFactor {p m : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    (ξ : Fin m → EuclideanSpace ℝ (Fin p)) (hm : 0 < m) :
    Real.exp (-((m : ℝ) / 2) *
        (-Real.log Q⁻¹.det + (blockSampleSecondMoment ξ * Q⁻¹).trace)) =
      Real.exp (-Matrix.trace (Q⁻¹ * (blockGramSum ξ : Matrix (Fin p) (Fin p) ℝ)) / 2) /
        Q.det ^ ((m : ℝ) / 2) := by
  have hlog : -Real.log Q⁻¹.det = Real.log Q.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, neg_neg]
  have htr : (m : ℝ) * (blockSampleSecondMoment ξ * Q⁻¹).trace =
      Matrix.trace (Q⁻¹ * (blockGramSum ξ : Matrix (Fin p) (Fin p) ℝ)) := by
    rw [coe_blockGramSum_eq_nsmul_blockSampleSecondMoment ξ hm, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_mul_comm]
    simp only [nsmul_eq_mul]
  have hsplit : -((m : ℝ) / 2) * (Real.log Q.det + (blockSampleSecondMoment ξ * Q⁻¹).trace) =
      (-((m : ℝ) / 2) * Real.log Q.det) +
        (-((m : ℝ) / 2) * (blockSampleSecondMoment ξ * Q⁻¹).trace) := by ring
  rw [hlog, hsplit, Real.exp_add]
  have hpow : Real.exp (-((m : ℝ) / 2) * Real.log Q.det) = (Q.det ^ ((m : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hQ.det_pos.le, Real.rpow_def_of_pos hQ.det_pos, mul_comm]
  have hexp_tr : Real.exp (-((m : ℝ) / 2) * (blockSampleSecondMoment ξ * Q⁻¹).trace) =
      Real.exp (-Matrix.trace (Q⁻¹ * (blockGramSum ξ : Matrix (Fin p) (Fin p) ℝ)) / 2) := by
    congr 1
    rw [← htr]
    ring
  rw [hpow, hexp_tr, mul_comm, ← div_eq_mul_inv]

/-- Under `Γ.PosSemidef`, shifting `SigmaBlock` by `Γ` (`Q i = Γ + SigmaBlock i`) is
chain-feasible if and only if `SigmaBlock` is block Loewner monotone
(`0 ⪯ SigmaBlock₀ ⪯ ⋯ ⪯ SigmaBlock_{n-1}`). -/
theorem chainPrimalFeasible_add_iff {p n : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosSemidef) (SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    chainPrimalFeasible Γ (fun i ↦ Γ + SigmaBlock i) ↔ IsBlockLoewnerMonotone SigmaBlock := by
  rw [chainPrimalFeasible_iff, isBlockLoewnerMonotone_iff]
  constructor
  · rintro ⟨_, hΓle, hmono⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa only [Matrix.le_iff, add_sub_cancel_left] using hΓle i
    · have h := hmono i j hij
      simpa only [Matrix.le_iff, add_sub_add_left_eq_sub] using h
  · rintro ⟨hpsd, hmono⟩
    refine ⟨fun i ↦ hΓ.add (hpsd i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa only [Matrix.le_iff, add_sub_cancel_left] using hpsd i
    · have h := hmono i j hij
      simpa only [Matrix.le_iff, add_sub_add_left_eq_sub] using h

/-- Under `Γ.PosSemidef`, `Q` is chain-feasible if and only if `fun i ↦ Q i - Γ` is block
Loewner monotone. -/
theorem chainPrimalFeasible_iff_isBlockLoewnerMonotone_sub {p n : ℕ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosSemidef)
    (Q : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    chainPrimalFeasible Γ Q ↔ IsBlockLoewnerMonotone (fun i ↦ Q i - Γ) := by
  have hQeq : (fun i ↦ Γ + (Q i - Γ)) = Q := funext fun i ↦ add_sub_cancel Γ (Q i)
  conv_lhs => rw [← hQeq]
  exact chainPrimalFeasible_add_iff hΓ (fun i ↦ Q i - Γ)

/-- Pointwise minimizer correspondence under `Q i = Γ + SigmaBlock i`: `SigmaBlock` minimizes
`SigmaB ↦ chainPrimalObj k S (fun i ↦ Γ + SigmaB i)` over block Loewner monotone covariances if
and only if `fun i ↦ Γ + SigmaBlock i` minimizes `chainPrimalObj k S` over chain-feasible
covariances. -/
theorem isMinOn_chainPrimalObj_add_iff {p n : ℕ} (k : Fin n → ℕ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosSemidef) (SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    IsMinOn (fun SigmaB ↦ chainPrimalObj k S (fun i ↦ Γ + SigmaB i))
      {SigmaB | IsBlockLoewnerMonotone SigmaB} SigmaBlock ↔
    IsMinOn (chainPrimalObj k S)
      {Q | chainPrimalFeasible Γ Q} (fun i ↦ Γ + SigmaBlock i) := by
  constructor
  · intro hmin Q hQ
    have hQ' : chainPrimalFeasible Γ Q := hQ
    have hQeq : (fun i ↦ Γ + (Q i - Γ)) = Q := funext fun i ↦ add_sub_cancel Γ (Q i)
    have hSigmaMem : IsBlockLoewnerMonotone (fun i ↦ Q i - Γ) :=
      (chainPrimalFeasible_iff_isBlockLoewnerMonotone_sub hΓ Q).mp hQ'
    have hle : chainPrimalObj k S (fun i ↦ Γ + SigmaBlock i) ≤
        chainPrimalObj k S (fun i ↦ Γ + (Q i - Γ)) := hmin hSigmaMem
    rwa [hQeq] at hle
  · intro hmin SigmaB hSigmaB
    exact hmin ((chainPrimalFeasible_add_iff hΓ SigmaB).mpr hSigmaB)

/-- Dual pointwise minimizer correspondence: `Q` minimizes `chainPrimalObj k S` over
chain-feasible covariances if and only if `fun i ↦ Q i - Γ` minimizes
`SigmaB ↦ chainPrimalObj k S (fun i ↦ Γ + SigmaB i)` over block Loewner monotone covariances. -/
theorem isMinOn_chainPrimalObj_iff_sub {p n : ℕ} (k : Fin n → ℕ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosSemidef) (Q : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    IsMinOn (chainPrimalObj k S) {Q' | chainPrimalFeasible Γ Q'} Q ↔
      IsMinOn (fun SigmaB ↦ chainPrimalObj k S (fun i ↦ Γ + SigmaB i))
        {SigmaB | IsBlockLoewnerMonotone SigmaB} (fun i ↦ Q i - Γ) := by
  have hQeq : (fun i ↦ Γ + (Q i - Γ)) = Q := funext fun i ↦ add_sub_cancel Γ (Q i)
  conv_lhs => rw [← hQeq]
  exact (isMinOn_chainPrimalObj_add_iff k S hΓ (fun i ↦ Q i - Γ)).symm

/-- **Equivalence of the chain `Q`-problem `(3)` and the block `Sigma`-model**: when `Γ.PosDef`,
minimizing `chainPrimalObj k S Q` subject to `chainPrimalFeasible Γ Q` is equivalent to
minimizing `chainPrimalObj k S (fun i ↦ Γ + SigmaBlock i)` subject to
`IsBlockLoewnerMonotone SigmaBlock`. -/
theorem chainPrimal_iff_sigmaModel {p n : ℕ} (k : Fin n → ℕ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) :
    (∃ SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ,
      IsBlockLoewnerMonotone SigmaBlock ∧
      IsMinOn (fun SigmaB ↦ chainPrimalObj k S (fun i ↦ Γ + SigmaB i))
        {SigmaB | IsBlockLoewnerMonotone SigmaB} SigmaBlock) ↔
    (∃ Q : Fin n → Matrix (Fin p) (Fin p) ℝ,
      chainPrimalFeasible Γ Q ∧
      IsMinOn (chainPrimalObj k S) {Q' | chainPrimalFeasible Γ Q'} Q) := by
  constructor
  · rintro ⟨SigmaBlock, hSigma, hmin⟩
    exact ⟨fun i ↦ Γ + SigmaBlock i,
      (chainPrimalFeasible_add_iff hΓ.posSemidef SigmaBlock).mpr hSigma,
      (isMinOn_chainPrimalObj_add_iff k S hΓ.posSemidef SigmaBlock).mp hmin⟩
  · rintro ⟨Q, hQ, hmin⟩
    exact ⟨fun i ↦ Q i - Γ,
      (chainPrimalFeasible_iff_isBlockLoewnerMonotone_sub hΓ.posSemidef Q).mp hQ,
      (isMinOn_chainPrimalObj_iff_sub k S hΓ.posSemidef Q).mp hmin⟩

/-- Equality of achieved minimum values (`IsLeast`) between the chain `Q`-problem `(3)` and the
block `Sigma`-model. -/
theorem isLeast_chainPrimalObj_iff_sigmaModel {p n : ℕ} (k : Fin n → ℕ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (v : ℝ) :
    IsLeast ((fun SigmaB ↦ chainPrimalObj k S (fun i ↦ Γ + SigmaB i)) ''
        {SigmaB | IsBlockLoewnerMonotone SigmaB}) v ↔
      IsLeast (chainPrimalObj k S '' {Q | chainPrimalFeasible Γ Q}) v := by
  have himg : ((fun SigmaB ↦ chainPrimalObj k S (fun i ↦ Γ + SigmaB i)) ''
      {SigmaB | IsBlockLoewnerMonotone SigmaB}) =
      (chainPrimalObj k S '' {Q | chainPrimalFeasible Γ Q}) := by
    ext y
    constructor
    · rintro ⟨SigmaB, hSigmaB, rfl⟩
      exact ⟨fun i ↦ Γ + SigmaB i,
        (chainPrimalFeasible_add_iff hΓ.posSemidef SigmaB).mpr hSigmaB, rfl⟩
    · rintro ⟨Q, hQ, rfl⟩
      have hQ' : chainPrimalFeasible Γ Q := hQ
      have hQeq : (fun i ↦ Γ + (Q i - Γ)) = Q := funext fun i ↦ add_sub_cancel Γ (Q i)
      refine ⟨fun i ↦ Q i - Γ,
        (chainPrimalFeasible_iff_isBlockLoewnerMonotone_sub hΓ.posSemidef Q).mp hQ',
        congrArg (chainPrimalObj k S) hQeq⟩
  rw [himg]

end ChainOptimization

/-! ### Full Bridge `(3) ↔ (4)`: Chain Specialization of Rooted DAG Problem `(4)` -/

section ChainSpecialization

/-- Specialization of DAG primal feasibility to `chainDigraph n`: `Q 0 = Γ`, each `Q i.succ` is
positive semidefinite, and `Γ ≤ Q 1 ≤ ⋯ ≤ Q n`. -/
theorem dagPrimalFeasible_chainDigraph_iff {p n : ℕ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosSemidef)
    {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} :
    dagPrimalFeasible (chainDigraph n) Γ Q ↔
      Q 0 = Γ ∧ (∀ i : Fin n, (Q i.succ).PosSemidef) ∧
        (∀ i : Fin n, Γ ≤ Q i.succ) ∧ (∀ i j : Fin n, i ≤ j → Q i.succ ≤ Q j.succ) := by
  rw [dagPrimalFeasible_iff]
  constructor
  · rintro ⟨hQ0, hQpsd, hQadj⟩
    have hΓle : ∀ i : Fin n, Γ ≤ Q i.succ := by
      rintro ⟨m, hm⟩
      induction m with
      | zero =>
        rw [← hQ0]
        exact hQadj 0 ⟨1, Nat.succ_lt_succ hm⟩ rfl
      | succ m ihm =>
        have hm' : m < n := Nat.lt_of_succ_lt hm
        exact le_trans (ihm hm')
          (hQadj ⟨m + 1, Nat.succ_lt_succ hm'⟩ ⟨m + 2, Nat.succ_lt_succ hm⟩ rfl)
    have hmono : ∀ i j : Fin n, i ≤ j → Q i.succ ≤ Q j.succ := by
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
      have hstep : ∀ (d : ℕ) (i j : Fin n), j.1 = i.1 + d → Q i.succ ≤ Q j.succ := by
        intro d
        induction d with
        | zero =>
          intro i j hij'
          have : i = j := Fin.ext (by omega)
          subst this
          exact le_rfl
        | succ d ihd =>
          intro i j hij'
          have hlt : i.1 + d < n := by have := j.isLt; omega
          let m : Fin n := ⟨i.1 + d, hlt⟩
          have hm1 : Q i.succ ≤ Q m.succ := ihd i m rfl
          have hm2 : Q m.succ ≤ Q j.succ :=
            hQadj m.succ j.succ (by simp [chainDigraph_adj, m, hij', add_assoc])
          exact le_trans hm1 hm2
      exact hstep d i j hd
    exact ⟨hQ0, fun i ↦ hQpsd i.succ, hΓle, hmono⟩
  · rintro ⟨hQ0, hQpsd, hΓle, hmono⟩
    refine ⟨hQ0, fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · cases v using Fin.cases with
      | zero => exact hQ0 ▸ hΓ
      | succ i => exact hQpsd i
    · rw [chainDigraph_adj] at huv
      have hv_ne : v ≠ 0 := Fin.ext_iff.not.mpr (by simp [← huv])
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv_ne
      cases u using Fin.cases with
      | zero =>
        have hpos : 0 < n := Nat.zero_lt_of_lt j.isLt
        have hj0 : j = ⟨0, hpos⟩ := Fin.ext (by simp at huv; omega)
        rw [hj0, hQ0]
        exact hΓle ⟨0, hpos⟩
      | succ i =>
        have hij : i ≤ j := Fin.le_def.mpr (by simp at huv; omega)
        exact hmono i j hij

/-- Under `Γ.PosSemidef`, prepending `Γ` at root `0` (`Fin.cases Γ Q`) is DAG-primal-feasible on
`chainDigraph n` if and only if `Q` is chain-primal-feasible. -/
theorem dagPrimalFeasible_chainDigraph_finCases_iff {p n : ℕ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosSemidef)
    (Q : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    dagPrimalFeasible (chainDigraph n) Γ (Fin.cases Γ Q) ↔ chainPrimalFeasible Γ Q := by
  rw [dagPrimalFeasible_chainDigraph_iff hΓ, chainPrimalFeasible_iff]
  simp

/-- The DAG primal objective `dagPrimalObj` with casted integer weights `(fun i ↦ (k i : ℝ))` on
any family `Q' : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ` equals `chainPrimalObj k S` evaluated on
the non-root slice `fun i ↦ Q' i.succ`. -/
theorem dagPrimalObj_eq_chainPrimalObj {p n : ℕ} (k : Fin n → ℕ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Q' : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :
    dagPrimalObj (fun i ↦ (k i : ℝ)) S Q' = chainPrimalObj k S (fun i ↦ Q' i.succ) := by
  rw [dagPrimalObj_def, chainPrimalObj_def]

/-- On `Fin.cases Γ Q`, the DAG primal objective `dagPrimalObj (fun i ↦ (k i : ℝ)) S` equals
`chainPrimalObj k S Q`. -/
theorem dagPrimalObj_chainDigraph_eq {p n : ℕ} (k : Fin n → ℕ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    dagPrimalObj (fun i ↦ (k i : ℝ)) S (Fin.cases Γ Q) = chainPrimalObj k S Q := by
  rw [dagPrimalObj_eq_chainPrimalObj]
  rfl

/-- Pointwise optimality equivalence between `(3)` (`chainPrimalObj`) and `(4)` (`dagPrimalObj` on
`chainDigraph n`). -/
theorem isMinOn_chainPrimalObj_iff_dagPrimalObj {p n : ℕ} {k : Fin n → ℕ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosSemidef)
    (QHat : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    IsMinOn (chainPrimalObj k S) {Q | chainPrimalFeasible Γ Q} QHat ↔
      IsMinOn (dagPrimalObj (fun i ↦ (k i : ℝ)) S)
        {Q' | dagPrimalFeasible (chainDigraph n) Γ Q'} (Fin.cases Γ QHat) := by
  constructor
  · intro hmin Q' hQ'
    have hslice : chainPrimalFeasible Γ (fun i ↦ Q' i.succ) := by
      have h' := (dagPrimalFeasible_chainDigraph_iff hΓ).mp hQ'
      exact ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩
    change dagPrimalObj (fun i ↦ (k i : ℝ)) S (Fin.cases Γ QHat) ≤
      dagPrimalObj (fun i ↦ (k i : ℝ)) S Q'
    rw [dagPrimalObj_chainDigraph_eq, dagPrimalObj_eq_chainPrimalObj]
    exact hmin hslice
  · intro hmin Q hQ
    have hQ' : dagPrimalFeasible (chainDigraph n) Γ (Fin.cases Γ Q) :=
      (dagPrimalFeasible_chainDigraph_finCases_iff hΓ Q).mpr hQ
    have hle := hmin hQ'
    change dagPrimalObj (fun i ↦ (k i : ℝ)) S (Fin.cases Γ QHat) ≤
      dagPrimalObj (fun i ↦ (k i : ℝ)) S (Fin.cases Γ Q) at hle
    rwa [dagPrimalObj_chainDigraph_eq, dagPrimalObj_chainDigraph_eq] at hle

/-- Equality of achieved minimum values (`IsLeast`) between the chain problem `(3)` and the DAG
problem `(4)` specialized to `chainDigraph n`. -/
theorem isLeast_chainPrimalObj_iff_dagPrimalObj {p n : ℕ} (k : Fin n → ℕ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosSemidef)
    (v : ℝ) :
    IsLeast (chainPrimalObj k S '' {Q | chainPrimalFeasible Γ Q}) v ↔
      IsLeast (dagPrimalObj (fun i ↦ (k i : ℝ)) S ''
        {Q' | dagPrimalFeasible (chainDigraph n) Γ Q'}) v := by
  have himg : (chainPrimalObj k S '' {Q | chainPrimalFeasible Γ Q}) =
      (dagPrimalObj (fun i ↦ (k i : ℝ)) S '' {Q' | dagPrimalFeasible (chainDigraph n) Γ Q'}) := by
    ext y
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact ⟨Fin.cases Γ Q, (dagPrimalFeasible_chainDigraph_finCases_iff hΓ Q).mpr hQ,
        dagPrimalObj_chainDigraph_eq k S Γ Q⟩
    · rintro ⟨Q', hQ', rfl⟩
      have h' := (dagPrimalFeasible_chainDigraph_iff hΓ).mp hQ'
      exact ⟨fun i ↦ Q' i.succ, ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩,
        (dagPrimalObj_eq_chainPrimalObj k S Q').symm⟩
  rw [himg]

/-- Existence of a minimizer in `(3)` is equivalent to existence of a minimizer in `(4)` on
`chainDigraph n`. -/
theorem chainPrimal_iff_dagPrimal {p n : ℕ} (k : Fin n → ℕ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosSemidef) :
    (∃ Q : Fin n → Matrix (Fin p) (Fin p) ℝ,
      chainPrimalFeasible Γ Q ∧ IsMinOn (chainPrimalObj k S) {Q' | chainPrimalFeasible Γ Q'} Q) ↔
    (∃ Q' : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ,
      dagPrimalFeasible (chainDigraph n) Γ Q' ∧
      IsMinOn (dagPrimalObj (fun i ↦ (k i : ℝ)) S)
        {Q'' | dagPrimalFeasible (chainDigraph n) Γ Q''} Q') := by
  constructor
  · rintro ⟨Q, hQ, hmin⟩
    exact ⟨Fin.cases Γ Q,
      (dagPrimalFeasible_chainDigraph_finCases_iff hΓ Q).mpr hQ,
      (isMinOn_chainPrimalObj_iff_dagPrimalObj hΓ Q).mp hmin⟩
  · rintro ⟨Q', hQ', hmin⟩
    have h' := (dagPrimalFeasible_chainDigraph_iff hΓ).mp hQ'
    have hslice : chainPrimalFeasible Γ (fun i ↦ Q' i.succ) := ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩
    have hQeq : Fin.cases Γ (fun i ↦ Q' i.succ) = Q' := by
      ext v a b
      cases v using Fin.cases with
      | zero => simp [h'.1]
      | succ i => simp
    refine ⟨fun i ↦ Q' i.succ, hslice, ?_⟩
    rw [isMinOn_chainPrimalObj_iff_dagPrimalObj hΓ, hQeq]
    exact hmin

/-- Uniqueness of the global minimizer `Q` for the chain primal problem `(3)` when `Γ.PosDef` and
`∀ i, 0 < k i`. -/
theorem eq_of_isMinOn_chainPrimalObj {p n : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℕ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Q₁ Q₂ : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hQ₁ : chainPrimalFeasible Γ Q₁) (hQ₂ : chainPrimalFeasible Γ Q₂)
    (hmin₁ : IsMinOn (chainPrimalObj k S) {Q | chainPrimalFeasible Γ Q} Q₁)
    (hmin₂ : IsMinOn (chainPrimalObj k S) {Q | chainPrimalFeasible Γ Q} Q₂) :
    Q₁ = Q₂ := by
  have hk_real : ∀ i : Fin n, 0 < (k i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hk i)
  have heq := eq_of_isMinOn_dagPrimalObj (isRootedDag_chainDigraph n) hΓ hk_real (S := S)
    ((dagPrimalFeasible_chainDigraph_finCases_iff hΓ.posSemidef Q₁).mpr hQ₁)
    ((dagPrimalFeasible_chainDigraph_finCases_iff hΓ.posSemidef Q₂).mpr hQ₂)
    ((isMinOn_chainPrimalObj_iff_dagPrimalObj hΓ.posSemidef Q₁).mp hmin₁)
    ((isMinOn_chainPrimalObj_iff_dagPrimalObj hΓ.posSemidef Q₂).mp hmin₂)
  ext i a b
  exact congrFun (congrFun (congrFun heq i.succ) a) b

end ChainSpecialization

/-! ### Intended-Domain Witness -/

section Witnesses

/-- Non-degenerate 2×2 chain-feasibility, piecewise-constant partition, and `chainDigraph 2` DAG
witness on `Fin 2` blocks of sizes `![2, 3]`. -/
theorem chainPrimal_finTwo_witness :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let SigmaBlock : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![1, (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ Γ + SigmaBlock i
    let k : Fin 2 → ℕ := ![2, 3]
    Γ.PosDef ∧
      IsBlockLoewnerMonotone SigmaBlock ∧
      IsLoewnerMonotoneCov (fun r : Fin (∑ i, k i) ↦ SigmaBlock (finSigmaFinEquiv.symm r).1) ∧
      chainPrimalFeasible Γ Q ∧
      dagPrimalFeasible (chainDigraph 2) Γ (Fin.cases Γ Q) ∧
      ∀ i, (Q i).PosDef := by
  intro Γ SigmaBlock Q k
  have hΓ : Γ.PosDef := Matrix.PosDef.one
  have hSigma : IsBlockLoewnerMonotone SigmaBlock := by
    rw [isBlockLoewnerMonotone_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact Matrix.PosSemidef.one
      · exact Matrix.PosSemidef.one.smul (by norm_num)
    · fin_cases i <;> fin_cases j
      · exact le_rfl
      · rw [Matrix.le_iff]
        simp [SigmaBlock, two_smul, Matrix.PosSemidef.one]
      · exact absurd hij (by decide)
      · exact le_rfl
  have hk : ∀ i, 0 < k i := fun i ↦ by fin_cases i <;> norm_num [k]
  have hseq : IsLoewnerMonotoneCov
      (fun r : Fin (∑ i, k i) ↦ SigmaBlock (finSigmaFinEquiv.symm r).1) :=
    (isLoewnerMonotoneCov_comp_finSigmaFinEquiv_iff k hk SigmaBlock).mpr hSigma
  have hQ : chainPrimalFeasible Γ Q :=
    (chainPrimalFeasible_add_iff hΓ.posSemidef SigmaBlock).mpr hSigma
  have hDag : dagPrimalFeasible (chainDigraph 2) Γ (Fin.cases Γ Q) :=
    (dagPrimalFeasible_chainDigraph_finCases_iff hΓ.posSemidef Q).mpr hQ
  exact ⟨hΓ, hSigma, hseq, hQ, hDag, posDef_of_chainPrimalFeasible hΓ hQ⟩

end Witnesses

end

end Papers.arxiv_2306_04084
