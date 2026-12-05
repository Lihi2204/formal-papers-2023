module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangkang Deng, Jiang Hu, "Decentralized
   projected Riemannian gradient method for smooth optimization on compact submanifolds",
   arXiv:2304.08241, https://arxiv.org/abs/2304.08241v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Doubly Stochastic Communication Networks and Spectral Consensus Bounds

This module formalizes Assumption 1 and the associated spectral, Kronecker,
total-variation, and logarithmic threshold estimates from Kangkang Deng and Jiang Hu,
"Decentralized projected Riemannian gradient method for smooth optimization on compact
submanifolds" (`arXiv:2304.08241`), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_08241.DoublyStochasticNetwork`: connected undirected agent network
  equipped with a symmetric doubly stochastic weight matrix with diagonal entries in `(0, 1)`
  and off-diagonal positivity matching graph adjacency.
* `Papers.arxiv_2304_08241.DoublyStochasticNetwork.two_le_card`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.isHermitian_weights`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.posSemidef_one_sub`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.one_sub_mulVec_eq_zero_iff`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.posDef_one_add`:
  structural cardinality, Laplacian quadratic form, connectedness kernel characterization, and
  strict positivity of `1 + W`.
* `Papers.arxiv_2304_08241.DoublyStochasticNetwork.eigenvalues₀_zero_eq_one`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.eigenvalues₀_mem_Ioo_of_pos`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.spectrum_weights_subset_Ioc`:
  derived spectral bounds showing all eigenvalues lie in `(-1, 1]` with simple top eigenvalue `1`.
* `Papers.arxiv_2304_08241.DoublyStochasticNetwork.secondLargestSV`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.secondLargestSV_nonneg`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.secondLargestSV_lt_one`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.abs_eigenvalues₀_le_secondLargestSV`:
  second largest singular value `σ₂ ∈ [0, 1)`.
* `Papers.arxiv_2304_08241.consensusAvgMatrix`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.weights_pow_sub_consensusAvgMatrix`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.norm_weights_pow_sub_mulVec_le`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.norm_kronIdMap_weights_pow_sub_le`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.norm_kronIdMap_weights_pow_sub_le_proj`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.sum_abs_weights_pow_sub_inv_le`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.norm_kronIdMap_one_sub_weights_pow_le`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.kronIdMap_one_sub_weights_pow_sub_replicate`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.sum_kronIdMap_one_sub_weights_pow_eq_zero`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.ceil_logb_le_imp_pow_le`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.logb_le_imp_pow_le`,
  `Papers.arxiv_2304_08241.DoublyStochasticNetwork.logb_lt_imp_pow_lt`.
* `Papers.arxiv_2304_08241.uniformCompleteNetwork`,
  `Papers.arxiv_2304_08241.twoNodeLazyNetwork`,
  `Papers.arxiv_2304_08241.twoNodeLazyNetwork_secondLargestSV_pos`:
  intended-domain network witnesses, including strictly positive `σ₂ = 1 / 3`.

## Source correspondence

Corresponds to `arXiv-article.tex`:
* `\label{assum-w}` (L406-409): `DoublyStochasticNetwork`, `secondLargestSV`,
  `secondLargestSV_nonneg`, `secondLargestSV_lt_one`, `spectrum_weights_subset_Ioc`.
* Section 1.2 & Section 3 (`\label{lem:stay-neighborhood}` L454,
  `\label{theo:linear-con-consensus}` L493-496) & Section 5 (`\label{lem:diff-avg-x}` L801,
  `\label{lem:diff-s-g}` L1052, `\label{lemma:neibohood}` L1077):
  `consensusAvgMatrix`, `weights_pow_sub_consensusAvgMatrix`, `norm_weights_pow_sub_mulVec_le`,
  `norm_kronIdMap_weights_pow_sub_le`, `norm_kronIdMap_weights_pow_sub_le_proj`,
  `sum_abs_weights_pow_sub_inv_le`, `norm_kronIdMap_one_sub_weights_pow_le`,
  `kronIdMap_one_sub_weights_pow_sub_replicate`, `sum_kronIdMap_one_sub_weights_pow_eq_zero`,
  `ceil_logb_le_imp_pow_le`, `logb_lt_imp_pow_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_08241

open Matrix
open scoped InnerProductSpace

/-! ### 1. Connected Doubly Stochastic Network Structure -/

/-- A connected undirected communication network of `n` agents equipped with a symmetric doubly
stochastic weight matrix having diagonal entries strictly in `(0, 1)` and positive off-diagonal
entries precisely along edges of the graph. -/
@[ext]
structure DoublyStochasticNetwork (n : ℕ) [NeZero n] where
  /-- Undirected communication graph on the `n` agents. -/
  graph : SimpleGraph (Fin n)
  /-- Connectivity of the communication graph. -/
  connected : graph.Connected
  /-- Doubly stochastic mixing matrix. -/
  weights : Matrix (Fin n) (Fin n) ℝ
  /-- Membership of `weights` in the monoid of doubly stochastic matrices. -/
  doublyStochastic_weights : weights ∈ doublyStochastic ℝ (Fin n)
  /-- Symmetry of `weights`. -/
  symm : weights.IsSymm
  /-- Strict positivity of diagonal self-weights. -/
  diag_pos : ∀ i, 0 < weights i i
  /-- Diagonal self-weights are strictly bounded above by `1`. -/
  diag_lt_one : ∀ i, weights i i < 1
  /-- Off-diagonal entries are positive if and only if the corresponding edge is present. -/
  pos_iff_adj : ∀ i j, i ≠ j → (0 < weights i j ↔ graph.Adj i j)

namespace DoublyStochasticNetwork

section BasicProperties

variable {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)

/-- Every entry of `net.weights` is nonnegative. -/
theorem weights_nonneg (i j : Fin n) : 0 ≤ net.weights i j :=
  nonneg_of_mem_doublyStochastic net.doublyStochastic_weights

/-- Each row of `net.weights` sums to `1`. -/
theorem sum_row_weights (i : Fin n) : ∑ j, net.weights i j = 1 :=
  sum_row_of_mem_doublyStochastic net.doublyStochastic_weights i

/-- Each column of `net.weights` sums to `1`. -/
theorem sum_col_weights (j : Fin n) : ∑ i, net.weights i j = 1 :=
  sum_col_of_mem_doublyStochastic net.doublyStochastic_weights j

/-- Multiplication of the all-ones vector by `net.weights` gives the all-ones vector. -/
theorem weights_mulVec_one : net.weights *ᵥ 1 = 1 :=
  mulVec_one_of_mem_doublyStochastic net.doublyStochastic_weights

/-- Multiplication of a constant vector by `net.weights` leaves it invariant. -/
theorem weights_mulVec_const (c : ℝ) : net.weights *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext i
  simp [mulVec, dotProduct, ← Finset.sum_mul, net.sum_row_weights i]

/-- Every matrix power `net.weights ^ t` is doubly stochastic. -/
theorem weights_pow_mem_doublyStochastic (t : ℕ) :
    net.weights ^ t ∈ doublyStochastic ℝ (Fin n) :=
  Submonoid.pow_mem (doublyStochastic ℝ (Fin n)) net.doublyStochastic_weights t

/-- Every matrix power `net.weights ^ t` is symmetric. -/
theorem isSymm_weights_pow (t : ℕ) : (net.weights ^ t).IsSymm := by
  rw [IsSymm, Matrix.transpose_pow, net.symm]

/-- Any network satisfying the strict diagonal bound `weights i i < 1` has at least two agents. -/
theorem two_le_card (net : DoublyStochasticNetwork n) : 2 ≤ n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let i₀ : Fin n := ⟨0, hpos⟩
  have hsum : ∑ j : Fin n, net.weights i₀ j = 1 := net.sum_row_weights i₀
  have hlt : net.weights i₀ i₀ < 1 := net.diag_lt_one i₀
  have hex : ∃ j : Fin n, j ≠ i₀ := by
    by_contra h
    push Not at h
    have heq : ∑ j : Fin n, net.weights i₀ j = net.weights i₀ i₀ :=
      Finset.sum_eq_single i₀ (fun j _ hj ↦ (hj (h j)).elim) fun hi ↦ (hi (Finset.mem_univ _)).elim
    linarith
  obtain ⟨j, hj⟩ := hex
  have hnt : Nontrivial (Fin n) := ⟨⟨j, i₀, hj⟩⟩
  have hcard : 1 < n := by simpa using Fintype.one_lt_card (α := Fin n)
  exact Nat.succ_le_of_lt hcard

/-- The weight matrix of a `DoublyStochasticNetwork` is Hermitian. -/
theorem isHermitian_weights : net.weights.IsHermitian :=
  isHermitian_iff_isSymm.mpr net.symm

/-! ### 2. Quadratic Forms and Spectral Properties of `W` -/

/-- Laplacian quadratic form identity
`x ⬝ᵥ ((1 - W) *ᵥ x) = 2⁻¹ * ∑ i, ∑ j, W i j * (x i - x j) ^ 2`. -/
theorem dotProduct_one_sub_weights_mulVec (x : Fin n → ℝ) :
    x ⬝ᵥ ((1 - net.weights) *ᵥ x) =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, net.weights i j * (x i - x j) ^ 2 := by
  have hrow : ∑ i, ∑ j, net.weights i j * x i ^ 2 = ∑ i, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, net.sum_row_weights i, one_mul]
  have hcol : ∑ i, ∑ j, net.weights i j * x j ^ 2 = ∑ j, x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, net.sum_col_weights j, one_mul]
  have hcross : ∑ i, ∑ j, net.weights i j * (2 * x i * x j) = 2 * (x ⬝ᵥ (net.weights *ᵥ x)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hexp : ∑ i, ∑ j, net.weights i j * (x i - x j) ^ 2 =
      (∑ i, ∑ j, net.weights i j * x i ^ 2) - (∑ i, ∑ j, net.weights i j * (2 * x i * x j)) +
        ∑ i, ∑ j, net.weights i j * x j ^ 2 := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp, hrow, hcol, hcross, sub_mulVec, one_mulVec, dotProduct_sub]
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [hxx]
  ring

/-- `1 - net.weights` is positive semidefinite. -/
theorem posSemidef_one_sub : (1 - net.weights).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub net.isHermitian_weights) fun x ↦ ?_
  rw [star_trivial, net.dotProduct_one_sub_weights_mulVec]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (net.weights_nonneg i j) (sq_nonneg _))

/-- Because the communication graph is connected, `(1 - net.weights) *ᵥ x = 0` holds if and only
if `x` is constant across all agents. -/
theorem one_sub_mulVec_eq_zero_iff (x : Fin n → ℝ) :
    (1 - net.weights) *ᵥ x = 0 ↔ ∀ i j, x i = x j := by
  constructor
  · intro hx i j
    have hq : ∑ a, ∑ b, net.weights a b * (x a - x b) ^ 2 = 0 := by
      have h0 : x ⬝ᵥ ((1 - net.weights) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
      rw [net.dotProduct_one_sub_weights_mulVec] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hadj : ∀ a b, net.graph.Adj a b → x a = x b := by
      intro a b hab
      have hpos : 0 < net.weights a b := (net.pos_iff_adj a b (net.graph.ne_of_adj hab)).mpr hab
      have ha : ∑ b', net.weights a b' * (x a - x b') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
          Finset.sum_nonneg fun b' _ ↦ mul_nonneg (net.weights_nonneg a' b') (sq_nonneg _)).mp hq
          a (Finset.mem_univ a)
      have hab0 : net.weights a b * (x a - x b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
          mul_nonneg (net.weights_nonneg a b') (sq_nonneg _)).mp ha b (Finset.mem_univ b)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hab0).resolve_left hpos.ne'))
    obtain ⟨w⟩ := net.connected i j
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  · intro hconst
    have h0 : x = fun _ ↦ x ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ :=
      funext fun i ↦ hconst i _
    rw [h0, sub_mulVec, one_mulVec, net.weights_mulVec_const, sub_self]

/-- Signless Laplacian quadratic form identity
`x ⬝ᵥ ((1 + W) *ᵥ x) = 2⁻¹ * ∑ i, ∑ j, W i j * (x i + x j) ^ 2`. -/
theorem dotProduct_one_add_weights_mulVec (x : Fin n → ℝ) :
    x ⬝ᵥ ((1 + net.weights) *ᵥ x) =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, net.weights i j * (x i + x j) ^ 2 := by
  have hrow : ∑ i, ∑ j, net.weights i j * x i ^ 2 = ∑ i, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, net.sum_row_weights i, one_mul]
  have hcol : ∑ i, ∑ j, net.weights i j * x j ^ 2 = ∑ j, x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, net.sum_col_weights j, one_mul]
  have hcross : ∑ i, ∑ j, net.weights i j * (2 * x i * x j) = 2 * (x ⬝ᵥ (net.weights *ᵥ x)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hexp : ∑ i, ∑ j, net.weights i j * (x i + x j) ^ 2 =
      (∑ i, ∑ j, net.weights i j * x i ^ 2) + (∑ i, ∑ j, net.weights i j * (2 * x i * x j)) +
        ∑ i, ∑ j, net.weights i j * x j ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp, hrow, hcol, hcross, add_mulVec, one_mulVec, dotProduct_add]
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [hxx]
  ring

/-- Because every diagonal weight is strictly positive, `1 + net.weights` is positive definite. -/
theorem posDef_one_add : (1 + net.weights).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_one.add net.isHermitian_weights) fun x hx ↦ ?_
  rw [star_trivial, net.dotProduct_one_add_weights_mulVec]
  have hdiag : ∀ i, 4 * net.weights i i * x i ^ 2 ≤ ∑ j, net.weights i j * (x i + x j) ^ 2 := by
    intro i
    calc 4 * net.weights i i * x i ^ 2 = net.weights i i * (x i + x i) ^ 2 := by ring
      _ ≤ ∑ j, net.weights i j * (x i + x j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ net.weights i j * (x i + x j) ^ 2)
          (fun j _ ↦ mul_nonneg (net.weights_nonneg i j) (sq_nonneg _)) (Finset.mem_univ i)
  have hsum_le : 2 * ∑ i, net.weights i i * x i ^ 2 ≤
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, net.weights i j * (x i + x j) ^ 2 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hdiag i
    have h2 : ∑ i, 4 * net.weights i i * x i ^ 2 = 4 * ∑ i, net.weights i i * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hpos : 0 < 2 * ∑ i, net.weights i i * x i ^ 2 := by
    refine mul_pos zero_lt_two (Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩)
    · exact mul_nonneg (net.diag_pos i).le (sq_nonneg _)
    · exact mul_pos (net.diag_pos i₀) (sq_pos_of_ne_zero hi₀)
  exact hpos.trans_le hsum_le

private lemma eigenvectorBasis_dotProduct_self (i : Fin n) :
    (net.isHermitian_weights.eigenvectorBasis i : Fin n → ℝ) ⬝ᵥ
      ⇑(net.isHermitian_weights.eigenvectorBasis i) = 1 := by
  have h : ‖net.isHermitian_weights.eigenvectorBasis i‖ ^ 2 = 1 := by
    rw [net.isHermitian_weights.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h
  simpa [dotProduct, sq] using h

private lemma eigenvectorBasis_ne_zero (i : Fin n) :
    (net.isHermitian_weights.eigenvectorBasis i : Fin n → ℝ) ≠ 0 := by
  intro h0
  have h1 := net.eigenvectorBasis_dotProduct_self i
  rw [h0, dotProduct_zero] at h1
  norm_num at h1

/-- Every eigenvalue of `net.weights` is strictly greater than `-1`. -/
theorem eigenvalues_gt_neg_one (i : Fin n) : -1 < net.isHermitian_weights.eigenvalues i := by
  let hW := net.isHermitian_weights
  let v : Fin n → ℝ := ⇑(hW.eigenvectorBasis i)
  have hv1 : v ⬝ᵥ v = 1 := net.eigenvectorBasis_dotProduct_self i
  have hpos := net.posDef_one_add.dotProduct_mulVec_pos (net.eigenvectorBasis_ne_zero i)
  have hmul : (1 + net.weights) *ᵥ v = (1 + hW.eigenvalues i) • v := by
    rw [add_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, add_smul, one_smul]
  rw [star_trivial, hmul, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos
  linarith

/-- Every eigenvalue of `net.weights` is at most `1`. -/
theorem eigenvalues_le_one (i : Fin n) : net.isHermitian_weights.eigenvalues i ≤ 1 := by
  let hW := net.isHermitian_weights
  let v : Fin n → ℝ := ⇑(hW.eigenvectorBasis i)
  have hv1 : v ⬝ᵥ v = 1 := net.eigenvectorBasis_dotProduct_self i
  have hnn := net.posSemidef_one_sub.dotProduct_mulVec_nonneg v
  have hmul : (1 - net.weights) *ᵥ v = (1 - hW.eigenvalues i) • v := by
    rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, sub_smul, one_smul]
  rw [star_trivial, hmul, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hnn
  linarith

/-- Every ordered eigenvalue `eigenvalues₀ k` of `net.weights` is strictly greater than `-1`. -/
theorem eigenvalues₀_gt_neg_one (k : Fin (Fintype.card (Fin n))) :
    -1 < net.isHermitian_weights.eigenvalues₀ k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  simpa [e, IsHermitian.eigenvalues] using net.eigenvalues_gt_neg_one (e k)

/-- Every ordered eigenvalue `eigenvalues₀ k` of `net.weights` is at most `1`. -/
theorem eigenvalues₀_le_one (k : Fin (Fintype.card (Fin n))) :
    net.isHermitian_weights.eigenvalues₀ k ≤ 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  simpa [e, IsHermitian.eigenvalues] using net.eigenvalues_le_one (e k)

/-- The largest eigenvalue of `net.weights` equals `1`. -/
theorem eigenvalues₀_zero_eq_one :
    net.isHermitian_weights.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  let hW := net.isHermitian_weights
  let U : Matrix (Fin n) (Fin n) ℝ := hW.eigenvectorUnitary
  let r : Fin n → ℝ := consensusUnitVec (Fin n)
  have hUt : Uᵀ = star U := by simp [U, Matrix.star_eq_conjTranspose]
  have hUs : (star U)ᵀ = U := by simp [U, Matrix.star_eq_conjTranspose]
  have hr_dot : r ⬝ᵥ r = 1 := consensusUnitVec_dotProduct_self
  have hWr : net.weights *ᵥ r = r := by
    simpa [r, consensusUnitVec_def, mulVec_smul] using
      congrArg ((Real.sqrt (Fintype.card (Fin n)))⁻¹ • ·) (net.weights_mulVec_const 1)
  have hspec : net.weights = U * diagonal hW.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hW.spectral_theorem
  have hquad : r ⬝ᵥ (net.weights *ᵥ r) = ∑ i, hW.eigenvalues i * ((star U *ᵥ r) i) ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      hUt]
    simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
  have hnorm : r ⬝ᵥ r = ∑ i, ((star U *ᵥ r) i) ^ 2 := by
    have h1 : (star U *ᵥ r) ⬝ᵥ (star U *ᵥ r) = r ⬝ᵥ r := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
        Unitary.coe_mul_star_self, one_mulVec]
    simpa [dotProduct, sq] using h1.symm
  have hle_top : ∀ i, hW.eigenvalues i ≤ hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := fun i ↦
    hW.eigenvalues₀_antitone (Fin.zero_le _)
  have h1_le : (1 : ℝ) ≤ hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    calc (1 : ℝ) = r ⬝ᵥ (net.weights *ᵥ r) := by rw [hWr, hr_dot]
      _ = ∑ i, hW.eigenvalues i * ((star U *ᵥ r) i) ^ 2 := hquad
      _ ≤ ∑ i, hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ((star U *ᵥ r) i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle_top i) (sq_nonneg _)
      _ = hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (r ⬝ᵥ r) := by rw [← Finset.mul_sum, ← hnorm]
      _ = hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rw [hr_dot, mul_one]
  exact le_antisymm (net.eigenvalues₀_le_one ⟨0, Fintype.card_pos⟩) h1_le

/-- `Matrix.largestEigenvalue` of `net.weights` is `1`. -/
theorem largestEigenvalue_weights_eq_one :
    largestEigenvalue net.isHermitian_weights = 1 :=
  net.eigenvalues₀_zero_eq_one

/-- Every eigenvalue index `k` with `0 < k.val` satisfies `eigenvalues₀ k < 1`. -/
theorem eigenvalues₀_lt_one_of_pos {k : Fin (Fintype.card (Fin n))} (hk : 0 < k.val) :
    net.isHermitian_weights.eigenvalues₀ k < 1 := by
  let hW := net.isHermitian_weights
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have heig (m : Fin (Fintype.card (Fin n))) : hW.eigenvalues (e m) = hW.eigenvalues₀ m := by
    simp [e, IsHermitian.eigenvalues]
  let z : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos⟩
  by_contra hle
  push Not at hle
  have hk1 : hW.eigenvalues₀ k = 1 := le_antisymm (net.eigenvalues₀_le_one k) hle
  have hz1 : hW.eigenvalues₀ z = 1 := net.eigenvalues₀_zero_eq_one
  let v₁ : Fin n → ℝ := ⇑(hW.eigenvectorBasis (e z))
  let v₂ : Fin n → ℝ := ⇑(hW.eigenvectorBasis (e k))
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hker₁ : (1 - net.weights) *ᵥ v₁ = 0 := by
    rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, heig z, hz1, one_smul, sub_self]
  have hker₂ : (1 - net.weights) *ᵥ v₂ = 0 := by
    rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, heig k, hk1, one_smul, sub_self]
  have hc₁ : ∀ i, v₁ i = v₁ i₀ := fun i ↦ (net.one_sub_mulVec_eq_zero_iff v₁).mp hker₁ i i₀
  have hc₂ : ∀ i, v₂ i = v₂ i₀ := fun i ↦ (net.one_sub_mulVec_eq_zero_iff v₂).mp hker₂ i i₀
  have hne : e z ≠ e k := e.injective.ne (Fin.ne_of_lt hk)
  have h12 : v₁ ⬝ᵥ v₂ = 0 := by
    simpa [v₁, v₂, PiLp.inner_apply, dotProduct, mul_comm] using
      hW.eigenvectorBasis.orthonormal.2 hne
  have hv1 : v₁ ⬝ᵥ v₁ = 1 := net.eigenvectorBasis_dotProduct_self (e z)
  have hv2 : v₂ ⬝ᵥ v₂ = 1 := net.eigenvectorBasis_dotProduct_self (e k)
  have hmul : (n : ℝ) * v₁ i₀ * v₂ i₀ = 0 := by
    simpa [dotProduct, hc₁, hc₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc] using h12
  have hsq1 : (n : ℝ) * (v₁ i₀ * v₁ i₀) = 1 := by
    simpa [dotProduct, hc₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hv1
  have hsq2 : (n : ℝ) * (v₂ i₀ * v₂ i₀) = 1 := by
    simpa [dotProduct, hc₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hv2
  rcases mul_eq_zero.mp hmul with h1 | h0
  · exact (mul_eq_zero.mp h1).elim (Nat.cast_ne_zero.mpr (NeZero.ne n))
      fun h0 ↦ by simp [h0] at hsq1
  · simp [h0] at hsq2

/-- Every non-leading eigenvalue `eigenvalues₀ k` (`0 < k.val`) lies strictly in `(-1, 1)`. -/
theorem eigenvalues₀_mem_Ioo_of_pos {k : Fin (Fintype.card (Fin n))} (hk : 0 < k.val) :
    net.isHermitian_weights.eigenvalues₀ k ∈ Set.Ioo (-1) 1 :=
  ⟨net.eigenvalues₀_gt_neg_one k, net.eigenvalues₀_lt_one_of_pos hk⟩

/-- The real spectrum of `net.weights` is contained in `(-1, 1]`. -/
theorem spectrum_weights_subset_Ioc : spectrum ℝ net.weights ⊆ Set.Ioc (-1) 1 := by
  rw [net.isHermitian_weights.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact ⟨net.eigenvalues_gt_neg_one i, net.eigenvalues_le_one i⟩

/-! ### 3. Second Largest Singular Value `σ₂` -/

private lemma pos_filter_nonempty (net : DoublyStochasticNetwork n) :
    (Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ 0 < k.val)).Nonempty := by
  have h2 := net.two_le_card
  exact ⟨⟨1, by rw [Fintype.card_fin]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

/-- Second largest singular value `σ₂(W) = max_{k > 0} |λ_k(W)|` of the weight matrix. -/
noncomputable def secondLargestSV : ℝ :=
  (Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ 0 < k.val)).sup'
    (pos_filter_nonempty net) fun k ↦ |net.isHermitian_weights.eigenvalues₀ k|

theorem secondLargestSV_def
    (h : (Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ 0 < k.val)).Nonempty) :
    net.secondLargestSV =
      (Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ 0 < k.val)).sup'
        h fun k ↦ |net.isHermitian_weights.eigenvalues₀ k| := by
  rw [secondLargestSV]

/-- `0 ≤ net.secondLargestSV`. -/
theorem secondLargestSV_nonneg : 0 ≤ net.secondLargestSV := by
  obtain ⟨k, hk⟩ := pos_filter_nonempty net
  rw [net.secondLargestSV_def (pos_filter_nonempty net)]
  exact (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |net.isHermitian_weights.eigenvalues₀ m|) hk)

/-- `net.secondLargestSV < 1`. -/
theorem secondLargestSV_lt_one : net.secondLargestSV < 1 := by
  rw [net.secondLargestSV_def (pos_filter_nonempty net), Finset.sup'_lt_iff]
  intro k hk
  have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2
  have hmem := net.eigenvalues₀_mem_Ioo_of_pos hkpos
  exact abs_lt.mpr ⟨hmem.1, hmem.2⟩

/-- Every non-leading eigenvalue `eigenvalues₀ k` (`0 < k.val`) is bounded in absolute value by
`net.secondLargestSV`. -/
theorem abs_eigenvalues₀_le_secondLargestSV {k : Fin (Fintype.card (Fin n))} (hk : 0 < k.val) :
    |net.isHermitian_weights.eigenvalues₀ k| ≤ net.secondLargestSV := by
  rw [net.secondLargestSV_def (pos_filter_nonempty net)]
  exact Finset.le_sup' (fun m ↦ |net.isHermitian_weights.eigenvalues₀ m|)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

end BasicProperties

end DoublyStochasticNetwork

/-! ### 4. Consensus Averaging Matrix `J` and Spectral Contraction Bounds -/

section ConsensusMatrix

/-- Uniform consensus averaging matrix `J = (n : ℝ)⁻¹ • 1 1ᵀ` on `Fin n`. -/
noncomputable def consensusAvgMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (n : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))

theorem consensusAvgMatrix_def (n : ℕ) :
    consensusAvgMatrix n = (n : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [consensusAvgMatrix]

@[simp, grind =]
theorem consensusAvgMatrix_apply (n : ℕ) (i j : Fin n) :
    consensusAvgMatrix n i j = (n : ℝ)⁻¹ := by
  simp [consensusAvgMatrix]

/-- `1 - consensusAvgMatrix n` coincides with `Matrix.consensusProjMatrix (Fin n)`. -/
theorem one_sub_consensusAvgMatrix (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) - consensusAvgMatrix n = consensusProjMatrix (Fin n) := by
  ext i j
  simp [Matrix.one_apply, consensusProjMatrix_apply, consensusAvgMatrix_apply]

@[simp]
theorem consensusAvgMatrix_transpose (n : ℕ) :
    (consensusAvgMatrix n)ᵀ = consensusAvgMatrix n := by
  ext i j
  simp

/-- `consensusAvgMatrix n` is idempotent whenever `n ≠ 0`. -/
theorem consensusAvgMatrix_mul_self (n : ℕ) [NeZero n] :
    consensusAvgMatrix n * consensusAvgMatrix n = consensusAvgMatrix n := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext i j
  simp [Matrix.mul_apply, ← mul_assoc, mul_inv_cancel₀ hne]

/-- Left multiplication of a doubly stochastic matrix by `consensusAvgMatrix n` fixes it. -/
theorem consensusAvgMatrix_mul_of_mem_doublyStochastic {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    consensusAvgMatrix n * M = consensusAvgMatrix n := by
  ext i j
  simp [Matrix.mul_apply, ← Finset.mul_sum, sum_col_of_mem_doublyStochastic hM j]

/-- Right multiplication of a doubly stochastic matrix by `consensusAvgMatrix n` fixes it. -/
theorem mul_consensusAvgMatrix_of_mem_doublyStochastic {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    M * consensusAvgMatrix n = consensusAvgMatrix n := by
  ext i j
  simp [Matrix.mul_apply, ← Finset.sum_mul, sum_row_of_mem_doublyStochastic hM i]

/-- `consensusAvgMatrix n` annihilates vectors whose components sum to `0`. -/
theorem consensusAvgMatrix_mulVec_eq_zero_of_sum_eq_zero {n : ℕ} {y : Fin n → ℝ}
    (hy : ∑ i, y i = 0) : consensusAvgMatrix n *ᵥ y = 0 := by
  ext i
  simp [mulVec, dotProduct, ← Finset.mul_sum, hy]

end ConsensusMatrix

namespace DoublyStochasticNetwork

section SpectralContraction

variable {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)

/-- For `1 ≤ t`, `(W - J) ^ t = W ^ t - J`. -/
theorem weights_pow_sub_consensusAvgMatrix {t : ℕ} (ht : 1 ≤ t) :
    (net.weights - consensusAvgMatrix n) ^ t = net.weights ^ t - consensusAvgMatrix n := by
  have ht0 : t ≠ 0 := Nat.ne_of_gt ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  clear ht ht0
  induction m with
  | zero => simp
  | succ m ih =>
    have hW := net.doublyStochastic_weights
    have hWm := net.weights_pow_mem_doublyStochastic (m + 1)
    calc (net.weights - consensusAvgMatrix n) ^ (m + 2)
        = (net.weights - consensusAvgMatrix n) ^ (m + 1) * (net.weights - consensusAvgMatrix n) :=
          pow_succ _ (m + 1)
      _ = (net.weights ^ (m + 1) - consensusAvgMatrix n) * (net.weights - consensusAvgMatrix n) :=
          by rw [ih]
      _ = net.weights ^ (m + 1) * net.weights - net.weights ^ (m + 1) * consensusAvgMatrix n -
            consensusAvgMatrix n * net.weights + consensusAvgMatrix n * consensusAvgMatrix n := by
          simp only [sub_mul, mul_sub]; abel
      _ = net.weights ^ (m + 2) - consensusAvgMatrix n := by
          rw [← pow_succ, mul_consensusAvgMatrix_of_mem_doublyStochastic hWm,
            consensusAvgMatrix_mul_of_mem_doublyStochastic hW, consensusAvgMatrix_mul_self]
          abel

private lemma norm_weights_mulVec_le {y : Fin n → ℝ} (hy : ∑ i, y i = 0) :
    ‖WithLp.toLp 2 (net.weights *ᵥ y)‖ ≤ net.secondLargestSV * ‖WithLp.toLp 2 y‖ := by
  let hW := net.isHermitian_weights
  let U : Matrix (Fin n) (Fin n) ℝ := hW.eigenvectorUnitary
  have hUt : Uᵀ = star U := by simp [U, Matrix.star_eq_conjTranspose]
  have hUs : (star U)ᵀ = U := by simp [U, Matrix.star_eq_conjTranspose]
  have hspec : net.weights = U * diagonal hW.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hW.spectral_theorem
  have hWW : net.weightsᵀ * net.weights =
      U * diagonal (fun i ↦ (hW.eigenvalues i) ^ 2) * star U := by
    rw [net.symm]
    conv_lhs => rw [hspec]
    calc (U * diagonal hW.eigenvalues * star U) * (U * diagonal hW.eigenvalues * star U)
        = U * diagonal hW.eigenvalues * ((star U * U) * diagonal hW.eigenvalues) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal hW.eigenvalues * diagonal hW.eigenvalues) * star U := by
          rw [Unitary.coe_star_mul_self, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (hW.eigenvalues i) ^ 2) * star U := by
          rw [diagonal_mul_diagonal]
          simp [sq]
  have hWy_sq : (net.weights *ᵥ y) ⬝ᵥ (net.weights *ᵥ y) =
      ∑ i, (hW.eigenvalues i) ^ 2 * ((star U *ᵥ y) i) ^ 2 := by
    have h1 : (net.weights *ᵥ y) ⬝ᵥ (net.weights *ᵥ y) =
        y ⬝ᵥ ((net.weightsᵀ * net.weights) *ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
    rw [h1, hWW, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hUt]
    simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
  have hy_sq : y ⬝ᵥ y = ∑ i, ((star U *ᵥ y) i) ^ 2 := by
    have h1 : (star U *ᵥ y) ⬝ᵥ (star U *ᵥ y) = y ⬝ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
        Unitary.coe_mul_star_self, one_mulVec]
    simpa [dotProduct, sq] using h1.symm
  have hterm : ∀ i : Fin n,
      (hW.eigenvalues i) ^ 2 * ((star U *ᵥ y) i) ^ 2 ≤
        net.secondLargestSV ^ 2 * ((star U *ᵥ y) i) ^ 2 := by
    intro i
    let k : Fin (Fintype.card (Fin n)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i
    have heig : hW.eigenvalues i = hW.eigenvalues₀ k := rfl
    by_cases hk : k.val = 0
    · have hk0 : k = ⟨0, Fintype.card_pos⟩ := Fin.ext hk
      have hev1 : hW.eigenvalues i = 1 := by rw [heig, hk0, net.eigenvalues₀_zero_eq_one]
      let v : Fin n → ℝ := ⇑(hW.eigenvectorBasis i)
      have hvker : (1 - net.weights) *ᵥ v = 0 := by
        rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, hev1, one_smul, sub_self]
      have hvc : ∀ a, v a = v i := fun a ↦ (net.one_sub_mulVec_eq_zero_iff v).mp hvker a i
      have hcoeff0 : (star U *ᵥ y) i = 0 := by
        have hcol : ∀ a, (star U) i a = v a := fun a ↦ by simp [U, v]
        simp only [mulVec, dotProduct]
        calc ∑ a, (star U) i a * y a = ∑ a, v a * y a :=
              Finset.sum_congr rfl fun a _ ↦ by rw [hcol a]
          _ = v i * ∑ a, y a := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by rw [hvc a]
          _ = 0 := by rw [hy, mul_zero]
      simp [hcoeff0]
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
      have habs : |hW.eigenvalues i| ≤ net.secondLargestSV := by
        rw [heig]
        exact net.abs_eigenvalues₀_le_secondLargestSV hkpos
      have hsq_le : (hW.eigenvalues i) ^ 2 ≤ net.secondLargestSV ^ 2 := by
        rw [← sq_abs (hW.eigenvalues i)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hsq : ‖WithLp.toLp 2 (net.weights *ᵥ y)‖ ^ 2 ≤
      (net.secondLargestSV * ‖WithLp.toLp 2 y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    dsimp
    have hl : ∑ i, |(net.weights *ᵥ y) i| ^ 2 = (net.weights *ᵥ y) ⬝ᵥ (net.weights *ᵥ y) := by
      simp [dotProduct, sq]
    have hr : ∑ i, |y i| ^ 2 = y ⬝ᵥ y := by simp [dotProduct, sq]
    rw [hl, hr, hWy_sq, hy_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  exact le_of_sq_le_sq hsq (mul_nonneg net.secondLargestSV_nonneg (norm_nonneg _))

/-- Spectral contraction on mean-zero real vectors for `1 ≤ t`. -/
theorem norm_weights_pow_sub_mulVec_le {t : ℕ} (ht : 1 ≤ t) {y : Fin n → ℝ}
    (hy : ∑ i, y i = 0) :
    ‖WithLp.toLp 2 ((net.weights ^ t - consensusAvgMatrix n) *ᵥ y)‖ ≤
      net.secondLargestSV ^ t * ‖WithLp.toLp 2 y‖ := by
  have hpow : ∀ k : ℕ, ∑ i, ((net.weights ^ k) *ᵥ y) i = 0 ∧
      ‖WithLp.toLp 2 ((net.weights ^ k) *ᵥ y)‖ ≤ net.secondLargestSV ^ k * ‖WithLp.toLp 2 y‖ := by
    intro k
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      have hmul : (net.weights ^ (k + 1)) *ᵥ y = net.weights *ᵥ ((net.weights ^ k) *ᵥ y) := by
        rw [pow_succ', mulVec_mulVec]
      refine ⟨?_, ?_⟩
      · rw [hmul, sum_mulVec_of_mem_doublyStochastic net.doublyStochastic_weights, ih.1]
      · rw [hmul, pow_succ', mul_assoc]
        exact (net.norm_weights_mulVec_le ih.1).trans
          (mul_le_mul_of_nonneg_left ih.2 net.secondLargestSV_nonneg)
  have hsub : (net.weights ^ t - consensusAvgMatrix n) *ᵥ y = (net.weights ^ t) *ᵥ y := by
    rw [← net.weights_pow_sub_consensusAvgMatrix ht, net.weights_pow_sub_consensusAvgMatrix ht,
      sub_mulVec, consensusAvgMatrix_mulVec_eq_zero_of_sum_eq_zero hy, sub_zero]
  rw [hsub]
  exact (hpow t).2

private lemma weights_pow_sub_mul_consensusProjMatrix {t : ℕ} (ht : 1 ≤ t) :
    (net.weights ^ t - consensusAvgMatrix n) * consensusProjMatrix (Fin n) =
      net.weights ^ t - consensusAvgMatrix n := by
  have hWt := net.weights_pow_mem_doublyStochastic t
  rw [← net.weights_pow_sub_consensusAvgMatrix ht, net.weights_pow_sub_consensusAvgMatrix ht,
    ← one_sub_consensusAvgMatrix]
  simp only [mul_sub, mul_one, sub_mul, mul_consensusAvgMatrix_of_mem_doublyStochastic hWt,
    consensusAvgMatrix_mul_self, sub_self, sub_zero]

private lemma posSemidef_sv_sq_sub_weights_pow_sub_mul_self {t : ℕ} (ht : 1 ≤ t) :
    ((net.secondLargestSV ^ t) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
      (net.weights ^ t - consensusAvgMatrix n)ᵀ *
        (net.weights ^ t - consensusAvgMatrix n)).PosSemidef := by
  let A : Matrix (Fin n) (Fin n) ℝ := net.weights ^ t - consensusAvgMatrix n
  have hHerm : ((net.secondLargestSV ^ t) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
      Aᵀ * A).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all _)).sub
      (isHermitian_conjTranspose_mul_mul A (isHermitian_one (n := Fin n)) |> fun h ↦ by
        simpa [conjTranspose_eq_transpose_of_trivial] using h)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun y ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  let z : Fin n → ℝ := consensusProjMatrix (Fin n) *ᵥ y
  have hz_sum : ∑ i, z i = 0 := by
    simpa [z, dotProduct] using const_dotProduct_consensusProjMatrix (ι := Fin n) 1 y
  have hAy : A *ᵥ y = A *ᵥ z := by
    conv_lhs =>
      dsimp only [A]
      rw [← net.weights_pow_sub_mul_consensusProjMatrix ht, ← mulVec_mulVec]
  have hz_le : z ⬝ᵥ z ≤ y ⬝ᵥ y := by
    have hzz : z ⬝ᵥ z = y ⬝ᵥ (consensusProjMatrix (Fin n) *ᵥ y) := by
      simp only [z, dotProduct_mulVec, ← mulVec_transpose, transpose_consensusProjMatrix,
        mulVec_mulVec, consensusProjMatrix_mul_self]
    rw [hzz, dotProduct_consensusProjMatrix_mulVec_eq_sub]
    linarith [sq_nonneg (consensusUnitVec (Fin n) ⬝ᵥ y)]
  have hnorm : (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ (net.secondLargestSV ^ t) ^ 2 * (z ⬝ᵥ z) := by
    have hle := net.norm_weights_pow_sub_mulVec_le ht hz_sum
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2] at hsq
    simpa [A, dotProduct, sq] using hsq
  have h1 : (A *ᵥ y) ⬝ᵥ (A *ᵥ y) ≤ (net.secondLargestSV ^ t) ^ 2 * (y ⬝ᵥ y) := by
    rw [hAy]
    exact hnorm.trans (mul_le_mul_of_nonneg_left hz_le (sq_nonneg _))
  linarith

/-- Kronecker-lifted spectral contraction bound on `PiLp 2 fun _ : Fin n ↦ V` for `1 ≤ t`. -/
theorem norm_kronIdMap_weights_pow_sub_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {t : ℕ} (ht : 1 ≤ t) (x : PiLp 2 fun _ : Fin n ↦ V) :
    ‖kronIdMap (net.weights ^ t - consensusAvgMatrix n) x‖ ≤
      net.secondLargestSV ^ t * ‖x‖ :=
  norm_kronIdMap_le_of_mul_transpose (pow_nonneg net.secondLargestSV_nonneg t)
    (net.posSemidef_sv_sq_sub_weights_pow_sub_mul_self ht) x

/-- Kronecker-lifted spectral contraction bound relative to the consensus projection
`kronIdMap (consensusProjMatrix (Fin n)) x` for `1 ≤ t`. -/
theorem norm_kronIdMap_weights_pow_sub_le_proj {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {t : ℕ} (ht : 1 ≤ t) (x : PiLp 2 fun _ : Fin n ↦ V) :
    ‖kronIdMap (net.weights ^ t - consensusAvgMatrix n) x‖ ≤
      net.secondLargestSV ^ t * ‖kronIdMap (consensusProjMatrix (Fin n)) x‖ := by
  conv_lhs =>
    rw [← net.weights_pow_sub_mul_consensusProjMatrix ht, kronIdMap_mul, LinearMap.comp_apply]
  exact net.norm_kronIdMap_weights_pow_sub_le ht (kronIdMap (consensusProjMatrix (Fin n)) x)

/-- Total-variation bound `∑ j, |(W^t) i j - n⁻¹| ≤ √n * σ₂^t` for `1 ≤ t`. -/
theorem sum_abs_weights_pow_sub_inv_le {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    ∑ j : Fin n, |(net.weights ^ t) i j - (n : ℝ)⁻¹| ≤ Real.sqrt n * net.secondLargestSV ^ t := by
  let A : Matrix (Fin n) (Fin n) ℝ := net.weights ^ t - consensusAvgMatrix n
  have hAsymm : A.IsSymm := (net.isSymm_weights_pow t).sub (consensusAvgMatrix_transpose n)
  let e : Fin n → ℝ := Pi.single i 1
  have hAe : ∀ j, A i j = (A *ᵥ e) j := fun j ↦ by
    have hij : A i j = A j i := congrFun (congrFun hAsymm j) i
    simp [e, hij, mulVec, dotProduct, Pi.single_apply]
  have hnorm_Ae : ‖WithLp.toLp 2 (A *ᵥ e)‖ ≤ net.secondLargestSV ^ t := by
    have hle := net.norm_kronIdMap_weights_pow_sub_le ht (WithLp.toLp 2 e)
    have he1 : ‖WithLp.toLp 2 e‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
      simp [e, Pi.single_apply]
    have hka : kronIdMap A (WithLp.toLp 2 e) = WithLp.toLp 2 (A *ᵥ e) := by
      ext j
      simp [kronIdMap_apply, mulVec, dotProduct, smul_eq_mul]
    rw [hka, he1, mul_one] at hle
    exact hle
  have hcs : (∑ j : Fin n, |(net.weights ^ t) i j - (n : ℝ)⁻¹|) ^ 2 ≤
      (Real.sqrt n * net.secondLargestSV ^ t) ^ 2 := by
    have heq : ∑ j : Fin n, |(net.weights ^ t) i j - (n : ℝ)⁻¹| =
        ∑ j : Fin n, (1 : ℝ) * |A i j| :=
      Finset.sum_congr rfl fun j _ ↦ by simp [A, consensusAvgMatrix_apply]
    rw [heq]
    calc (∑ j : Fin n, (1 : ℝ) * |A i j|) ^ 2
        ≤ (∑ _ : Fin n, (1 : ℝ) ^ 2) * (∑ j : Fin n, |A i j| ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (n : ℝ) * ‖WithLp.toLp 2 (A *ᵥ e)‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp [hAe, sq_abs]
      _ ≤ (n : ℝ) * (net.secondLargestSV ^ t) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hnorm_Ae 2) (Nat.cast_nonneg n)
      _ = (Real.sqrt n * net.secondLargestSV ^ t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact le_of_sq_le_sq hcs
    (mul_nonneg (Real.sqrt_nonneg n) (pow_nonneg net.secondLargestSV_nonneg t))

/-! ### 5. Helpers for `(1 - W^t) ⊗ I_V` and Logarithmic Round Thresholds -/

omit [NeZero n] in
private lemma norm_kronIdMap_doublyStochastic_le {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : PiLp 2 fun _ : Fin n ↦ V) :
    ‖kronIdMap M x‖ ≤ ‖x‖ := by
  have hsq : ‖kronIdMap M x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    calc ∑ i, ‖kronIdMap M x i‖ ^ 2
        ≤ ∑ i, (∑ j, Real.sqrt (M i j) * (Real.sqrt (M i j) * ‖x j‖)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖∑ j, M i j • x j‖ ≤ ∑ j, ‖M i j • x j‖ := norm_sum_le _ _
            _ = ∑ j, M i j * ‖x j‖ := Finset.sum_congr rfl fun j _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hM)]
            _ = ∑ j, Real.sqrt (M i j) * (Real.sqrt (M i j) * ‖x j‖) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [← mul_assoc, Real.mul_self_sqrt (nonneg_of_mem_doublyStochastic hM)]
      _ ≤ ∑ i, (∑ j, (Real.sqrt (M i j)) ^ 2) * (∑ j, (Real.sqrt (M i j) * ‖x j‖) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = ∑ i, ∑ j, M i j * ‖x j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : ∑ j, (Real.sqrt (M i j)) ^ 2 = 1 := by
            simp_rw [Real.sq_sqrt (nonneg_of_mem_doublyStochastic hM)]
            exact sum_row_of_mem_doublyStochastic hM i
          rw [h1, one_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (nonneg_of_mem_doublyStochastic hM)]
      _ = ∑ j, ‖x j‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hM j, one_mul]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Contraction bound `‖kronIdMap (1 - W^t) x‖ ≤ 2 * ‖x‖`. -/
theorem norm_kronIdMap_one_sub_weights_pow_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (t : ℕ) (x : PiLp 2 fun _ : Fin n ↦ V) :
    ‖kronIdMap (1 - net.weights ^ t) x‖ ≤ 2 * ‖x‖ := by
  rw [kronIdMap_sub, kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply]
  calc ‖x - kronIdMap (net.weights ^ t) x‖ ≤ ‖x‖ + ‖kronIdMap (net.weights ^ t) x‖ :=
        norm_sub_le _ _
    _ ≤ ‖x‖ + ‖x‖ := by
        gcongr
        exact norm_kronIdMap_doublyStochastic_le (net.weights_pow_mem_doublyStochastic t) x
    _ = 2 * ‖x‖ := by ring

/-- Shifting `x` by any replicated vector `WithLp.toLp 2 (fun _ ↦ z)` leaves
`kronIdMap (1 - W^t) x` unchanged. -/
theorem kronIdMap_one_sub_weights_pow_sub_replicate {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (t : ℕ) (x : PiLp 2 fun _ : Fin n ↦ V) (z : V) :
    kronIdMap (1 - net.weights ^ t) x =
      kronIdMap (1 - net.weights ^ t) (x - WithLp.toLp 2 fun _ : Fin n ↦ z) := by
  have hz : kronIdMap (1 - net.weights ^ t) (WithLp.toLp 2 fun _ : Fin n ↦ z) = 0 := by
    ext i
    have hrow : ∑ j : Fin n, (1 - net.weights ^ t) i j = 0 := by
      simp [Matrix.sub_apply, Matrix.one_apply,
        sum_row_of_mem_doublyStochastic (net.weights_pow_mem_doublyStochastic t) i]
    simp only [kronIdMap_apply, PiLp.zero_apply, ← Finset.sum_smul, hrow, zero_smul]
  rw [map_sub, hz, sub_zero]

/-- Component sum of `kronIdMap (1 - W^t) x` vanishes identically. -/
theorem sum_kronIdMap_one_sub_weights_pow_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (t : ℕ) (x : PiLp 2 fun _ : Fin n ↦ V) :
    ∑ i : Fin n, kronIdMap (1 - net.weights ^ t) x i = 0 := by
  simp only [kronIdMap_apply, Matrix.sub_apply, Matrix.one_apply, sub_smul, ite_smul, one_smul,
    zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, (net.weights ^ t) i j • x j = ∑ j : Fin n, x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul,
      sum_col_of_mem_doublyStochastic (net.weights_pow_mem_doublyStochastic t) j, one_smul]
  rw [hswap, sub_self]

/-- When `0 < net.secondLargestSV` and `0 < c`, `Real.logb net.secondLargestSV c < t` implies
`net.secondLargestSV ^ t < c`. -/
theorem logb_lt_imp_pow_lt (hσ : 0 < net.secondLargestSV) {c : ℝ} (hc : 0 < c) {t : ℕ}
    (ht : Real.logb net.secondLargestSV c < (t : ℝ)) :
    net.secondLargestSV ^ t < c := by
  have hlog : Real.log net.secondLargestSV < 0 := Real.log_neg hσ net.secondLargestSV_lt_one
  rw [Real.logb, div_lt_iff_of_neg hlog] at ht
  rw [← Real.log_pow] at ht
  exact (Real.log_lt_log_iff (pow_pos hσ t) hc).mp ht

/-- When `0 < net.secondLargestSV` and `0 < c`, `Real.logb net.secondLargestSV c ≤ t` implies
`net.secondLargestSV ^ t ≤ c`. -/
theorem logb_le_imp_pow_le (hσ : 0 < net.secondLargestSV) {c : ℝ} (hc : 0 < c) {t : ℕ}
    (ht : Real.logb net.secondLargestSV c ≤ (t : ℝ)) :
    net.secondLargestSV ^ t ≤ c := by
  have hlog : Real.log net.secondLargestSV < 0 := Real.log_neg hσ net.secondLargestSV_lt_one
  rw [Real.logb, div_le_iff_of_neg hlog] at ht
  rw [← Real.log_pow] at ht
  exact (Real.log_le_log_iff (pow_pos hσ t) hc).mp ht

/-- When `0 < net.secondLargestSV` and `0 < c`, `⌈Real.logb net.secondLargestSV c⌉ ≤ (t : ℤ)`
implies `net.secondLargestSV ^ t ≤ c`. -/
theorem ceil_logb_le_imp_pow_le (hσ : 0 < net.secondLargestSV) {c : ℝ} (hc : 0 < c) {t : ℕ}
    (ht : ⌈Real.logb net.secondLargestSV c⌉ ≤ (t : ℤ)) :
    net.secondLargestSV ^ t ≤ c :=
  net.logb_le_imp_pow_le hσ hc ((Int.le_ceil _).trans (by exact_mod_cast ht))

end SpectralContraction

end DoublyStochasticNetwork

/-! ### 6. Intended-Domain Witnesses -/

section Witnesses

/-- Uniform doubly stochastic complete-graph network on `n ≥ 2` agents. -/
noncomputable def uniformCompleteNetwork (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    DoublyStochasticNetwork n where
  graph := ⊤
  connected :=
    { preconnected := SimpleGraph.preconnected_top
      nonempty := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩ }
  weights := consensusAvgMatrix n
  doublyStochastic_weights := by
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by simp, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simp [mul_inv_cancel₀ hne]
  symm := consensusAvgMatrix_transpose n
  diag_pos _ := by
    rw [consensusAvgMatrix_apply, inv_pos]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  diag_lt_one _ := by
    rw [consensusAvgMatrix_apply]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  pos_iff_adj _ _ hij := by
    rw [consensusAvgMatrix_apply, SimpleGraph.top_adj]
    refine iff_of_true ?_ hij
    rw [inv_pos]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))

/-- Two-agent lazy complete-graph network with diagonal weight `2 / 3` and off-diagonal `1 / 3`. -/
noncomputable def twoNodeLazyNetwork : DoublyStochasticNetwork 2 where
  graph := ⊤
  connected := { preconnected := SimpleGraph.preconnected_top, nonempty := ⟨0⟩ }
  weights := Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else 1 / 3
  doublyStochastic_weights := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  symm := by
    ext i j
    simp [eq_comm]
  diag_pos _ := by norm_num
  diag_lt_one _ := by norm_num
  pos_iff_adj i j hij := by simp [hij]

/-- `twoNodeLazyNetwork` has strictly positive second largest singular value `1 / 3`. -/
theorem twoNodeLazyNetwork_secondLargestSV_pos : 0 < twoNodeLazyNetwork.secondLargestSV := by
  let hW := twoNodeLazyNetwork.isHermitian_weights
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  have htr_mat : twoNodeLazyNetwork.weights.trace = 4 / 3 := by
    simp [twoNodeLazyNetwork, trace]
    norm_num
  have htr_eig : twoNodeLazyNetwork.weights.trace =
      hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
        hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ := by
    rw [hW.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hsum : ∑ i : Fin 2, hW.eigenvalues i =
        ∑ k : Fin (Fintype.card (Fin 2)), hW.eigenvalues₀ k := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [e, IsHermitian.eigenvalues]
    rw [hsum]
    have h2 : ∀ f : Fin (Fintype.card (Fin 2)) → ℝ,
        ∑ k, f k = f ⟨0, Fintype.card_pos⟩ + f ⟨1, by rw [Fintype.card_fin]; omega⟩ := by
      intro f
      have hcard := Fintype.card_fin 2
      let e2 : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := Fin.castOrderIso hcard.symm |>.toEquiv
      rw [← e2.sum_comp, Fin.sum_univ_two]
      rfl
    exact h2 hW.eigenvalues₀
  have h1 : hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ = 1 / 3 := by
    have h0 := twoNodeLazyNetwork.eigenvalues₀_zero_eq_one
    linarith
  have hle : |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩| ≤
      twoNodeLazyNetwork.secondLargestSV :=
    twoNodeLazyNetwork.abs_eigenvalues₀_le_secondLargestSV
      (k := ⟨1, by rw [Fintype.card_fin]; omega⟩) (by simp)
  rw [h1] at hle
  linarith [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]

end Witnesses

end Papers.arxiv_2304_08241
