module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhusudan Kumar Sinha, Arun Pachai Kannu,
   "Generalized Sparse Regression Codes for Short Block Lengths", arXiv:2303.13860 (v1),
   https://arxiv.org/abs/2303.13860v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Generalized SPARC Encoding and Sub-Block Partitioning

Formalization of Section II-A (Sub-block Structure Encoding, SSE), Section II-B (Sub-block
Partitioning Algorithm, SPA), and the Section II-C bit-count comparison between SSE and Sub-block
Free Encoding (SFE) from Sinha and Kannu, *Generalized Sparse Regression Codes for Short Block
Lengths* (`arXiv:2303.13860v1`).

## Main declarations

- Sub-block partitions and SSE codewords (`SubblockPartition`, `SubblockPartition.blockStart`,
  `SubblockPartition.blockCol`, `SubblockPartition.blockCols`, `SubblockPartition.IsPowTwoSizes`,
  `SubblockPartition.IsFull`, `SubblockPartition.IsValidSelection`, `HasUnitNormCols`,
  `unitConstellation`, `sparseVec`, `sseCodeword`, `sseCodeword_eq_mulVec`,
  `ncard_support_sparseVec`, `sseBitCount`, `sseBitCountNat`, `realChannelUses`, `sseCodeRate`).
- Sub-block Partitioning Algorithm (`spaRem`, `spaSize`, `spaPartition`): closed-form two-level
  power-of-two characterization (`spaSize_eq_two_pow_of_lt`, `spaSize_eq_two_pow_succ_of_ge`,
  `spaSize_eq_ite`), iterative cumulative-sum identity (`spaSize_eq_sub_sum_formula`),
  feasibility (`spaSize_pos`, `sum_spaSize_le`, `sum_spaSize_eq`), monotonicity and ratio bounds
  (`spaSize_mono`, `spaSize_last_le_two_mul_first`, `div_two_mul_lt_spaSize`), continuous log
  upper bound (`continuous_logb_bound`), and exact discrete global optimality (`spa_optimal`,
  `spa_optimal_sseBitCount`).
- SFE codewords, bit-count, and combinatorial dominance (`sfeCodeword`, `sfeBitCount`,
  `sfeBitCountNat`, `prod_le_choose_sum`, `sseBitCount_le_sfeBitCount`).
- Concrete Section II-B and Section VI parameter checks (`spa_example_23_3`, `sse_mub64_k6`,
  `sse_mub64_k5_lt_sfe`, `sse_gold127_k5`, `sse_gold127_k6`, `sse_unit_norm_dictionary_witness`).

## Source correspondence

From `bare_conf.tex` (`arXiv:2303.13860v1`):

- `\label{sec:sse}`, `\eqref{cw1}`, `\eqref{cw2}`: `SubblockPartition`, `sparseVec`,
  `sseCodeword`, `sseCodeword_eq_mulVec`, `ncard_support_sparseVec`.
- `\eqref{nbsse}`: `sseBitCount`, `sseBitCountNat`, `sseBitCount_eq_natCast`, `realChannelUses`,
  `sseCodeRate`.
- `\label{sec:spa}`: `spaRem`, `spaSize`, `spaPartition`, `spaSize_eq_ite`,
  `spaSize_eq_sub_sum_formula`, `spaSize_mono`, `spaSize_last_le_two_mul_first`,
  `div_two_mul_lt_spaSize`, `continuous_logb_bound`, `spa_optimal`, `spa_optimal_sseBitCount`,
  `spa_example_23_3`.
- `\eqref{nbsc}` and dominance: `sfeCodeword`, `sfeBitCount`, `sfeBitCountNat`,
  `prod_le_choose_sum`, `sseBitCount_le_sfeBitCount`.

## Formalization notes

None for Section II-A, Section II-B, and `\eqref{nbsc}` (the recursive indexing formula in
Section II-C is addressed in `CombinadicIndexing.lean` and `README.md` under
`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2303_13860

open scoped BigOperators

/-! ### 1. Sub-block partitions and Section II-A (SSE) codewords -/

section SubblockPartition

/-- An ordered partition of at most `L` dictionary columns into `K` nonempty contiguous
sub-blocks, where sub-block `k` has `sizes k` columns. -/
@[ext]
structure SubblockPartition (K L : ℕ) where
  /-- Number of columns in each sub-block `k : Fin K`. -/
  sizes : Fin K → ℕ
  /-- Every sub-block has at least one column. -/
  pos : ∀ k, 0 < sizes k
  /-- The total number of columns used across all sub-blocks does not exceed `L`. -/
  sum_le : ∑ k, sizes k ≤ L

variable {K L : ℕ}

/-- Starting column offset in `0, ..., L - 1` of the `k`-th sub-block of `P`. -/
def SubblockPartition.blockStart (P : SubblockPartition K L) (k : Fin K) : ℕ :=
  ∑ j : Fin K, if j < k then P.sizes j else 0

theorem SubblockPartition.blockStart_def (P : SubblockPartition K L) (k : Fin K) :
    P.blockStart k = ∑ j : Fin K, if j < k then P.sizes j else 0 := by rfl

lemma SubblockPartition.blockStart_add_sizes_le (P : SubblockPartition K L) (k : Fin K) :
    P.blockStart k + P.sizes k ≤ ∑ j : Fin K, P.sizes j := by
  rw [SubblockPartition.blockStart_def]
  have h1 : P.sizes k = ∑ j : Fin K, if j = k then P.sizes j else 0 := by simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj1 : j < k <;> by_cases hj2 : j = k
  · exact absurd hj2 (ne_of_lt hj1)
  · simp [hj1, hj2]
  · subst hj2
    simp
  · simp [hj1, hj2]

lemma SubblockPartition.blockStart_add_sizes_le_of_lt (P : SubblockPartition K L)
    {k₁ k₂ : Fin K} (h : k₁ < k₂) :
    P.blockStart k₁ + P.sizes k₁ ≤ P.blockStart k₂ := by
  simp only [SubblockPartition.blockStart_def]
  have h1 : P.sizes k₁ = ∑ j : Fin K, if j = k₁ then P.sizes j else 0 := by simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj1 : j = k₁ <;> by_cases hlt : j < k₁ <;> by_cases hj2 : j < k₂
  · exact absurd (hj1 ▸ hlt) (lt_irrefl _)
  · exact absurd (hj1 ▸ hlt) (lt_irrefl _)
  · subst hj1
    simp [hj2]
  · subst hj1
    exact absurd h hj2
  · simp [hj1, hlt, hj2]
  · exact absurd (lt_trans hlt h) hj2
  · simp [hj1, hlt, hj2]
  · simp [hj1, hlt, hj2]

/-- The `j`-th column index in `Fin L` belonging to the `k`-th sub-block of `P`. -/
def SubblockPartition.blockCol (P : SubblockPartition K L) (k : Fin K)
    (j : Fin (P.sizes k)) : Fin L :=
  ⟨P.blockStart k + j.1, by
    have h1 := P.blockStart_add_sizes_le k
    have h2 := P.sum_le
    omega⟩

theorem SubblockPartition.blockCol_def (P : SubblockPartition K L) (k : Fin K)
    (j : Fin (P.sizes k)) :
    (P.blockCol k j : ℕ) = P.blockStart k + j.1 := by rfl

lemma SubblockPartition.blockCol_injective (P : SubblockPartition K L) :
    Function.Injective (fun p : (k : Fin K) × Fin (P.sizes k) ↦ P.blockCol p.1 p.2) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  have hval : P.blockStart k₁ + j₁.1 = P.blockStart k₂ + j₂.1 := congrArg Fin.val h
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := P.blockStart_add_sizes_le_of_lt hlt
    omega
  · have hj : j₁ = j₂ := Fin.ext (by omega)
    simp [hj]
  · have := P.blockStart_add_sizes_le_of_lt hgt
    omega

/-- The set of dictionary column indices belonging to the `k`-th sub-block of `P`. -/
def SubblockPartition.blockCols (P : SubblockPartition K L) (k : Fin K) : Finset (Fin L) :=
  Finset.univ.image (P.blockCol k)

theorem SubblockPartition.blockCols_def (P : SubblockPartition K L) (k : Fin K) :
    P.blockCols k = Finset.univ.image (P.blockCol k) := by rfl

/-- Cardinality of the `k`-th sub-block equals `P.sizes k`. -/
theorem SubblockPartition.card_blockCols (P : SubblockPartition K L) (k : Fin K) :
    (P.blockCols k).card = P.sizes k := by
  rw [blockCols_def, Finset.card_image_of_injective]
  · exact Finset.card_fin (P.sizes k)
  · intro j₁ j₂ h
    exact (eq_of_heq (Sigma.ext_iff.mp (@blockCol_injective K L P ⟨k, j₁⟩ ⟨k, j₂⟩ h)).2)

/-- Distinct sub-blocks occupy pairwise disjoint column index sets. -/
theorem SubblockPartition.disjoint_blockCols (P : SubblockPartition K L)
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) :
    Disjoint (P.blockCols k₁) (P.blockCols k₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [blockCols_def, Finset.mem_image, Finset.mem_univ, true_and] at hi₁ hi₂
  rcases hi₁ with ⟨j₁, rfl⟩
  rcases hi₂ with ⟨j₂, hj₂⟩
  exact hne (Sigma.ext_iff.mp (@blockCol_injective K L P ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hj₂.symm)).1

/-- A sub-block partition has power-of-two sub-block sizes when every `P.sizes k = 2 ^ e`. -/
def SubblockPartition.IsPowTwoSizes (P : SubblockPartition K L) : Prop :=
  ∀ k : Fin K, ∃ e : ℕ, P.sizes k = 2 ^ e

theorem SubblockPartition.isPowTwoSizes_def (P : SubblockPartition K L) :
    P.IsPowTwoSizes = ∀ k : Fin K, ∃ e : ℕ, P.sizes k = 2 ^ e := by rfl

/-- A partition is full when all `L` columns of the dictionary matrix are used (`∑ L_k = L`). -/
def SubblockPartition.IsFull (P : SubblockPartition K L) : Prop :=
  ∑ k : Fin K, P.sizes k = L

theorem SubblockPartition.isFull_def (P : SubblockPartition K L) :
    P.IsFull = (∑ k : Fin K, P.sizes k = L) := by rfl

/-- A column selection `α : Fin K → Fin L` respects `P` when each `α k` lies in
`P.blockCols k`. -/
def SubblockPartition.IsValidSelection (P : SubblockPartition K L) (α : Fin K → Fin L) : Prop :=
  ∀ k : Fin K, α k ∈ P.blockCols k

theorem SubblockPartition.isValidSelection_def (P : SubblockPartition K L)
    (α : Fin K → Fin L) :
    P.IsValidSelection α = ∀ k : Fin K, α k ∈ P.blockCols k := by rfl

/-- Any valid sub-block selection `α : Fin K → Fin L` is injective. -/
theorem SubblockPartition.IsValidSelection.injective {P : SubblockPartition K L}
    {α : Fin K → Fin L} (hα : P.IsValidSelection α) : Function.Injective α := by
  intro k₁ k₂ h
  by_contra hne
  have hdisj := P.disjoint_blockCols hne
  exact Finset.disjoint_left.mp hdisj (hα k₁) (h ▸ hα k₂)

/-- Predicate stating that dictionary columns `A.col j` have unit Euclidean norm. -/
def HasUnitNormCols {N L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin N) (Fin L) 𝕜) : Prop :=
  ∀ j : Fin L, ‖Matrix.frameCol A j‖ = 1

theorem hasUnitNormCols_def {N L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin L) 𝕜) :
    HasUnitNormCols A = ∀ j : Fin L, ‖Matrix.frameCol A j‖ = 1 := by rfl

/-- Standard unmodulated (`M = 1`) constellation `fun _ ↦ 1`, corresponding to Section II-A's
case where `β_k = +1` for all `k`. -/
def unitConstellation (𝕜 : Type*) [One 𝕜] : Fin 1 → 𝕜 := fun _ ↦ 1

theorem unitConstellation_def (𝕜 : Type*) [One 𝕜] :
    unitConstellation 𝕜 = fun _ : Fin 1 ↦ (1 : 𝕜) := by rfl

theorem unitConstellation_apply (𝕜 : Type*) [One 𝕜] (m : Fin 1) :
    unitConstellation 𝕜 m = 1 := by rfl

end SubblockPartition

section SparseCodeword

variable {N L K M : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Sparse vector `x : Fin L → 𝕜` supported on `α` with coefficients `β`. When `α` is
injective, `sparseVec α β (α k) = β k` and all other entries vanish. -/
def sparseVec {L K : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜]
    (α : Fin K → Fin L) (β : Fin K → 𝕜) : Fin L → 𝕜 :=
  fun i ↦ ∑ k : Fin K, if α k = i then β k else 0

theorem sparseVec_def {L K : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜]
    (α : Fin K → Fin L) (β : Fin K → 𝕜) :
    sparseVec α β = fun i ↦ ∑ k : Fin K, if α k = i then β k else 0 := by rfl

/-- At an injective support map `α`, the entry of `sparseVec α β` at `α k` equals `β k`. -/
theorem sparseVec_apply_of_injective {L K : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜]
    {α : Fin K → Fin L} (hα : Function.Injective α) (β : Fin K → 𝕜) (k : Fin K) :
    sparseVec α β (α k) = β k := by
  simp only [sparseVec_def]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne
    have hne' : α j ≠ α k := fun h ↦ hne (hα h)
    simp [hne']
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Outside `Set.range α`, every coordinate of `sparseVec α β` vanishes. -/
theorem sparseVec_eq_zero_of_not_mem_range {L K : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜]
    (α : Fin K → Fin L) (β : Fin K → 𝕜) {i : Fin L} (hi : i ∉ Set.range α) :
    sparseVec α β i = 0 := by
  simp only [sparseVec_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : α k ≠ i := fun h ↦ hi ⟨k, h⟩
  simp [hne]

/-- When `α` is injective and every modulation symbol `β k` is nonzero, the sparse signal
`sparseVec α β` has support of cardinality exactly `K`. -/
theorem ncard_support_sparseVec {L K : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜]
    {α : Fin K → Fin L} (hα : Function.Injective α) {β : Fin K → 𝕜} (hβ : ∀ k, β k ≠ 0) :
    (Function.support (sparseVec α β)).ncard = K := by
  have hsupp : Function.support (sparseVec α β) = Set.range α := by
    ext i
    simp only [Function.mem_support, Set.mem_range]
    constructor
    · intro hi
      by_contra hnot
      exact hi (sparseVec_eq_zero_of_not_mem_range α β hnot)
    · rintro ⟨k, rfl⟩
      rw [sparseVec_apply_of_injective hα β k]
      exact hβ k
  rw [hsupp, ← Set.image_univ, Set.ncard_image_of_injective _ hα]
  simp

/-- Sparse regression codeword `s = ∑ k, β k • A_{α k}` in `EuclideanSpace 𝕜 (Fin N)`
(\eqref{cw1}). -/
noncomputable def sseCodeword (A : Matrix (Fin N) (Fin L) 𝕜)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) : EuclideanSpace 𝕜 (Fin N) :=
  ∑ k : Fin K, β k • Matrix.frameCol A (α k)

theorem sseCodeword_def (A : Matrix (Fin N) (Fin L) 𝕜)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) :
    sseCodeword A α β = ∑ k : Fin K, β k • Matrix.frameCol A (α k) := by rfl

/-- SFE codeword formed by summing any `K`-subset `S : Finset (Fin L)` of columns modulated by
constellation symbols `β : Fin L → 𝕜`. -/
noncomputable def sfeCodeword (A : Matrix (Fin N) (Fin L) 𝕜)
    (S : Finset (Fin L)) (β : Fin L → 𝕜) : EuclideanSpace 𝕜 (Fin N) :=
  ∑ i ∈ S, β i • Matrix.frameCol A i

theorem sfeCodeword_def (A : Matrix (Fin N) (Fin L) 𝕜)
    (S : Finset (Fin L)) (β : Fin L → 𝕜) :
    sfeCodeword A S β = ∑ i ∈ S, β i • Matrix.frameCol A i := by rfl

/-- Matrix-vector equivalence `\eqref{cw1} = \eqref{cw2}`: the sparse linear combination of
selected columns equals `A *ᵥ sparseVec α β`. -/
theorem sseCodeword_eq_mulVec (A : Matrix (Fin N) (Fin L) 𝕜)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) :
    sseCodeword A α β = WithLp.toLp 2 (A.mulVec (sparseVec α β)) := by
  refine PiLp.ext fun r ↦ ?_
  simp only [sseCodeword_def, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.frameCol_apply, Matrix.mulVec, dotProduct,
    sparseVec_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (α k)]
  · simp [mul_comm]
  · intro i _ hi
    simp [hi.symm]
  · intro hk
    exact absurd (Finset.mem_univ (α k)) hk

/-- Information bit count \eqref{nbsse} for SSE: `N_b = K log₂ M + ∑_{k=1}^K log₂ L_k`. -/
noncomputable def sseBitCount (K M : ℕ) (sizes : Fin K → ℕ) : ℝ :=
  (K : ℝ) * Real.logb 2 M + ∑ k : Fin K, Real.logb 2 (sizes k)

theorem sseBitCount_def (K M : ℕ) (sizes : Fin K → ℕ) :
    sseBitCount K M sizes = (K : ℝ) * Real.logb 2 M + ∑ k : Fin K, Real.logb 2 (sizes k) := by
  rfl

/-- Exact integer information bit count `K * log₂ M + ∑ k, log₂ (sizes k)` when `M` and each
`sizes k` are powers of two. -/
def sseBitCountNat (K M : ℕ) (sizes : Fin K → ℕ) : ℕ :=
  K * Nat.log 2 M + ∑ k : Fin K, Nat.log 2 (sizes k)

theorem sseBitCountNat_def (K M : ℕ) (sizes : Fin K → ℕ) :
    sseBitCountNat K M sizes = K * Nat.log 2 M + ∑ k : Fin K, Nat.log 2 (sizes k) := by rfl

private lemma logb_two_pow (e : ℕ) : Real.logb 2 ((2 ^ e : ℕ) : ℝ) = (e : ℝ) := by
  push_cast
  rw [Real.logb_pow]
  simp

private lemma nat_log_two_pow (e : ℕ) : Nat.log 2 (2 ^ e) = e :=
  Nat.log_pow (by norm_num) e

/-- When `M` and every `sizes k` are powers of two, `sseBitCount` equals
`(sseBitCountNat : ℝ)`. -/
theorem sseBitCount_eq_natCast {K M : ℕ} {sizes : Fin K → ℕ}
    (hM : ∃ r : ℕ, M = 2 ^ r) (hS : ∀ k : Fin K, ∃ e : ℕ, sizes k = 2 ^ e) :
    sseBitCount K M sizes = (sseBitCountNat K M sizes : ℝ) := by
  rcases hM with ⟨r, rfl⟩
  have hsum : ∑ k : Fin K, Real.logb 2 (sizes k) =
      ((∑ k : Fin K, Nat.log 2 (sizes k) : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hS k with ⟨e, hk⟩
    rw [hk, logb_two_pow, nat_log_two_pow]
  rw [sseBitCount_def, sseBitCountNat_def, logb_two_pow, nat_log_two_pow, hsum]
  push_cast
  ring

/-- Number of real channel uses: `N` when both `A` and the constellation `constel` are
real-valued, and `2N` when at least one has a complex entry. -/
noncomputable def realChannelUses (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) : ℕ :=
  by classical
  exact if (∀ i j, RCLike.im (A i j) = 0) ∧ (∀ m, RCLike.im (constel m) = 0) then N else 2 * N

theorem realChannelUses_def (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) :
    realChannelUses A constel =
      (by classical exact
        if (∀ i j, RCLike.im (A i j) = 0) ∧ (∀ m, RCLike.im (constel m) = 0) then N
        else 2 * N) := by rfl

/-- Over `ℝ`, the number of real channel uses equals `N`. -/
theorem realChannelUses_real (A : Matrix (Fin N) (Fin L) ℝ) (constel : Fin M → ℝ) :
    realChannelUses A constel = N := by
  classical
  simp [realChannelUses_def]

/-- Over `ℂ`, if at least one entry of `A` or `constel` has nonzero imaginary part, the number
of real channel uses equals `2 * N`. -/
theorem realChannelUses_complex_of_not_real (A : Matrix (Fin N) (Fin L) ℂ)
    (constel : Fin M → ℂ)
    (h : ¬ ((∀ i j, RCLike.im (A i j) = 0) ∧ (∀ m, RCLike.im (constel m) = 0))) :
    realChannelUses A constel = 2 * N := by
  classical
  rw [realChannelUses_def]
  exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- If `0 < N`, the number of real channel uses is strictly positive. -/
theorem realChannelUses_pos (hN : 0 < N) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) : 0 < realChannelUses A constel := by
  classical
  rw [realChannelUses_def]
  split_ifs <;> omega

/-- SSE code rate in bits per real channel use (bpcu). Requires `0 < N`. -/
noncomputable def sseCodeRate (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (sizes : Fin K → ℕ) : ℝ :=
  sseBitCount K M sizes / (realChannelUses A constel : ℝ)

theorem sseCodeRate_def (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (sizes : Fin K → ℕ) :
    sseCodeRate A constel sizes =
      sseBitCount K M sizes / (realChannelUses A constel : ℝ) := by rfl

end SparseCodeword

/-! ### 2. Section II-B: Sub-block Partitioning Algorithm (SPA) and global optimality -/

section SPA

/-- Remaining columns after choosing the first `k` sub-block sizes via SPA. -/
def spaRem (L K : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => spaRem L K k - 2 ^ Nat.log 2 (spaRem L K k / (K - k))

theorem spaRem_zero (L K : ℕ) : spaRem L K 0 = L := by rfl

theorem spaRem_succ (L K k : ℕ) :
    spaRem L K (k + 1) = spaRem L K k - 2 ^ Nat.log 2 (spaRem L K k / (K - k)) := by rfl

/-- Sub-block sizes produced by the Sub-block Partitioning Algorithm (Section II-B):
`L_k = 2 ^ ⌊log₂ ((L - ∑_{m < k} L_m) / (K - k))⌋`. -/
def spaSize (L K : ℕ) (k : Fin K) : ℕ :=
  2 ^ Nat.log 2 (spaRem L K k.1 / (K - k.1))

theorem spaSize_def (L K : ℕ) (k : Fin K) :
    spaSize L K k = 2 ^ Nat.log 2 (spaRem L K k.1 / (K - k.1)) := by rfl

private lemma spa_params {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) :
    let e := Nat.log 2 (L / K)
    let P := 2 ^ e
    let r := L - K * P
    let m := r / P
    let s := r % P
    P = 2 ^ e ∧ 0 < P ∧ L = K * P + r ∧ r < K * P ∧ m < K ∧ r = m * P + s ∧ s < P := by
  intro e P r m s
  have h1 : 1 ≤ L / K := (Nat.le_div_iff_mul_le hK).2 (by omega)
  have hdiv_ne : L / K ≠ 0 := by omega
  have hlow : P ≤ L / K := Nat.pow_log_le_self 2 hdiv_ne
  have hhigh : L / K < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) (L / K)
  have hKlow : K * P ≤ L := by
    have hmul : P * K ≤ L := (Nat.le_div_iff_mul_le hK).1 hlow
    simpa [mul_comm] using hmul
  have hKhigh : L < K * (2 * P) := by
    by_contra hge
    have hge' : K * 2 ^ (e + 1) ≤ L := by
      have : K * (2 * P) ≤ L := Nat.le_of_not_lt hge
      rwa [pow_succ']
    have hdiv : 2 ^ (e + 1) ≤ L / K :=
      (Nat.le_div_iff_mul_le hK).2 (by simpa [mul_comm] using hge')
    omega
  have hrlt : r < K * P := by
    have hK2 : K * (2 * P) = K * P + K * P := by ring
    dsimp [r]
    omega
  have hm_lt : m < K := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hrlt)
  have hdiv_mod : r = m * P + s := by
    have h := Nat.div_add_mod r P
    rw [mul_comm] at h
    exact h.symm
  have hs_lt : s < P := Nat.mod_lt r (by positivity)
  exact ⟨rfl, by positivity, by omega, hrlt, hm_lt, hdiv_mod, hs_lt⟩

private lemma spaRem_first_phase (L K e P r m s : ℕ) (hP : P = 2 ^ e)
    (hL : L = K * P + r) (hm : m < K) (hdm : r = m * P + s) (hs : s < P) :
    ∀ k ≤ K - m, spaRem L K k = (K - k) * P + r := by
  intro k hk
  induction k with
  | zero =>
    rw [spaRem_zero, Nat.sub_zero, hL]
  | succ k ih =>
    have hremk := ih (Nat.le_of_succ_le hk)
    have hKc : 0 < K - k := by omega
    have hrem_ge : (K - k) * P ≤ spaRem L K k := by omega
    have hr_lt_rem : r < (K - k) * P := by
      have hm1 : m + 1 ≤ K - k := by omega
      have h1 : (m + 1) * P ≤ (K - k) * P := Nat.mul_le_mul_right P hm1
      rw [Nat.add_mul, one_mul] at h1
      omega
    have hrem_lt : spaRem L K k < (K - k) * 2 ^ (e + 1) := by
      rw [hremk, pow_succ', ← hP]
      have h2 : (K - k) * (2 * P) = (K - k) * P + (K - k) * P := by ring
      omega
    have hlog : Nat.log 2 (spaRem L K k / (K - k)) = e := by
      refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
      · rw [← hP]
        exact (Nat.le_div_iff_mul_le hKc).2 (by simpa [mul_comm] using hrem_ge)
      · exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hrem_lt)
    rw [spaRem_succ, hlog, ← hP, hremk]
    have hsub : (K - k) * P = (K - (k + 1)) * P + P := by
      have : K - k = (K - (k + 1)) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]
    omega

private lemma spaSize_first_phase (L K e P r m s : ℕ) (hP : P = 2 ^ e) (hL : L = K * P + r)
    (hm : m < K) (hdm : r = m * P + s) (hs : s < P) (k : Fin K) (hk : k.1 < K - m) :
    spaSize L K k = P := by
  have hrem := spaRem_first_phase L K e P r m s hP hL hm hdm hs k.1 (Nat.le_of_lt hk)
  have hKc : 0 < K - k.1 := by omega
  have hrem_ge : (K - k.1) * P ≤ spaRem L K k.1 := by omega
  have hr_lt_rem : r < (K - k.1) * P := by
    have hm1 : m + 1 ≤ K - k.1 := by omega
    have h1 : (m + 1) * P ≤ (K - k.1) * P := Nat.mul_le_mul_right P hm1
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hrem_lt : spaRem L K k.1 < (K - k.1) * 2 ^ (e + 1) := by
    rw [hrem, pow_succ', ← hP]
    have h2 : (K - k.1) * (2 * P) = (K - k.1) * P + (K - k.1) * P := by ring
    omega
  have hlog : Nat.log 2 (spaRem L K k.1 / (K - k.1)) = e := by
    refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
    · rw [← hP]
      exact (Nat.le_div_iff_mul_le hKc).2 (by simpa [mul_comm] using hrem_ge)
    · exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hrem_lt)
  rw [spaSize_def, hlog, ← hP]

private lemma spaRem_second_phase (L K e P r m s : ℕ) (hP : P = 2 ^ e)
    (hL : L = K * P + r) (hm : m < K) (hdm : r = m * P + s) (hs : s < P) :
    ∀ j ≤ m, spaRem L K (K - m + j) = (m - j) * (2 * P) + s := by
  intro j hj
  induction j with
  | zero =>
    rw [Nat.add_zero, Nat.sub_zero]
    rw [spaRem_first_phase L K e P r m s hP hL hm hdm hs (K - m) le_rfl]
    have hKsub : K - (K - m) = m := by omega
    rw [hKsub, hdm]
    ring
  | succ j ih =>
    have hremj := ih (Nat.le_of_lt hj)
    have hm_sub : 0 < m - j := by omega
    have hrem_ge : (m - j) * (2 * P) ≤ spaRem L K (K - m + j) := by omega
    have hs_lt_mul : s < (m - j) * (2 * P) := by
      have h1 : 2 * P ≤ (m - j) * (2 * P) := Nat.le_mul_of_pos_left _ hm_sub
      omega
    have hrem_lt : spaRem L K (K - m + j) < (m - j) * 2 ^ (e + 2) := by
      rw [hremj, pow_succ' _ (e + 1), pow_succ', ← hP]
      have h2 : (m - j) * (2 * (2 * P)) = (m - j) * (2 * P) + (m - j) * (2 * P) := by ring
      omega
    have hsubK : K - (K - m + j) = m - j := by omega
    have hlog : Nat.log 2 (spaRem L K (K - m + j) / (K - (K - m + j))) = e + 1 := by
      rw [hsubK]
      refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
      · rw [pow_succ', ← hP]
        exact (Nat.le_div_iff_mul_le hm_sub).2 (by simpa [mul_comm] using hrem_ge)
      · exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hrem_lt)
    have hadd : K - m + (j + 1) = (K - m + j) + 1 := by omega
    rw [hadd, spaRem_succ, hlog, pow_succ', ← hP, hremj]
    have hsubm : (m - j) * (2 * P) = (m - (j + 1)) * (2 * P) + 2 * P := by
      have : m - j = (m - (j + 1)) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]
    have hpow_le : 2 * P ≤ (m - j) * (2 * P) := Nat.le_mul_of_pos_left _ hm_sub
    omega

private lemma spaSize_second_phase (L K e P r m s : ℕ) (hP : P = 2 ^ e) (hL : L = K * P + r)
    (hm : m < K) (hdm : r = m * P + s) (hs : s < P) (k : Fin K) (hk : K - m ≤ k.1) :
    spaSize L K k = 2 * P := by
  let j := k.1 - (K - m)
  have hk_eq : k.1 = K - m + j := by omega
  have hj_lt : j < m := by omega
  have hrem := spaRem_second_phase L K e P r m s hP hL hm hdm hs j (Nat.le_of_lt hj_lt)
  have hm_sub : 0 < m - j := by omega
  have hs_lt_mul : s < (m - j) * (2 * P) := by
    have h1 : 2 * P ≤ (m - j) * (2 * P) := Nat.le_mul_of_pos_left _ hm_sub
    omega
  have hrem_ge : (m - j) * (2 * P) ≤ spaRem L K (K - m + j) := by omega
  have hrem_lt : spaRem L K (K - m + j) < (m - j) * 2 ^ (e + 2) := by
    rw [hrem, pow_succ' _ (e + 1), pow_succ', ← hP]
    have h2 : (m - j) * (2 * (2 * P)) = (m - j) * (2 * P) + (m - j) * (2 * P) := by ring
    omega
  have hsubK : K - (K - m + j) = m - j := by omega
  rw [spaSize_def, hk_eq, hsubK]
  have hlog : Nat.log 2 (spaRem L K (K - m + j) / (m - j)) = e + 1 := by
    refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
    · rw [pow_succ', ← hP]
      exact (Nat.le_div_iff_mul_le hm_sub).2 (by simpa [mul_comm] using hrem_ge)
    · exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hrem_lt)
  rw [hlog, pow_succ', ← hP]

/-- Explicit closed form for the first `K - m` sub-block sizes in SPA (`L_k = 2 ^ e`). -/
theorem spaSize_eq_two_pow_of_lt {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L)
    (k : Fin K)
    (hk : k.1 < K - (L - K * 2 ^ Nat.log 2 (L / K)) / 2 ^ Nat.log 2 (L / K)) :
    spaSize L K k = 2 ^ Nat.log 2 (L / K) := by
  have ⟨hP, _, hL, _, hm, hdm, hs⟩ := spa_params hK hKL
  exact spaSize_first_phase L K _ _ _ _ _ hP hL hm hdm hs k hk

/-- Explicit closed form for the last `m` sub-block sizes in SPA (`L_k = 2 ^ (e + 1)`). -/
theorem spaSize_eq_two_pow_succ_of_ge {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L)
    (k : Fin K)
    (hk : K - (L - K * 2 ^ Nat.log 2 (L / K)) / 2 ^ Nat.log 2 (L / K) ≤ k.1) :
    spaSize L K k = 2 ^ (Nat.log 2 (L / K) + 1) := by
  have ⟨hP, _, hL, _, hm, hdm, hs⟩ := spa_params hK hKL
  rw [pow_succ']
  exact spaSize_second_phase L K _ _ _ _ _ hP hL hm hdm hs k hk

/-- Unified `if`-expression closed form for SPA sub-block sizes. -/
theorem spaSize_eq_ite {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) (k : Fin K) :
    spaSize L K k =
      if k.1 < K - (L - K * 2 ^ Nat.log 2 (L / K)) / 2 ^ Nat.log 2 (L / K)
      then 2 ^ Nat.log 2 (L / K)
      else 2 ^ (Nat.log 2 (L / K) + 1) := by
  split_ifs with hk
  · exact spaSize_eq_two_pow_of_lt hK hKL k hk
  · exact spaSize_eq_two_pow_succ_of_ge hK hKL k (by omega)

/-- Every sub-block size produced by SPA is strictly positive. -/
theorem spaSize_pos (L K : ℕ) (k : Fin K) :
    0 < spaSize L K k := by
  rw [spaSize_def]
  positivity

/-- Every sub-block size produced by SPA is a power of two. -/
theorem spaSize_isPowTwo (L K : ℕ) (k : Fin K) :
    ∃ e : ℕ, spaSize L K k = 2 ^ e :=
  ⟨Nat.log 2 (spaRem L K k.1 / (K - k.1)), rfl⟩

private lemma card_filter_lt_eq (K t : ℕ) (ht : t ≤ K) :
    (Finset.univ.filter fun k : Fin K ↦ k.1 < t).card = t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hsub : Finset.univ.filter (fun k : Fin t ↦ k.1 < t) = Finset.univ := by
      ext k
      simp
    rw [hsub, Finset.card_fin]
  · have hsub : Finset.univ.filter (fun k : Fin K ↦ k.1 < t) = Finset.Iio ⟨t, hlt⟩ := by
      ext k
      simp [Fin.lt_def]
    rw [hsub, Fin.card_Iio]

private lemma card_filter_not_lt_eq (K t : ℕ) (ht : t ≤ K) :
    (Finset.univ.filter fun k : Fin K ↦ ¬ k.1 < t).card = K - t := by
  have htot : (∑ k : Fin K, if k.1 < t then 1 else 0) +
      (∑ k : Fin K, if ¬ k.1 < t then 1 else 0) = K := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ k : Fin K, ((if k.1 < t then 1 else 0) + (if ¬ k.1 < t then 1 else 0)) =
          ∑ _k : Fin K, 1 := Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> omega
      _ = K := by simp
  have h1 := card_filter_lt_eq K t ht
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    mul_one] at htot
  omega

private lemma sum_spaSize_params (L K e P r m s : ℕ) (hP : P = 2 ^ e) (hL : L = K * P + r)
    (hm : m < K) (hdm : r = m * P + s) (hs : s < P) :
    ∑ k : Fin K, spaSize L K k = (K + m) * P ∧ ∑ k : Fin K, spaSize L K k + s = L := by
  have hsplit : ∑ k : Fin K, spaSize L K k =
      (∑ k : Fin K, if k.1 < K - m then P else 2 * P) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · exact spaSize_first_phase L K e P r m s hP hL hm hdm hs k hk
    · exact spaSize_second_phase L K e P r m s hP hL hm hdm hs k (by omega)
  have hcount :
      (∑ k : Fin K, if k.1 < K - m then P else 2 * P) =
        (K - m) * P + m * (2 * P) := by
    have hsplit' :
        (∑ k : Fin K, if k.1 < K - m then P else 2 * P) =
          (∑ k : Fin K, if k.1 < K - m then P else 0) +
            ∑ k : Fin K, if k.1 < K - m then 0 else 2 * P := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> omega
    rw [hsplit', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite,
      Finset.sum_const_zero, zero_add]
    simp only [Finset.sum_const, smul_eq_mul]
    rw [card_filter_lt_eq K (K - m) (Nat.sub_le K m)]
    have hc2 : (Finset.univ.filter fun k : Fin K ↦ ¬ k.1 < K - m).card = m := by
      rw [card_filter_not_lt_eq K (K - m) (Nat.sub_le K m)]
      omega
    rw [hc2]
  have hm_le_K : m ≤ K := Nat.le_of_lt hm
  have hKeq : (K - m) * P + m * (2 * P) = (K + m) * P := by
    have hsub_add : (K - m) * P + m * P = K * P := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hm_le_K]
    linarith
  have hsum_eq : ∑ k : Fin K, spaSize L K k = (K + m) * P := hsplit.trans (hcount.trans hKeq)
  refine ⟨hsum_eq, ?_⟩
  rw [hsum_eq, hL, hdm]
  ring

/-- Exact total column sum and leftover count for SPA:
`∑ L_k = (K + m) * 2^e = L - (r % 2^e)`. -/
theorem sum_spaSize_eq {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) :
    let e := Nat.log 2 (L / K)
    let r := L - K * 2 ^ e
    let m := r / 2 ^ e
    let s := r % 2 ^ e
    ∑ k : Fin K, spaSize L K k = (K + m) * 2 ^ e ∧ ∑ k : Fin K, spaSize L K k + s = L := by
  have ⟨hP, _, hL, _, hm, hdm, hs⟩ := spa_params hK hKL
  exact sum_spaSize_params L K _ _ _ _ _ hP hL hm hdm hs

/-- The total number of columns used by SPA is at most `L`. -/
theorem sum_spaSize_le {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) :
    ∑ k : Fin K, spaSize L K k ≤ L := by
  have h := (sum_spaSize_eq hK hKL).2
  omega

/-- Bundled `SubblockPartition` constructed by the Sub-block Partitioning Algorithm. -/
def spaPartition (L K : ℕ) (hK : 0 < K) (hKL : K ≤ L) : SubblockPartition K L where
  sizes := spaSize L K
  pos := fun k ↦ spaSize_pos L K k
  sum_le := sum_spaSize_le hK hKL

theorem spaPartition_sizes (L K : ℕ) (hK : 0 < K) (hKL : K ≤ L) :
    (spaPartition L K hK hKL).sizes = spaSize L K := by rfl

/-- The SPA sub-block partition has power-of-two sub-block sizes. -/
theorem spaPartition_isPowTwoSizes (L K : ℕ) (hK : 0 < K) (hKL : K ≤ L) :
    (spaPartition L K hK hKL).IsPowTwoSizes :=
  fun k ↦ spaSize_isPowTwo L K k

private lemma sum_if_lt_succ {K : ℕ} (f : Fin K → ℕ) (n : ℕ) (hn : n < K) :
    (∑ j : Fin K, if j.1 < n + 1 then f j else 0) =
      (∑ j : Fin K, if j.1 < n then f j else 0) + f ⟨n, hn⟩ := by
  have hsing : f ⟨n, hn⟩ = ∑ j : Fin K, if j.1 = n then f j else 0 := by
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hne
      have : j.1 ≠ n := fun h ↦ hne (Fin.ext h)
      simp [this]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < n <;> by_cases hjeq : j.1 = n
  · omega
  · simp [hj, hjeq, Nat.lt_succ_of_lt hj]
  · subst hjeq; simp
  · have h3 : ¬ j.1 < n + 1 := by omega
    simp [hj, hjeq, h3]

private lemma spaRem_add_sum_eq (L K e P r m s : ℕ) (hP : P = 2 ^ e) (hL : L = K * P + r)
    (hm : m < K) (hdm : r = m * P + s) (hs : s < P) :
    ∀ n ≤ K, spaRem L K n + (∑ j : Fin K, if j.1 < n then spaSize L K j else 0) = L := by
  intro n hn
  induction n with
  | zero => simp [spaRem_zero]
  | succ n ih =>
    have hih := ih (Nat.le_of_succ_le hn)
    have hsplit := sum_if_lt_succ (spaSize L K) n hn
    have hle_rem : spaSize L K ⟨n, hn⟩ ≤ spaRem L K n := by
      by_cases hlt : n < K - m
      · have hs' := spaSize_first_phase L K e P r m s hP hL hm hdm hs ⟨n, hn⟩ hlt
        have hrem := spaRem_first_phase L K e P r m s hP hL hm hdm hs n (Nat.le_of_lt hlt)
        have h1 : 1 ≤ K - n := by omega
        have h2 : P ≤ (K - n) * P := Nat.le_mul_of_pos_left P h1
        rw [hs', hrem]
        omega
      · have hs' := spaSize_second_phase L K e P r m s hP hL hm hdm hs ⟨n, hn⟩
          (Nat.not_lt.mp hlt)
        have hrem := spaRem_second_phase L K e P r m s hP hL hm hdm hs (n - (K - m)) (by omega)
        have hadd : K - m + (n - (K - m)) = n := by omega
        rw [hadd] at hrem
        have h1 : 1 ≤ m - (n - (K - m)) := by omega
        have h2 : 2 * P ≤ (m - (n - (K - m))) * (2 * P) := Nat.le_mul_of_pos_left _ h1
        rw [hs', hrem]
        omega
    rw [hsplit, spaRem_succ]
    change spaRem L K n - spaSize L K ⟨n, hn⟩ + _ = L
    omega

/-- Inductive equivalence confirming that `spaRem L K m = L - ∑ j < m, spaSize L K j`, so
`spaSize L K k` implements the paper's exact cumulative-subtraction formula from Section II-B. -/
theorem spaSize_eq_sub_sum_formula {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) (k : Fin K) :
    spaSize L K k =
      2 ^ Nat.log 2 ((L - ∑ j : Fin K, if j < k then spaSize L K j else 0) / (K - k.1)) := by
  have ⟨hP, _, hL, _, hm, hdm, hs⟩ := spa_params hK hKL
  have hk_eq := spaRem_add_sum_eq L K _ _ _ _ _ hP hL hm hdm hs k.1 (Nat.le_of_lt k.2)
  have hsum_eq : (∑ j : Fin K, if j < k then spaSize L K j else 0) =
      ∑ j : Fin K, if j.1 < k.1 then spaSize L K j else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [spaSize_def, hsum_eq]
  congr 3
  omega

/-- Monotonicity of SPA sub-block sizes: `k₁ ≤ k₂ → L_{k₁} ≤ L_{k₂}`. -/
theorem spaSize_mono {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) {k₁ k₂ : Fin K} (hle : k₁ ≤ k₂) :
    spaSize L K k₁ ≤ spaSize L K k₂ := by
  rw [spaSize_eq_ite hK hKL k₁, spaSize_eq_ite hK hKL k₂]
  by_cases h1 : k₁.1 < K - (L - K * 2 ^ Nat.log 2 (L / K)) / 2 ^ Nat.log 2 (L / K) <;>
    by_cases h2 : k₂.1 < K - (L - K * 2 ^ Nat.log 2 (L / K)) / 2 ^ Nat.log 2 (L / K)
  · simp [h1, h2]
  · simp [h1, h2, pow_succ]
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hle) h2) h1
  · simp [h1, h2]

/-- The largest sub-block size in SPA is at most twice the smallest (`L_K ≤ 2 * L_1`), and
in fact `L_{k₁} ≤ 2 * L_{k₂}` for all `k₁, k₂`. -/
theorem spaSize_le_two_mul {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) (k₁ k₂ : Fin K) :
    spaSize L K k₁ ≤ 2 * spaSize L K k₂ := by
  have hpow : 2 ^ (Nat.log 2 (L / K) + 1) = 2 * 2 ^ Nat.log 2 (L / K) := pow_succ' _ _
  rw [spaSize_eq_ite hK hKL k₁, spaSize_eq_ite hK hKL k₂]
  split_ifs <;> try simp only [hpow]
  all_goals omega

/-- Direct paper bound `L_K ≤ 2 * L_1` from Section II-B. -/
theorem spaSize_last_le_two_mul_first {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) :
    spaSize L K ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ ≤ 2 * spaSize L K ⟨0, hK⟩ :=
  spaSize_le_two_mul hK hKL _ _

/-- Lower bound `(L : ℝ) / (2 * K) < (spaSize L K k : ℝ)` from Section III-B (`L_k ≥ N^2 / (2K)`).
-/
theorem div_two_mul_lt_spaSize {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) (k : Fin K) :
    (L : ℝ) / (2 * (K : ℝ)) < (spaSize L K k : ℝ) := by
  have hKpos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  rw [div_lt_iff₀ hKpos]
  have hL_lt : L < K * 2 ^ (Nat.log 2 (L / K) + 1) := by
    have hdiv_lt : L / K < 2 ^ (Nat.log 2 (L / K) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (L / K)
    by_contra hge
    have hge' : K * 2 ^ (Nat.log 2 (L / K) + 1) ≤ L := Nat.le_of_not_lt hge
    have hdiv := (Nat.le_div_iff_mul_le hK).2 (by simpa [mul_comm] using hge')
    omega
  have hpow_le : 2 ^ Nat.log 2 (L / K) ≤ spaSize L K k := by
    rw [spaSize_eq_ite hK hKL k]
    split_ifs
    · exact le_rfl
    · rw [pow_succ]; omega
  have hL_lt_real : (L : ℝ) < (K : ℝ) * (2 * (2 ^ Nat.log 2 (L / K) : ℝ)) := by
    have h1 : (L : ℝ) < ((K * 2 ^ (Nat.log 2 (L / K) + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hL_lt
    push_cast at h1
    rw [pow_succ] at h1
    linarith
  have hpow_le_real : (2 ^ Nat.log 2 (L / K) : ℝ) ≤ (spaSize L K k : ℝ) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hpow_le
    push_cast at h1
    exact h1
  nlinarith [show (0 : ℝ) < (K : ℝ) by positivity]

/-- Continuous relaxation upper bound (Section II-B): for positive reals `x_k` summing to at most
`L`, `∑_{k} log₂ x_k ≤ K log₂ (L / K)`, attained at the uniform choice `x_k = L / K`. -/
theorem continuous_logb_bound {K : ℕ} (hK : 0 < K) {L : ℝ} (hL : 0 < L)
    {x : Fin K → ℝ} (hxpos : ∀ k, 0 < x k) (hxsum : ∑ k : Fin K, x k ≤ L) :
    ∑ k : Fin K, Real.logb 2 (x k) ≤ (K : ℝ) * Real.logb 2 (L / K) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hm_pos : 0 < L / (K : ℝ) := div_pos hL hKpos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hineq : ∑ k : Fin K, Real.log (x k / (L / (K : ℝ))) ≤
      ∑ k : Fin K, (x k / (L / (K : ℝ)) - 1) :=
    Finset.sum_le_sum fun k _ ↦ Real.log_le_sub_one_of_pos (div_pos (hxpos k) hm_pos)
  have hrhs : ∑ k : Fin K, (x k / (L / (K : ℝ)) - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.sum_div]
    have h1 : (∑ k : Fin K, x k) / (L / (K : ℝ)) ≤ L / (L / (K : ℝ)) :=
      div_le_div_of_nonneg_right hxsum (le_of_lt hm_pos)
    have h2 : L / (L / (K : ℝ)) = (K : ℝ) := by
      field_simp [ne_of_gt hL, ne_of_gt hKpos]
    linarith
  have hlhs : ∑ k : Fin K, Real.log (x k / (L / (K : ℝ))) =
      (∑ k : Fin K, Real.log (x k)) - (K : ℝ) * Real.log (L / (K : ℝ)) := by
    have hpt : ∀ k : Fin K, Real.log (x k / (L / (K : ℝ))) =
        Real.log (x k) - Real.log (L / (K : ℝ)) := fun k ↦
      Real.log_div (ne_of_gt (hxpos k)) (ne_of_gt hm_pos)
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hnat_log : ∑ k : Fin K, Real.log (x k) ≤ (K : ℝ) * Real.log (L / (K : ℝ)) := by linarith
  have hdiv2 := div_le_div_of_nonneg_right hnat_log (le_of_lt hlog2_pos)
  simp only [Real.logb]
  rw [← Finset.sum_div]
  simpa [mul_div_assoc] using hdiv2

private lemma two_pow_tangent_bound (e b : ℕ) :
    ((b : ℤ) - (e : ℤ) + 1) * (2 ^ e : ℤ) ≤ (2 ^ b : ℤ) := by
  by_cases hbe : b ≤ e
  · have hpow_pos : (0 : ℤ) < (2 ^ b : ℤ) := by positivity
    by_cases hbeq : b = e
    · subst hbeq
      simp
    · have hle0 : (b : ℤ) - (e : ℤ) + 1 ≤ 0 := by omega
      have hpow_nonneg : (0 : ℤ) ≤ (2 ^ e : ℤ) := by positivity
      have hmul : ((b : ℤ) - (e : ℤ) + 1) * (2 ^ e : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle0 hpow_nonneg
      omega
  · have heb : e < b := Nat.lt_of_not_ge hbe
    set t := b - e
    have hbt : b = e + t := by omega
    have ht_bound : t + 1 ≤ 2 ^ t := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ]
        have hpow1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        omega
    have ht_int : (t : ℤ) + 1 ≤ (2 ^ t : ℤ) := by exact_mod_cast ht_bound
    have hpow_nonneg : (0 : ℤ) ≤ (2 ^ e : ℤ) := by positivity
    rw [hbt]
    push_cast
    rw [pow_add]
    have hmul := mul_le_mul_of_nonneg_right ht_int hpow_nonneg
    have hlin : ((e : ℤ) + (t : ℤ) - (e : ℤ) + 1) = (t : ℤ) + 1 := by ring
    rw [hlin]
    simpa [mul_comm] using hmul

private lemma spa_optimal_nat_exp_params (L K e P r m s : ℕ)
    (hP : P = 2 ^ e) (hL : L = K * P + r) (hm : m < K) (hdm : r = m * P + s) (hs : s < P)
    {b : Fin K → ℕ} (hsum : ∑ k : Fin K, 2 ^ (b k) ≤ L) :
    ∑ k : Fin K, b k ≤ ∑ k : Fin K, Nat.log 2 (spaSize L K k) := by
  have hL_lt : (L : ℤ) < ((K + m + 1 : ℕ) : ℤ) * (P : ℤ) := by
    have hnat : L < (K + m + 1) * P := by
      have h1 : K * P + r = (K + m) * P + s := by
        rw [hdm]
        ring
      have h2 : (K + m) * P + s < (K + m) * P + P := Nat.add_lt_add_left hs _
      have h3 : (K + m) * P + P = (K + m + 1) * P := by ring
      omega
    exact_mod_cast hnat
  have htan : (∑ k : Fin K, ((b k : ℤ) - (e : ℤ) + 1)) * (P : ℤ) ≤ (L : ℤ) := by
    rw [Finset.sum_mul]
    have h1 : (∑ k : Fin K, ((b k : ℤ) - (e : ℤ) + 1) * (P : ℤ)) ≤
        ∑ k : Fin K, (2 ^ (b k) : ℤ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hP]
      exact_mod_cast two_pow_tangent_bound e (b k)
    have h2 : (∑ k : Fin K, (2 ^ (b k) : ℤ)) ≤ (L : ℤ) := by
      have : ((∑ k : Fin K, 2 ^ (b k) : ℕ) : ℤ) ≤ (L : ℤ) := Int.ofNat_le.mpr hsum
      push_cast at this
      exact this
    exact le_trans h1 h2
  have hpow_pos : (0 : ℤ) < (P : ℤ) := by rw [hP]; positivity
  have hlt_mul : (∑ k : Fin K, ((b k : ℤ) - (e : ℤ) + 1)) * (P : ℤ) <
      ((K + m + 1 : ℕ) : ℤ) * (P : ℤ) := lt_of_le_of_lt htan hL_lt
  have hlt_sum : ∑ k : Fin K, ((b k : ℤ) - (e : ℤ) + 1) < ((K + m + 1 : ℕ) : ℤ) :=
    lt_of_mul_lt_mul_right hlt_mul (le_of_lt hpow_pos)
  have hsum_id : ∑ k : Fin K, ((b k : ℤ) - (e : ℤ) + 1) =
      (∑ k : Fin K, (b k : ℤ)) - (K : ℤ) * (e : ℤ) + (K : ℤ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsum_id] at hlt_sum
  have hbound : ∑ k : Fin K, b k ≤ K * e + m := by
    have hz : ((∑ k : Fin K, b k : ℕ) : ℤ) ≤ ((K * e + m : ℕ) : ℤ) := by
      push_cast at hlt_sum ⊢
      omega
    exact Int.ofNat_le.mp hz
  have hspa_sum : ∑ k : Fin K, Nat.log 2 (spaSize L K k) = K * e + m := by
    have hsplit : ∑ k : Fin K, Nat.log 2 (spaSize L K k) =
        ∑ k : Fin K, if k.1 < K - m then e else e + 1 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [spaSize_first_phase L K e P r m s hP hL hm hdm hs k hk, hP, nat_log_two_pow]
      · rw [spaSize_second_phase L K e P r m s hP hL hm hdm hs k (by omega), hP, ← pow_succ',
          nat_log_two_pow]
    rw [hsplit]
    have hconst : (∑ k : Fin K, if k.1 < K - m then e else e + 1) =
        (∑ _k : Fin K, e) + ∑ k : Fin K, if k.1 < K - m then 0 else 1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> omega
    rw [hconst, Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_ite,
      Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    rw [card_filter_not_lt_eq K (K - m) (Nat.sub_le K m)]
    have hm_le_K : m ≤ K := Nat.le_of_lt hm
    omega
  rw [hspa_sum]
  exact hbound

/-- Exact integer global optimality of SPA: for any choice of exponents `b : Fin K → ℕ` with
`∑ k, 2 ^ (b k) ≤ L`, the total bit-exponent `∑ k, b k` is at most the SPA total exponent. -/
theorem spa_optimal_nat_exp {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L)
    {b : Fin K → ℕ} (hsum : ∑ k : Fin K, 2 ^ (b k) ≤ L) :
    ∑ k : Fin K, b k ≤ ∑ k : Fin K, Nat.log 2 (spaSize L K k) := by
  have ⟨hP, _, hL, _, hm, hdm, hs⟩ := spa_params hK hKL
  exact spa_optimal_nat_exp_params L K _ _ _ _ _ hP hL hm hdm hs hsum

/-- Global discrete optimality of SPA (Section II-B): among all `SubblockPartition K L` with
power-of-two sub-block sizes, the SPA partition maximizes `∑_{k=1}^K log₂ L_k`. -/
theorem spa_optimal {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L)
    (P : SubblockPartition K L) (hpow : P.IsPowTwoSizes) :
    ∑ k : Fin K, Real.logb 2 (P.sizes k) ≤ ∑ k : Fin K, Real.logb 2 (spaSize L K k) := by
  classical
  choose b hb using hpow
  have hsum : ∑ k : Fin K, 2 ^ (b k) ≤ L := by
    calc
      ∑ k : Fin K, 2 ^ (b k) = ∑ k : Fin K, P.sizes k :=
        Finset.sum_congr rfl fun k _ ↦ (hb k).symm
      _ ≤ L := P.sum_le
  have hnat := spa_optimal_nat_exp hK hKL hsum
  have hlhs : ∑ k : Fin K, Real.logb 2 (P.sizes k) = ((∑ k : Fin K, b k : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hb k, logb_two_pow]
  have hrhs : ∑ k : Fin K, Real.logb 2 (spaSize L K k) =
      ((∑ k : Fin K, Nat.log 2 (spaSize L K k) : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases spaSize_isPowTwo L K k with ⟨e, he⟩
    rw [he, logb_two_pow, nat_log_two_pow]
  rw [hlhs, hrhs]
  exact Nat.cast_le.mpr hnat

/-- Consequence of SPA optimality for total SSE bit count \eqref{nbsse}. -/
theorem spa_optimal_sseBitCount {L K : ℕ} (hK : 0 < K) (hKL : K ≤ L) (M : ℕ)
    (P : SubblockPartition K L) (hpow : P.IsPowTwoSizes) :
    sseBitCount K M P.sizes ≤ sseBitCount K M (spaSize L K) := by
  simp only [sseBitCount_def]
  exact add_le_add le_rfl (spa_optimal hK hKL P hpow)

end SPA

/-! ### 3. Section II-C: SFE bit-count formula and dominance over SSE -/

section BitCountDominance

/-- SFE information bit count \eqref{nbsc}: `N_b = K log₂ M + ⌊log₂ \binom{L}{K}⌋`. -/
noncomputable def sfeBitCount (K M L : ℕ) : ℝ :=
  (K : ℝ) * Real.logb 2 M + (⌊Real.logb 2 (Nat.choose L K)⌋ : ℝ)

theorem sfeBitCount_def (K M L : ℕ) :
    sfeBitCount K M L = (K : ℝ) * Real.logb 2 M + (⌊Real.logb 2 (Nat.choose L K)⌋ : ℝ) := by
  rfl

/-- Exact natural-number SFE bit count when `M` is a power of two:
`K * Nat.log 2 M + Nat.log 2 (L.choose K)`. -/
def sfeBitCountNat (K M L : ℕ) : ℕ :=
  K * Nat.log 2 M + Nat.log 2 (Nat.choose L K)

theorem sfeBitCountNat_def (K M L : ℕ) :
    sfeBitCountNat K M L = K * Nat.log 2 M + Nat.log 2 (Nat.choose L K) := by rfl

private lemma mul_choose_le_add_choose (a S K : ℕ) :
    a * Nat.choose S K ≤ Nat.choose (a + S) (K + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_mul, one_mul, Nat.succ_add, Nat.choose_succ_succ']
    have hle : Nat.choose S K ≤ Nat.choose (a + S) K := Nat.choose_le_choose K (Nat.le_add_left S a)
    omega

/-- Fundamental product-binomial inequality: for any `K`-tuple of block sizes `s : Fin K → ℕ`,
`∏ k, s k ≤ (∑ k, s k).choose K`. -/
theorem prod_le_choose_sum : ∀ {K : ℕ} (s : Fin K → ℕ),
    ∏ k : Fin K, s k ≤ Nat.choose (∑ k : Fin K, s k) K
  | 0, _ => by simp
  | K + 1, s => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := prod_le_choose_sum (fun k : Fin K ↦ s k.succ)
    exact le_trans (Nat.mul_le_mul_left (s 0) ih) (mul_choose_le_add_choose _ _ K)

/-- For any sub-block partition `P` of `L` columns into `K` blocks,
`∏ k, P.sizes k ≤ L.choose K`. -/
theorem prod_le_choose_of_partition {K L : ℕ} (P : SubblockPartition K L) :
    ∏ k : Fin K, P.sizes k ≤ Nat.choose L K :=
  le_trans (prod_le_choose_sum P.sizes) (Nat.choose_le_choose K P.sum_le)

private lemma prod_two_pow_eq {K : ℕ} (s : Finset (Fin K)) (e : Fin K → ℕ) :
    ∏ k ∈ s, 2 ^ (e k) = 2 ^ ∑ k ∈ s, e k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

/-- SFE dominates SSE in exact integer bit count whenever each sub-block size is a power of two.
-/
theorem sseBitCountNat_le_sfeBitCountNat {K L : ℕ} (M : ℕ)
    (P : SubblockPartition K L) (hpow : P.IsPowTwoSizes) :
    sseBitCountNat K M P.sizes ≤ sfeBitCountNat K M L := by
  classical
  choose e he using hpow
  have hprod : 2 ^ (∑ k : Fin K, e k) ≤ Nat.choose L K := by
    calc
      2 ^ (∑ k : Fin K, e k) = ∏ k : Fin K, 2 ^ (e k) := (prod_two_pow_eq Finset.univ e).symm
      _ = ∏ k : Fin K, P.sizes k := Finset.prod_congr rfl fun k _ ↦ (he k).symm
      _ ≤ Nat.choose L K := prod_le_choose_of_partition P
  have hlog_sum : ∑ k : Fin K, Nat.log 2 (P.sizes k) = ∑ k : Fin K, e k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [he k, nat_log_two_pow]
  have hlog_le : ∑ k : Fin K, e k ≤ Nat.log 2 (Nat.choose L K) := by
    have hpos : 0 < Nat.choose L K := lt_of_lt_of_le (by positivity) hprod
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hprod
  rw [sseBitCountNat_def, sfeBitCountNat_def, hlog_sum]
  omega

/-- Bit-count dominance (Section II-C): for any power-of-two SSE partition `P`, the SSE bit
count \eqref{nbsse} is at most the SFE bit count \eqref{nbsc}. -/
theorem sseBitCount_le_sfeBitCount {K L : ℕ} (M : ℕ)
    (P : SubblockPartition K L) (hpow : P.IsPowTwoSizes) :
    sseBitCount K M P.sizes ≤ sfeBitCount K M L := by
  classical
  choose e he using hpow
  have hprod : 2 ^ (∑ k : Fin K, e k) ≤ Nat.choose L K := by
    calc
      2 ^ (∑ k : Fin K, e k) = ∏ k : Fin K, 2 ^ (e k) := (prod_two_pow_eq Finset.univ e).symm
      _ = ∏ k : Fin K, P.sizes k := Finset.prod_congr rfl fun k _ ↦ (he k).symm
      _ ≤ Nat.choose L K := prod_le_choose_of_partition P
  have hlhs_sum : ∑ k : Fin K, Real.logb 2 (P.sizes k) = ((∑ k : Fin K, e k : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [he k, logb_two_pow]
  have hrhs_floor : ((∑ k : Fin K, e k : ℕ) : ℝ) ≤ (⌊Real.logb 2 (Nat.choose L K)⌋ : ℝ) := by
    have hchoose_pos : (0 : ℝ) < (Nat.choose L K : ℝ) := by
      have hpos : 0 < Nat.choose L K := lt_of_lt_of_le (by positivity) hprod
      exact Nat.cast_pos.mpr hpos
    have hpow_real : (2 : ℝ) ^ (((∑ k : Fin K, e k : ℕ) : ℝ)) ≤ (Nat.choose L K : ℝ) := by
      have hnat : ((2 ^ (∑ k : Fin K, e k) : ℕ) : ℝ) ≤ (Nat.choose L K : ℝ) :=
        Nat.cast_le.mpr hprod
      push_cast at hnat
      rw [Real.rpow_natCast]
      exact hnat
    have hlog_real : ((∑ k : Fin K, e k : ℕ) : ℝ) ≤ Real.logb 2 (Nat.choose L K) :=
      (Real.le_logb_iff_rpow_le (by norm_num) hchoose_pos).mpr hpow_real
    have hz : ((∑ k : Fin K, e k : ℕ) : ℤ) ≤ ⌊Real.logb 2 (Nat.choose L K)⌋ :=
      Int.le_floor.mpr (by exact_mod_cast hlog_real)
    exact_mod_cast hz
  rw [sseBitCount_def, sfeBitCount_def, hlhs_sum]
  exact add_le_add le_rfl hrhs_floor

end BitCountDominance

/-! ### 4. Concrete Section II-B and Section VI parameter verifications -/

section ConcreteInstances

/-- Section II-B worked example: for `L = 23` and `K = 3`, SPA yields sub-block sizes
`(L₁, L₂, L₃) = (4, 8, 8)` with `3` discarded columns. -/
theorem spa_example_23_3 :
    spaSize 23 3 0 = 4 ∧ spaSize 23 3 1 = 8 ∧ spaSize 23 3 2 = 8 ∧
      23 - ∑ k : Fin 3, spaSize 23 3 k = 3 := by
  decide

/-- Section VI MUB example (`N = 64, L = 4096, K = 6`, QPSK `M = 4`): SSE gives a `(128, 68)`
code with sub-block sizes `[512, 512, 512, 512, 1024, 1024]`. -/
theorem sse_mub64_k6 :
    sseBitCountNat 6 4 (spaSize 4096 6) = 68 ∧
      (∀ k : Fin 6, spaSize 4096 6 k = if k.1 < 4 then 512 else 1024) := by
  have he : Nat.log 2 (4096 / 6) = 9 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hite : ∀ k : Fin 6, spaSize 4096 6 k = if k.1 < 4 then 512 else 1024 := fun k ↦ by
    rw [spaSize_eq_ite (by norm_num) (by norm_num) k, he]
    norm_num
  refine ⟨?_, hite⟩
  rw [sseBitCountNat_def]
  have hlog4 : Nat.log 2 4 = 2 := by decide
  have hlog9 : Nat.log 2 512 = 9 := by simpa using nat_log_two_pow 9
  have hlog10 : Nat.log 2 1024 = 10 := by simpa using nat_log_two_pow 10
  simp_rw [hite]
  rw [Fin.sum_univ_six]
  simp [hlog4, hlog9, hlog10]

/-- Section VI comparison (`N = 64, L = 4096, K = 5`, QPSK `M = 4`): SSE carries `58` bits
whereas SFE carries `63` bits. -/
theorem sse_mub64_k5_lt_sfe :
    sseBitCountNat 5 4 (spaSize 4096 5) = 58 ∧ sfeBitCountNat 5 4 4096 = 63 := by
  have he : Nat.log 2 (4096 / 5) = 9 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hlog4 : Nat.log 2 4 = 2 := by decide
  constructor
  · have hite : ∀ k : Fin 5, spaSize 4096 5 k = if k.1 < 2 then 512 else 1024 := fun k ↦ by
      rw [spaSize_eq_ite (by norm_num) (by norm_num) k, he]
      norm_num
    rw [sseBitCountNat_def]
    have hlog9 : Nat.log 2 512 = 9 := by simpa using nat_log_two_pow 9
    have hlog10 : Nat.log 2 1024 = 10 := by simpa using nat_log_two_pow 10
    simp_rw [hite]
    rw [Fin.sum_univ_five]
    simp [hlog4, hlog9, hlog10]
  · have hchoose : Nat.choose 4096 5 = 9584242993188864 := by
      norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
        Nat.descFactorial_zero]
    have hlog : Nat.log 2 9584242993188864 = 53 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [sfeBitCountNat_def, hchoose, hlog, hlog4]

/-- Section VI Gold example (`N = 127, L = 128^2 = 16384, K = 5`, BPSK `M = 2`): SSE gives a
`(127, 63)` code. -/
theorem sse_gold127_k5 :
    sseBitCountNat 5 2 (spaSize 16384 5) = 63 := by
  have he : Nat.log 2 (16384 / 5) = 11 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hite : ∀ k : Fin 5, spaSize 16384 5 k = if k.1 < 2 then 2048 else 4096 := fun k ↦ by
    rw [spaSize_eq_ite (by norm_num) (by norm_num) k, he]
    norm_num
  rw [sseBitCountNat_def]
  have hlog2 : Nat.log 2 2 = 1 := by decide
  have hlog11 : Nat.log 2 2048 = 11 := by simpa using nat_log_two_pow 11
  have hlog12 : Nat.log 2 4096 = 12 := by simpa using nat_log_two_pow 12
  simp_rw [hite]
  rw [Fin.sum_univ_five]
  simp [hlog2, hlog11, hlog12]

/-- Section VI Gold multi-user example (`N = 127, L = 128^2 = 16384, K = 6`, BPSK `M = 2`):
SSE gives a `(127, 74)` code. -/
theorem sse_gold127_k6 :
    sseBitCountNat 6 2 (spaSize 16384 6) = 74 := by
  have he : Nat.log 2 (16384 / 6) = 11 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hite : ∀ k : Fin 6, spaSize 16384 6 k = if k.1 < 4 then 2048 else 4096 := fun k ↦ by
    rw [spaSize_eq_ite (by norm_num) (by norm_num) k, he]
    norm_num
  rw [sseBitCountNat_def]
  have hlog2 : Nat.log 2 2 = 1 := by decide
  have hlog11 : Nat.log 2 2048 = 11 := by simpa using nat_log_two_pow 11
  have hlog12 : Nat.log 2 4096 = 12 := by simpa using nat_log_two_pow 12
  simp_rw [hite]
  rw [Fin.sum_univ_six]
  simp [hlog2, hlog11, hlog12]

/-- Concrete non-vacuous witness: a `2 × 4` real dictionary formed from the identity basis and
the `2 × 2` Hadamard basis has unit-norm columns, admits a valid `(2, 2)` SPA selection `α`,
supports a `2`-sparse BPSK signal, and achieves `sseCodeRate = 2` bpcu. -/
theorem sse_unit_norm_dictionary_witness :
    let A : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦
      if j.1 = 0 then (if i.1 = 0 then 1 else 0)
      else if j.1 = 1 then (if i.1 = 1 then 1 else 0)
      else if j.1 = 2 then (1 / Real.sqrt 2)
      else (if i.1 = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2))
    let P := spaPartition 4 2 (by norm_num) (by norm_num)
    let α : Fin 2 → Fin 4 := ![⟨0, by norm_num⟩, ⟨2, by norm_num⟩]
    let β : Fin 2 → ℝ := ![1, -1]
    let bpsk : Fin 2 → ℝ := ![1, -1]
    HasUnitNormCols A ∧ P.IsPowTwoSizes ∧ P.IsFull ∧ P.IsValidSelection α ∧
      (Function.support (sparseVec α β)).ncard = 2 ∧
      sseCodeword A α β = WithLp.toLp 2 (A.mulVec (sparseVec α β)) ∧
      sseCodeRate A bpsk P.sizes = 2 := by
  intro A P α β bpsk
  have hunit : HasUnitNormCols A := by
    intro j
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    fin_cases j <;> simp [A, Matrix.frameCol_apply] <;> norm_num
  have hpow : P.IsPowTwoSizes := spaPartition_isPowTwoSizes 4 2 (by norm_num) (by norm_num)
  have hfull : P.IsFull := by
    rw [SubblockPartition.isFull_def, spaPartition_sizes]
    decide
  have hsel : P.IsValidSelection α := by
    intro k
    have hstart0 : P.blockStart 0 = 0 := by decide
    have hstart1 : P.blockStart 1 = 2 := by
      rw [SubblockPartition.blockStart_def, spaPartition_sizes]
      decide
    fin_cases k
    · rw [SubblockPartition.blockCols_def, Finset.mem_image]
      refine ⟨⟨0, P.pos 0⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp [SubblockPartition.blockCol_def, hstart0, α]
    · rw [SubblockPartition.blockCols_def, Finset.mem_image]
      refine ⟨⟨0, P.pos 1⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp [SubblockPartition.blockCol_def, hstart1, α]
  have hsupp : (Function.support (sparseVec α β)).ncard = 2 :=
    ncard_support_sparseVec hsel.injective (fun k ↦ by fin_cases k <;> norm_num [β])
  have hrate : sseCodeRate A bpsk P.sizes = 2 := by
    rw [sseCodeRate_def, realChannelUses_real,
      sseBitCount_eq_natCast (⟨1, by norm_num⟩ : ∃ r, 2 = 2 ^ r) hpow]
    have hbits : sseBitCountNat 2 2 P.sizes = 4 := by
      rw [sseBitCountNat_def, spaPartition_sizes]
      decide
    rw [hbits]
    norm_num
  exact ⟨hunit, hpow, hfull, hsel, hsupp, sseCodeword_eq_mulVec A α β, hrate⟩

end ConcreteInstances

end Papers.arxiv_2303_13860
