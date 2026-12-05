module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Wei Jiang, Themistoklis
   Charalambous, Ling Shi, "A Privacy-Preserving Finite-Time Push-Sum based Gradient Method for
   Distributed Optimization over Digraphs", arXiv:2305.15202, https://arxiv.org/abs/2305.15202.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2305_15202.Defs

/-!
# Conventional Push-Sum Protocol and Asymptotic Consensus (`Section II.B`, `Proposition 1`)

Formalizes the matrix properties, mass conservation, strict denominator positivity, and asymptotic
average consensus of the conventional Push-Sum algorithm (`Section II.B`, `Proposition 1` of Kempe
et al., cited in `arXiv:2305.15202`):

1. **Transition matrix properties**: entrywise nonnegativity (`pushSumWeight_nonneg`), column
   stochasticity on loopless digraphs (`pushSumMatrix_mem_colStochastic`), irreducibility
   (`pushSumMatrix_isIrreducible`), and primitivity (`pushSumMatrix_isPrimitive`) on strongly
   connected digraphs.
2. **Trajectory identities and conservation**: power representation `pushSumTraj_eq_pow_vecApply`,
   mass conservation `sum_pushSumTraj_eq` and `sum_pushSumWeightTraj_eq`, and strict denominator
   positivity `pushSumWeightTraj_pos`.
3. **Asymptotic consensus (`Proposition 1`)**: rank-one power convergence
   `tendsto_pushSumMatrix_pow` via
   `Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one` on
   `(pushSumMatrix G)ᵀ`, and ratio convergence `tendsto_pushSumRatio` (for any real normed space
   `E`) and `tendsto_pushSumRatio_real` (over `ℝ`).

## Main declarations

* `pushSumWeight_nonneg`, `pushSumWeight_pos_of_eq_or_adj`
* `pushSumMatrix_mem_colStochastic`, `pushSumMatrix_isIrreducible`, `pushSumMatrix_isPrimitive`
* `pushSumTraj_eq_pow_vecApply`, `pushSumWeightTraj_eq_pow_mulVec`, `sum_pushSumTraj_eq`,
  `sum_pushSumWeightTraj_eq`, `pushSumWeightTraj_pos`
* `tendsto_pushSumMatrix_pow`, `tendsto_pushSumTraj`, `tendsto_pushSumWeightTraj`,
  `tendsto_pushSumRatio`, `tendsto_pushSumRatio_real`

## Source correspondence

Corresponds to `pr_arxiv.tex` (`arXiv:2305.15202`):
* `Section II.B` (L119–L135): `pushSumMatrix_mem_colStochastic`, `pushSumTraj_eq_pow_vecApply`,
  `sum_pushSumTraj_eq`, `pushSumWeightTraj_pos`, and `Proposition 1` (`tendsto_pushSumRatio`,
  `tendsto_pushSumRatio_real`).

## Formalization notes

None.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2305_15202

/-! ### 1. Transition Matrix Properties of Conventional Push-Sum -/

section PushSumMatrix

variable {V : Type*} [Fintype V]

/-- Every Push-Sum transition weight `p_{ij}` is nonnegative. -/
theorem pushSumWeight_nonneg (G : Digraph V) (i j : V) : 0 ≤ pushSumWeight G i j := by
  classical
  rw [pushSumWeight_apply]
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Every self-loop or outgoing arc weight `p_{ij}` (`i = j ∨ G.Adj j i`) is strictly positive. -/
theorem pushSumWeight_pos_of_eq_or_adj {G : Digraph V} {i j : V} (h : i = j ∨ G.Adj j i) :
    0 < pushSumWeight G i j := by
  classical
  rw [pushSumWeight_apply]
  split_ifs
  exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))

/-- On a loopless digraph `G`, `pushSumMatrix G` is column-stochastic. -/
theorem pushSumMatrix_mem_colStochastic [DecidableEq V] (G : Digraph V) (hloop : G.IsLoopless) :
    pushSumMatrix G ∈ Matrix.colStochastic ℝ V := by
  classical
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [pushSumMatrix_apply]
    exact pushSumWeight_nonneg G i j
  · simp only [pushSumMatrix_apply, pushSumWeight_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilter :
        Finset.univ.filter (fun i : V ↦ i = j ∨ G.Adj j i) =
          insert j (Finset.univ.filter (fun i : V ↦ G.Adj j i)) := by
      ext i
      simp [Finset.mem_filter, Finset.mem_insert]
    have hj_notMem : j ∉ Finset.univ.filter (fun i : V ↦ G.Adj j i) := by
      simp [hloop.not_adj_self j]
    rw [hfilter, Finset.card_insert_of_notMem hj_notMem, ← Digraph.outDegree_eq_card_filter]
    have hcard : ((G.outDegree j + 1 : ℕ) : ℝ) = ((1 + G.outDegree j : ℕ) : ℝ) := by
      exact_mod_cast (show G.outDegree j + 1 = 1 + G.outDegree j by omega)
    rw [hcard]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- On a strongly connected digraph `G`, `pushSumMatrix G` is irreducible. -/
theorem pushSumMatrix_isIrreducible {G : Digraph V}
    (hconn : G.IsStronglyConnected) :
    (pushSumMatrix G).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos fun i j ↦ by
    rw [pushSumMatrix_apply]; exact pushSumWeight_nonneg G i j]
  refine ⟨?_, fun i ↦ ⟨i, ?_⟩⟩
  · refine hconn.reverse.mono fun a b hab ↦ ?_
    change 0 < pushSumMatrix G a b
    rw [pushSumMatrix_apply]
    exact pushSumWeight_pos_of_eq_or_adj (.inr hab)
  · rw [pushSumMatrix_apply]
    exact pushSumWeight_pos_of_eq_or_adj (.inl rfl)

/-- On a strongly connected digraph `G`, `pushSumMatrix G` is primitive. -/
theorem pushSumMatrix_isPrimitive [DecidableEq V] {G : Digraph V}
    (hconn : G.IsStronglyConnected) :
    (pushSumMatrix G).IsPrimitive := by
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨fun i ↦ isEmptyElim i, 1, Nat.one_pos, fun i ↦ isEmptyElim i⟩
  | inr _ =>
    obtain ⟨i₀⟩ := ‹Nonempty V›
    refine Matrix.isPrimitive_of_isIrreducible_of_pos_diag (pushSumMatrix_isIrreducible hconn)
      ⟨i₀, ?_⟩
    rw [pushSumMatrix_apply]
    exact pushSumWeight_pos_of_eq_or_adj (.inl rfl)

end PushSumMatrix

/-! ### 2. Trajectory Identities, Mass Conservation, and Denominator Positivity -/

section PushSumTraj

variable {V : Type*} [Fintype V]

private lemma sum_vecApply_of_colStochastic [DecidableEq V]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A : Matrix V V ℝ} (hA : A ∈ Matrix.colStochastic ℝ V) (x : V → E) :
    ∑ i : V, A.vecApply x i = ∑ j : V, x j := by
  simp only [Matrix.vecApply_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.sum_col_of_mem_colStochastic hA j, one_smul]

/-- Closed-form matrix-power representation `x_{·,1}(k) = P^k x_0` of Push-Sum. -/
theorem pushSumTraj_eq_pow_vecApply [DecidableEq V]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (x₀ : V → E) (k : ℕ) :
    pushSumTraj G x₀ k = (pushSumMatrix G ^ k).vecApply x₀ := by
  induction k with
  | zero => rw [pushSumTraj_zero, pow_zero, Matrix.vecApply_one]
  | succ k ih => rw [pushSumTraj_succ, ih, ← Matrix.vecApply_mul, ← pow_succ']

/-- Closed-form matrix-power representation `x_{·,2}(k) = P^k 1` of Push-Sum weights. -/
theorem pushSumWeightTraj_eq_pow_mulVec [DecidableEq V] (G : Digraph V) (k : ℕ) :
    pushSumWeightTraj G k = (pushSumMatrix G ^ k) *ᵥ (fun _ ↦ (1 : ℝ)) := by
  rw [pushSumWeightTraj_def, pushSumTraj_eq_pow_vecApply, Matrix.vecApply_self_eq_mulVec]

/-- Mass conservation: on a loopless digraph, the sum of `pushSumTraj G x₀ k` is invariant in
`k`. -/
theorem sum_pushSumTraj_eq
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) (x₀ : V → E) (k : ℕ) :
    ∑ i : V, pushSumTraj G x₀ k i = ∑ i : V, x₀ i := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pushSumTraj_succ,
      sum_vecApply_of_colStochastic (pushSumMatrix_mem_colStochastic G hloop), ih]

/-- Denominator mass conservation: on a loopless digraph, `∑ i, pushSumWeightTraj G k i = |V|`. -/
theorem sum_pushSumWeightTraj_eq
    {G : Digraph V} (hloop : G.IsLoopless) (k : ℕ) :
    ∑ i : V, pushSumWeightTraj G k i = Fintype.card V := by
  rw [pushSumWeightTraj_def, sum_pushSumTraj_eq hloop]
  simp

/-- Every Push-Sum denominator `x_{i,2}(k)` remains strictly positive at all steps `k`. -/
theorem pushSumWeightTraj_pos (G : Digraph V) (k : ℕ) (i : V) :
    0 < pushSumWeightTraj G k i := by
  induction k generalizing i with
  | zero =>
    rw [pushSumWeightTraj_zero]
    exact zero_lt_one
  | succ k ih =>
    rw [pushSumWeightTraj_succ, Matrix.mulVec, dotProduct]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [pushSumMatrix_apply]
      exact mul_nonneg (pushSumWeight_nonneg G i j) (ih j).le
    · rw [pushSumMatrix_apply]
      exact mul_pos (pushSumWeight_pos_of_eq_or_adj (.inl rfl)) (ih i)

end PushSumTraj

/-! ### 3. Asymptotic Average Consensus (`Proposition 1`) -/

section PushSumConvergence

private lemma continuous_matrix_transpose {V : Type*} :
    Continuous (Matrix.transpose : Matrix V V ℝ → Matrix V V ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

private lemma tendsto_finset_sum_nhds {V α β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {l : Filter α} (s : Finset V) (f : V → α → β)
    (L : V → β) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

variable {V : Type*} [Fintype V]

/-- Rank-one power convergence of `pushSumMatrix G`: for a strongly connected loopless digraph on a
nonempty finite vertex set, `(pushSumMatrix G) ^ k → vecMulVec π 1` where `π > 0`, `∑ i, π i = 1`,
and `(pushSumMatrix G) *ᵥ π = π`. -/
theorem tendsto_pushSumMatrix_pow [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    ∃ π : V → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧
      (pushSumMatrix G) *ᵥ π = π ∧
      Tendsto (fun k : ℕ ↦ pushSumMatrix G ^ k) atTop
        (𝓝 (Matrix.vecMulVec π (fun _ ↦ 1))) := by
  let P := pushSumMatrix G
  have hPcol : P ∈ Matrix.colStochastic ℝ V := pushSumMatrix_mem_colStochastic G hloop
  have hPTrow : Pᵀ ∈ Matrix.rowStochastic ℝ V :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hPcol
  have hPirr : P.IsIrreducible := pushSumMatrix_isIrreducible hconn
  have hPTirr : Pᵀ.IsIrreducible := hPirr.transpose
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hPTper : Matrix.matrixPeriod Pᵀ = 1 :=
    Matrix.matrixPeriod_eq_one_of_pos_diag hPTirr ⟨i₀, by
      dsimp [P]
      rw [pushSumMatrix_apply]
      exact pushSumWeight_pos_of_eq_or_adj (.inl rfl)⟩
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπ_stat⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hPTrow hPTirr
  have hPT_lim :=
    Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
      hPTrow hPTirr hPTper hπ_pos hπ_sum hπ_stat
  have hP_lim : Tendsto (fun k : ℕ ↦ P ^ k) atTop (𝓝 (Matrix.vecMulVec π (fun _ ↦ 1))) := by
    have hcomp := (continuous_matrix_transpose.tendsto _).comp hPT_lim
    have hfun : (Matrix.transpose ∘ fun t : ℕ ↦ Pᵀ ^ t) = fun k : ℕ ↦ P ^ k := by
      ext k i j
      simp only [Function.comp_apply, Matrix.transpose_apply, ← Matrix.transpose_pow]
    rw [hfun, Matrix.transpose_vecMulVec] at hcomp
    exact hcomp
  have hPπ : P *ᵥ π = π := by
    have htr := Matrix.mulVec_transpose Pᵀ π
    rw [Matrix.transpose_transpose] at htr
    exact htr.trans hπ_stat
  exact ⟨π, hπ_pos, hπ_sum, hPπ, hP_lim⟩

/-- Asymptotic convergence of Push-Sum numerator trajectories `x_{i,1}(k) → π_i • ∑ j, x_j(0)`
in any real normed space `E`. -/
theorem tendsto_pushSumTraj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (x₀ : V → E) (i : V) :
    ∃ π : V → ℝ, (∀ j, 0 < π j) ∧ (∑ j, π j = 1) ∧
      Tendsto (fun k : ℕ ↦ pushSumTraj G x₀ k i) atTop (𝓝 (π i • ∑ j : V, x₀ j)) := by
  classical
  have : Nonempty V := ⟨i⟩
  obtain ⟨π, hπ_pos, hπ_sum, _, hmat⟩ := tendsto_pushSumMatrix_pow hloop hconn
  refine ⟨π, hπ_pos, hπ_sum, ?_⟩
  have hentry : ∀ j : V,
      Tendsto (fun k : ℕ ↦ (pushSumMatrix G ^ k) i j) atTop (𝓝 (π i)) := fun j ↦ by
    simpa [Matrix.vecMulVec_apply] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat i)) j
  have hsum :
      Tendsto (fun k : ℕ ↦ ∑ j : V, (pushSumMatrix G ^ k) i j • x₀ j) atTop
        (𝓝 (∑ j : V, π i • x₀ j)) :=
    tendsto_finset_sum_nhds Finset.univ _ _ fun j _ ↦ (hentry j).smul_const (x₀ j)
  rw [← Finset.smul_sum] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [pushSumTraj_eq_pow_vecApply, Matrix.vecApply_apply]

/-- **Proposition 1** (`Kempe et al.`, cited in `Section II.B`): on a strongly connected loopless
digraph `G`, the Push-Sum ratio `r_i(k) = x_{i,1}(k + 1) / x_{i,2}(k + 1)` converges to the exact
initial average `|V|⁻¹ • ∑ j, x_j(0)` in any real normed space `E`. -/
theorem tendsto_pushSumRatio
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (x₀ : V → E) (i : V) :
    Tendsto (fun k : ℕ ↦ pushSumRatio G x₀ k i) atTop
      (𝓝 (((Fintype.card V : ℝ))⁻¹ • ∑ j : V, x₀ j)) := by
  classical
  have : Nonempty V := ⟨i⟩
  obtain ⟨π, hπ_pos, hπ_sum, _, hmat⟩ := tendsto_pushSumMatrix_pow hloop hconn
  have hentry : ∀ j : V,
      Tendsto (fun k : ℕ ↦ (pushSumMatrix G ^ k) i j) atTop (𝓝 (π i)) := fun j ↦ by
    simpa [Matrix.vecMulVec_apply] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat i)) j
  have hnum0 :
      Tendsto (fun k : ℕ ↦ pushSumTraj G x₀ k i) atTop (𝓝 (π i • ∑ j : V, x₀ j)) := by
    have hsum := tendsto_finset_sum_nhds Finset.univ _ _ fun j _ ↦ (hentry j).smul_const (x₀ j)
    rw [← Finset.smul_sum] at hsum
    exact hsum.congr fun k ↦ by rw [pushSumTraj_eq_pow_vecApply, Matrix.vecApply_apply]
  have hnum :
      Tendsto (fun k : ℕ ↦ pushSumTraj G x₀ (k + 1) i) atTop (𝓝 (π i • ∑ j : V, x₀ j)) :=
    hnum0.comp (tendsto_add_atTop_nat 1)
  have hden0 :
      Tendsto (fun k : ℕ ↦ pushSumWeightTraj G k i) atTop
        (𝓝 (π i * (Fintype.card V : ℝ))) := by
    have hsum := tendsto_finset_sum_nhds Finset.univ _ _ fun j _ ↦ (hentry j).mul_const (1 : ℝ)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [mul_comm]
    refine hsum.congr fun k ↦ ?_
    rw [pushSumWeightTraj_eq_pow_mulVec, Matrix.mulVec, dotProduct]
    simp only [mul_one]
  have hden :
      Tendsto (fun k : ℕ ↦ pushSumWeightTraj G (k + 1) i) atTop
        (𝓝 (π i * (Fintype.card V : ℝ))) :=
    hden0.comp (tendsto_add_atTop_nat 1)
  have hden_ne : π i * (Fintype.card V : ℝ) ≠ 0 :=
    mul_ne_zero (hπ_pos i).ne' (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hlim := (hden.inv₀ hden_ne).smul hnum
  have htarget :
      (π i * (Fintype.card V : ℝ))⁻¹ • (π i • ∑ j : V, x₀ j) =
        ((Fintype.card V : ℝ))⁻¹ • ∑ j : V, x₀ j := by
    rw [mul_inv, smul_smul]
    congr 1
    have hπ_ne : π i ≠ 0 := (hπ_pos i).ne'
    field_simp [hπ_ne]
  rw [htarget] at hlim
  exact hlim.congr fun k ↦ (pushSumRatio_def G x₀ k i).symm

/-- Scalar `ℝ`-valued specialization of **Proposition 1**:
`lim_{k → ∞} r_i(k) = (∑ j, x_j(0)) / |V|`. -/
theorem tendsto_pushSumRatio_real
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (x₀ : V → ℝ) (i : V) :
    Tendsto (fun k : ℕ ↦ pushSumRatio G x₀ k i) atTop
      (𝓝 ((∑ j : V, x₀ j) / Fintype.card V)) := by
  simpa [smul_eq_mul, div_eq_inv_mul] using tendsto_pushSumRatio hloop hconn x₀ i

end PushSumConvergence

end Papers.arxiv_2305_15202
