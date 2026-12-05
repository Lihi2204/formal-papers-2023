module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v1),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FundamentalMatrix

/-!
# Finite Bipartite-Graph MDPs, Policies, and Weak Unichain Absorbing Blocks

This module formalizes finite bipartite-graph Markov decision processes (`MDP`), deterministic
stationary policies (`Policy`), induced row-stochastic transition matrices (`MDP.policyMatrix`),
weak unichain policies (`MDP.IsWeakUnichain`), and the reduction to canonical
`Matrix.IsAbsorbingBlock` matrices (`MDP.IsWeakUnichain.isAbsorbingBlock`) from Disser and Mosis
(`arXiv:2309.14034v1`, Section 2), under standard Lean axioms.

## Main declarations

* `MDP`, `MDP.AgentEdge`, `MDP.outNeighbors`, `MDP.GraphReaches`, `MDP.IsSink`, `MDP.IsSink.eq`.
* `Policy`, `Policy.apply_sink`.
* `MDP.sinkPartitionEquiv`, `MDP.policyMatrix`, `MDP.isStochasticMatrix_policyMatrix`,
  `MDP.isAbsorbingState_policyMatrix_sink`, `MDP.IsWeakUnichain`,
  `MDP.isWeakUnichain_iff_exists_sink_pow_pos`, `MDP.transientMatrix`, `MDP.sinkColMatrix`,
  `MDP.transientMatrix_pow_apply`, `MDP.IsWeakUnichain.isAbsorbingBlock`.
* `MDP.policyMatrix_mulVec_inl`, `MDP.policyMatrix_mulVec_inr`,
  `MDP.one_sub_transient_mulVec_restrict`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Matrix

/-- Power of a real row-stochastic matrix is row-stochastic. -/
theorem isStochasticMatrix_pow {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (t : ℕ) :
    IsStochasticMatrix (P ^ t) :=
  hP.pow t

/-- Characterization of row-stochasticity for a canonical absorbing block matrix
`Matrix.fromBlocks Q R 0 1`. -/
theorem isStochasticMatrix_fromBlocks_iff {T A : Type*} [Fintype T] [Fintype A] [DecidableEq A]
    (Q : Matrix T T ℝ) (R : Matrix T A ℝ) :
    IsStochasticMatrix (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ↔
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i a, 0 ≤ R i a) ∧ ∀ i, (∑ j, Q i j) + (∑ a, R i a) = 1 := by
  constructor
  · intro hst
    refine ⟨fun i j ↦ hst.nonneg (Sum.inl i) (Sum.inl j),
      fun i a ↦ hst.nonneg (Sum.inl i) (Sum.inr a), fun i ↦ ?_⟩
    have hrow := hst.row_sum (Sum.inl i)
    rw [Fintype.sum_sum_type] at hrow
    simpa using hrow
  · rintro ⟨hQ, hR, hrow⟩
    refine ⟨?_, ?_⟩
    · rintro (i | a) (j | b)
      · exact hQ i j
      · exact hR i b
      · simp
      · by_cases hab : a = b <;> simp [hab]
    · rintro (i | a)
      · rw [Fintype.sum_sum_type]
        simpa using hrow i
      · rw [Fintype.sum_sum_type]
        simp [Matrix.one_apply]

/-- A state `a` is absorbing for `P` if `P a a = 1`. -/
@[expose] def IsAbsorbingState {S : Type*} (P : Matrix S S ℝ) (a : S) : Prop :=
  P a a = 1

/-- Definitional characterization of `Matrix.IsAbsorbingState`. -/
theorem isAbsorbingState_iff {S : Type*} (P : Matrix S S ℝ) (a : S) :
    P.IsAbsorbingState a ↔ P a a = 1 :=
  Iff.rfl

/-- An absorbing state of a row-stochastic matrix has zero transition probability to every other
state. -/
theorem IsAbsorbingState.apply_eq_zero_of_ne {S : Type*} [Fintype S] {P : Matrix S S ℝ} {a : S}
    (habs : P.IsAbsorbingState a) (hst : IsStochasticMatrix P) {j : S} (hj : j ≠ a) :
    P a j = 0 := by
  classical
  have hrow : ∑ x : S, P a x = 1 := hst.row_sum a
  have hsplit : P a a + ∑ x ∈ Finset.univ.erase a, P a x = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    exact hrow
  have herase_zero : ∑ x ∈ Finset.univ.erase a, P a x = 0 := by
    have ha : P a a = 1 := habs
    linarith
  have hnonneg : ∀ x ∈ Finset.univ.erase a, (0 : ℝ) ≤ P a x := fun x _ ↦ hst.nonneg a x
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp herase_zero j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- Every power of a row-stochastic matrix fixes an absorbing state. -/
theorem IsAbsorbingState.pow_apply {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    {a : S} (habs : P.IsAbsorbingState a) (hst : IsStochasticMatrix P) (t : ℕ) (j : S) :
    (P ^ t) a j = if j = a then 1 else 0 := by
  induction t generalizing j with
  | zero =>
    by_cases hja : j = a
    · subst hja; simp
    · simp [Ne.symm hja, hja]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hterm : ∀ x : S, P a x * (P ^ t) x j =
        if x = a then (P ^ t) a j else 0 := fun x ↦ by
      by_cases hxa : x = a
      · subst hxa
        have ha : P x x = 1 := habs
        simp [ha]
      · simp [hxa, habs.apply_eq_zero_of_ne hst hxa]
    simp_rw [hterm]
    simp [ih j]

/-- Powers of a canonical absorbing block matrix `Matrix.fromBlocks Q R 0 1`. -/
theorem fromBlocks_pow {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
    (Q : Matrix T T ℝ) (R : Matrix T A ℝ) (t : ℕ) :
    (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ^ t =
      Matrix.fromBlocks (Q ^ t) ((∑ k ∈ Finset.range t, Q ^ k) * R) 0 1 := by
  induction t with
  | zero =>
    simp [Matrix.fromBlocks_one]
  | succ t ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply, Finset.sum_range_succ, Matrix.add_mul,
      pow_succ]
    simp [add_comm]

/-- A pair `(Q, R)` forms a canonical absorbing block if `fromBlocks Q R 0 1` is row-stochastic
and every transient state `i : T` eventually has transient row sum strictly less than `1`. -/
@[expose] def IsAbsorbingBlock {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
    (Q : Matrix T T ℝ) (R : Matrix T A ℝ) : Prop :=
  IsStochasticMatrix (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ∧
    ∀ i : T, ∃ t : ℕ, ∑ j : T, (Q ^ t) i j < 1

/-- Definitional characterization of `Matrix.IsAbsorbingBlock`. -/
theorem isAbsorbingBlock_iff {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
    (Q : Matrix T T ℝ) (R : Matrix T A ℝ) :
    Matrix.IsAbsorbingBlock Q R ↔
      IsStochasticMatrix (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ∧
        ∀ i : T, ∃ t : ℕ, ∑ j : T, (Q ^ t) i j < 1 :=
  Iff.rfl

/-- Fundamental matrix `(1 - Q)⁻¹` of the transient block `Q`. -/
@[expose] noncomputable def absorbingFundamental {T : Type*} [Fintype T] [DecidableEq T]
    (Q : Matrix T T ℝ) : Matrix T T ℝ :=
  (1 - Q)⁻¹

/-- Definitional formula for `Matrix.absorbingFundamental`. -/
theorem absorbingFundamental_def {T : Type*} [Fintype T] [DecidableEq T] (Q : Matrix T T ℝ) :
    Matrix.absorbingFundamental Q = (1 - Q)⁻¹ :=
  rfl

section AbsorbingBlockProps

variable {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
variable {Q : Matrix T T ℝ} {R : Matrix T A ℝ}

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem IsAbsorbingBlock.q_nonneg (hQR : Matrix.IsAbsorbingBlock Q R) (i j : T) :
    0 ≤ Q i j :=
  hQR.1.nonneg (Sum.inl i) (Sum.inl j)

theorem IsAbsorbingBlock.r_nonneg (hQR : Matrix.IsAbsorbingBlock Q R) (i : T) (a : A) :
    0 ≤ R i a :=
  hQR.1.nonneg (Sum.inl i) (Sum.inr a)

theorem IsAbsorbingBlock.pow_q_nonneg (hQR : Matrix.IsAbsorbingBlock Q R) (t : ℕ) (i j : T) :
    0 ≤ (Q ^ t) i j := by
  have h := (hQR.1.pow t).nonneg (Sum.inl i) (Sum.inl j)
  rw [Matrix.fromBlocks_pow] at h
  simpa using h

private lemma IsAbsorbingBlock.row_sum_q_le_one (hQR : Matrix.IsAbsorbingBlock Q R) (i : T) :
    ∑ j : T, Q i j ≤ 1 := by
  have hrow := ((Matrix.isStochasticMatrix_fromBlocks_iff Q R).mp hQR.1).2.2 i
  have hR : 0 ≤ ∑ a : A, R i a := Finset.sum_nonneg fun a _ ↦ hQR.r_nonneg i a
  linarith

private lemma IsAbsorbingBlock.row_sum_pow_q_succ_le (hQR : Matrix.IsAbsorbingBlock Q R)
    (t : ℕ) (i : T) :
    ∑ j : T, (Q ^ (t + 1)) i j ≤ ∑ j : T, (Q ^ t) i j := by
  calc ∑ j : T, (Q ^ (t + 1)) i j
      = ∑ j : T, ∑ k : T, (Q ^ t) i k * Q k j := by
        simp_rw [pow_succ, Matrix.mul_apply]
    _ = ∑ k : T, (Q ^ t) i k * ∑ j : T, Q k j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k : T, (Q ^ t) i k * 1 := by
        exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hQR.row_sum_q_le_one k) (hQR.pow_q_nonneg t i k)
    _ = ∑ k : T, (Q ^ t) i k := by simp

private lemma IsAbsorbingBlock.row_sum_pow_q_antitone (hQR : Matrix.IsAbsorbingBlock Q R) (i : T) :
    Antitone (fun t : ℕ ↦ ∑ j : T, (Q ^ t) i j) :=
  antitone_nat_of_succ_le fun t ↦ hQR.row_sum_pow_q_succ_le t i

private lemma IsAbsorbingBlock.exists_contraction (hQR : Matrix.IsAbsorbingBlock Q R) :
    ∃ (m : ℕ) (θ : ℝ), 1 ≤ m ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (t : ℕ) (i : T), ∑ j : T, (Q ^ t) i j ≤ θ ^ (t / m) := by
  by_cases hT : Nonempty T
  · choose τ hτ using hQR.2
    let m : ℕ := max 1 (Finset.univ.sup τ)
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlt_one : ∀ i : T, ∑ j : T, (Q ^ m) i j < 1 := fun i ↦ by
      have hle_m : τ i ≤ m := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
      exact (hQR.row_sum_pow_q_antitone i hle_m).trans_lt (hτ i)
    let θ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : T ↦ ∑ j : T, (Q ^ m) i j
    have hθ_ge : ∀ i : T, ∑ j : T, (Q ^ m) i j ≤ θ := fun i ↦
      Finset.le_sup' (f := fun i : T ↦ ∑ j : T, (Q ^ m) i j) (Finset.mem_univ i)
    have hθ_nonneg : 0 ≤ θ := by
      obtain ⟨i₀⟩ := hT
      exact le_trans (Finset.sum_nonneg fun j _ ↦ hQR.pow_q_nonneg m i₀ j) (hθ_ge i₀)
    have hθ_lt : θ < 1 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hlt_one i
    have hmul_bound : ∀ (q : ℕ) (i : T), ∑ j : T, (Q ^ (q * m)) i j ≤ θ ^ q := by
      intro q
      induction q with
      | zero =>
        intro i
        simp [Matrix.one_apply]
      | succ q ih =>
        intro i
        rw [Nat.succ_mul, add_comm, pow_add]
        calc ∑ j : T, (Q ^ m * Q ^ (q * m)) i j
            = ∑ j : T, ∑ k : T, (Q ^ m) i k * (Q ^ (q * m)) k j := by
              simp_rw [Matrix.mul_apply]
          _ = ∑ k : T, (Q ^ m) i k * ∑ j : T, (Q ^ (q * m)) k j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ k : T, (Q ^ m) i k * θ ^ q := by
              exact Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (ih k) (hQR.pow_q_nonneg m i k)
          _ = (∑ k : T, (Q ^ m) i k) * θ ^ q := (Finset.sum_mul _ _ _).symm
          _ ≤ θ * θ ^ q := mul_le_mul_of_nonneg_right (hθ_ge i) (pow_nonneg hθ_nonneg q)
          _ = θ ^ (q + 1) := by rw [pow_succ']
    refine ⟨m, θ, hm1, hθ_nonneg, hθ_lt, fun t i ↦ ?_⟩
    have hdiv_le : t / m * m ≤ t := Nat.div_mul_le_self t m
    exact (hQR.row_sum_pow_q_antitone i hdiv_le).trans (hmul_bound (t / m) i)
  · refine ⟨1, 0, le_rfl, le_rfl, zero_lt_one, fun _ i ↦ (hT ⟨i⟩).elim⟩

theorem IsAbsorbingBlock.tendsto_pow_apply_zero (hQR : Matrix.IsAbsorbingBlock Q R) (i j : T) :
    Tendsto (fun t : ℕ ↦ (Q ^ t) i j) atTop (𝓝 0) := by
  obtain ⟨m, θ, hm1, hθ0, hθ1, hbound⟩ := hQR.exists_contraction
  have hdiv_top : Tendsto (fun t : ℕ ↦ t / m) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * m, fun t ht ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr ht
  have hupper : Tendsto (fun t : ℕ ↦ θ ^ (t / m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).comp hdiv_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun t ↦ hQR.pow_q_nonneg t i j) fun t ↦ ?_
  exact (Finset.single_le_sum (fun k _ ↦ hQR.pow_q_nonneg t i k) (Finset.mem_univ j)).trans
    (hbound t i)

theorem IsAbsorbingBlock.summable_pow_apply (hQR : Matrix.IsAbsorbingBlock Q R) (i j : T) :
    Summable (fun t : ℕ ↦ (Q ^ t) i j) := by
  obtain ⟨m, θ, hm1, hθ0, hθ1, hbound⟩ := hQR.exists_contraction
  have hm_pos : 0 < m := by omega
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine summable_of_sum_range_le (c := (m : ℝ) / (1 - θ))
    (fun t ↦ hQR.pow_q_nonneg t i j) fun N ↦ ?_
  have hle_Nm : N ≤ N * m := Nat.le_mul_of_pos_right N hm_pos
  have hstep1 : ∑ t ∈ Finset.range N, (Q ^ t) i j ≤ ∑ t ∈ Finset.range (N * m), θ ^ (t / m) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_Nm)
      fun t _ _ ↦ hQR.pow_q_nonneg t i j) ?_
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact (Finset.single_le_sum (fun k _ ↦ hQR.pow_q_nonneg t i k) (Finset.mem_univ j)).trans
      (hbound t i)
  have hblock_sum : ∀ n : ℕ, ∑ t ∈ Finset.range (n * m), θ ^ (t / m) =
      (m : ℝ) * ∑ q ∈ Finset.range n, θ ^ q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ r ∈ Finset.range m, θ ^ ((n * m + r) / m) = θ ^ n := fun r hr ↦ by
        have hr_lt : r < m := Finset.mem_range.mp hr
        have hdiv : (n * m + r) / m = n := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_left m n), Nat.mul_div_cancel n hm_pos,
            Nat.div_eq_of_lt hr_lt, add_zero]
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst]
      simp
  have hgeom : ∑ q ∈ Finset.range N, θ ^ q ≤ 1 / (1 - θ) := by
    rw [geom_sum_eq hθ1.ne]
    have hθN : 0 ≤ θ ^ N := pow_nonneg hθ0 N
    have hnum : 1 - θ ^ N ≤ 1 := by linarith
    have h1 : (θ ^ N - 1) / (θ - 1) = (1 - θ ^ N) / (1 - θ) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [h1]
    exact div_le_div_of_nonneg_right hnum h1θ.le
  calc ∑ t ∈ Finset.range N, (Q ^ t) i j
      ≤ ∑ t ∈ Finset.range (N * m), θ ^ (t / m) := hstep1
    _ = (m : ℝ) * ∑ q ∈ Finset.range N, θ ^ q := hblock_sum N
    _ ≤ (m : ℝ) * (1 / (1 - θ)) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg m)
    _ = (m : ℝ) / (1 - θ) := by ring

private lemma sum_range_pow_mul_one_sub (Q : Matrix T T ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range K, Q ^ t) * (1 - Q) = 1 - Q ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Matrix.add_mul, ih, Matrix.mul_sub, Matrix.mul_one, ← pow_succ]
    abel

private lemma one_sub_mul_sum_range_pow (Q : Matrix T T ℝ) (K : ℕ) :
    (1 - Q) * (∑ t ∈ Finset.range K, Q ^ t) = 1 - Q ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    abel

private lemma IsAbsorbingBlock.one_sub_mul_neumann (hQR : Matrix.IsAbsorbingBlock Q R) :
    (1 - Q) * (Matrix.of fun i j : T ↦ ∑' t : ℕ, (Q ^ t) i j) = 1 := by
  ext i j
  have hlim1 : Tendsto (fun K : ℕ ↦ ((1 - Q) * (∑ t ∈ Finset.range K, Q ^ t)) i j) atTop
      (𝓝 (((1 - Q) * (Matrix.of fun a b : T ↦ ∑' t : ℕ, (Q ^ t) a b)) i j)) := by
    have hrew (K : ℕ) : ((1 - Q) * (∑ t ∈ Finset.range K, Q ^ t)) i j =
        ∑ k : T, (1 - Q) i k * ∑ t ∈ Finset.range K, (Q ^ t) k j := by
      simp [Matrix.mul_apply, Matrix.sum_apply]
    simp_rw [hrew]
    rw [Matrix.mul_apply]
    refine tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_
    simpa [Matrix.of_apply] using
      ((hQR.summable_pow_apply k j).hasSum.tendsto_sum_nat).const_mul ((1 - Q) i k)
  have hlim2 : Tendsto (fun K : ℕ ↦ ((1 - Q) * (∑ t ∈ Finset.range K, Q ^ t)) i j) atTop
      (𝓝 ((1 : Matrix T T ℝ) i j)) := by
    simp_rw [one_sub_mul_sum_range_pow Q, Matrix.sub_apply]
    simpa using tendsto_const_nhds.sub (hQR.tendsto_pow_apply_zero i j)
  exact tendsto_nhds_unique hlim1 hlim2

private lemma IsAbsorbingBlock.neumann_mul_one_sub (hQR : Matrix.IsAbsorbingBlock Q R) :
    (Matrix.of fun i j : T ↦ ∑' t : ℕ, (Q ^ t) i j) * (1 - Q) = 1 := by
  ext i j
  have hlim1 : Tendsto (fun K : ℕ ↦ ((∑ t ∈ Finset.range K, Q ^ t) * (1 - Q)) i j) atTop
      (𝓝 (((Matrix.of fun a b : T ↦ ∑' t : ℕ, (Q ^ t) a b) * (1 - Q)) i j)) := by
    have hrew (K : ℕ) : ((∑ t ∈ Finset.range K, Q ^ t) * (1 - Q)) i j =
        ∑ k : T, (∑ t ∈ Finset.range K, (Q ^ t) i k) * (1 - Q) k j := by
      simp [Matrix.mul_apply, Matrix.sum_apply]
    simp_rw [hrew]
    rw [Matrix.mul_apply]
    refine tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_
    simpa [Matrix.of_apply] using
      ((hQR.summable_pow_apply i k).hasSum.tendsto_sum_nat).mul_const ((1 - Q) k j)
  have hlim2 : Tendsto (fun K : ℕ ↦ ((∑ t ∈ Finset.range K, Q ^ t) * (1 - Q)) i j) atTop
      (𝓝 ((1 : Matrix T T ℝ) i j)) := by
    simp_rw [sum_range_pow_mul_one_sub Q, Matrix.sub_apply]
    simpa using tendsto_const_nhds.sub (hQR.tendsto_pow_apply_zero i j)
  exact tendsto_nhds_unique hlim1 hlim2

private lemma IsAbsorbingBlock.isUnit_det_one_sub (hQR : Matrix.IsAbsorbingBlock Q R) :
    IsUnit (1 - Q).det := by
  refine isUnit_iff_exists_inv.mpr ⟨(Matrix.of fun i j : T ↦ ∑' t : ℕ, (Q ^ t) i j).det, ?_⟩
  rw [← Matrix.det_mul, hQR.one_sub_mul_neumann, Matrix.det_one]

theorem IsAbsorbingBlock.one_sub_mul_inv (hQR : Matrix.IsAbsorbingBlock Q R) :
    (1 - Q) * (1 - Q)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (1 - Q) hQR.isUnit_det_one_sub

theorem IsAbsorbingBlock.inv_mul_one_sub (hQR : Matrix.IsAbsorbingBlock Q R) :
    (1 - Q)⁻¹ * (1 - Q) = 1 :=
  Matrix.nonsing_inv_mul (1 - Q) hQR.isUnit_det_one_sub

theorem IsAbsorbingBlock.inv_one_sub_apply_eq_tsum (hQR : Matrix.IsAbsorbingBlock Q R) (i j : T) :
    (1 - Q)⁻¹ i j = ∑' t : ℕ, (Q ^ t) i j := by
  let N : Matrix T T ℝ := Matrix.of fun a b : T ↦ ∑' t : ℕ, (Q ^ t) a b
  have hEq : (1 - Q)⁻¹ = N := by
    calc (1 - Q)⁻¹ = (1 - Q)⁻¹ * ((1 - Q) * N) := by rw [hQR.one_sub_mul_neumann, Matrix.mul_one]
      _ = ((1 - Q)⁻¹ * (1 - Q)) * N := (Matrix.mul_assoc _ _ _).symm
      _ = N := by rw [hQR.inv_mul_one_sub, Matrix.one_mul]
  rw [hEq]
  rfl

theorem IsAbsorbingBlock.inv_one_sub_nonneg (hQR : Matrix.IsAbsorbingBlock Q R) (i j : T) :
    0 ≤ (1 - Q)⁻¹ i j := by
  rw [hQR.inv_one_sub_apply_eq_tsum]
  exact tsum_nonneg fun t ↦ hQR.pow_q_nonneg t i j

theorem IsAbsorbingBlock.inv_one_sub_mul_nonneg (hQR : Matrix.IsAbsorbingBlock Q R)
    (i : T) (a : A) :
    0 ≤ ((1 - Q)⁻¹ * R) i a := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQR.inv_one_sub_nonneg i j) (hQR.r_nonneg j a)

theorem IsAbsorbingBlock.absorbingFundamental_eq_one_add_mul
    (hQR : Matrix.IsAbsorbingBlock Q R) :
    Matrix.absorbingFundamental Q = 1 + Q * Matrix.absorbingFundamental Q := by
  rw [Matrix.absorbingFundamental_def]
  have h := hQR.one_sub_mul_inv
  rw [Matrix.sub_mul, Matrix.one_mul] at h
  exact eq_add_of_sub_eq h

theorem IsAbsorbingBlock.one_sub_mul_absorbingFundamental_mul_right
    (hQR : Matrix.IsAbsorbingBlock Q R) :
    (1 - Q) * (Matrix.absorbingFundamental Q * R) = R := by
  rw [Matrix.absorbingFundamental_def, ← Matrix.mul_assoc, hQR.one_sub_mul_inv, Matrix.one_mul]

theorem IsAbsorbingBlock.inv_one_sub_mul_mulVec_one (hQR : Matrix.IsAbsorbingBlock Q R) :
    ((1 - Q)⁻¹ * R) *ᵥ (1 : A → ℝ) = (1 : T → ℝ) := by
  have hrow : (1 - Q) *ᵥ (1 : T → ℝ) = R *ᵥ (1 : A → ℝ) := by
    ext i
    have hsum := ((Matrix.isStochasticMatrix_fromBlocks_iff Q R).mp hQR.1).2.2 i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    linarith
  calc ((1 - Q)⁻¹ * R) *ᵥ (1 : A → ℝ)
      = (1 - Q)⁻¹ *ᵥ (R *ᵥ (1 : A → ℝ)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (1 - Q)⁻¹ *ᵥ ((1 - Q) *ᵥ (1 : T → ℝ)) := by rw [← hrow]
    _ = ((1 - Q)⁻¹ * (1 - Q)) *ᵥ (1 : T → ℝ) := Matrix.mulVec_mulVec _ _ _
    _ = (1 : T → ℝ) := by rw [hQR.inv_mul_one_sub, Matrix.one_mulVec]

end AbsorbingBlockProps

end Matrix

namespace Papers.arxiv_2309_14034

/-! ### Part 1: Finite Bipartite Graph MDPs, Sinks, and Policies -/

section MDPDefs

/-- A finite bipartite-graph Markov decision process `G = (V_A, V_R, E_A, E_R, r, p)` with agent
vertices `VA` and randomization vertices `VR`. -/
structure MDP (VA VR : Type*) [Fintype VA] [Fintype VR] where
  /-- Directed outgoing edges from agent vertices `VA` into `VA ⊕ VR`. -/
  agentEdges : Finset (VA × (VA ⊕ VR))
  /-- Directed outgoing edges from randomization vertices `VR` into `VA ⊕ VR`. -/
  randEdges : Finset (VR × (VA ⊕ VR))
  /-- Reward `r(u, v)` earned upon traversing an agent edge `(u, v)`. -/
  reward : VA → (VA ⊕ VR) → ℝ
  /-- Transition probability `p(u, v)` along a randomization edge `(u, v)`. -/
  prob : VR → (VA ⊕ VR) → ℝ
  /-- Every agent vertex has at least one outgoing edge. -/
  agent_out_nonempty : ∀ u : VA, ∃ v : VA ⊕ VR, (u, v) ∈ agentEdges
  /-- Every randomization vertex has at least one outgoing edge. -/
  rand_out_nonempty : ∀ u : VR, ∃ v : VA ⊕ VR, (u, v) ∈ randEdges
  /-- Transition probabilities are nonnegative. -/
  prob_nonneg : ∀ u v, 0 ≤ prob u v
  /-- Non-edges from randomization vertices carry probability zero. -/
  prob_eq_zero_of_notMem : ∀ u v, (u, v) ∉ randEdges → prob u v = 0
  /-- Outgoing probabilities sum to `1` at every randomization vertex. -/
  prob_sum_one : ∀ u : VR, ∑ v : VA ⊕ VR, prob u v = 1

variable {VA VR : Type*} [Fintype VA] [Fintype VR]

/-- The set of agent edges `E_A` as a subtype. -/
@[expose] def MDP.AgentEdge (G : MDP VA VR) : Type _ :=
  {e : VA × (VA ⊕ VR) // e ∈ G.agentEdges}

/-- Definitional equality for `MDP.AgentEdge`. -/
theorem MDP.agentEdge_def (G : MDP VA VR) :
    G.AgentEdge = {e : VA × (VA ⊕ VR) // e ∈ G.agentEdges} := by
  rfl

noncomputable instance MDP.instFintypeAgentEdge (G : MDP VA VR) : Fintype G.AgentEdge :=
  inferInstanceAs (Fintype {e : VA × (VA ⊕ VR) // e ∈ G.agentEdges})

instance MDP.instDecidableEqAgentEdge [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) :
    DecidableEq G.AgentEdge :=
  inferInstanceAs (DecidableEq {e : VA × (VA ⊕ VR) // e ∈ G.agentEdges})

/-- Out-neighborhood `Γ⁺_G(v)` of a vertex `v : VA ⊕ VR` in the directed graph of `G`. -/
def MDP.outNeighbors [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) :
    VA ⊕ VR → Finset (VA ⊕ VR)
  | Sum.inl u => Finset.univ.filter fun v ↦ (u, v) ∈ G.agentEdges
  | Sum.inr u => Finset.univ.filter fun v ↦ (u, v) ∈ G.randEdges

/-- Definitional equality for `MDP.outNeighbors`. -/
theorem MDP.outNeighbors_def [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) :
    G.outNeighbors = fun x ↦ match x with
      | Sum.inl u => Finset.univ.filter fun v ↦ (u, v) ∈ G.agentEdges
      | Sum.inr u => Finset.univ.filter fun v ↦ (u, v) ∈ G.randEdges := by
  rfl

/-- Membership in `G.outNeighbors (Sum.inl u)`. -/
@[simp, grind =]
theorem MDP.mem_outNeighbors_inl [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) (u : VA)
    (v : VA ⊕ VR) : v ∈ G.outNeighbors (Sum.inl u) ↔ (u, v) ∈ G.agentEdges := by
  simp [outNeighbors]

/-- Membership in `G.outNeighbors (Sum.inr u)`. -/
@[simp, grind =]
theorem MDP.mem_outNeighbors_inr [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) (u : VR)
    (v : VA ⊕ VR) : v ∈ G.outNeighbors (Sum.inr u) ↔ (u, v) ∈ G.randEdges := by
  simp [outNeighbors]

/-- Directed graph reachability in `G`. -/
def MDP.GraphReaches [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) :
    (VA ⊕ VR) → (VA ⊕ VR) → Prop :=
  Relation.ReflTransGen fun x y ↦ y ∈ G.outNeighbors x

/-- Definitional equality for `MDP.GraphReaches`. -/
theorem MDP.graphReaches_def [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) :
    G.GraphReaches = Relation.ReflTransGen fun x y ↦ y ∈ G.outNeighbors x := by
  rfl

/-- An agent vertex `s : VA` is a **sink** of `G` if its unique outgoing edge is the
zero-reward self-loop `(s, Sum.inl s)` and `Sum.inl s` is reachable from every vertex. -/
def MDP.IsSink [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) (s : VA) : Prop :=
  (∀ v : VA ⊕ VR, (s, v) ∈ G.agentEdges ↔ v = Sum.inl s) ∧
    G.reward s (Sum.inl s) = 0 ∧
    ∀ u : VA ⊕ VR, G.GraphReaches u (Sum.inl s)

/-- Definitional equality for `MDP.IsSink`. -/
theorem MDP.isSink_def [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) (s : VA) :
    G.IsSink s =
      ((∀ v : VA ⊕ VR, (s, v) ∈ G.agentEdges ↔ v = Sum.inl s) ∧
        G.reward s (Sum.inl s) = 0 ∧
        ∀ u : VA ⊕ VR, G.GraphReaches u (Sum.inl s)) := by
  rfl

/-- Unfolding equivalence for `MDP.IsSink`. -/
@[grind =]
theorem MDP.isSink_iff [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) (s : VA) :
    G.IsSink s ↔
      ((∀ v : VA ⊕ VR, (s, v) ∈ G.agentEdges ↔ v = Sum.inl s) ∧
        G.reward s (Sum.inl s) = 0 ∧
        ∀ u : VA ⊕ VR, G.GraphReaches u (Sum.inl s)) := by
  exact Iff.rfl

/-- Outgoing edge characterization at a sink `s`. -/
theorem MDP.IsSink.mem_agentEdges_iff [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR} {s : VA}
    (hs : G.IsSink s) (v : VA ⊕ VR) : (s, v) ∈ G.agentEdges ↔ v = Sum.inl s :=
  hs.1 v

/-- Self-loop reward at a sink `s` is zero. -/
theorem MDP.IsSink.reward_self [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR} {s : VA}
    (hs : G.IsSink s) : G.reward s (Sum.inl s) = 0 :=
  hs.2.1

/-- Every vertex reaches a sink `s` in the directed graph of `G`. -/
theorem MDP.IsSink.graphReaches [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR} {s : VA}
    (hs : G.IsSink s) (u : VA ⊕ VR) : G.GraphReaches u (Sum.inl s) :=
  hs.2.2 u

/-- Any vertex reachable in `G` from a sink equals that sink. -/
theorem MDP.IsSink.eq_of_graphReaches [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR} {s : VA}
    (hs : G.IsSink s) {v : VA ⊕ VR} (h : G.GraphReaches (Sum.inl s) v) : v = Sum.inl s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact (hs.1 _).mp ((G.mem_outNeighbors_inl s _).mp hstep)

/-- A sink of `G`, if one exists, is unique. -/
theorem MDP.IsSink.eq [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR} {s₁ s₂ : VA}
    (h₁ : G.IsSink s₁) (h₂ : G.IsSink s₂) : s₁ = s₂ := by
  have heq := h₁.eq_of_graphReaches (h₂.2.2 (Sum.inl s₁))
  exact (Sum.inl.inj heq).symm

/-- A deterministic stationary **policy** `π : VA → VA ⊕ VR` for `G`, choosing one outgoing
agent edge `(u, π u) ∈ G.agentEdges` at every agent vertex `u : VA`. -/
@[ext]
structure Policy (G : MDP VA VR) where
  /-- Target vertex selected at each agent vertex. -/
  toFun : VA → VA ⊕ VR
  /-- Every chosen edge belongs to `G.agentEdges`. -/
  mem_agentEdges : ∀ u : VA, (u, toFun u) ∈ G.agentEdges

instance Policy.instCoeFun (G : MDP VA VR) : CoeFun (Policy G) (fun _ ↦ VA → VA ⊕ VR) :=
  ⟨Policy.toFun⟩

instance Policy.instDecidableEq [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) :
    DecidableEq (Policy G) := fun π₁ π₂ ↦
  decidable_of_iff (π₁.toFun = π₂.toFun) ⟨fun h ↦ Policy.ext h, fun h ↦ by rw [h]⟩

noncomputable instance Policy.instFintype (G : MDP VA VR) : Fintype (Policy G) := by
  classical
  exact Fintype.ofInjective (fun π : Policy G ↦ π.toFun) fun _ _ h ↦ Policy.ext h

/-- Every policy selects the self-loop at a sink `s`. -/
@[simp, grind =]
theorem Policy.apply_sink [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR} {s : VA}
    (hs : G.IsSink s) (π : Policy G) : π s = Sum.inl s :=
  (hs.1 (π s)).mp (π.mem_agentEdges s)

end MDPDefs

section SinkEquiv

/-- Equivalence splitting `VA ⊕ VR` into non-sink vertices `{u // u ≠ Sum.inl s}` and the
singleton `{Sum.inl s}` indexed by `Unit`. -/
def MDP.sinkPartitionEquiv (VA VR : Type*) [DecidableEq VA] [DecidableEq VR] (s : VA) :
    {u : VA ⊕ VR // u ≠ Sum.inl s} ⊕ Unit ≃ VA ⊕ VR where
  toFun := Sum.elim Subtype.val fun _ ↦ Sum.inl s
  invFun u := if h : u = Sum.inl s then Sum.inr () else Sum.inl ⟨u, h⟩
  left_inv x := by
    rcases x with ⟨u, hu⟩ | ⟨⟩
    · simp [hu]
    · simp
  right_inv u := by
    by_cases h : u = Sum.inl s <;> simp [h]

/-- Forward application of `MDP.sinkPartitionEquiv` on non-sink states. -/
@[simp, grind =]
theorem MDP.sinkPartitionEquiv_inl (VA VR : Type*) [DecidableEq VA] [DecidableEq VR] (s : VA)
    (u : {u : VA ⊕ VR // u ≠ Sum.inl s}) :
    MDP.sinkPartitionEquiv VA VR s (Sum.inl u) = u.1 := by
  rfl

/-- Forward application of `MDP.sinkPartitionEquiv` on the sink branch. -/
@[simp, grind =]
theorem MDP.sinkPartitionEquiv_inr (VA VR : Type*) [DecidableEq VA] [DecidableEq VR] (s : VA)
    (u : Unit) :
    MDP.sinkPartitionEquiv VA VR s (Sum.inr u) = Sum.inl s := by
  rfl

end SinkEquiv

/-! ### Part 2: Transition Matrix, Weak Unichain Policies, and Absorbing Blocks -/

section WeakUnichain

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA] [DecidableEq VR]

/-- Row-stochastic transition matrix `P_π` on `VA ⊕ VR` induced by a policy `π` for `G`. -/
def MDP.policyMatrix (G : MDP VA VR) (π : Policy G) : Matrix (VA ⊕ VR) (VA ⊕ VR) ℝ :=
  Matrix.of fun x y ↦ match x with
    | Sum.inl u => if y = π u then 1 else 0
    | Sum.inr u => G.prob u y

/-- Definitional equality for `MDP.policyMatrix`. -/
theorem MDP.policyMatrix_def (G : MDP VA VR) (π : Policy G) :
    G.policyMatrix π = Matrix.of fun x y ↦ match x with
      | Sum.inl u => if y = π u then 1 else 0
      | Sum.inr u => G.prob u y := by
  rfl

/-- Entrywise evaluation of `MDP.policyMatrix` at an agent row. -/
@[simp, grind =]
theorem MDP.policyMatrix_inl (G : MDP VA VR) (π : Policy G) (u : VA) (y : VA ⊕ VR) :
    G.policyMatrix π (Sum.inl u) y = if y = π u then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `MDP.policyMatrix` at a randomization row. -/
@[simp, grind =]
theorem MDP.policyMatrix_inr (G : MDP VA VR) (π : Policy G) (u : VR) (y : VA ⊕ VR) :
    G.policyMatrix π (Sum.inr u) y = G.prob u y := by
  rfl

/-- Action of `G.policyMatrix π` on a function at an agent vertex. -/
@[simp, grind =]
theorem MDP.policyMatrix_mulVec_inl (G : MDP VA VR) (π : Policy G) (f : VA ⊕ VR → ℝ) (u : VA) :
    (G.policyMatrix π *ᵥ f) (Sum.inl u) = f (π u) := by
  simp [Matrix.mulVec, dotProduct, MDP.policyMatrix_inl]

/-- Action of `G.policyMatrix π` on a function at a randomization vertex. -/
@[simp, grind =]
theorem MDP.policyMatrix_mulVec_inr (G : MDP VA VR) (π : Policy G) (f : VA ⊕ VR → ℝ) (u : VR) :
    (G.policyMatrix π *ᵥ f) (Sum.inr u) =
      ∑ v ∈ G.outNeighbors (Sum.inr u), G.prob u v * f v := by
  simp only [Matrix.mulVec, dotProduct, MDP.policyMatrix_inr]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  rw [MDP.mem_outNeighbors_inr] at hv
  simp [G.prob_eq_zero_of_notMem u v hv]

/-- `G.policyMatrix π` is row-stochastic. -/
theorem MDP.isStochasticMatrix_policyMatrix (G : MDP VA VR) (π : Policy G) :
    IsStochasticMatrix (G.policyMatrix π) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rcases x with u | u
    · simp only [policyMatrix_inl]
      split_ifs <;> norm_num
    · exact G.prob_nonneg u y
  · rcases x with u | u
    · simp [policyMatrix_inl]
    · exact G.prob_sum_one u

/-- At a sink `s`, `Sum.inl s` is an absorbing state of `G.policyMatrix π`. -/
theorem MDP.isAbsorbingState_policyMatrix_sink {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    (π : Policy G) : (G.policyMatrix π).IsAbsorbingState (Sum.inl s) := by
  simp [Matrix.isAbsorbingState_iff, policyMatrix_inl, π.apply_sink hs]

/-- A policy `π` for `G` is **weak unichain** if `G` has a sink `s` that the induced Markov
chain reaches with probability `1` from every starting vertex. -/
def MDP.IsWeakUnichain (G : MDP VA VR) (π : Policy G) : Prop :=
  let _ : MeasurableSpace (VA ⊕ VR) := ⊤
  have _ : DiscreteMeasurableSpace (VA ⊕ VR) := ⟨fun _ ↦ trivial⟩
  ∃ s : VA, G.IsSink s ∧ ∀ u : VA ⊕ VR,
    markovChainLaw (Measure.dirac u)
      (Matrix.rowStochastic.toKernel
        (IsStochasticMatrix.toRowStochastic (G.isStochasticMatrix_policyMatrix π)))
      {ω : ℕ → VA ⊕ VR | hittingAfter (fun k ω ↦ ω k) {Sum.inl s} 0 ω ≠ ⊤} = 1

/-- Definitional equality for `MDP.IsWeakUnichain`. -/
theorem MDP.isWeakUnichain_def (G : MDP VA VR) (π : Policy G) :
    G.IsWeakUnichain π =
      (let _ : MeasurableSpace (VA ⊕ VR) := ⊤
       have _ : DiscreteMeasurableSpace (VA ⊕ VR) := ⟨fun _ ↦ trivial⟩
       ∃ s : VA, G.IsSink s ∧ ∀ u : VA ⊕ VR,
         markovChainLaw (Measure.dirac u)
           (Matrix.rowStochastic.toKernel
             (IsStochasticMatrix.toRowStochastic (G.isStochasticMatrix_policyMatrix π)))
           {ω : ℕ → VA ⊕ VR | hittingAfter (fun k ω ↦ ω k) {Sum.inl s} 0 ω ≠ ⊤} = 1) := by
  rfl

private lemma markovChainLaw_hittingAfter_singleton_eq_one_iff
    {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (a : S) :
    (let _ : MeasurableSpace S := ⊤
     have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
     ∀ u : S,
       markovChainLaw (Measure.dirac u)
         (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP))
         {ω : ℕ → S | hittingAfter (fun k ω ↦ ω k) {a} 0 ω ≠ ⊤} = 1) ↔
      ∀ u : S, ∃ t : ℕ, 0 < (P ^ t) u a := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ : Kernel S S := Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
  have hpow_pos (t : ℕ) (u : S) : 0 < (κ ^ t) u {a} ↔ 0 < (P ^ t) u a := by
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply hP]
  constructor
  · intro hprob u
    by_contra hno
    push Not at hno
    have hzero (t : ℕ) : (κ ^ t) u {a} = 0 := by
      have hle : (P ^ t) u a ≤ 0 := hno t
      have hge : 0 ≤ (P ^ t) u a := (Matrix.isStochasticMatrix_pow hP t).nonneg u a
      have heq : (P ^ t) u a = 0 := le_antisymm hle hge
      rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
        SubmonoidClass.coe_pow, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
        IsStochasticMatrix.coe_toRowStochastic_pow_apply hP, heq]
    let μ := markovChainLaw (Measure.dirac u) κ
    have hhit_eq :
        {ω : ℕ → S | hittingAfter (fun k ω ↦ ω k) {a} 0 ω ≠ ⊤} =
          ⋃ t : ℕ, {ω : ℕ → S | ω t = a} := by
      ext ω
      simp [hittingAfter_eq_top_iff]
    have hmeas_zero : μ (⋃ t : ℕ, {ω : ℕ → S | ω t = a}) = 0 := by
      refine measure_iUnion_null fun t ↦ ?_
      have heval : μ {ω : ℕ → S | ω t = a} = ((κ ^ t) ∘ₘ Measure.dirac u) {a} :=
        Measure.markovChainLaw_setOf_apply_eq_comp (ν := Measure.dirac u) (κ := κ) t a
      rw [heval, Measure.dirac_bind (κ ^ t).measurable, hzero t]
    have h1 := hprob u
    rw [hhit_eq, hmeas_zero] at h1
    exact zero_ne_one h1
  · intro hreach _ _ u
    have hae := κ.ae_hittingAfter_ne_top_of_finite (A := {a}) (measurableSet_singleton a)
      (fun x ↦ let ⟨t, ht⟩ := hreach x; ⟨t, (hpow_pos t x).mpr ht⟩) (Measure.dirac u)
    have hmeas : MeasurableSet {ω : ℕ → S | hittingAfter (fun k ω ↦ ω k) {a} 0 ω ≠ ⊤} := by
      convert MeasurableSet.iUnion (fun t : ℕ ↦ (measurableSet_singleton a).preimage
        (measurable_pi_apply t)) using 1
      ext ω
      simp [hittingAfter_eq_top_iff]
    rw [ae_iff] at hae
    have hcompl :
        markovChainLaw (Measure.dirac u) κ
          ({ω : ℕ → S | hittingAfter (fun k ω ↦ ω k) {a} 0 ω ≠ ⊤})ᶜ = 0 := by
      simpa [Set.compl_def] using hae
    have hprob_add := measure_add_measure_compl hmeas (μ := markovChainLaw (Measure.dirac u) κ)
    rw [hcompl, add_zero, measure_univ] at hprob_add
    exact hprob_add

/-- **Algebraic characterization of weak unichain policies.** A policy `π` is weak unichain if
and only if `G` has a sink `s` reachable with positive probability in finitely many steps under
`G.policyMatrix π` from every vertex. -/
theorem MDP.isWeakUnichain_iff_exists_sink_pow_pos (G : MDP VA VR) (π : Policy G) :
    G.IsWeakUnichain π ↔
      ∃ s : VA, G.IsSink s ∧ ∀ u : VA ⊕ VR, ∃ t : ℕ, 0 < ((G.policyMatrix π) ^ t) u (Sum.inl s) :=
  exists_congr fun s ↦ and_congr_right fun _ ↦
    markovChainLaw_hittingAfter_singleton_eq_one_iff (G.isStochasticMatrix_policyMatrix π)
      (Sum.inl s)

/-- Transient submatrix `Q_π` of `G.policyMatrix π` on `{u : VA ⊕ VR // u ≠ Sum.inl s}`. -/
def MDP.transientMatrix (G : MDP VA VR) (π : Policy G) (s : VA) :
    Matrix {u : VA ⊕ VR // u ≠ Sum.inl s} {u : VA ⊕ VR // u ≠ Sum.inl s} ℝ :=
  (G.policyMatrix π).submatrix Subtype.val Subtype.val

/-- Definitional equality for `MDP.transientMatrix`. -/
theorem MDP.transientMatrix_def (G : MDP VA VR) (π : Policy G) (s : VA) :
    G.transientMatrix π s = (G.policyMatrix π).submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `MDP.transientMatrix`. -/
@[simp, grind =]
theorem MDP.transientMatrix_apply (G : MDP VA VR) (π : Policy G) (s : VA)
    (i j : {u : VA ⊕ VR // u ≠ Sum.inl s}) :
    G.transientMatrix π s i j = G.policyMatrix π i.1 j.1 := by
  rfl

/-- Absorption column vector `R_π` of `G.policyMatrix π` into the sink `s`. -/
def MDP.sinkColMatrix (G : MDP VA VR) (π : Policy G) (s : VA) :
    Matrix {u : VA ⊕ VR // u ≠ Sum.inl s} Unit ℝ :=
  Matrix.of fun i _ ↦ G.policyMatrix π i.1 (Sum.inl s)

/-- Definitional equality for `MDP.sinkColMatrix`. -/
theorem MDP.sinkColMatrix_def (G : MDP VA VR) (π : Policy G) (s : VA) :
    G.sinkColMatrix π s = Matrix.of fun i _ ↦ G.policyMatrix π i.1 (Sum.inl s) := by
  rfl

/-- Entrywise evaluation of `MDP.sinkColMatrix`. -/
@[simp, grind =]
theorem MDP.sinkColMatrix_apply (G : MDP VA VR) (π : Policy G) (s : VA)
    (i : {u : VA ⊕ VR // u ≠ Sum.inl s}) (u : Unit) :
    G.sinkColMatrix π s i u = G.policyMatrix π i.1 (Sum.inl s) := by
  rfl

/-- On non-sink vertices, `(1 - Q_π) *ᵥ val = val - P_π *ᵥ val` whenever `val (Sum.inl s) = 0`. -/
theorem MDP.one_sub_transient_mulVec_restrict {G : MDP VA VR} {π : Policy G} {s : VA}
    (hs : G.IsSink s) {val : VA ⊕ VR → ℝ} (hzero : val (Sum.inl s) = 0)
    (i : {u : VA ⊕ VR // u ≠ Sum.inl s}) :
    ((1 - G.transientMatrix π s) *ᵥ (fun j ↦ val j.1)) i =
      val i.1 - (G.policyMatrix π *ᵥ val) i.1 := by
  let _ := hs
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  congr 1
  let e := MDP.sinkPartitionEquiv VA VR s
  have hsum :
      (G.policyMatrix π *ᵥ val) i.1 =
        ∑ x : {u : VA ⊕ VR // u ≠ Sum.inl s} ⊕ Unit, G.policyMatrix π i.1 (e x) * val (e x) := by
    simpa [Matrix.mulVec, dotProduct] using
      (e.sum_comp fun v ↦ G.policyMatrix π i.1 v * val v).symm
  rw [hsum, Fintype.sum_sum_type]
  simp [Matrix.mulVec, dotProduct, e, MDP.sinkPartitionEquiv, hzero]

private lemma policyMatrix_reindex_sink (G : MDP VA VR) {s : VA} (hs : G.IsSink s) (π : Policy G) :
    (G.policyMatrix π).reindex (MDP.sinkPartitionEquiv VA VR s).symm
        (MDP.sinkPartitionEquiv VA VR s).symm =
      Matrix.fromBlocks (G.transientMatrix π s) (G.sinkColMatrix π s) 0 1 := by
  have habs := G.isAbsorbingState_policyMatrix_sink hs π
  have hst := G.isStochasticMatrix_policyMatrix π
  ext x y
  rcases x with ⟨i, hi⟩ | ⟨⟩ <;> rcases y with ⟨j, hj⟩ | ⟨⟩
  · simp [Matrix.reindex_apply, MDP.sinkPartitionEquiv]
  · simp [Matrix.reindex_apply, MDP.sinkPartitionEquiv]
  · simp [Matrix.reindex_apply, MDP.sinkPartitionEquiv, habs.apply_eq_zero_of_ne hst hj]
  · have h1 : G.policyMatrix π (Sum.inl s) (Sum.inl s) = 1 := habs
    simp [Matrix.reindex_apply, MDP.sinkPartitionEquiv, h1]

private lemma reindex_pow_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (e : m ≃ n) (k : ℕ) :
    (A.reindex e e) ^ k = (A ^ k).reindex e e := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [Matrix.reindex_apply, hij]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun l ↦ (A ^ k) (e.symm i) l * A l (e.symm j)

/-- Entrywise identification of powers of `G.transientMatrix π s` with powers of
`G.policyMatrix π` on non-sink states. -/
theorem MDP.transientMatrix_pow_apply (G : MDP VA VR) {s : VA} (hs : G.IsSink s) (π : Policy G)
    (t : ℕ) (i j : {u : VA ⊕ VR // u ≠ Sum.inl s}) :
    ((G.transientMatrix π s) ^ t) i j = ((G.policyMatrix π) ^ t) i.1 j.1 := by
  let e := MDP.sinkPartitionEquiv VA VR s
  have h1 := congrArg (fun M ↦ (M ^ t) (Sum.inl i) (Sum.inl j))
    (policyMatrix_reindex_sink G hs π)
  rw [reindex_pow_eq, Matrix.fromBlocks_pow] at h1
  simpa [Matrix.reindex_apply, e, MDP.sinkPartitionEquiv] using h1.symm

/-- For a weak unichain policy `π` with sink `s`, `(G.transientMatrix π s, G.sinkColMatrix π s)`
forms a canonical `Matrix.IsAbsorbingBlock`. -/
theorem MDP.IsWeakUnichain.isAbsorbingBlock {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) {s : VA} (hs : G.IsSink s) :
    Matrix.IsAbsorbingBlock (G.transientMatrix π s) (G.sinkColMatrix π s) := by
  obtain ⟨s', hs', hreach⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  have hss : s' = s := hs'.eq hs
  subst hss
  let e := MDP.sinkPartitionEquiv VA VR s'
  have hst := G.isStochasticMatrix_policyMatrix π
  have hfb_stoch : IsStochasticMatrix
      (Matrix.fromBlocks (G.transientMatrix π s') (G.sinkColMatrix π s')
        (0 : Matrix Unit _ ℝ) (1 : Matrix Unit Unit ℝ)) := by
    rw [← policyMatrix_reindex_sink G hs' π]
    refine ⟨fun x y ↦ hst.nonneg _ _, fun x ↦ ?_⟩
    change ∑ y, G.policyMatrix π (e x) (e y) = 1
    exact (e.sum_comp fun v ↦ G.policyMatrix π (e x) v).trans (hst.row_sum (e x))
  refine (Matrix.isAbsorbingBlock_iff _ _).mpr ⟨hfb_stoch, fun i ↦ ?_⟩
  obtain ⟨t, ht⟩ := hreach i.1
  refine ⟨t, ?_⟩
  have hpow_stoch := Matrix.isStochasticMatrix_pow hst t
  have hsum_all : ∑ v : VA ⊕ VR, ((G.policyMatrix π) ^ t) i.1 v = 1 := hpow_stoch.row_sum i.1
  have hsum_split :
      (∑ j : {u : VA ⊕ VR // u ≠ Sum.inl s'}, ((G.transientMatrix π s') ^ t) i j) +
        ((G.policyMatrix π) ^ t) i.1 (Sum.inl s') = 1 := by
    calc (∑ j : {u : VA ⊕ VR // u ≠ Sum.inl s'}, ((G.transientMatrix π s') ^ t) i j) +
          ((G.policyMatrix π) ^ t) i.1 (Sum.inl s')
        = (∑ j : {u : VA ⊕ VR // u ≠ Sum.inl s'}, ((G.policyMatrix π) ^ t) i.1 j.1) +
          ∑ _ : Unit, ((G.policyMatrix π) ^ t) i.1 (Sum.inl s') := by
          simp_rw [G.transientMatrix_pow_apply hs' π t]
          simp
      _ = ∑ x : {u : VA ⊕ VR // u ≠ Sum.inl s'} ⊕ Unit, ((G.policyMatrix π) ^ t) i.1 (e x) := by
          rw [Fintype.sum_sum_type]
          simp [e]
      _ = ∑ v : VA ⊕ VR, ((G.policyMatrix π) ^ t) i.1 v := e.sum_comp _
      _ = 1 := hsum_all
  linarith

end WeakUnichain

end Papers.arxiv_2309_14034
