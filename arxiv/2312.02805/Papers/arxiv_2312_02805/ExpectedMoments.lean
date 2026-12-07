module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2312_02805.MomentSequences
public import Papers.arxiv_2312_02805.WalkCombinatorics

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Expected Spectral Moments (Section 3.1 Lemma 1.1 and Corollary 1.5)

Finite-`N` expected spectral moment approximation (`Section 3.1 Lemma 1.1`), general sparse scaling
limit, Corollary 1.5, and `O(N⁻¹)` rate counterexample under general
`N ε_N → λ` (`arXiv:2312.02805v1`), proved under standard Lean axioms.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`), Section 3.1 (Lemma 1.1, Corollary 1.5):
* `expected_moment_sparseScaledAdj_sub_isBigO` (Lemma 1.1 under exact `ε_N = λ / N`).
* `tendsto_expected_moment_sparseScaledAdj_sub_zero` (general `IsSparseScaling` asymptotic).
* `tendsto_expected_odd_moment_sparseScaledAdj` (Corollary 1.5).
* `expected_moment_sparse_rate_counterexample` (sharpness of `ε_N = λ / N` for `O(N⁻¹)` rate).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_02805

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology
/-! ### 4. Section 3.1 Lemma 1.1, Corollary 1.5, and sparse rate counterexample -/

private lemma sum_tupleFiber_integral_walkProd_gammaPi {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} (hk : 1 ≤ k) {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ}
    {ε_N : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} (hf : IsIERKernel f)
    (hε0 : 0 ≤ ε_N) (hw : ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsSymmetricBernoulliMatrix P M (fun i j ↦ ierEdgeProb ε_N f (w N) i.val j.val))
    (hsmall : ∀ i j : Fin N, ε_N * f (w N i.val) (w N j.val) ≤ 1)
    {π : Finpartition (univ : Finset (Fin k))} (hπ : π ∈ specialSymmetricFinset k) :
    ∑ idx ∈ tupleFiber N (gammaPi π), ∫ ω, walkProd M idx ω ∂P =
      ε_N ^ ((gammaPi π).parts.card - 1) * (N : ℝ) ^ (gammaPi π).parts.card *
        empiricalPartitionSum f w N π := by
  rw [empiricalPartitionSum_eq_of_isIERKernel hf hw]
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hpos : 0 < (gammaPi π).parts.card := by
      rw [card_gammaPi_parts hk hπ]; exact Nat.succ_pos _
    have hemp : tupleFiber 0 (gammaPi π) = ∅ := by
      rw [← card_eq_zero, card_tupleFiber]; exact Nat.descFactorial_eq_zero_iff_lt.mpr hpos
    simp [hemp, zero_pow hpos.ne']
  · rw [mul_assoc, mul_inv_cancel_left₀ (by positivity : (N : ℝ) ^ (gammaPi π).parts.card ≠ 0),
      Finset.mul_sum]
    refine sum_congr rfl fun idx hidx ↦ ?_
    have hedges : walkSym2Finset (gammaPi π) = (partitionGraph π).edgeFinset := by
      rw [walkSym2Finset_eq_edgeFinset_of_isLooplessWalk (isLooplessWalk_gammaPi hπ)]
      ext e; simp [SimpleGraph.mem_edgeFinset, partitionGraph_def]
    have hcard_e : #(partitionGraph π).edgeFinset = (gammaPi π).parts.card - 1 := by
      rw [card_edgeFinset_partitionGraph hπ, card_gammaPi_parts hk hπ]; omega
    rw [integral_walkProd hM, walkUpperEdges_eq_image_liftUpperOfEmb hidx, hedges,
      prod_image fun a _ b _ h ↦ liftUpperOfEmb_injective _ h, ← hcard_e, ← prod_const ε_N,
      ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ U W =>
      rw [liftUpperOfEmb_def]; dsimp only [Sym2.lift_mk]
      have hp_symm : ierEdgeProb ε_N f (w N)
            (upperTriOfPair (embOfTupleFiber idx hidx U) (embOfTupleFiber idx hidx W)).1.1.val
            (upperTriOfPair (embOfTupleFiber idx hidx U) (embOfTupleFiber idx hidx W)).1.2.val =
          ierEdgeProb ε_N f (w N) (embOfTupleFiber idx hidx U).val
            (embOfTupleFiber idx hidx W).val := by
        rw [upperTriOfPair_def]; split_ifs
        · rfl
        · exact ((isSymmetricBernoulliMatrix_def P M _).mp hM).2.1 _ _ |>.1
      rw [hp_symm, ierEdgeProb_eq_mul_of_le_one
        (mul_nonneg hε0 (hf.nonneg (hw _) (hw _))) (hsmall _ _),
        embOfTupleFiber_apply, embOfTupleFiber_apply]

private lemma abs_expected_moment_zeroDiag_sparseScaledAdj_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ}
    {lam ε_N C_f : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    (hC_pos : 0 < C_f) (hC : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    (hε0 : 0 ≤ ε_N) (hεC : C_f * ε_N ≤ 1)
    {w : ℕ → ℕ → ℝ} (hw : ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsSymmetricBernoulliMatrix P M (fun i j ↦ ierEdgeProb ε_N f (w N) i.val j.val))
    (k : ℕ) (hk : 1 ≤ k) :
    |(∫ ω, ∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M ω))).spectralMeasure
        (isHermitian_zeroDiag (isHermitian_sparseScaledAdj lam (hM.isSymm ω))) : Measure ℝ) ∂P) -
      (if Odd k then 0
       else ∑ π ∈ specialSymmetricFinset k,
         lam ^ (((gammaPi π).parts.card : ℤ) - 1 - ((k / 2 : ℕ) : ℤ)) *
           empiricalPartitionSum f w N π)| ≤
      (∑ π ∈ specialSymmetricFinset k,
        |(N : ℝ) ^ ((gammaPi π).parts.card - 1) * ε_N ^ ((gammaPi π).parts.card - 1) -
          lam ^ ((gammaPi π).parts.card - 1)| *
          ((Real.sqrt lam)⁻¹ ^ k * C_f ^ (partitionGraph π).edgeFinset.card)) +
      ((Fintype.card (Finpartition (univ : Finset (Fin k))) : ℝ) *
        (Real.sqrt lam)⁻¹ ^ k * (max 1 (C_f * ((N : ℝ) * ε_N))) ^ k) * ((N : ℝ))⁻¹ := by
  classical
  have hprob : IsProbabilityMeasure P := (isSymmetricBernoulliMatrix_def P M _ ▸ hM).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hexp_eq : (∫ ω, ∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M ω))).spectralMeasure
        (isHermitian_zeroDiag (isHermitian_sparseScaledAdj lam (hM.isSymm ω))) : Measure ℝ) ∂P) =
      ((N : ℝ))⁻¹ * (Real.sqrt lam)⁻¹ ^ k *
        ∑ σ : Finpartition (univ : Finset (Fin k)),
          if IsLooplessWalk σ then ∑ idx ∈ tupleFiber N σ, ∫ ω, walkProd M idx ω ∂P else 0 := by
    have hpt (ω : Ω) : ∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M ω))).spectralMeasure
          (isHermitian_zeroDiag (isHermitian_sparseScaledAdj lam (hM.isSymm ω))) : Measure ℝ) =
        (((N : ℝ))⁻¹ * (Real.sqrt lam)⁻¹ ^ k) *
          ∑ σ : Finpartition (univ : Finset (Fin k)),
            if IsLooplessWalk σ then ∑ idx ∈ tupleFiber N σ, walkProd M idx ω else 0 := by
      rw [integral_pow_spectralMeasure_eq_normalized_trace,
        trace_pow_eq_sum_closedWalk hk (zeroDiag (sparseScaledAdj lam (M ω))), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      have hzero : ∀ idx : Fin k → Fin N,
          ∏ j : Fin k, zeroDiag (sparseScaledAdj lam (M ω)) (idx j) (idx (cyclicShiftPerm k j)) =
          (Real.sqrt lam)⁻¹ ^ k * walkProd (fun ω' ↦ zeroDiag (M ω')) idx ω := fun idx ↦ by
        rw [walkProd_def, show (Real.sqrt lam)⁻¹ ^ k = ∏ _j : Fin k, (Real.sqrt lam)⁻¹ from
            by rw [prod_const, card_univ, Fintype.card_fin], ← prod_mul_distrib]
        refine prod_congr rfl fun j _ ↦ ?_
        by_cases hij : idx j = idx (cyclicShiftPerm k j)
        · simp [hij]
        · simp [hij, sparseScaledAdj_apply]
      simp_rw [hzero, ← Finset.mul_sum, ← biUnion_tupleFiber_eq_univ N,
        sum_biUnion fun σ _ τ _ hne ↦ disjoint_tupleFiber N hne]
      congr 1; refine sum_congr rfl fun σ _ ↦ ?_
      split_ifs with hloop
      · exact sum_congr rfl fun idx hidx ↦ walkProd_zeroDiag_eq_of_isLooplessWalk M hloop hidx ω
      · exact sum_eq_zero fun idx hidx ↦
          walkProd_zeroDiag_eq_zero_of_not_isLooplessWalk M hloop hidx ω
    simp_rw [hpt, integral_const_mul]; congr 1
    have hint_σ (σ : Finpartition (univ : Finset (Fin k))) :
        Integrable (fun ω ↦ if IsLooplessWalk σ then ∑ idx ∈ tupleFiber N σ, walkProd M idx ω
          else 0) P := by
      split_ifs
      · exact integrable_finsetSum _ fun idx _ ↦ (memLp_walkProd hM idx 1).integrable le_rfl
      · exact integrable_zero _ _ _
    rw [integral_finsetSum univ fun σ _ ↦ hint_σ σ]
    refine sum_congr rfl fun σ _ ↦ ?_
    split_ifs
    · exact integral_finsetSum _ fun idx _ ↦ (memLp_walkProd hM idx 1).integrable le_rfl
    · simp
  have hmain_eq : (if Odd k then (0 : ℝ)
      else ∑ π ∈ specialSymmetricFinset k,
        lam ^ (((gammaPi π).parts.card : ℤ) - 1 - ((k / 2 : ℕ) : ℤ)) *
          empiricalPartitionSum f w N π) =
      ∑ π ∈ specialSymmetricFinset k,
        (Real.sqrt lam)⁻¹ ^ k * lam ^ ((gammaPi π).parts.card - 1) *
          empiricalPartitionSum f w N π := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ⟨m, hm⟩)]
      have hk2m : k = 2 * m := by omega
      subst hk2m; rw [Nat.mul_div_right m two_pos]
      refine sum_congr rfl fun π hπ ↦ congrArg (· * empiricalPartitionSum f w N π) ?_
      have hsq : ((Real.sqrt lam)⁻¹) ^ (2 * m) = lam ^ (-(m : ℤ)) := by
        rw [pow_mul, inv_pow, Real.sq_sqrt hlam.le, _root_.zpow_neg, zpow_natCast, inv_pow]
      have hpos : 1 ≤ (gammaPi π).parts.card := by
        rw [card_gammaPi_parts hk hπ]; exact Nat.succ_pos _
      rw [hsq, ← zpow_natCast lam ((gammaPi π).parts.card - 1), ← zpow_add₀ hlam.ne']
      congr 1; omega
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
        specialSymmetricFinset_eq_empty_of_odd hodd, sum_empty]
  rw [hexp_eq, hmain_eq]
  set treeSet := (univ : Finset (Finpartition (univ : Finset (Fin k)))).filter
    fun σ ↦ IsLooplessWalk σ ∧ (walkGraph σ).IsTree
  set remSet := (univ : Finset (Finpartition (univ : Finset (Fin k)))).filter
    fun σ ↦ ¬ (IsLooplessWalk σ ∧ (walkGraph σ).IsTree)
  have htree_eq : ((N : ℝ))⁻¹ * (Real.sqrt lam)⁻¹ ^ k *
        ∑ σ ∈ treeSet, (if IsLooplessWalk σ then
            ∑ idx ∈ tupleFiber N σ, ∫ ω, walkProd M idx ω ∂P else 0) =
      ∑ π ∈ specialSymmetricFinset k,
        (Real.sqrt lam)⁻¹ ^ k * ((N : ℝ) ^ ((gammaPi π).parts.card - 1) *
          ε_N ^ ((gammaPi π).parts.card - 1)) * empiricalPartitionSum f w N π := by
    have hbij : ∑ σ ∈ treeSet, (if IsLooplessWalk σ then
            ∑ idx ∈ tupleFiber N σ, ∫ ω, walkProd M idx ω ∂P else 0) =
        ∑ π ∈ specialSymmetricFinset k,
          ∑ idx ∈ tupleFiber N (gammaPi π), ∫ ω, walkProd M idx ω ∂P :=
      (Finset.sum_bij (fun π _ ↦ gammaPi π)
        (fun π hπ ↦ mem_filter.mpr ⟨mem_univ _, isLooplessWalk_gammaPi hπ,
          partitionGraph_def π ▸ isTree_partitionGraph hk hπ⟩)
        (fun _ h₁ _ h₂ h ↦ by rw [← edgePartition_gammaPi_eq h₁, ← edgePartition_gammaPi_eq h₂, h])
        (fun σ hσ ↦ let h := (mem_filter.mp hσ).2; ⟨edgePartition σ,
          edgePartition_mem_specialSymmetricFinset h.1 h.2, gammaPi_edgePartition_eq h.1 h.2⟩)
        fun π hπ ↦ (ite_eq_left_iff.mpr fun hn ↦ absurd (isLooplessWalk_gammaPi hπ) hn).symm).symm
    rw [hbij, Finset.mul_sum]; refine sum_congr rfl fun π hπ ↦ ?_
    rw [sum_tupleFiber_integral_walkProd_gammaPi hk hf hε0 hw hM
      (fun i j ↦ (mul_le_mul_of_nonneg_left (hC (hw i) (hw j)) hε0).trans (by linarith)) hπ]
    have hpos : 1 ≤ (gammaPi π).parts.card := by
      rw [card_gammaPi_parts hk hπ]; exact Nat.succ_pos _
    have hNpow : (N : ℝ) ^ (gammaPi π).parts.card =
        (N : ℝ) * (N : ℝ) ^ ((gammaPi π).parts.card - 1) := by
      conv_lhs => rw [show (gammaPi π).parts.card = 1 + ((gammaPi π).parts.card - 1) by omega,
        pow_add, pow_one]
    rw [hNpow]; field_simp [hN_pos.ne']
  rw [show ((N : ℝ))⁻¹ * (Real.sqrt lam)⁻¹ ^ k *
        (∑ σ : Finpartition (univ : Finset (Fin k)),
          if IsLooplessWalk σ then ∑ idx ∈ tupleFiber N σ, ∫ ω, walkProd M idx ω ∂P else 0) -
      (∑ π ∈ specialSymmetricFinset k,
        (Real.sqrt lam)⁻¹ ^ k * lam ^ ((gammaPi π).parts.card - 1) *
          empiricalPartitionSum f w N π) =
      ((∑ π ∈ specialSymmetricFinset k,
        (Real.sqrt lam)⁻¹ ^ k * ((N : ℝ) ^ ((gammaPi π).parts.card - 1) *
          ε_N ^ ((gammaPi π).parts.card - 1)) * empiricalPartitionSum f w N π) -
       (∑ π ∈ specialSymmetricFinset k,
        (Real.sqrt lam)⁻¹ ^ k * lam ^ ((gammaPi π).parts.card - 1) *
          empiricalPartitionSum f w N π)) +
      (((N : ℝ))⁻¹ * (Real.sqrt lam)⁻¹ ^ k *
        ∑ σ ∈ remSet, if IsLooplessWalk σ then
          ∑ idx ∈ tupleFiber N σ, ∫ ω, walkProd M idx ω ∂P else 0) by
    rw [← Finset.sum_filter_add_sum_filter_not univ
      (fun σ : Finpartition (univ : Finset (Fin k)) ↦ IsLooplessWalk σ ∧ (walkGraph σ).IsTree),
      mul_add, htree_eq]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ ↦ ?_)
    rw [show (Real.sqrt lam)⁻¹ ^ k *
          ((N : ℝ) ^ ((gammaPi π).parts.card - 1) * ε_N ^ ((gammaPi π).parts.card - 1)) *
          empiricalPartitionSum f w N π -
        (Real.sqrt lam)⁻¹ ^ k * lam ^ ((gammaPi π).parts.card - 1) *
          empiricalPartitionSum f w N π =
        ((N : ℝ) ^ ((gammaPi π).parts.card - 1) * ε_N ^ ((gammaPi π).parts.card - 1) -
          lam ^ ((gammaPi π).parts.card - 1)) *
          ((Real.sqrt lam)⁻¹ ^ k * empiricalPartitionSum f w N π) by ring,
      abs_mul, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hlam)) k)]
    gcongr; exact abs_empiricalPartitionSum_le hf hw hC_pos.le hC π
  · have hterm_nn : ∀ σ ∈ remSet, 0 ≤ if IsLooplessWalk σ then
        ∑ idx ∈ tupleFiber N σ, ∫ ω, walkProd M idx ω ∂P else 0 := fun σ _ ↦ by
      split_ifs
      · exact sum_nonneg fun _ _ ↦ by
          rw [integral_walkProd hM]; exact prod_nonneg fun _ _ ↦ (ierEdgeProb_mem_Icc _ _ _ _ _).1
      · exact le_rfl
    rw [abs_of_nonneg (mul_nonneg (by positivity) (sum_nonneg hterm_nn))]
    set B : ℝ := max 1 (C_f * ((N : ℝ) * ε_N))
    have hσ_le : ∀ σ ∈ remSet, (if IsLooplessWalk σ then
        ∑ idx ∈ tupleFiber N σ, ∫ ω, walkProd M idx ω ∂P else 0) ≤ B ^ k :=
      fun σ hσ ↦ by
        split_ifs with hloop
        · obtain ⟨hve, hek⟩ := card_parts_le_card_walkSym2Finset_of_not_loopless_or_not_tree hk
            (not_and_or.mp (mem_filter.mp hσ).2)
          have hidx_le : ∀ idx ∈ tupleFiber N σ,
              ∫ ω, walkProd M idx ω ∂P ≤ (C_f * ε_N) ^ (walkSym2Finset σ).card := fun idx hidx ↦ by
            rw [integral_walkProd hM, ← card_walkUpperEdges_eq_card_walkSym2Finset hidx,
              ← prod_const (C_f * ε_N)]
            gcongr with e _
            · intro e₀ _; exact (ierEdgeProb_mem_Icc _ _ _ _ _).1
            · exact (ierEdgeProb_le_mul hε0 hf (hw e.1.1) (hw e.1.2)).trans
                (by linarith [mul_le_mul_of_nonneg_left (hC (hw e.1.1) (hw e.1.2)) hε0])
          have hcard_fib : ((tupleFiber N σ).card : ℝ) ≤ (N : ℝ) ^ σ.parts.card := by
            rw [card_tupleFiber]; exact_mod_cast Nat.descFactorial_le_pow N σ.parts.card
          calc ∑ idx ∈ tupleFiber N σ, ∫ ω, walkProd M idx ω ∂P
              ≤ ((tupleFiber N σ).card : ℝ) * (C_f * ε_N) ^ (walkSym2Finset σ).card :=
                (sum_le_sum hidx_le).trans_eq (by rw [sum_const, nsmul_eq_mul])
            _ ≤ (N : ℝ) ^ σ.parts.card * (C_f * ε_N) ^ (walkSym2Finset σ).card := by gcongr
            _ = (C_f * ((N : ℝ) * ε_N)) ^ σ.parts.card *
                  (C_f * ε_N) ^ ((walkSym2Finset σ).card - σ.parts.card) := by
                conv_lhs => rw [show (walkSym2Finset σ).card =
                  σ.parts.card + ((walkSym2Finset σ).card - σ.parts.card) by omega, pow_add]
                rw [← mul_assoc, ← mul_pow]; congr 2; ring
            _ ≤ (C_f * ((N : ℝ) * ε_N)) ^ σ.parts.card * 1 := by
                gcongr; exact pow_le_one₀ (by positivity) hεC
            _ ≤ B ^ σ.parts.card := by
                rw [mul_one]; exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
            _ ≤ B ^ k := pow_le_pow_right₀ (le_max_left _ _) (hve.trans hek)
        · exact pow_nonneg (by positivity) k
    have hsum_rem : ∑ σ ∈ remSet, (if IsLooplessWalk σ then
          ∑ idx ∈ tupleFiber N σ, ∫ ω, walkProd M idx ω ∂P else 0) ≤
        (Fintype.card (Finpartition (univ : Finset (Fin k))) : ℝ) * B ^ k :=
      (sum_le_sum hσ_le).trans <| by
        rw [sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast Finset.card_le_univ remSet
    exact (mul_le_mul_of_nonneg_left hsum_rem (by positivity)).trans_eq (by ring)

/-- Section 3.1 Lemma 1.1 (`main.tex:1052`, exact `ε_N = lam / N` scaling): the
expected `k`-th spectral moment of `zeroDiag (sparseScaledAdj lam (M (N + 1) ω))` matches the
`specialSymmetricFinset k` finite-`N` sum up to `O(lam ^ (k / 2) * N⁻¹)`. -/
theorem expected_moment_sparseScaledAdj_sub_isBigO
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M (fun N : ℕ ↦ lam / (N : ℝ)) f w) (k : ℕ) :
    IsBigO atTop
      (fun N : ℕ ↦
        (∫ ω, ∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
            (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ)
          ∂(P (N + 1))) -
          (if k = 0 then 1
           else if Odd k then 0
           else ∑ π ∈ specialSymmetricFinset k,
             lam ^ (((gammaPi π).parts.card : ℤ) - 1 - ((k / 2 : ℕ) : ℤ)) *
               empiricalPartitionSum f w (N + 1) π))
      (fun N : ℕ ↦ lam ^ ((k : ℝ) / 2) * (((N + 1 : ℕ) : ℝ))⁻¹) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine IsBigO.of_bound 0 (Eventually.of_forall fun N ↦ ?_)
    have hprob : IsProbabilityMeasure (P (N + 1)) :=
      ((isSymmetricBernoulliMatrix_def (P (N + 1)) _ _).mp (hM.symmBernoulli (N + 1))).1
    simp_rw [show ∀ ω, ∫ x, x ^ 0 ∂((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
        (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ) = 1
      from fun _ ↦ by simp]
    simp
  · obtain ⟨C_f, hC_pos, hC⟩ := hf.exists_pos_bound
    set C₀ : ℝ := ((Fintype.card (Finpartition (univ : Finset (Fin k))) : ℝ) *
      (Real.sqrt lam)⁻¹ ^ k * (max 1 (C_f * lam)) ^ k) / lam ^ ((k : ℝ) / 2)
    refine IsBigO.of_bound C₀ ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (C_f * lam))] with N hN
    have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hεC : C_f * (lam / ((N + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hn_pos]
      exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr hN).trans (by push_cast; linarith))
    have hmul : ((N + 1 : ℕ) : ℝ) * (lam / ((N + 1 : ℕ) : ℝ)) = lam :=
      mul_div_cancel₀ lam hn_pos.ne'
    have hbd := abs_expected_moment_zeroDiag_sparseScaledAdj_sub_le (N := N + 1) hlam hf hC_pos hC
      (by positivity) hεC (hw (N + 1)) (hM.symmBernoulli (N + 1)) k hk_pos
    have hsum_zero : (∑ π ∈ specialSymmetricFinset k,
        |((N + 1 : ℕ) : ℝ) ^ ((gammaPi π).parts.card - 1) *
            (lam / ((N + 1 : ℕ) : ℝ)) ^ ((gammaPi π).parts.card - 1) -
          lam ^ ((gammaPi π).parts.card - 1)| *
          ((Real.sqrt lam)⁻¹ ^ k * C_f ^ (partitionGraph π).edgeFinset.card)) = 0 :=
      Finset.sum_eq_zero fun π _ ↦ by rw [← mul_pow, hmul, sub_self, abs_zero, zero_mul]
    rw [hsum_zero, zero_add, hmul] at hbd
    have hlr : 0 < lam ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_pos.ne', Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos hlr (inv_pos.mpr hn_pos))]
    exact hbd.trans_eq (by dsimp [C₀]; field_simp [hlr.ne'])

/-- Under general `IsSparseScaling ε lam`, the difference between the expected `k`-th spectral
moment of `zeroDiag (sparseScaledAdj lam (M (N + 1) ω))` and the `specialSymmetricFinset k`
finite-`N` sum tends to `0`. -/
theorem tendsto_expected_moment_sparseScaledAdj_sub_zero
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦
        (∫ ω, ∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
            (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ)
          ∂(P (N + 1))) -
          (if k = 0 then 1
           else if Odd k then 0
           else ∑ π ∈ specialSymmetricFinset k,
             lam ^ (((gammaPi π).parts.card : ℤ) - 1 - ((k / 2 : ℕ) : ℤ)) *
               empiricalPartitionSum f w (N + 1) π))
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine tendsto_const_nhds.congr fun N ↦ ?_
    have hprob : IsProbabilityMeasure (P (N + 1)) :=
      ((isSymmetricBernoulliMatrix_def (P (N + 1)) _ _).mp (hM.symmBernoulli (N + 1))).1
    simp_rw [show ∀ ω, ∫ x, x ^ 0 ∂((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
        (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ) = 1
      from fun _ ↦ by simp]
    simp
  · obtain ⟨C_f, hC_pos, hC⟩ := hf.exists_pos_bound
    have hε_def := isSparseScaling_def ε lam ▸ hε
    have hε_lim : Tendsto (fun N : ℕ ↦ ε (N + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hε.tendsto_zero
    have hmul_lim : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ε (N + 1)) atTop (𝓝 lam) :=
      (tendsto_add_atTop_iff_nat 1).mpr hε_def.2.2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set K_rem : ℝ := (Fintype.card (Finpartition (univ : Finset (Fin k))) : ℝ) *
      (Real.sqrt lam)⁻¹ ^ k * (max 1 (C_f * (lam + 1))) ^ k
    have hupper0 : Tendsto (fun N : ℕ ↦
        (∑ π ∈ specialSymmetricFinset k,
          |(((N + 1 : ℕ) : ℝ) * ε (N + 1)) ^ ((gammaPi π).parts.card - 1) -
            lam ^ ((gammaPi π).parts.card - 1)| *
            ((Real.sqrt lam)⁻¹ ^ k * C_f ^ (partitionGraph π).edgeFinset.card)) +
        K_rem * (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ∑ π ∈ specialSymmetricFinset k,
          |(((N + 1 : ℕ) : ℝ) * ε (N + 1)) ^ ((gammaPi π).parts.card - 1) -
            lam ^ ((gammaPi π).parts.card - 1)| *
            ((Real.sqrt lam)⁻¹ ^ k * C_f ^ (partitionGraph π).edgeFinset.card)) atTop (𝓝 0) := by
        rw [← Finset.sum_const_zero (s := specialSymmetricFinset k)]
        refine tendsto_finsetSum _ fun π _ ↦ ?_
        have hp := ((hmul_lim.pow ((gammaPi π).parts.card - 1)).sub
          (tendsto_const_nhds (x := lam ^ ((gammaPi π).parts.card - 1)))).abs
        rw [sub_self, abs_zero] at hp; simpa using hp.mul_const _
      have hinv := (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa using h1.add (hinv.const_mul K_rem)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper0
    filter_upwards [(hε_lim.const_mul C_f).eventually (gt_mem_nhds (by simpa using zero_lt_one)),
      hmul_lim.eventually (gt_mem_nhds (lt_add_one lam))] with N hεC hmul_lt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_pos.ne', Real.norm_eq_abs]
    refine (abs_expected_moment_zeroDiag_sparseScaledAdj_sub_le (N := N + 1) hε_def.1 hf hC_pos hC
      (hε_def.2.1 (N + 1)) hεC.le (hw (N + 1)) (hM.symmBernoulli (N + 1)) k hk_pos).trans
      (add_le_add (sum_le_sum fun _ _ ↦ by rw [← mul_pow]) ?_)
    dsimp [K_rem]; gcongr

/-- Section 3.1 Corollary 1.5 (`main.tex:1177`): expected odd spectral moments of zero-diagonal
sparse scaled adjacency matrices vanish as `N → ∞`. -/
theorem tendsto_expected_odd_moment_sparseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {k : ℕ} (hk : Odd k) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, ∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ)
        ∂(P (N + 1)))
      atTop (𝓝 0) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
  simpa [hk0, hk] using tendsto_expected_moment_sparseScaledAdj_sub_zero hε hf hw hM k

/-- Counterexample showing that under general `IsSparseScaling ε 1` (`N * ε N → 1`), the
Section 3.1 Lemma 1.1 remainder at `k = 2` need not satisfy `O(N⁻¹)` when `N * ε N - 1 = N⁻¹/²`.
-/
theorem expected_moment_sparse_rate_counterexample :
    let ε : ℕ → ℝ := fun N ↦
      if N = 0 then 0 else min 1 ((1 + Real.sqrt ((N : ℝ))⁻¹) / (N : ℝ))
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let w : ℕ → ℕ → ℝ := constWeightArray (fun _ ↦ 0)
    let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩
    let P : ∀ N, Measure (canonicalBernoulliSpace N) := fun N ↦
      canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε N) f (w N) i.val j.val
    let hM : IsIERAdjacencyEnsemble P canonicalBernoulliMatrix ε f w :=
      isIERAdjacencyEnsemble_canonical
        (by rw [isIERKernel_def]; exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ zero_le_one,
          continuousOn_const, 1, zero_lt_one, fun _ _ _ _ ↦ le_rfl⟩)
        (fun N i ↦ by dsimp [w]; rw [constWeightArray_apply])
    IsSparseScaling ε 1 ∧ IsIERKernel f ∧ HasLimitingWeightLaw w μ₀ ∧
      ¬ IsBigO atTop
        (fun N : ℕ ↦
          (∫ ω, ∫ x, x ^ 2 ∂(Matrix.spectralMeasure
              (zeroDiag (sparseScaledAdj 1 (canonicalBernoulliMatrix (N + 1) ω)))
              (isHermitian_zeroDiag
                (hM.isHermitian_sparseScaledAdj 1 (N + 1) ω)) : Measure ℝ) ∂(P (N + 1))) -
            ∑ π ∈ specialSymmetricFinset 2,
              (1 : ℝ) ^ (((gammaPi π).parts.card : ℤ) - 1 - ((2 / 2 : ℕ) : ℤ)) *
                empiricalPartitionSum f w (N + 1) π)
        (fun N : ℕ ↦ (1 : ℝ) ^ ((2 : ℝ) / 2) * (((N + 1 : ℕ) : ℝ))⁻¹) := by
  intro ε f w μ₀ P hM
  have hf : IsIERKernel f := by
    rw [isIERKernel_def]; exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ zero_le_one,
      continuousOn_const, 1, zero_lt_one, fun _ _ _ _ ↦ le_rfl⟩
  have hε_eq {n : ℕ} (hn : 2 ≤ n) : ε n = (1 + Real.sqrt ((n : ℝ))⁻¹) / (n : ℝ) := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.sqrt ((n : ℝ))⁻¹ ≤ 1 :=
      Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (by linarith))
    dsimp [ε]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega),
      min_eq_right ((div_le_one (by positivity)).mpr (by linarith))]
  have hε_sparse : IsSparseScaling ε 1 := by
    rw [isSparseScaling_def]
    refine ⟨zero_lt_one, fun N ↦ by
      dsimp [ε]; split_ifs; exacts [le_rfl, le_min zero_le_one (by positivity)], ?_⟩
    have hlim : Tendsto (fun N : ℕ ↦ 1 + Real.sqrt ((N : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((Real.continuous_sqrt.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    refine hlim.congr' (by filter_upwards [eventually_ge_atTop 2] with N hN; rw [hε_eq hN,
      mul_div_cancel₀ _ (by positivity)])
  have hw_law : HasLimitingWeightLaw w μ₀ := by
    rw [hasLimitingWeightLaw_def]
    refine ⟨fun N i ↦ by dsimp [w]; rw [constWeightArray_apply], by simp [μ₀], fun g ↦ ?_⟩
    have hdir : ∫ x, g x ∂(μ₀ : Measure ℝ) = g 0 := by
      change ∫ x, g x ∂Measure.dirac 0 = g 0; rw [integral_dirac]
    rw [hdir]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp [w, constWeightArray_apply, sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity : (N : ℝ) ≠ 0)]
  refine ⟨hε_sparse, hf, hw_law, fun hbigO ↦ ?_⟩
  obtain ⟨C, hC_ev⟩ := hbigO.bound; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC_ev
  let N : ℕ := max N₀ (max 1 (Nat.ceil (max (2 * C) 0) ^ 2)); let n : ℕ := N + 1
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hSM := hM.symmBernoulli n
  have hexp : (∫ ω, ∫ x, x ^ 2 ∂(Matrix.spectralMeasure
        (zeroDiag (sparseScaledAdj 1 (canonicalBernoulliMatrix n ω)))
        (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj 1 n ω)) : Measure ℝ) ∂(P n)) =
      ((n : ℝ) - 1) * ε n := by
    have hpt (ω) : ∫ x, x ^ 2 ∂(Matrix.spectralMeasure
          (zeroDiag (sparseScaledAdj 1 (canonicalBernoulliMatrix n ω)))
          (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj 1 n ω)) : Measure ℝ) =
        ((n : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          if i = j then 0 else canonicalBernoulliMatrix n ω i j := by
      rw [integral_pow_spectralMeasure_eq_normalized_trace,
        trace_sq_eq_sum_sq_of_isHermitian (isHermitian_zeroDiag
          (hM.isHermitian_sparseScaledAdj 1 n ω))]
      refine congrArg _ (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
      by_cases hij : i = j <;> simp [hij, sparseScaledAdj_apply, hSM.entry_sq ω i j]
    have hint_ij (i j : Fin n) : Integrable (fun ω ↦
        if i = j then (0 : ℝ) else canonicalBernoulliMatrix n ω i j) (P n) := by
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]; exact hSM.integrable_entry i j
    have hp (i j : Fin n) : ierEdgeProb (ε n) f (w n) i.val j.val = ε n := by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hsq : Real.sqrt ((n : ℝ))⁻¹ ≤ 1 :=
        Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (by linarith))
      rw [ierEdgeProb_eq_mul_of_le_one]
      · simp [f]
      · simp only [hε_eq hn2, Real.sqrt_inv, mul_one, f]; positivity
      · simp only [f, mul_one, hε_eq hn2, div_le_one hn_pos]; linarith
    have hsum_row (i : Fin n) : ∫ ω, ∑ j : Fin n,
          (if i = j then (0 : ℝ) else canonicalBernoulliMatrix n ω i j) ∂(P n) =
        ((n : ℝ) - 1) * ε n := by
      rw [integral_finsetSum univ fun j _ ↦ hint_ij i j]
      have hrow : ∑ j : Fin n, ∫ ω, (if i = j then (0 : ℝ) else canonicalBernoulliMatrix n ω i j)
            ∂(P n) = ∑ j ∈ univ.erase i, ε n := by
        rw [← Finset.add_sum_erase univ _ (mem_univ i)]
        simp only [↓reduceIte, integral_zero, zero_add]
        refine sum_congr rfl fun j hj ↦ ?_
        have hne : i ≠ j := (ne_of_mem_erase hj).symm
        simp only [hne, ↓reduceIte, hSM.integral_entry, hp]
      rw [hrow, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun j _ ↦
      hint_ij i j]
    simp_rw [hsum_row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hsum2 : ∑ π ∈ specialSymmetricFinset 2,
        (1 : ℝ) ^ (((gammaPi π).parts.card : ℤ) - 1 - ((2 / 2 : ℕ) : ℤ)) *
          empiricalPartitionSum f w n π = 1 - ((n : ℝ))⁻¹ := by
    rw [specialSymmetricFinset_two_eq_singleton, sum_singleton, _root_.one_zpow, one_mul,
      empiricalPartitionSum_eq_of_isIERKernel hf
        (fun i ↦ by dsimp [w]; rw [constWeightArray_apply])]
    have hcg : (gammaPi (⊤ : Finpartition (univ : Finset (Fin 2)))).parts.card = 2 := by
      rw [card_gammaPi_parts two_pos
          (specialSymmetricFinset_two_eq_singleton ▸ mem_singleton_self ⊤),
        Finpartition.parts_top (by decide : (univ : Finset (Fin 2)) ≠ ⊥), card_singleton]
    simp only [f]
    rw [sum_congr rfl (fun _ _ ↦ prod_eq_one fun e _ ↦ by
        induction e using Sym2.ind with | _ _ _ => rfl),
      sum_const, card_tupleFiber, hcg, nsmul_eq_mul, mul_one,
      show (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_one, mul_comm]]
    field_simp [hn_pos.ne']
  have hspec := hN₀ N (le_max_left _ _)
  change ‖(∫ ω, ∫ x, x ^ 2 ∂(Matrix.spectralMeasure
          (zeroDiag (sparseScaledAdj 1 (canonicalBernoulliMatrix n ω)))
          (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj 1 n ω)) : Measure ℝ) ∂(P n)) -
      ∑ π ∈ specialSymmetricFinset 2, _‖ ≤ C * ‖(1 : ℝ) ^ ((2 : ℝ) / 2) * ((n : ℝ))⁻¹‖ at hspec
  rw [hexp, hsum2, hε_eq hn2, Real.one_rpow, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    show ((n : ℝ) - 1) * ((1 + Real.sqrt ((n : ℝ))⁻¹) / (n : ℝ)) - (1 - ((n : ℝ))⁻¹) =
      (1 - ((n : ℝ))⁻¹) * Real.sqrt ((n : ℝ))⁻¹ by field_simp [hn_pos.ne']; ring,
    abs_of_nonneg (mul_nonneg (by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have : ((n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1; linarith) (Real.sqrt_nonneg _)),
    abs_of_pos (inv_pos.mpr hn_pos)] at hspec
  have hmul_n := mul_le_mul_of_nonneg_right hspec hn_pos.le
  have hhalf : (1 / 2 : ℝ) ≤ 1 - ((n : ℝ))⁻¹ := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have : ((n : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsqrt_inv : Real.sqrt ((n : ℝ))⁻¹ * (n : ℝ) = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_inv, inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne',
      Real.mul_self_sqrt hn_pos.le]
  have hbound : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ C := calc
    (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ (1 - ((n : ℝ))⁻¹) * Real.sqrt (n : ℝ) := by gcongr
    _ = (1 - ((n : ℝ))⁻¹) * Real.sqrt ((n : ℝ))⁻¹ * (n : ℝ) := by rw [mul_assoc, hsqrt_inv]
    _ ≤ C * ((n : ℝ))⁻¹ * (n : ℝ) := hmul_n
    _ = C := by field_simp [hn_pos.ne']
  have hsqrt_gt : max (2 * C) 0 < Real.sqrt (n : ℝ) := calc
    max (2 * C) 0 ≤ (Nat.ceil (max (2 * C) 0) : ℝ) := Nat.le_ceil _
    _ = Real.sqrt (((Nat.ceil (max (2 * C) 0) : ℝ)) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) (by
      dsimp [n]; exact_mod_cast Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _)))
  linarith [le_max_left (2 * C) 0]

end Papers.arxiv_2312_02805

end
