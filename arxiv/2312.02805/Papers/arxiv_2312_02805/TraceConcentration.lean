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

public import Papers.arxiv_2312_02805.WalkMomentBounds

/-!
# Sparse Expected Moments and Trace Variance Concentration

Sparse expected spectral moment limits (`tendsto_expected_moment_zeroDiag_sparseScaledAdj`,
`tendsto_expected_moment_sparseScaledAdj`), trace variance concentration (`Lemma 3.7`), and
in-probability convergence of normalized traces in the sparse regime (`arXiv:2312.02805v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».tendsto_expected_moment_zeroDiag_sparseScaledAdj`,
  `Papers.«arxiv-2312.02805».tendsto_expected_moment_sparseScaledAdj`: sparse expected moments.
* `Papers.«arxiv-2312.02805».variance_trace_zeroDiag_sparseScaledAdj_isBigO`,
  `Papers.«arxiv-2312.02805».variance_trace_sparseScaledAdj_isBigO`: Lemma 3.7
  (`\label{pap1-traceconcentrate}`).
* `Papers.«arxiv-2312.02805».tendstoInProb_normalizedTrace_zeroDiag_sparseScaledAdj`,
  `Papers.«arxiv-2312.02805».tendstoInProb_normalizedTrace_sparseScaledAdj`: convergence in
  probability of normalized traces.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 3.1 (`\label{pap1-integrability}`, Eq. `(\ref{eq:limitmoments})`): sparse expected
  moments.
* Section 3.2 (`Lemma \ref{pap1-traceconcentrate}`): trace variance concentration and convergence
  in probability.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_02805

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Sparse expected moments (with and without `zeroDiag`) -/

/-- Sparse-regime expected `k`-th spectral moment convergence for zero-diagonal scaled adjacency
matrices. -/
theorem tendsto_expected_moment_zeroDiag_sparseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, ∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ)
        ∂(P (N + 1)))
      atTop (𝓝 (sparseMomentSeq f μ_w lam k)) := by
  have hw_nn : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  have hsub := tendsto_expected_moment_sparseScaledAdj_sub_zero hε hf hw_nn hM k
  have hsum : Tendsto
      (fun N : ℕ ↦
        if k = 0 then (1 : ℝ)
        else if Odd k then 0
        else ∑ π ∈ specialSymmetricFinset k,
          lam ^ (((gammaPi π).parts.card : ℤ) - 1 - ((k / 2 : ℕ) : ℤ)) *
            empiricalPartitionSum f w (N + 1) π)
      atTop (𝓝 (sparseMomentSeq f μ_w lam k)) := by
    rw [sparseMomentSeq_def]
    split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_finsetSum (specialSymmetricFinset k) fun π _ ↦
        ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_empiricalPartitionSum hf hw π)).const_mul _
  simpa using hsub.add hsum

/-- Sparse-regime expected `k`-th spectral moment convergence for scaled adjacency matrices without
diagonal removal. -/
theorem tendsto_expected_moment_sparseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, ∫ x, x ^ k ∂((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) ∂(P (N + 1)))
      atTop (𝓝 (sparseMomentSeq f μ_w lam k)) := by
  have hzd := tendsto_expected_moment_zeroDiag_sparseScaledAdj hε hf hw hM k
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine hzd.congr fun N ↦ ?_
    have htr0 (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian) :
        ∫ x : ℝ, x ^ 0 ∂(A.spectralMeasure hA : Measure ℝ) = 1 := by
      rw [integral_pow_spectralMeasure_eq_normalized_trace, pow_zero, trace_one, Fintype.card_fin]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [htr0 (zeroDiag (sparseScaledAdj lam (M (N + 1) ω)))
      (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)),
      htr0 (sparseScaledAdj lam (M (N + 1) ω)) (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)]
  · have hw_nn : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
    obtain ⟨C_f, hC_pos, hC⟩ := hf.exists_pos_bound
    have hε_def := isSparseScaling_def ε lam ▸ hε
    have hε_lim : Tendsto (fun N : ℕ ↦ ε (N + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hε.tendsto_zero
    have hmul_lim : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ε (N + 1)) atTop (𝓝 lam) :=
      (tendsto_add_atTop_iff_nat 1).mpr hε_def.2.2
    set K_diag : ℝ := (Fintype.card (Finpartition (univ : Finset (Fin k))) : ℝ) *
      (Real.sqrt lam)⁻¹ ^ k * (max 1 (C_f * (lam + 1))) ^ k
    have hupper : Tendsto (fun N : ℕ ↦ K_diag * (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_natCast_succ.const_mul K_diag
    have hdiff0 : Tendsto
        (fun N : ℕ ↦
          (∫ ω, ∫ x, x ^ k ∂((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
              (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) ∂(P (N + 1))) -
          (∫ ω, ∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
              (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ)
            ∂(P (N + 1))))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
      filter_upwards [(hε_lim.const_mul C_f).eventually
          (gt_mem_nhds (by rw [mul_zero]; exact zero_lt_one)),
        hmul_lim.eventually (gt_mem_nhds (lt_add_one lam))] with N hεC hmul_lt
      have hSM := hM.symmBernoulli (N + 1)
      have hprob := isProb_of_symmBernoulli hSM
      have hε0 : 0 ≤ ε (N + 1) := hε_def.2.1 (N + 1)
      have hpt1 (ω : Ω (N + 1)) :
          ∫ x, x ^ k ∂((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
              (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) =
            ((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt lam)⁻¹ ^ k *
              ∑ σ : Finpartition (univ : Finset (Fin k)),
                ∑ idx ∈ tupleFiber (N + 1) σ, walkProd (M (N + 1)) idx ω := by
        rw [integral_pow_spectralMeasure_eq_normalized_trace, sparseScaledAdj_def]
        exact normalizedTrace_smul_sigma_eq hk_pos (Real.sqrt lam)⁻¹ (M (N + 1)) ω
      have hpt2 (ω : Ω (N + 1)) :
          ∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
              (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ) =
            ((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt lam)⁻¹ ^ k *
              ∑ σ : Finpartition (univ : Finset (Fin k)),
                if IsLooplessWalk σ then
                  ∑ idx ∈ tupleFiber (N + 1) σ, walkProd (M (N + 1)) idx ω
                else 0 := by
        rw [integral_pow_spectralMeasure_eq_normalized_trace, sparseScaledAdj_def]
        exact normalizedTrace_zeroDiag_smul_sigma_eq hk_pos (Real.sqrt lam)⁻¹ (M (N + 1)) ω
      have hint1 (σ : Finpartition (univ : Finset (Fin k))) :
          Integrable (fun ω ↦ ∑ idx ∈ tupleFiber (N + 1) σ,
            walkProd (M (N + 1)) idx ω) (P (N + 1)) :=
        integrable_finsetSum _ fun idx _ ↦ (memLp_walkProd hSM idx 1).integrable le_rfl
      have hint2 (σ : Finpartition (univ : Finset (Fin k))) :
          Integrable (fun ω ↦ if IsLooplessWalk σ then
            ∑ idx ∈ tupleFiber (N + 1) σ, walkProd (M (N + 1)) idx ω else 0) (P (N + 1)) := by
        split_ifs; exacts [hint1 σ, integrable_zero _ _ _]
      simp_rw [hpt1, hpt2, integral_const_mul]
      rw [integral_finsetSum univ fun σ _ ↦ hint1 σ,
        integral_finsetSum univ fun σ _ ↦ hint2 σ, ← mul_sub, ← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not univ IsLooplessWalk]
      have hloop0 : ∑ σ ∈ univ.filter (IsLooplessWalk (k := k)),
          (∫ ω, ∑ idx ∈ tupleFiber (N + 1) σ, walkProd (M (N + 1)) idx ω ∂(P (N + 1)) -
            ∫ ω, (if IsLooplessWalk σ then
              ∑ idx ∈ tupleFiber (N + 1) σ, walkProd (M (N + 1)) idx ω else 0) ∂(P (N + 1))) =
          0 := sum_eq_zero fun σ hσ ↦ by
        simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_filter.mp hσ).2 h]; rw [sub_self]
      have hrew_rem : ∑ σ ∈ univ.filter (fun σ : Finpartition (univ : Finset (Fin k)) ↦
            ¬ IsLooplessWalk σ),
            (∫ ω, ∑ idx ∈ tupleFiber (N + 1) σ, walkProd (M (N + 1)) idx ω ∂(P (N + 1)) -
              ∫ ω, (if IsLooplessWalk σ then
                ∑ idx ∈ tupleFiber (N + 1) σ, walkProd (M (N + 1)) idx ω else 0) ∂(P (N + 1))) =
          ∑ σ ∈ univ.filter (fun σ : Finpartition (univ : Finset (Fin k)) ↦
            ¬ IsLooplessWalk σ),
            ∑ idx ∈ tupleFiber (N + 1) σ, ∫ ω, walkProd (M (N + 1)) idx ω ∂(P (N + 1)) :=
        sum_congr rfl fun σ hσ ↦ by
          have hn : ¬ IsLooplessWalk σ := (mem_filter.mp hσ).2
          simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, integral_zero, sub_zero]
          exact integral_finsetSum _ fun idx _ ↦ (memLp_walkProd hSM idx 1).integrable le_rfl
      rw [hloop0, zero_add, hrew_rem, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
          rw [integral_walkProd hSM]
          exact prod_nonneg fun _ _ ↦ (ierEdgeProb_mem_Icc _ _ _ _ _).1))]
      set B : ℝ := max 1 (C_f * (lam + 1))
      have hσ_le : ∀ σ ∈ univ.filter (fun σ : Finpartition (univ : Finset (Fin k)) ↦
          ¬ IsLooplessWalk σ),
          ∑ idx ∈ tupleFiber (N + 1) σ, ∫ ω, walkProd (M (N + 1)) idx ω ∂(P (N + 1)) ≤ B ^ k := by
        intro σ hσ
        obtain ⟨hve, hek⟩ := card_parts_le_card_walkSym2Finset_of_not_loopless_or_not_tree hk_pos
          (Or.inl (mem_filter.mp hσ).2)
        have hidx_le : ∀ idx ∈ tupleFiber (N + 1) σ,
            ∫ ω, walkProd (M (N + 1)) idx ω ∂(P (N + 1)) ≤
              (C_f * ε (N + 1)) ^ (walkSym2Finset σ).card := fun idx hidx ↦ by
          rw [integral_walkProd hSM, ← card_walkUpperEdges_eq_card_walkSym2Finset hidx]
          exact prod_ierEdgeProb_le hε0 hf hC (hw_nn (N + 1)) _
        have hcard_fib : ((tupleFiber (N + 1) σ).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ σ.parts.card := by
          rw [card_tupleFiber]; exact_mod_cast Nat.descFactorial_le_pow (N + 1) σ.parts.card
        calc ∑ idx ∈ tupleFiber (N + 1) σ, ∫ ω, walkProd (M (N + 1)) idx ω ∂(P (N + 1))
            ≤ ((tupleFiber (N + 1) σ).card : ℝ) * (C_f * ε (N + 1)) ^ (walkSym2Finset σ).card :=
              (sum_le_sum hidx_le).trans_eq (by rw [sum_const, nsmul_eq_mul])
          _ ≤ ((N + 1 : ℕ) : ℝ) ^ σ.parts.card * (C_f * ε (N + 1)) ^ (walkSym2Finset σ).card := by
              gcongr
          _ = (C_f * (((N + 1 : ℕ) : ℝ) * ε (N + 1))) ^ σ.parts.card *
                (C_f * ε (N + 1)) ^ ((walkSym2Finset σ).card - σ.parts.card) := by
              conv_lhs => rw [show (walkSym2Finset σ).card =
                σ.parts.card + ((walkSym2Finset σ).card - σ.parts.card) by omega, pow_add]
              rw [← mul_assoc, ← mul_pow]; congr 2; ring
          _ ≤ (C_f * (((N + 1 : ℕ) : ℝ) * ε (N + 1))) ^ σ.parts.card * 1 := by
              gcongr; exact pow_le_one₀ (by positivity) hεC.le
          _ ≤ B ^ σ.parts.card := by
              rw [mul_one]
              exact pow_le_pow_left₀ (by positivity)
                ((mul_le_mul_of_nonneg_left hmul_lt.le hC_pos.le).trans (le_max_right _ _)) _
          _ ≤ B ^ k := pow_le_pow_right₀ (le_max_left _ _) (hve.trans hek)
      have hsum_rem : ∑ σ ∈ univ.filter (fun σ : Finpartition (univ : Finset (Fin k)) ↦
            ¬ IsLooplessWalk σ),
            ∑ idx ∈ tupleFiber (N + 1) σ, ∫ ω, walkProd (M (N + 1)) idx ω ∂(P (N + 1)) ≤
          (Fintype.card (Finpartition (univ : Finset (Fin k))) : ℝ) * B ^ k :=
        (sum_le_sum hσ_le).trans <| by
          rw [sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast Finset.card_le_univ _
      exact (mul_le_mul_of_nonneg_left hsum_rem (by positivity)).trans_eq (by dsimp [K_diag]; ring)
    simpa using hdiff0.add hzd

/-! ### 2. Lemma 3.7: Sparse trace variance concentration and convergence in probability -/

private def sparseMat (useZeroDiag : Bool) (lam : ℝ) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  if useZeroDiag then zeroDiag (sparseScaledAdj lam A) else sparseScaledAdj lam A

private def sparseWalkProd (useZeroDiag : Bool) {Ω : Type*} {N k : ℕ}
    (M : Ω → Matrix (Fin N) (Fin N) ℝ) (idx : Fin k → Fin N) (ω : Ω) : ℝ :=
  if useZeroDiag then walkProd (fun ω' ↦ zeroDiag (M ω')) idx ω else walkProd M idx ω

private lemma isHermitian_sparseMat (useZeroDiag : Bool)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (lam : ℝ) (N : ℕ) (ω : Ω N) :
    (sparseMat useZeroDiag lam (M N ω)).IsHermitian := by
  cases useZeroDiag
  · exact hM.isHermitian_sparseScaledAdj lam N ω
  · exact isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam N ω)

private lemma sparse_variance_isBigO (useZeroDiag : Bool)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) :
    IsBigO atTop
      (fun N : ℕ ↦ ∫ ω, ((((N + 1 : ℕ) : ℝ))⁻¹ *
          ((sparseMat useZeroDiag lam (M (N + 1) ω)) ^ k).trace -
        ∫ ω', (((N + 1 : ℕ) : ℝ))⁻¹ *
          ((sparseMat useZeroDiag lam (M (N + 1) ω')) ^ k).trace ∂(P (N + 1))) ^ 2
        ∂(P (N + 1)))
      (fun N : ℕ ↦ (lam * ((N + 1 : ℕ) : ℝ))⁻¹) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine IsBigO.of_bound 0 (Eventually.of_forall fun N ↦ ?_)
    have hprob := isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)); simp
  · obtain ⟨C_f, hC_pos, hC⟩ := hf.exists_pos_bound
    have hε_def := isSparseScaling_def ε lam ▸ hε
    have hlam : 0 < lam := hε_def.1
    have hmul_lim : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ε (N + 1)) atTop (𝓝 lam) :=
      (tendsto_add_atTop_iff_nat 1).mpr hε_def.2.2
    set B := max 1 (C_f * (lam + 1))
    set K₀ : ℝ := (Fintype.card (Finpartition (univ : Finset (Fin (k + k)))) : ℝ) *
      lam⁻¹ ^ k * B ^ (2 * k) * lam
    refine IsBigO.of_bound K₀ ?_
    filter_upwards [hmul_lim.eventually (gt_mem_nhds (lt_add_one lam))] with N hmul_lt
    have hSM := hM.symmBernoulli (N + 1)
    have hprob := isProb_of_symmBernoulli hSM
    have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hε0 : 0 ≤ ε (N + 1) := hε_def.2.1 (N + 1)
    have hmE := (isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) _ ▸ hSM).2.2.2.1
    have h01 := (isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) _ ▸ hSM).2.2.1
    have htr (ω : Ω (N + 1)) : (((N + 1 : ℕ) : ℝ))⁻¹ *
          ((sparseMat useZeroDiag lam (M (N + 1) ω)) ^ k).trace =
        (((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt lam)⁻¹ ^ k) *
          ∑ idx : Fin k → Fin (N + 1), sparseWalkProd useZeroDiag (M (N + 1)) idx ω := by
      cases useZeroDiag
      · simp only [sparseMat, sparseWalkProd, Bool.false_eq_true, ↓reduceIte, sparseScaledAdj_def]
        exact normalizedTrace_smul_walk_eq hk_pos (Real.sqrt lam)⁻¹ (M (N + 1)) ω
      · simp only [sparseMat, sparseWalkProd, ↓reduceIte, sparseScaledAdj_def, zeroDiag_smul]
        exact normalizedTrace_smul_walk_eq hk_pos (Real.sqrt lam)⁻¹
          (fun ω' ↦ zeroDiag (M (N + 1) ω')) ω
    have hmeas (idx : Fin k → Fin (N + 1)) :
        Measurable (sparseWalkProd useZeroDiag (M (N + 1)) idx) := by
      cases useZeroDiag
      · exact measurable_walkProd hmE idx
      · exact measurable_walkProd (measurable_zeroDiag_entries hmE) idx
    have hbdd (idx : Fin k → Fin (N + 1)) (ω : Ω (N + 1)) :
        |sparseWalkProd useZeroDiag (M (N + 1)) idx ω| ≤ 1 := by
      have hM1 (ω' : Ω (N + 1)) (i j : Fin (N + 1)) : |M (N + 1) ω' i j| ≤ 1 := by
        rcases (h01 ω').2 i j with h | h <;> simp [h]
      cases useZeroDiag
      · exact abs_walkProd_le_one hM1 idx ω
      · exact abs_walkProd_le_one
          (fun ω' i j ↦ abs_zeroDiag_le_of_abs_le zero_le_one (hM1 ω') i j) idx ω
    simp_rw [htr]; rw [variance_const_mul_sum_eq _ hmeas hbdd]
    let cov : (Fin k → Fin (N + 1)) × (Fin k → Fin (N + 1)) → ℝ := fun p ↦
      ∫ ω, sparseWalkProd useZeroDiag (M (N + 1)) p.1 ω *
          sparseWalkProd useZeroDiag (M (N + 1)) p.2 ω ∂(P (N + 1)) -
        (∫ ω, sparseWalkProd useZeroDiag (M (N + 1)) p.1 ω ∂(P (N + 1))) *
          (∫ ω, sparseWalkProd useZeroDiag (M (N + 1)) p.2 ω ∂(P (N + 1)))
    have hcov_nn : ∀ idx₁ idx₂ : Fin k → Fin (N + 1),
        0 ≤ cov (idx₁, idx₂) ∧
        (Disjoint (walkUpperEdges idx₁) (walkUpperEdges idx₂) → cov (idx₁, idx₂) = 0) ∧
        cov (idx₁, idx₂) ≤
          (C_f * ε (N + 1)) ^ (walkUpperEdges idx₁ ∪ walkUpperEdges idx₂).card := by
      intro idx₁ idx₂
      by_cases hloop : useZeroDiag = true ∧
          ((∃ j, idx₁ j = idx₁ (cyclicShiftPerm k j)) ∨
           (∃ j, idx₂ j = idx₂ (cyclicShiftPerm k j)))
      · obtain ⟨hz, h12⟩ := hloop
        have hzero : sparseWalkProd useZeroDiag (M (N + 1)) idx₁ = 0 ∨
            sparseWalkProd useZeroDiag (M (N + 1)) idx₂ = 0 := by
          subst hz
          rcases h12 with ⟨j, hj⟩ | ⟨j, hj⟩
          · left; ext ω; simp only [sparseWalkProd, ↓reduceIte, walkProd_def, Pi.zero_apply]
            exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])
          · right; ext ω; simp only [sparseWalkProd, ↓reduceIte, walkProd_def, Pi.zero_apply]
            exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])
        have hcov0 : cov (idx₁, idx₂) = 0 := by
          dsimp only [cov]
          rcases hzero with hz1 | hz2
          · rw [hz1]; simp
          · rw [hz2]; simp
        exact ⟨hcov0.ge, fun _ ↦ hcov0, hcov0.le.trans (pow_nonneg (mul_nonneg hC_pos.le hε0) _)⟩
      · have hsw (idx : Fin k → Fin (N + 1)) (hn : ∀ j, idx j ≠ idx (cyclicShiftPerm k j)) :
            sparseWalkProd useZeroDiag (M (N + 1)) idx = walkProd (M (N + 1)) idx := by
          cases useZeroDiag
          · rfl
          · ext ω; simp only [sparseWalkProd, ↓reduceIte, walkProd_def]
            exact prod_congr rfl fun j _ ↦ zeroDiag_apply_of_ne _ (hn j)
        have h1eq : sparseWalkProd useZeroDiag (M (N + 1)) idx₁ = walkProd (M (N + 1)) idx₁ := by
          cases hzd : useZeroDiag
          · rfl
          · exact hzd ▸ hsw idx₁ fun j hj ↦ hloop ⟨hzd, Or.inl ⟨j, hj⟩⟩
        have h2eq : sparseWalkProd useZeroDiag (M (N + 1)) idx₂ = walkProd (M (N + 1)) idx₂ := by
          cases hzd : useZeroDiag
          · rfl
          · exact hzd ▸ hsw idx₂ fun j hj ↦ hloop ⟨hzd, Or.inr ⟨j, hj⟩⟩
        have hEA : ∫ ω, walkProd (M (N + 1)) idx₁ ω * walkProd (M (N + 1)) idx₂ ω ∂(P (N + 1)) =
            ∏ e ∈ walkUpperEdges idx₁ ∪ walkUpperEdges idx₂,
              ierEdgeProb (ε (N + 1)) f (w (N + 1)) e.1.1.val e.1.2.val := by
          rw [show (fun ω ↦ walkProd (M (N + 1)) idx₁ ω * walkProd (M (N + 1)) idx₂ ω) =
              fun ω ↦ ∏ e ∈ walkUpperEdges idx₁ ∪ walkUpperEdges idx₂, M (N + 1) ω e.1.1 e.1.2 from
              funext fun ω ↦ by
                rw [walkProd_eq_prod_walkUpperEdges hSM, walkProd_eq_prod_walkUpperEdges hSM]
                exact prod_union_of_zero_or_one _ _
                  (fun e : UpperTriIndex (N + 1) ↦ M (N + 1) ω e.1.1 e.1.2)
                  fun e ↦ (h01 ω).2 e.1.1 e.1.2,
            integral_prod_upperTriFinset hSM _]
        have hEB : (∫ ω, walkProd (M (N + 1)) idx₁ ω ∂(P (N + 1))) *
              (∫ ω, walkProd (M (N + 1)) idx₂ ω ∂(P (N + 1))) =
            (∏ e ∈ walkUpperEdges idx₁ ∪ walkUpperEdges idx₂,
              ierEdgeProb (ε (N + 1)) f (w (N + 1)) e.1.1.val e.1.2.val) *
            (∏ e ∈ walkUpperEdges idx₁ ∩ walkUpperEdges idx₂,
              ierEdgeProb (ε (N + 1)) f (w (N + 1)) e.1.1.val e.1.2.val) := by
          rw [integral_walkProd hSM, integral_walkProd hSM, Finset.prod_union_inter]
        have hprod_nn : 0 ≤ ∏ e ∈ walkUpperEdges idx₁ ∪ walkUpperEdges idx₂,
            ierEdgeProb (ε (N + 1)) f (w (N + 1)) e.1.1.val e.1.2.val :=
          prod_nonneg fun _ _ ↦ (ierEdgeProb_mem_Icc _ _ _ _ _).1
        have hinter_nn : 0 ≤ ∏ e ∈ walkUpperEdges idx₁ ∩ walkUpperEdges idx₂,
            ierEdgeProb (ε (N + 1)) f (w (N + 1)) e.1.1.val e.1.2.val :=
          prod_nonneg fun _ _ ↦ (ierEdgeProb_mem_Icc _ _ _ _ _).1
        have hinter_le : ∏ e ∈ walkUpperEdges idx₁ ∩ walkUpperEdges idx₂,
            ierEdgeProb (ε (N + 1)) f (w (N + 1)) e.1.1.val e.1.2.val ≤ 1 :=
          prod_le_one₀ (fun _ _ ↦ (ierEdgeProb_mem_Icc _ _ _ _ _).1)
            fun _ _ ↦ (ierEdgeProb_mem_Icc _ _ _ _ _).2
        dsimp only [cov]; rw [h1eq, h2eq, hEA, hEB]
        refine ⟨by rw [← mul_one_sub]; exact mul_nonneg hprod_nn (sub_nonneg.mpr hinter_le),
          fun hdisj ↦ by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, prod_empty, mul_one,
            sub_self],
          (sub_le_self _ (mul_nonneg hprod_nn hinter_nn)).trans
            (prod_ierEdgeProb_le hε0 hf hC (hw (N + 1)) _)⟩
    have hvar_nn : 0 ≤ (((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt lam)⁻¹ ^ k) ^ 2 *
        ∑ idx₁ : Fin k → Fin (N + 1), ∑ idx₂ : Fin k → Fin (N + 1), cov (idx₁, idx₂) :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun idx₁ _ ↦
        sum_nonneg fun idx₂ _ ↦ (hcov_nn idx₁ idx₂).1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hvar_nn,
      abs_of_pos (inv_pos.mpr (mul_pos hlam hN_pos))]
    have hsq_lam : (Real.sqrt lam)⁻¹ ^ 2 = lam⁻¹ := by rw [inv_pow, Real.sq_sqrt hlam.le]
    have hscale_sq : (((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt lam)⁻¹ ^ k) ^ 2 =
        ((N + 1 : ℕ) : ℝ)⁻¹ ^ 2 * lam⁻¹ ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hsq_lam]
    rw [hscale_sq]
    refine (sum_pair_tupleFiber_le hN_pos cov (((N + 1 : ℕ) : ℝ)⁻¹ ^ 2 * lam⁻¹ ^ k)
        (lam⁻¹ ^ k * B ^ (2 * k) * ((N + 1 : ℕ) : ℝ)⁻¹) (by positivity)
        fun σ {idx} hidx ↦ ?_).trans_eq (by dsimp [K₀]; field_simp [hlam.ne', hN_pos.ne'])
    set idx₁ := splitLeft idx; set idx₂ := splitRight idx
    by_cases hdisj : Disjoint (walkUpperEdges idx₁) (walkUpperEdges idx₂)
    · rw [(hcov_nn idx₁ idx₂).2.1 hdisj, mul_zero]; positivity
    · have hinter := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
      have hpair := pair_walk_vertex_edge_bound hk_pos idx₁ idx₂ hinter
      dsimp only at hpair
      have hv_eq := card_union_image_split_eq_card_parts hidx
      have hve : #σ.parts ≤ (walkUpperEdges idx₁ ∪ walkUpperEdges idx₂).card + 1 := by
        rw [← hv_eq]; rcases hpair with hle | ⟨heq, _⟩
        · exact hle.trans (Nat.le_succ _)
        · exact heq.le
      have hsub (idx' : Fin k → Fin (N + 1)) : (walkUpperEdges idx').card ≤ k := by
        rw [walkUpperEdges_def]
        exact Finset.card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
      have he_le : (walkUpperEdges idx₁ ∪ walkUpperEdges idx₂).card ≤ 2 * k :=
        (Finset.card_union_le _ _).trans ((Nat.add_le_add (hsub idx₁) (hsub idx₂)).trans_eq
          (two_mul k).symm)
      set e := (walkUpperEdges idx₁ ∪ walkUpperEdges idx₂).card
      have hcov_bd := (hcov_nn idx₁ idx₂).2.2
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ σ.parts.card)]
      calc ((N + 1 : ℕ) : ℝ)⁻¹ ^ 2 * lam⁻¹ ^ k * cov (idx₁, idx₂) *
            ((N + 1 : ℕ) : ℝ) ^ σ.parts.card
          ≤ ((N + 1 : ℕ) : ℝ)⁻¹ ^ 2 * lam⁻¹ ^ k * (C_f * ε (N + 1)) ^ e *
              ((N + 1 : ℕ) : ℝ) ^ σ.parts.card := by gcongr
        _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ ^ 2 * lam⁻¹ ^ k * (C_f * ε (N + 1)) ^ e *
              ((N + 1 : ℕ) : ℝ) ^ (e + 1) := by
            gcongr; exact_mod_cast Nat.le_add_left 1 N
        _ = lam⁻¹ ^ k * (C_f * (((N + 1 : ℕ) : ℝ) * ε (N + 1))) ^ e * ((N + 1 : ℕ) : ℝ)⁻¹ := by
            rw [pow_succ', ← mul_assoc _ ((N + 1 : ℕ) : ℝ) _]
            field_simp [hN_pos.ne']; rw [mul_pow, mul_pow]; ring
        _ ≤ lam⁻¹ ^ k * B ^ e * ((N + 1 : ℕ) : ℝ)⁻¹ := by
            gcongr; exact (mul_le_mul_of_nonneg_left hmul_lt.le hC_pos.le).trans (le_max_right _ _)
        _ ≤ lam⁻¹ ^ k * B ^ (2 * k) * ((N + 1 : ℕ) : ℝ)⁻¹ := by gcongr; exact le_max_left _ _

/-- Lemma 3.7 (`\label{pap1-traceconcentrate}`): variance of the normalized `k`-th trace of
`zeroDiag (sparseScaledAdj lam (M (N + 1) ω))` is `O((lam * (N + 1))⁻¹)`. -/
theorem variance_trace_zeroDiag_sparseScaledAdj_isBigO
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) :
    IsBigO atTop
      (fun N : ℕ ↦ ∫ ω, ((((N + 1 : ℕ) : ℝ))⁻¹ *
          ((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))) ^ k).trace -
        ∫ ω', (((N + 1 : ℕ) : ℝ))⁻¹ *
          ((zeroDiag (sparseScaledAdj lam (M (N + 1) ω'))) ^ k).trace ∂(P (N + 1))) ^ 2
        ∂(P (N + 1)))
      (fun N : ℕ ↦ (lam * ((N + 1 : ℕ) : ℝ))⁻¹) := by
  simpa [sparseMat] using sparse_variance_isBigO true hε hf hw hM k

/-- Lemma 3.7 (`\label{pap1-traceconcentrate}`): variance of the normalized `k`-th trace of
`sparseScaledAdj lam (M (N + 1) ω)` is `O((lam * (N + 1))⁻¹)`. -/
theorem variance_trace_sparseScaledAdj_isBigO
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) :
    IsBigO atTop
      (fun N : ℕ ↦ ∫ ω, ((((N + 1 : ℕ) : ℝ))⁻¹ *
          ((sparseScaledAdj lam (M (N + 1) ω)) ^ k).trace -
        ∫ ω', (((N + 1 : ℕ) : ℝ))⁻¹ *
          ((sparseScaledAdj lam (M (N + 1) ω')) ^ k).trace ∂(P (N + 1))) ^ 2
        ∂(P (N + 1)))
      (fun N : ℕ ↦ (lam * ((N + 1 : ℕ) : ℝ))⁻¹) := by
  simpa [sparseMat] using sparse_variance_isBigO false hε hf hw hM k

private lemma sparse_tendstoInProb (useZeroDiag : Bool)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ |∫ x, x ^ k ∂((sparseMat useZeroDiag lam (M (N + 1) ω)).spectralMeasure
          (isHermitian_sparseMat useZeroDiag hM lam (N + 1) ω) : Measure ℝ) -
        sparseMomentSeq f μ_w lam k|}) atTop (𝓝 0) := by
  have (N : ℕ) : IsProbabilityMeasure (P (N + 1)) :=
    isProb_of_symmBernoulli (hM.symmBernoulli (N + 1))
  have hw_nn : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  let T : ∀ N, Ω (N + 1) → ℝ :=
    fun N ω ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * ((sparseMat useZeroDiag lam (M (N + 1) ω)) ^ k).trace
  have hT_eq (N : ℕ) (ω : Ω (N + 1)) :
      ∫ x, x ^ k ∂((sparseMat useZeroDiag lam (M (N + 1) ω)).spectralMeasure
          (isHermitian_sparseMat useZeroDiag hM lam (N + 1) ω) : Measure ℝ) = T N ω :=
    integral_pow_spectralMeasure_eq_normalized_trace _ _ k
  have hmean : Tendsto (fun N ↦ ∫ ω, T N ω ∂(P (N + 1))) atTop
      (𝓝 (sparseMomentSeq f μ_w lam k)) := by
    simp_rw [← hT_eq]
    cases useZeroDiag
    · simpa [sparseMat] using tendsto_expected_moment_sparseScaledAdj hε hf hw hM k
    · simpa [sparseMat] using tendsto_expected_moment_zeroDiag_sparseScaledAdj hε hf hw hM k
  have hvar : Tendsto (fun N ↦ ∫ ω, (T N ω - ∫ ω', T N ω' ∂(P (N + 1))) ^ 2 ∂(P (N + 1)))
      atTop (𝓝 0) :=
    (sparse_variance_isBigO useZeroDiag hε hf hw_nn hM k).trans_tendsto
      (by simpa [mul_inv, mul_comm] using tendsto_inv_natCast_succ.const_mul lam⁻¹)
  simp_rw [hT_eq]
  refine tendstoInProb_of_tendsto_mean_of_tendsto_variance (fun N ↦ ?_) hmean hvar hδ
  have hSM := hM.symmBernoulli (N + 1)
  have hmE := (isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) _ ▸ hSM).2.2.2.1
  have h01 := (isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) _ ▸ hSM).2.2.1
  have hmS (i j : Fin (N + 1)) : Measurable fun ω ↦ sparseScaledAdj lam (M (N + 1) ω) i j := by
    simp only [sparseScaledAdj_apply]; exact (hmE i j).const_mul _
  have hB (ω : Ω (N + 1)) (i j : Fin (N + 1)) :
      |sparseScaledAdj lam (M (N + 1) ω) i j| ≤ (Real.sqrt lam)⁻¹ := by
    simp only [sparseScaledAdj_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rcases (h01 ω).2 i j with h | h <;> simp [h]
  refine integrable_normalizedTrace_pow (P := P (N + 1))
    (A := fun ω ↦ sparseMat useZeroDiag lam (M (N + 1) ω)) (fun i j ↦ ?_)
    (B := (Real.sqrt lam)⁻¹) (fun ω i j ↦ ?_) k
  · cases useZeroDiag
    · exact hmS i j
    · exact measurable_zeroDiag_entries hmS i j
  · cases useZeroDiag
    · exact hB ω i j
    · exact abs_zeroDiag_le_of_abs_le (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hB ω) i j

/-- Convergence in probability of the `k`-th empirical spectral moment of
`zeroDiag (sparseScaledAdj lam (M (N + 1) ω))` to `sparseMomentSeq f μ_w lam k`. -/
theorem tendstoInProb_normalizedTrace_zeroDiag_sparseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ |∫ x, x ^ k ∂((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ) -
        sparseMomentSeq f μ_w lam k|}) atTop (𝓝 0) := by
  simpa only [sparseMat, ↓reduceIte] using sparse_tendstoInProb true hε hf hw hM k hδ

/-- Convergence in probability of the `k`-th empirical spectral moment of
`sparseScaledAdj lam (M (N + 1) ω)` to `sparseMomentSeq f μ_w lam k`. -/
theorem tendstoInProb_normalizedTrace_sparseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ |∫ x, x ^ k ∂((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) -
        sparseMomentSeq f μ_w lam k|}) atTop (𝓝 0) := by
  simpa only [sparseMat, Bool.false_eq_true, ↓reduceIte] using
    sparse_tendstoInProb false hε hf hw hM k hδ

end Papers.arxiv_2312_02805

end
