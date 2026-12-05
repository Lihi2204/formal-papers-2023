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


public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Papers.arxiv_2312_02805.DenseMoments
public import Papers.arxiv_2312_02805.MomentSequences
public import Papers.arxiv_2312_02805.SpectralCoupling
public import Papers.arxiv_2312_02805.TraceConcentration

import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Method of Moments: Sparse and Dense Limiting Spectral Distributions

Carleman moment uniqueness, Hankel positive semidefiniteness, limiting spectral distributions
`sparseLSD` and `denseLSD`, compact support of `denseLSD`, and the method-of-moments weak
convergence theorems in the sparse and dense regimes (`arXiv:2312.02805v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».satisfiesCarlemanSeries_sparseMomentSeq`: Lemma 3.8
  (`\label{pap1-Carleman}`).
* `Papers.«arxiv-2312.02805».isHankelPosSemidef_sparseMomentSeq`,
  `Papers.«arxiv-2312.02805».isHankelPosSemidef_denseMomentSeq`: Hankel positive semidefiniteness
  of sparse and dense limiting moment sequences.
* `Papers.«arxiv-2312.02805».sparseLSD`, `Papers.«arxiv-2312.02805».denseLSD`: sparse and dense
  limiting spectral probability measures.
* `Papers.«arxiv-2312.02805».denseLSD_support_subset_Icc`: compact support bound `[-2 √M, 2 √M]`
  for `denseLSD`.
* `Papers.«arxiv-2312.02805».tendstoSpectralDistributionInProb_sparseScaledAdj`,
  `Papers.«arxiv-2312.02805».tendsto_sparseLSD_atTop`: Theorem 2.6(a,b)
  (`\label{pap1-momenttheorem}`).
* `Papers.«arxiv-2312.02805».tendstoSpectralDistributionInProb_denseScaledAdj`: Theorem 2.1
  (`\label{theorem:dense}`).
* `Papers.«arxiv-2312.02805».integral_pow_two_mul_denseLSD_eq_closedTreeWalk`,
  `Papers.«arxiv-2312.02805».integral_pow_two_mul_add_one_denseLSD`: Proposition 2.2(a)
  (`\label{moments:zhu}`).
* `Papers.«arxiv-2312.02805».integral_pow_two_sparseLSD`: Remark 2.7.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 2.1: Theorem 2.1 (`\label{theorem:dense}`) and Proposition 2.2(a) (`\label{moments:zhu}`).
* Section 2.2: Theorem 2.6(a,b) (`\label{pap1-momenttheorem}`) and Remark 2.7.
* Section 3.3: Lemma 3.8 (`\label{pap1-Carleman}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_02805

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Carleman uniqueness (Lemma 3.8) and Hankel positive semidefiniteness -/

private lemma card_finpartition_univ_le (k : ℕ) :
    Fintype.card (Finpartition (univ : Finset (Fin k))) ≤ k ^ k := by
  let minRep : Finpartition (univ : Finset (Fin k)) → Fin k → Fin k := fun π i ↦
    (π.part i).min' ⟨i, π.mem_part (mem_univ i)⟩
  have hinj : Function.Injective minRep := by
    intro π₁ π₂ hEq
    refine Finpartition.ext_of_part fun i _ ↦ ?_
    ext j
    have hmem_iff (π : Finpartition (univ : Finset (Fin k))) :
        j ∈ π.part i ↔ minRep π j = minRep π i := by
      refine ⟨fun hj ↦ ?_, fun hmin ↦ ?_⟩
      · have hpeq : π.part j = π.part i :=
          (π.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)).mp hj
        dsimp only [minRep]
        congr 1
      · have hm_j : minRep π j ∈ π.part j :=
          Finset.min'_mem (π.part j) ⟨j, π.mem_part (mem_univ j)⟩
        have hm_i : minRep π j ∈ π.part i := by
          rw [hmin]
          exact Finset.min'_mem (π.part i) ⟨i, π.mem_part (mem_univ i)⟩
        have hpeq :=
          (π.part_eq_of_mem (π.part_mem.mpr (mem_univ j)) hm_j).symm.trans
            (π.part_eq_of_mem (π.part_mem.mpr (mem_univ i)) hm_i)
        exact hpeq ▸ π.mem_part (mem_univ j)
    have hfun : minRep π₁ = minRep π₂ := hEq
    rw [hmem_iff π₁, hmem_iff π₂, hfun]
  simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective minRep hinj

private lemma card_parts_le_half_specialSymmetric {n : ℕ}
    {π : Finpartition (univ : Finset (Fin (2 * n)))}
    (hπ : π ∈ specialSymmetricFinset (2 * n)) : #π.parts ≤ n := by
  have hev := ((isSpecialSymmetricPartition_def π).mp (mem_specialSymmetricFinset.mp hπ)).1
  have hsum : 2 * #π.parts ≤ 2 * n := calc
    2 * #π.parts = ∑ _V ∈ π.parts, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ V ∈ π.parts, #V := sum_le_sum fun V hV ↦ by
      obtain ⟨r, hr⟩ := hev V hV
      have hpos : 0 < #V := (π.nonempty_of_mem_parts hV).card_pos
      omega
    _ = 2 * n := by rw [π.sum_card_parts, card_univ, Fintype.card_fin]
  omega

/-- Lemma 3.8 (`\label{pap1-Carleman}`): the sparse limiting moment sequence satisfies
Carleman's condition `∑ n, (m_{2n})^{-1/(2n)} = ∞`. -/
theorem satisfiesCarlemanSeries_sparseMomentSeq {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (sparseMomentSeq f μ_w lam (2 * n))) := by
  obtain ⟨C_f, hCf_pos, hCf⟩ := hf.exists_pos_bound
  let L : ℝ := max 1 lam⁻¹
  let M : ℝ := max 1 C_f
  have hL1 : 1 ≤ L := le_max_left _ _
  have hM1 : 1 ≤ M := le_max_left _ _
  have hA : 0 < L * M := by positivity
  refine satisfiesCarlemanSeries_of_le_two_mul_pow hA fun n hn ↦ ?_
  have hk0 : 2 * n ≠ 0 := by omega
  have hnot_odd : ¬ Odd (2 * n) := Nat.not_odd_iff_even.mpr (even_two_mul n)
  rw [sparseMomentSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot_odd, Nat.mul_div_right n two_pos]
  have hterm_nonneg : ∀ π ∈ specialSymmetricFinset (2 * n),
      0 ≤ lam ^ (((gammaPi π).parts.card : ℤ) - 1 - (n : ℤ)) *
        ierHomDensity (partitionGraph π) f μ_w := fun π _ ↦
    mul_nonneg (zpow_nonneg hlam.le _) (ierHomDensity_nonneg _ hf hμ)
  refine ⟨sum_nonneg hterm_nonneg, ?_⟩
  have hterm_le : ∀ π ∈ specialSymmetricFinset (2 * n),
      lam ^ (((gammaPi π).parts.card : ℤ) - 1 - (n : ℤ)) *
        ierHomDensity (partitionGraph π) f μ_w ≤ (L * M) ^ n := fun π hπ ↦ by
    have hk_pos : 0 < 2 * n := by omega
    have hle_n : #π.parts ≤ n := card_parts_le_half_specialSymmetric hπ
    have hgcard : #(gammaPi π).parts = #π.parts + 1 := card_gammaPi_parts hk_pos hπ
    have hedge : #(partitionGraph π).edgeFinset = #π.parts := card_edgeFinset_partitionGraph hπ
    have hexp : (((gammaPi π).parts.card : ℤ) - 1 - (n : ℤ)) = -((n - #π.parts : ℕ) : ℤ) := by
      rw [hgcard]; omega
    have hlam_pow : lam ^ (((gammaPi π).parts.card : ℤ) - 1 - (n : ℤ)) ≤ L ^ n := by
      rw [hexp, _root_.zpow_neg, zpow_natCast, ← inv_pow]
      calc (lam⁻¹) ^ (n - #π.parts)
          ≤ L ^ (n - #π.parts) := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
        _ ≤ L ^ n := pow_le_pow_right₀ hL1 (Nat.sub_le n #π.parts)
    have hhom : ierHomDensity (partitionGraph π) f μ_w ≤ M ^ n := by
      have h1 := ierHomDensity_le_pow_card_edgeFinset (partitionGraph π) hf hμ hCf
      rw [hedge] at h1
      exact h1.trans ((pow_le_pow_left₀ hCf_pos.le (le_max_right _ _) _).trans
        (pow_le_pow_right₀ hM1 hle_n))
    rw [mul_pow]
    exact mul_le_mul hlam_pow hhom (ierHomDensity_nonneg _ hf hμ) (pow_nonneg (by positivity) n)
  have hcard_ss : (#(specialSymmetricFinset (2 * n)) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n) := by
    exact_mod_cast (Finset.card_le_univ (specialSymmetricFinset (2 * n))).trans
      (card_finpartition_univ_le (2 * n))
  calc ∑ π ∈ specialSymmetricFinset (2 * n),
        lam ^ (((gammaPi π).parts.card : ℤ) - 1 - (n : ℤ)) *
          ierHomDensity (partitionGraph π) f μ_w
      ≤ ∑ _π ∈ specialSymmetricFinset (2 * n), (L * M) ^ n := sum_le_sum hterm_le
    _ = (#(specialSymmetricFinset (2 * n)) : ℝ) * (L * M) ^ n := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n) * (L * M) ^ (2 * n) := by
        refine mul_le_mul hcard_ss (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL1 hM1)
          (by omega)) (pow_nonneg (by positivity) n) (by positivity)
    _ = (L * M * (2 * (n : ℝ))) ^ (2 * n) := by
        push_cast; rw [← mul_pow, mul_comm ((2 : ℝ) * n) (L * M)]

private lemma isHankelPosSemidef_of_tendsto_canonical
    {P' : ∀ N, Measure (canonicalBernoulliSpace (N + 1))}
    (hP' : ∀ N, IsProbabilityMeasure (P' N))
    {A : ∀ N, canonicalBernoulliSpace (N + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hA : ∀ N ω, (A N ω).IsHermitian) {m : ℕ → ℝ}
    (htend : ∀ k : ℕ, Tendsto (fun N : ℕ ↦
      ∫ ω, ∫ x : ℝ, x ^ k ∂((A N ω).spectralMeasure (hA N ω) : Measure ℝ) ∂(P' N))
      atTop (𝓝 (m k))) :
    IsHankelPosSemidef m := by
  let mSeq : ℕ → ℕ → ℝ := fun N k ↦
    ∫ ω, ∫ x : ℝ, x ^ k ∂((A N ω).spectralMeasure (hA N ω) : Measure ℝ) ∂(P' N)
  refine (isHankelPosSemidef_of_tendsto_moments (Eventually.of_forall fun N ↦ ?_)
    (Eventually.of_forall fun N K c ↦ ?_) htend).2
  · have := hP' N
    simp
  · have := hP' N
    let ν : canonicalBernoulliSpace (N + 1) → Measure ℝ :=
      fun ω ↦ ((A N ω).spectralMeasure (hA N ω) : Measure ℝ)
    have hint (k : ℕ) : Integrable (fun ω ↦ ∫ x : ℝ, x ^ k ∂ν ω) (P' N) := Integrable.of_finite
    have hrew_ω (ω) :
        (∑ j : Fin K, ∑ k : Fin K,
          (∫ x : ℝ, x ^ ((j : ℕ) + (k : ℕ)) ∂ν ω) * (c j * c k)) =
          ∫ x : ℝ, (∑ j : Fin K, c j * x ^ (j : ℕ)) ^ 2 ∂ν ω := by
      have hexp (x : ℝ) :
          (∑ j : Fin K, c j * x ^ (j : ℕ)) ^ 2 =
            ∑ j : Fin K, ∑ k : Fin K, (c j * c k) * x ^ ((j : ℕ) + (k : ℕ)) := by
        rw [sq, Finset.sum_mul]; refine sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
      simp_rw [hexp]
      have hint_x (j k : Fin K) :
          Integrable (fun x : ℝ ↦ (c j * c k) * x ^ ((j : ℕ) + (k : ℕ))) (ν ω) :=
        (integrable_pow_spectralMeasure (A N ω) (hA N ω) ((j : ℕ) + (k : ℕ))).const_mul _
      rw [integral_finsetSum (Finset.univ : Finset (Fin K)) fun j _ ↦
        integrable_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ hint_x j k]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ hint_x j k]
      exact sum_congr rfl fun k _ ↦ by rw [integral_const_mul, mul_comm]
    have hrew : (∑ j : Fin K, ∑ k : Fin K, mSeq N ((j : ℕ) + (k : ℕ)) * c j * c k) =
        ∫ ω, ∫ x : ℝ, (∑ j : Fin K, c j * x ^ (j : ℕ)) ^ 2 ∂ν ω ∂(P' N) := by
      calc ∑ j : Fin K, ∑ k : Fin K, mSeq N ((j : ℕ) + (k : ℕ)) * c j * c k
          = ∑ j : Fin K, ∑ k : Fin K,
              ∫ ω, (∫ x : ℝ, x ^ ((j : ℕ) + (k : ℕ)) ∂ν ω) * (c j * c k) ∂(P' N) :=
            sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by
              rw [mul_assoc, ← integral_mul_const]
        _ = ∫ ω, ∑ j : Fin K, ∑ k : Fin K,
              (∫ x : ℝ, x ^ ((j : ℕ) + (k : ℕ)) ∂ν ω) * (c j * c k) ∂(P' N) := by
            symm
            rw [integral_finsetSum (Finset.univ : Finset (Fin K)) fun j _ ↦
              integrable_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
                (hint ((j : ℕ) + (k : ℕ))).mul_const _]
            exact sum_congr rfl fun j _ ↦
              integral_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
                (hint ((j : ℕ) + (k : ℕ))).mul_const _
        _ = ∫ ω, ∫ x : ℝ, (∑ j : Fin K, c j * x ^ (j : ℕ)) ^ 2 ∂ν ω ∂(P' N) :=
            integral_congr_ae (ae_of_all _ fun ω ↦ hrew_ω ω)
    rw [hrew]
    exact integral_nonneg fun ω ↦ integral_nonneg fun x ↦ sq_nonneg _

/-- Hankel positive semidefiniteness of `sparseMomentSeq f μ_w lam`. -/
theorem isHankelPosSemidef_sparseMomentSeq {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    IsHankelPosSemidef (sparseMomentSeq f μ_w lam) := by
  let w : ℕ → ℕ → ℝ := quantileWeightArray μ_w
  have hw : HasLimitingWeightLaw w μ_w := hasLimitingWeightLaw_quantileWeightArray hμ
  let ε : ℕ → ℝ := fun N ↦ if N = 0 then 0 else min (lam / (N : ℝ)) 1
  have hε : IsSparseScaling ε lam := by
    rw [isSparseScaling_def]
    refine ⟨hlam, fun N ↦ ?_, ?_⟩
    · by_cases hN : N = 0
      · simp [ε, hN]
      · simp only [ε, hN, ↓reduceIte]
        exact le_min (div_nonneg hlam.le (Nat.cast_nonneg N)) zero_le_one
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil lam + 1)] with N hN
      have hN0 : N ≠ 0 := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hdiv_le : lam / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr
        ((Nat.le_ceil lam).trans (by exact_mod_cast (by omega : Nat.ceil lam ≤ N)))
      simp only [ε, hN0, ↓reduceIte, min_eq_left hdiv_le]
      field_simp [hN_pos.ne']
  let P : ∀ N, Measure (canonicalBernoulliSpace N) :=
    fun N ↦ canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε N) f (w N) i.val j.val
  have hM : IsIERAdjacencyEnsemble P canonicalBernoulliMatrix ε f w :=
    isIERAdjacencyEnsemble_canonical hf fun N i ↦ quantileWeightArray_nonneg μ_w N i.val
  exact isHankelPosSemidef_of_tendsto_canonical
    (fun N ↦ isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)))
    (fun N ω ↦ hM.isHermitian_sparseScaledAdj lam (N + 1) ω)
    (fun k ↦ tendsto_expected_moment_sparseScaledAdj hε hf hw hM k)

/-- Upper bound `denseMomentSeq f μ_w (2 * n) ≤ (4 * max 1 C_f) ^ n`. -/
theorem denseMomentSeq_two_mul_le {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {C_f : ℝ} (hCf : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) (n : ℕ) :
    denseMomentSeq f μ_w (2 * n) ≤ (4 * max 1 C_f) ^ n := by
  rw [denseMomentSeq_two_mul]
  have hterm : ∀ π ∈ noncrossingPairingFinset (2 * n),
      ierHomDensity (partitionGraph π) f μ_w ≤ (max 1 C_f) ^ n := fun π hπ ↦ by
    have hfil := filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset n ▸ hπ
    obtain ⟨hss, hcard⟩ := mem_filter.mp hfil
    have h1 := ierHomDensity_le_pow_card_edgeFinset (partitionGraph π) hf hμ
      (fun _ _ hx hy ↦ (hCf hx hy).trans (le_max_right 1 C_f))
    rwa [card_edgeFinset_partitionGraph hss, hcard] at h1
  calc ∑ π ∈ noncrossingPairingFinset (2 * n), ierHomDensity (partitionGraph π) f μ_w
      ≤ ∑ _π ∈ noncrossingPairingFinset (2 * n), (max 1 C_f) ^ n := sum_le_sum hterm
    _ = (#(noncrossingPairingFinset (2 * n)) : ℝ) * (max 1 C_f) ^ n := by
        rw [sum_const, nsmul_eq_mul]
    _ = (_root_.catalan n : ℝ) * (max 1 C_f) ^ n := by rw [card_noncrossingPairingFinset]
    _ ≤ (4 : ℝ) ^ n * (max 1 C_f) ^ n := by
        gcongr; exact_mod_cast Nat.catalan_le_four_pow n
    _ = (4 * max 1 C_f) ^ n := by rw [← mul_pow]

/-- Carleman condition for `denseMomentSeq f μ_w`. -/
theorem satisfiesCarlemanSeries_denseMomentSeq {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (denseMomentSeq f μ_w (2 * n))) := by
  obtain ⟨C_f, _, hCf⟩ := hf.exists_pos_bound
  let M : ℝ := max 1 C_f
  let A : ℝ := 2 * Real.sqrt M
  have hA : 0 < A := by positivity
  refine satisfiesCarlemanSeries_of_le_pow hA fun n hn ↦ ?_
  have hnn : 0 ≤ denseMomentSeq f μ_w (2 * n) := by
    rw [denseMomentSeq_two_mul]
    exact sum_nonneg fun π _ ↦ ierHomDensity_nonneg _ hf hμ
  have hsq : A ^ 2 = 4 * M := by
    dsimp only [A]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨hnn, (denseMomentSeq_two_mul_le hf hμ hCf n).trans ?_⟩
  calc (4 * M) ^ n = (A ^ 2) ^ n := by rw [hsq]
    _ = A ^ (2 * n) := by rw [← pow_mul, mul_comm 2 n]
    _ ≤ (A * (n : ℝ)) ^ (2 * n) := by
        refine pow_le_pow_left₀ (by positivity) ?_ (2 * n)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact le_mul_of_one_le_right hA.le hn1

/-- Hankel positive semidefiniteness of `denseMomentSeq f μ_w`. -/
theorem isHankelPosSemidef_denseMomentSeq {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    IsHankelPosSemidef (denseMomentSeq f μ_w) := by
  let w : ℕ → ℕ → ℝ := quantileWeightArray μ_w
  have hw : HasLimitingWeightLaw w μ_w := hasLimitingWeightLaw_quantileWeightArray hμ
  let ε : ℕ → ℝ := fun N ↦ (Real.sqrt (N : ℝ))⁻¹
  have hε : IsDenseScaling ε := by
    rw [isDenseScaling_def]
    refine ⟨fun N ↦ by positivity, tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
    refine (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hs_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    calc Real.sqrt (N : ℝ)
        = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹ := by
          field_simp [hs_ne]
      _ = (N : ℝ) * ε N := by rw [Real.mul_self_sqrt hN_pos.le]
  let P : ∀ N, Measure (canonicalBernoulliSpace N) :=
    fun N ↦ canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε N) f (w N) i.val j.val
  have hM : IsIERAdjacencyEnsemble P canonicalBernoulliMatrix ε f w :=
    isIERAdjacencyEnsemble_canonical hf fun N i ↦ quantileWeightArray_nonneg μ_w N i.val
  exact isHankelPosSemidef_of_tendsto_canonical
    (fun N ↦ isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)))
    (fun N ω ↦ isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω))
    (fun k ↦ tendsto_expected_moment_zeroDiag_centered_denseScaledAdj hε hf hw hM k)

/-! ### 2. Limiting spectral distributions `sparseLSD` and `denseLSD` -/

private noncomputable def chooseMomentMeasure {m : ℕ → ℝ} (hm0 : m 0 = 1)
    (hhankel : IsHankelPosSemidef m)
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (m (2 * n)))) :
    ProbabilityMeasure ℝ :=
  Classical.choose
    (existsUnique_probabilityMeasure_of_isHankelPosSemidef_carleman hm0 hhankel hcarl)

private lemma chooseMomentMeasure_spec {m : ℕ → ℝ} (hm0 : m 0 = 1)
    (hhankel : IsHankelPosSemidef m)
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (m (2 * n)))) :
    ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k)
        (chooseMomentMeasure hm0 hhankel hcarl : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(chooseMomentMeasure hm0 hhankel hcarl : Measure ℝ) = m k :=
  (Classical.choose_spec
    (existsUnique_probabilityMeasure_of_isHankelPosSemidef_carleman hm0 hhankel hcarl)).1

/-- Limiting spectral probability distribution `μ_λ` in the sparse inhomogeneous Erdős–Rényi
regime. -/
def sparseLSD (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) : ProbabilityMeasure ℝ :=
  let _ := Classical.propDecidable
  if h : IsIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧ 0 < lam then
    chooseMomentMeasure (sparseMomentSeq_zero f μ_w lam)
      (isHankelPosSemidef_sparseMomentSeq h.1 h.2.1 h.2.2)
      (satisfiesCarlemanSeries_sparseMomentSeq h.1 h.2.1 h.2.2)
  else ⟨Measure.dirac 0, inferInstance⟩

private lemma sparseLSD_spec {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (sparseLSD f μ_w lam : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(sparseLSD f μ_w lam : Measure ℝ) = sparseMomentSeq f μ_w lam k := by
  have hcond : IsIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧ 0 < lam := ⟨hf, hμ, hlam⟩
  have hdef : sparseLSD f μ_w lam = chooseMomentMeasure (sparseMomentSeq_zero f μ_w lam)
      (isHankelPosSemidef_sparseMomentSeq hf hμ hlam)
      (satisfiesCarlemanSeries_sparseMomentSeq hf hμ hlam) := by
    dsimp only [sparseLSD]
    exact dite_eq_left_of_eq_true (eq_true hcond)
  rw [hdef]
  exact chooseMomentMeasure_spec (sparseMomentSeq_zero f μ_w lam)
    (isHankelPosSemidef_sparseMomentSeq hf hμ hlam)
    (satisfiesCarlemanSeries_sparseMomentSeq hf hμ hlam)

/-- Every monomial `x ↦ x ^ k` is integrable under `sparseLSD f μ_w lam`. -/
theorem integrable_pow_sparseLSD {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (sparseLSD f μ_w lam : Measure ℝ) :=
  (sparseLSD_spec hf hμ hlam k).1

/-- The `k`-th moment of `sparseLSD f μ_w lam` equals `sparseMomentSeq f μ_w lam k`. -/
theorem integral_pow_sparseLSD {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(sparseLSD f μ_w lam : Measure ℝ) = sparseMomentSeq f μ_w lam k :=
  (sparseLSD_spec hf hμ hlam k).2

/-- Moment determinacy of `sparseLSD f μ_w lam`. -/
theorem isMomentDeterminate_sparseLSD {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    IsMomentDeterminate (sparseLSD f μ_w lam) := by
  refine isMomentDeterminate_of_carleman (integrable_pow_sparseLSD hf hμ hlam) ?_
  simpa only [integral_pow_sparseLSD hf hμ hlam] using
    satisfiesCarlemanSeries_sparseMomentSeq hf hμ hlam

/-- Uniqueness characterization of `sparseLSD f μ_w lam` by its moments. -/
theorem eq_sparseLSD_of_forall_integral_pow_eq {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {lam : ℝ} (hlam : 0 < lam) {ν : ProbabilityMeasure ℝ}
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = sparseMomentSeq f μ_w lam k) :
    ν = sparseLSD f μ_w lam :=
  (isMomentDeterminate_sparseLSD hf hμ hlam).eq_of_forall_integral_pow_eq fun k ↦
    ⟨(hν k).1, (hν k).2.trans (integral_pow_sparseLSD hf hμ hlam k).symm⟩

/-- Limiting spectral probability distribution `μ_f` in the dense inhomogeneous Erdős–Rényi
regime. -/
def denseLSD (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  let _ := Classical.propDecidable
  if h : IsIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 then
    chooseMomentMeasure (denseMomentSeq_zero f μ_w)
      (isHankelPosSemidef_denseMomentSeq h.1 h.2)
      (satisfiesCarlemanSeries_denseMomentSeq h.1 h.2)
  else ⟨Measure.dirac 0, inferInstance⟩

private lemma denseLSD_spec {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (denseLSD f μ_w : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(denseLSD f μ_w : Measure ℝ) = denseMomentSeq f μ_w k := by
  have hcond : IsIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 := ⟨hf, hμ⟩
  have hdef : denseLSD f μ_w = chooseMomentMeasure (denseMomentSeq_zero f μ_w)
      (isHankelPosSemidef_denseMomentSeq hf hμ)
      (satisfiesCarlemanSeries_denseMomentSeq hf hμ) := by
    dsimp only [denseLSD]
    exact dite_eq_left_of_eq_true (eq_true hcond)
  rw [hdef]
  exact chooseMomentMeasure_spec (denseMomentSeq_zero f μ_w)
    (isHankelPosSemidef_denseMomentSeq hf hμ)
    (satisfiesCarlemanSeries_denseMomentSeq hf hμ)

/-- Every monomial `x ↦ x ^ k` is integrable under `denseLSD f μ_w`. -/
theorem integrable_pow_denseLSD {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (denseLSD f μ_w : Measure ℝ) :=
  (denseLSD_spec hf hμ k).1

/-- The `k`-th moment of `denseLSD f μ_w` equals `denseMomentSeq f μ_w k`. -/
theorem integral_pow_denseLSD {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(denseLSD f μ_w : Measure ℝ) = denseMomentSeq f μ_w k :=
  (denseLSD_spec hf hμ k).2

/-- Compact support bound: `denseLSD f μ_w` is concentrated on `[-2 √(max 1 C_f), 2 √(max 1 C_f)]`.
-/
theorem denseLSD_support_subset_Icc {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {C_f : ℝ} (hCf : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) :
    (denseLSD f μ_w : Measure ℝ)
      (Set.Icc (-(2 * Real.sqrt (max 1 C_f))) (2 * Real.sqrt (max 1 C_f)))ᶜ = 0 := by
  let M : ℝ := max 1 C_f
  let R : ℝ := 2 * Real.sqrt M
  have hR_pos : 0 < R := by positivity
  have hR_sq : R ^ 2 = 4 * M := by
    dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  let μ : Measure ℝ := (denseLSD f μ_w : Measure ℝ)
  have hnull_m : ∀ m : ℕ, μ {x : ℝ | R + ((m : ℝ) + 1)⁻¹ ≤ |x|} = 0 := fun m ↦ by
    let r : ℝ := R + ((m : ℝ) + 1)⁻¹
    have hr_pos : 0 < r := by positivity
    have hR_lt_r : R < r := lt_add_of_pos_right R (by positivity)
    have hbound : ∀ n : ℕ, μ.real {x : ℝ | r ≤ |x|} ≤ (R / r) ^ (2 * n) := fun n ↦ by
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (f := fun x : ℝ ↦ x ^ (2 * n))
        (ae_of_all _ fun x ↦ by simp only [pow_mul]; exact pow_nonneg (sq_nonneg x) n)
        (integrable_pow_denseLSD hf hμ (2 * n)) (r ^ (2 * n))
      have hsub : {x : ℝ | r ≤ |x|} ⊆ {x : ℝ | r ^ (2 * n) ≤ x ^ (2 * n)} := fun x hx ↦ by
        simp only [mem_ofPred_eq] at hx ⊢
        rw [← (even_two_mul n).pow_abs x]
        exact pow_le_pow_left₀ hr_pos.le hx (2 * n)
      have hle_mom : r ^ (2 * n) * μ.real {x : ℝ | r ≤ |x|} ≤ R ^ (2 * n) := by
        calc r ^ (2 * n) * μ.real {x : ℝ | r ≤ |x|}
            ≤ r ^ (2 * n) * μ.real {x : ℝ | r ^ (2 * n) ≤ x ^ (2 * n)} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hr_pos.le _)
          _ ≤ ∫ x : ℝ, x ^ (2 * n) ∂μ := hmarkov
          _ = denseMomentSeq f μ_w (2 * n) := integral_pow_denseLSD hf hμ (2 * n)
          _ ≤ (4 * M) ^ n := denseMomentSeq_two_mul_le hf hμ hCf n
          _ = R ^ (2 * n) := by rw [← hR_sq, ← pow_mul, mul_comm 2 n]
      calc μ.real {x : ℝ | r ≤ |x|}
          = (r ^ (2 * n))⁻¹ * (r ^ (2 * n) * μ.real {x : ℝ | r ≤ |x|}) := by
            field_simp [hr_pos.ne']
        _ ≤ (r ^ (2 * n))⁻¹ * R ^ (2 * n) :=
            mul_le_mul_of_nonneg_left hle_mom (by positivity)
        _ = (R / r) ^ (2 * n) := by rw [div_pow, div_eq_inv_mul, mul_comm]
    have htend : Tendsto (fun n : ℕ ↦ (R / r) ^ (2 * n)) atTop (𝓝 0) := by
      have hlt : (R / r) ^ 2 < 1 := by
        have h1 : R / r < 1 := (div_lt_one hr_pos).mpr hR_lt_r
        nlinarith [div_nonneg hR_pos.le hr_pos.le]
      have heq : (fun n : ℕ ↦ (R / r) ^ (2 * n)) = fun n : ℕ ↦ ((R / r) ^ 2) ^ n := by
        ext n; rw [← pow_mul]
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hlt
    have hreal0 : μ.real {x : ℝ | r ≤ |x|} = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hbound n)
        measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal0
  have hunion : (Set.Icc (-R) R)ᶜ = ⋃ m : ℕ, {x : ℝ | R + ((m : ℝ) + 1)⁻¹ ≤ |x|} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    rw [← lt_neg (a := R), or_comm, ← lt_abs]
    refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ lt_of_lt_of_le (lt_add_of_pos_right R (by positivity)) hm⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    refine ⟨m, ?_⟩
    rw [one_div] at hm
    linarith
  rw [hunion]
  exact measure_iUnion_null hnull_m

/-- `denseLSD f μ_w` is concentrated on a compact subset of `ℝ`. -/
theorem exists_compact_support_denseLSD {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    ∃ K : Set ℝ, IsCompact K ∧ (denseLSD f μ_w : Measure ℝ) Kᶜ = 0 := by
  obtain ⟨C_f, _, hCf⟩ := hf.exists_pos_bound
  exact ⟨Set.Icc (-(2 * Real.sqrt (max 1 C_f))) (2 * Real.sqrt (max 1 C_f)),
    isCompact_Icc, denseLSD_support_subset_Icc hf hμ hCf⟩

/-- Moment determinacy of `denseLSD f μ_w`. -/
theorem isMomentDeterminate_denseLSD {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    IsMomentDeterminate (denseLSD f μ_w) := by
  obtain ⟨K, hK, hμK⟩ := exists_compact_support_denseLSD hf hμ
  exact isMomentDeterminate_of_isCompact_support hK hμK

/-- Uniqueness characterization of `denseLSD f μ_w` by its moments. -/
theorem eq_denseLSD_of_forall_integral_pow_eq {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {ν : ProbabilityMeasure ℝ}
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = denseMomentSeq f μ_w k) :
    ν = denseLSD f μ_w :=
  (isMomentDeterminate_denseLSD hf hμ).eq_of_forall_integral_pow_eq fun k ↦
    ⟨(hν k).1, (hν k).2.trans (integral_pow_denseLSD hf hμ k).symm⟩

/-! ### 3. Main method-of-moments theorems (Theorems 2.6, 2.1, Proposition 2.2(a), Remark 2.7) -/

private lemma tendstoSpectralDistributionInProb_of_tendstoInProb_moments
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} (hP : ∀ N, IsProbabilityMeasure (P N))
    {A : ∀ N, Ω N → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hA : ∀ N ω, (A N ω).IsHermitian)
    {μ : ProbabilityMeasure ℝ} (hdet : IsMomentDeterminate μ)
    (hmom : ∀ k : ℕ, ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {ω : Ω N |
        δ ≤ |∫ x : ℝ, x ^ k ∂((A N ω).spectralMeasure (hA N ω) : Measure ℝ) -
          ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)|}) atTop (𝓝 0)) :
    TendstoSpectralDistributionInProb P A hA (μ : Measure ℝ) := by
  rw [tendstoSpectralDistributionInProb_iff]
  intro g ε₀ hε₀
  simp_rw [Measure.real_def]
  exact tendsto_prob_integral_of_tendsto_moments_in_prob P
    (fun N ω ↦ (A N ω).spectralMeasure (hA N ω)) hdet
    (fun k ↦ Eventually.of_forall fun N ω ↦ integrable_pow_spectralMeasure _ _ k)
    (fun k _ δ hδ ↦ by simpa only [Measure.real_def] using hmom k hδ)
    g hε₀

/-- Theorem 2.6(a) (`\label{pap1-momenttheorem}`): weak convergence in probability of the
empirical spectral distribution of `sparseScaledAdj lam (M (N + 1) ω)` to `sparseLSD f μ_w lam`.
-/
theorem tendstoSpectralDistributionInProb_sparseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
      (fun N ω ↦ sparseScaledAdj lam (M (N + 1) ω))
      (fun N ω ↦ hM.isHermitian_sparseScaledAdj lam (N + 1) ω)
      (sparseLSD f μ_w lam : Measure ℝ) := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  have hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0 := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  refine tendstoSpectralDistributionInProb_of_tendstoInProb_moments
    (fun N ↦ isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)))
    (fun N ω ↦ hM.isHermitian_sparseScaledAdj lam (N + 1) ω)
    (isMomentDeterminate_sparseLSD hf hμ hlam) fun k {δ} hδ ↦ ?_
  rw [integral_pow_sparseLSD hf hμ hlam k]
  exact tendstoInProb_normalizedTrace_sparseScaledAdj hε hf hw hM k hδ

/-- Theorem 2.6(a) for zero-diagonal sparse scaled adjacency matrices
`zeroDiag (sparseScaledAdj lam (M (N + 1) ω))`. -/
theorem tendstoSpectralDistributionInProb_zeroDiag_sparseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} (hε : IsSparseScaling ε lam)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
      (fun N ω ↦ zeroDiag (sparseScaledAdj lam (M (N + 1) ω)))
      (fun N ω ↦ isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω))
      (sparseLSD f μ_w lam : Measure ℝ) :=
  (tendstoSpectralDistributionInProb_zeroDiag_sparseScaledAdj_iff hf hε hw hM).mpr
    (tendstoSpectralDistributionInProb_sparseScaledAdj hε hf hw hM)

/-- Theorem 2.6(b) (`\label{pap1-momenttheorem}`): as `lam → ∞`, `sparseLSD f μ_w lam` converges
weakly to `denseLSD f μ_w`. -/
theorem tendsto_sparseLSD_atTop {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun lam : ℝ ↦ sparseLSD f μ_w lam) atTop (𝓝 (denseLSD f μ_w)) := by
  rw [tendsto_probabilityMeasure_iff_tendsto_levyDist_zero]
  let g : ℝ → ℝ := fun lam ↦ levyDist (sparseLSD f μ_w lam : Measure ℝ) (denseLSD f μ_w : Measure ℝ)
  change Tendsto g atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ lam : ℝ, max 1 (n : ℝ) ≤ lam ∧ ε ≤ g lam := fun n ↦ by
    obtain ⟨lam, hlam, hge⟩ := hno (max 1 (n : ℝ))
    refine ⟨lam, hlam, ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (levyDist_nonneg _ _)] at hge
  choose lams hlams_ge hlams_eps using hseq
  have hlams_pos : ∀ n : ℕ, 0 < lams n := fun n ↦
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 (n : ℝ)).trans (hlams_ge n))
  have hlams_top : Tendsto lams atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right 1 (n : ℝ)).trans (hlams_ge n))
      tendsto_natCast_atTop_atTop
  have hweak : Tendsto (fun n : ℕ ↦ sparseLSD f μ_w (lams n)) atTop (𝓝 (denseLSD f μ_w)) := by
    refine tendsto_of_tendsto_integral_pow_of_isMomentDeterminate
      (isMomentDeterminate_denseLSD hf hμ)
      (fun k ↦ Eventually.of_forall fun n ↦ integrable_pow_sparseLSD hf hμ (hlams_pos n) k)
      fun k ↦ ?_
    have heq : (fun n : ℕ ↦ ∫ x : ℝ, x ^ k ∂(sparseLSD f μ_w (lams n) : Measure ℝ)) =
        fun n : ℕ ↦ sparseMomentSeq f μ_w (lams n) k :=
      funext fun n ↦ integral_pow_sparseLSD hf hμ (hlams_pos n) k
    rw [heq, integral_pow_denseLSD hf hμ k]
    exact (tendsto_sparseMomentSeq_atTop f μ_w k).comp hlams_top
  have hlevy0 : Tendsto (fun n : ℕ ↦ g (lams n)) atTop (𝓝 0) :=
    tendsto_probabilityMeasure_iff_tendsto_levyDist_zero.mp hweak
  obtain ⟨n, hn⟩ := (hlevy0.eventually (gt_mem_nhds hε)).exists
  exact hn.not_ge (hlams_eps n)

/-- Theorem 2.1 (`\label{theorem:dense}`) for centered zero-diagonal dense scaled adjacency
matrices. -/
theorem tendstoSpectralDistributionInProb_zeroDiag_centered_denseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} (hε : IsDenseScaling ε)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
      (fun N ω ↦ zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
        (M (N + 1) ω - Matrix.of fun i j ↦
          ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val)))
      (fun N ω ↦ isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω))
      (denseLSD f μ_w : Measure ℝ) := by
  have hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0 := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  refine tendstoSpectralDistributionInProb_of_tendstoInProb_moments
    (fun N ↦ isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)))
    (fun N ω ↦ isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω))
    (isMomentDeterminate_denseLSD hf hμ) fun k {δ} hδ ↦ ?_
  rw [integral_pow_denseLSD hf hμ k]
  exact tendstoInProb_normalizedTrace_zeroDiag_centered_denseScaledAdj hε hf hw hM k hδ

/-- Theorem 2.1 (`\label{theorem:dense}`): weak convergence in probability of the empirical
spectral distribution of `denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω)` to
`denseLSD f μ_w`. -/
theorem tendstoSpectralDistributionInProb_denseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} (hε : IsDenseScaling ε)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
      (fun N ω ↦ denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω))
      (fun N ω ↦ hM.isHermitian_denseScaledAdj (N + 1) ω)
      (denseLSD f μ_w : Measure ℝ) :=
  (tendstoSpectralDistributionInProb_zeroDiag_centered_denseScaledAdj_iff hf hε hw hM).mp
    (tendstoSpectralDistributionInProb_zeroDiag_centered_denseScaledAdj hε hf hw hM)

/-- Proposition 2.2(a) (`\label{moments:zhu}`), odd moments: all odd moments of `denseLSD f μ_w`
vanish. -/
theorem integral_pow_two_mul_add_one_denseLSD {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) ∂(denseLSD f μ_w : Measure ℝ) = 0 := by
  rw [integral_pow_denseLSD hf hμ, denseMomentSeq_of_odd f μ_w ⟨k, rfl⟩]

/-- Noncrossing-pairing representation of the even moments of `denseLSD f μ_w`. -/
theorem integral_pow_two_mul_denseLSD_eq_noncrossing {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂(denseLSD f μ_w : Measure ℝ) =
      ∑ π ∈ noncrossingPairingFinset (2 * k), ierHomDensity (partitionGraph π) f μ_w := by
  rw [integral_pow_denseLSD hf hμ, denseMomentSeq_two_mul]

/-- Proposition 2.2(a) (`\label{moments:zhu}`), even moments: `∫ x^{2k} dμ_f` equals the sum of
homomorphism densities `ierHomDensity` over all rooted planar trees (closed tree walks of
semilength `k`). -/
theorem integral_pow_two_mul_denseLSD_eq_closedTreeWalk {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂(denseLSD f μ_w : Measure ℝ) =
      ∑' τ : TauCeti.TreeWalk.ClosedTreeWalk k, ierHomDensity (closedTreeWalkGraph τ) f μ_w := by
  let _ : Fintype (TauCeti.TreeWalk.ClosedTreeWalk k) :=
    Fintype.ofEquiv _ (noncrossingPairingEquivClosedTreeWalk k)
  rw [tsum_fintype, ← Equiv.sum_comp (noncrossingPairingEquivClosedTreeWalk k),
    integral_pow_two_mul_denseLSD_eq_noncrossing hf hμ k, ← Finset.sum_coe_sort]
  cases k with
  | zero =>
    have hgraph0 : ∀ τ : TauCeti.TreeWalk.ClosedTreeWalk 0, closedTreeWalkGraph τ = ⊥ := fun τ ↦ by
      ext u v
      simp only [closedTreeWalkGraph_adj, SimpleGraph.bot_adj, mul_zero]
      exact ⟨fun ⟨_, j, hj, _⟩ ↦ absurd hj (Nat.not_lt_zero j), False.elim⟩
    have hsum_lhs : (∑ π : noncrossingPairingFinset (2 * 0),
        ierHomDensity (partitionGraph π.1) f μ_w) = 1 := by
      rw [Finset.sum_coe_sort (noncrossingPairingFinset (2 * 0))
          (fun π ↦ ierHomDensity (partitionGraph π) f μ_w),
        ← integral_pow_two_mul_denseLSD_eq_noncrossing hf hμ 0, mul_zero,
        integral_pow_denseLSD hf hμ 0, denseMomentSeq_zero f μ_w]
    have hsum_rhs : (∑ π : noncrossingPairingFinset (2 * 0),
        ierHomDensity (closedTreeWalkGraph (noncrossingPairingEquivClosedTreeWalk 0 π)) f μ_w) =
        1 := by
      simp_rw [hgraph0, ierHomDensity_bot]
      simp [card_noncrossingPairingFinset 0, catalan_zero]
    exact hsum_lhs.trans hsum_rhs.symm
  | succ m =>
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    exact ierHomDensity_congr_equiv (partitionGraphIsoClosedTreeWalkGraph (Nat.succ_pos m) π) f μ_w

/-- Remark 2.7: the second moment of `sparseLSD f μ_w lam` equals
`∫ x, ∫ y, f x y dμ_w(y) dμ_w(x)`. -/
theorem integral_pow_two_sparseLSD {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ, x ^ 2 ∂(sparseLSD f μ_w lam : Measure ℝ) =
      ∫ x, ∫ y, f x y ∂(μ_w : Measure ℝ) ∂(μ_w : Measure ℝ) :=
  (integral_pow_sparseLSD hf hμ hlam 2).trans (sparseMomentSeq_two hf hμ lam)

end Papers.arxiv_2312_02805

end
