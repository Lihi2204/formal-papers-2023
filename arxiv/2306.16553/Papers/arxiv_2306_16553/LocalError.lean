module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Papers.arxiv_2306_16553.LinearSetup

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Micro-Scale Local Approximation Error Bounds

This module proves the micro-scale local error estimates of Theorem 3.1 (`\label{theo-loc}`) and
Appendix A.1 (`\label{proof:theo-loc}`) for `arXiv:2306.16553v1` under standard Lean axioms,
covering common $M$-sample surveys, independent $M$-sample surveys, and the McKean--Vlasov
approximation. Canonical $K = 3$ counterexamples to the unadjusted $1 / 2$ factor are provided in
`Papers.«arxiv-2306.16553».Section3Counterexamples`.

## Main declarations

* `Papers.«arxiv-2306.16553».sum_mul_one_sub_le_one_of_mem_communitySimplex`,
  `Papers.«arxiv-2306.16553».sum_mul_one_sub_fin_one_le_quarter`,
  `Papers.«arxiv-2306.16553».sum_mul_one_sub_le_of_two_le`: sharp quadratic sum bounds on
  `communitySimplex K` ($1 / 4$ for $K = 1$ and $(K - 1) / K \le 1$ for $K \ge 2$).
* `Papers.«arxiv-2306.16553».integral_sq_sampleMean_sub_mean_eq`,
  `Papers.«arxiv-2306.16553».integral_sq_sampleMean_sub_mean_le`: exact finite-population
  without-replacement (hypergeometric) second-moment identity and universal $p(1 - p)/M$ bound.
* `Papers.«arxiv-2306.16553».indepFun_single_prefix_bg`: independence of a fresh coordinate from a
  finite prefix together with a jointly independent background random variable.
* `Papers.«arxiv-2306.16553».localError_commonSampleApprox_le`,
  `Papers.«arxiv-2306.16553».localError_commonSampleApprox_le_of_two_le`,
  `Papers.«arxiv-2306.16553».localError_commonSampleApprox_one_le`,
  `Papers.«arxiv-2306.16553».localError_indepSampleApprox_le`,
  `Papers.«arxiv-2306.16553».localError_indepSampleApprox_le_of_two_le`,
  `Papers.«arxiv-2306.16553».localError_indepSampleApprox_one_le`: repaired general-$K$, sharp
  $K \ge 2$, and exact $K = 1$ local error bounds for common and independent $M$-sample
  approximations.
* `Papers.«arxiv-2306.16553».integral_sum_sq_mkvPublicOpinion_sub_empirical_eq`,
  `Papers.«arxiv-2306.16553».localError_mkvApprox_le`,
  `Papers.«arxiv-2306.16553».localError_mkvApprox_le_of_two_le`,
  `Papers.«arxiv-2306.16553».localError_mkvApprox_one_le`: exact community $L^2$ variance identity
  and local error bounds for the McKean--Vlasov approximation.

## Source correspondence

* Subsection 3.1, Theorem 3.1 (`\label{theo-loc}`, lines 711--730) and Appendix A.1
  (`\label{proof:theo-loc}`, lines 1853--1938).

## Formalization notes

* In `arXiv:2306.16553v1`, Theorem 3.1 (lines 721, 725) and Appendix A.1 (lines 1903, 1909, 1928,
  1935) equate the sum of $K$ community variances with the variance of the total sum, omitting the
  negative cross-covariances between distinct community indicators and bounding
  $\sum_{k=1}^K p_k(1 - p_k)$ on $\mathcal{S}_K$ by $1 / 4$ instead of $(K - 1) / K$ for
  $K \ge 2$. Both the exact $K = 1$ bound with factor $1 / 2$ and the sharp repaired
  multi-community bounds with $\sqrt{K - 1}$ and $\sqrt{K}$ are proved below; the matching $K = 3$
  counterexamples are proved in `Section3Counterexamples.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### Simplex quadratic sum bounds -/

section SimplexQuadraticBounds

/-- On `communitySimplex K`, the sum $\sum_{k=1}^K p_k (1 - p_k)$ is at most `1`. -/
theorem sum_mul_one_sub_le_one_of_mem_communitySimplex {K : ℕ} {p : Fin K → ℝ}
    (hp : p ∈ communitySimplex K) : ∑ k : Fin K, p k * (1 - p k) ≤ 1 := by
  calc ∑ k : Fin K, p k * (1 - p k) ≤ ∑ k : Fin K, p k * 1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by linarith [hp.1 k]) (hp.1 k)
    _ ≤ 1 := by simpa using hp.2

/-- For $K = 1$, $\sum_{k \in \mathrm{Fin}\,1} p_k (1 - p_k) \le 1 / 4$ for every vector `p`. -/
theorem sum_mul_one_sub_fin_one_le_quarter (p : Fin 1 → ℝ) :
    ∑ k : Fin 1, p k * (1 - p k) ≤ 1 / 4 := by
  rw [Fin.sum_univ_one]; nlinarith [sq_nonneg (p 0 - 1 / 2)]

/-- For $K \ge 2$ and $p \in \mathcal{S}_K$, the quadratic sum $\sum_{k=1}^K p_k (1 - p_k)$ is at
most $(K - 1) / K$. -/
theorem sum_mul_one_sub_le_of_two_le {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ}
    (hp : p ∈ communitySimplex K) :
    ∑ k : Fin K, p k * (1 - p k) ≤ ((K : ℝ) - 1) / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  let s : ℝ := ∑ k : Fin K, p k
  have hs_le : s ≤ 1 := hp.2
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ hp.1 k
  have hcs : s ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, p k ^ 2 := by
    have h1 := communityL1Norm_le_sqrt_mul_sqrt_sum_sq p
    rw [communityL1Norm_def, Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hp.1 k)] at h1
    have hsq := pow_le_pow_left₀ hs_nn h1 2
    rwa [mul_pow, Real.sq_sqrt hK_pos.le,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (p k))] at hsq
  have hexp : ∑ k : Fin K, p k * (1 - p k) = s - ∑ k : Fin K, p k ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, le_div_iff₀ hK_pos]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs_le) (show (0 : ℝ) ≤ (K : ℝ) - 1 - s by linarith)]

private lemma sqrt_mul_sqrt_sub_div_eq {K : ℕ} (hK : 2 ≤ K) (d : ℝ) :
    Real.sqrt K * Real.sqrt ((((K : ℝ) - 1) / (K : ℝ)) / d) =
      Real.sqrt ((K : ℝ) - 1) / Real.sqrt d := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  rw [div_div, Real.sqrt_div hK1_nn, Real.sqrt_mul hK_pos.le,
    mul_div_assoc', mul_div_mul_left _ _ (Real.sqrt_pos.mpr hK_pos).ne']

private lemma sqrt_one_mul_sqrt_quarter_div_eq (d : ℝ) :
    Real.sqrt ((1 : ℕ) : ℝ) * Real.sqrt ((1 / 4 : ℝ) / d) = 1 / (2 * Real.sqrt d) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Nat.cast_one, Real.sqrt_one, one_mul, div_div, Real.sqrt_div zero_le_one,
    Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]

end SimplexQuadraticBounds

/-! ### Hypergeometric / without-replacement second-moment lemmas -/

section HypergeometricMoments

/-- Integration against the uniform probability measure on a nonempty finite set `A`. -/
lemma integral_uniformOn_finset {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Finset α} (hA : A.Nonempty) (f : α → ℝ) :
    ∫ x, f x ∂(uniformOn (A : Set α)) = (A.card : ℝ)⁻¹ * ∑ x ∈ A, f x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have _ : IsProbabilityMeasure (uniformOn (A : Set α)) :=
    isProbabilityMeasure_uniformOn A.finite_toSet (Finset.coe_nonempty.mpr hA)
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  have hmem (x : α) :
      (uniformOn (A : Set α)).real {x} = if x ∈ A then (A.card : ℝ)⁻¹ else 0 := by
    rw [measureReal_def, show ({x} : Set α) = (({x} : Finset α) : Set α) by simp,
      uniformOn_apply_finset]
    split_ifs with hx
    · rw [show A ∩ {x} = {x} by ext y; simp [hx]]; simp
    · rw [show A ∩ {x} = ∅ by ext y; simp [hx]]; simp
  simp_rw [hmem, smul_eq_mul, ite_mul, zero_mul, ← Finset.sum_filter,
    show Finset.univ.filter (· ∈ A) = A by ext x; simp]

/-- For `M ≤ N`, the family of `M`-element subsets of `Fin N` is nonempty. -/
lemma powersetCard_nonempty {N M : ℕ} (hMN : M ≤ N) :
    ((Finset.univ : Finset (Fin N)).powersetCard M).Nonempty := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (by simpa using hMN)
  exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩

private lemma sum_powersetCard_perm {N M : ℕ} (σ : Equiv.Perm (Fin N)) (f : Finset (Fin N) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard M, f (S.map σ.toEmbedding) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard M, f S := by
  refine Finset.sum_bij (fun S _ ↦ S.map σ.toEmbedding)
    (fun S hS ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hS).2⟩)
    (fun _ _ _ _ h ↦ by ext x; simpa using Finset.ext_iff.mp h (σ x))
    (fun T hT ↦ ⟨T.map σ.symm.toEmbedding, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hT).2⟩,
      by ext x; simp⟩) (fun _ _ ↦ rfl)

private lemma integral_mem_powersetCard {N M : ℕ} [NeZero N] (hMN : M ≤ N) (i : Fin N) :
    ∫ S, (if i ∈ S then (1 : ℝ) else 0)
        ∂(uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) =
      (M : ℝ) / (N : ℝ) := by
  let A := (Finset.univ : Finset (Fin N)).powersetCard M
  have hA : A.Nonempty := powersetCard_nonempty hMN
  rw [integral_uniformOn_finset hA]
  have hconst (j : Fin N) :
      (∑ S ∈ A, if j ∈ S then (1 : ℝ) else 0) = ∑ S ∈ A, if i ∈ S then (1 : ℝ) else 0 := by
    let σ : Equiv.Perm (Fin N) := Equiv.swap i j
    rw [← sum_powersetCard_perm σ]
    refine Finset.sum_congr rfl fun S _ ↦ if_ctx_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [Finset.mem_map_equiv, show σ.symm j = i by simp [σ, Equiv.swap_apply_right]]
  have htot : (N : ℝ) * (∑ S ∈ A, if i ∈ S then (1 : ℝ) else 0) = (A.card : ℝ) * (M : ℝ) := by
    rw [show (N : ℝ) * (∑ S ∈ A, if i ∈ S then (1 : ℝ) else 0) =
        ∑ j : Fin N, ∑ S ∈ A, if j ∈ S then (1 : ℝ) else 0 by
      simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul], Finset.sum_comm,
      show (∑ S ∈ A, ∑ j : Fin N, if j ∈ S then (1 : ℝ) else 0) = ∑ _S ∈ A, (M : ℝ) from
        Finset.sum_congr rfl fun S hS ↦ by simp [(Finset.mem_powersetCard.mp hS).2],
      Finset.sum_const, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  field_simp [hN0, hA0]; linarith

private lemma nat_cast_mul_sub_self (n : ℕ) : ((n * n - n : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with | zero => simp | succ m => rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring

private lemma integral_mem_pair_powersetCard {N M : ℕ} (hN2 : 2 ≤ N) (hMN : M ≤ N)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ S, (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0)
        ∂(uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) =
      ((M : ℝ) * ((M : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  let A := (Finset.univ : Finset (Fin N)).powersetCard M
  have hA : A.Nonempty := powersetCard_nonempty hMN
  rw [integral_uniformOn_finset hA]
  have hconst {i' j' : Fin N} (hij' : i' ≠ j') :
      (∑ S ∈ A, if i' ∈ S ∧ j' ∈ S then (1 : ℝ) else 0) =
        ∑ S ∈ A, if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0 := by
    let τ₁ : Equiv.Perm (Fin N) := Equiv.swap i i'
    let τ₂ : Equiv.Perm (Fin N) := Equiv.swap (τ₁ j) j'
    let σ : Equiv.Perm (Fin N) := τ₁.trans τ₂
    have hσi : σ i = i' := by
      have hτ₁i : τ₁ i = i' := Equiv.swap_apply_left i i'
      change τ₂ (τ₁ i) = i'; rw [hτ₁i]
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hij (τ₁.injective (hτ₁i.trans h))) hij'
    have hσj : σ j = j' := Equiv.swap_apply_left (τ₁ j) j'
    rw [← sum_powersetCard_perm σ]
    refine Finset.sum_congr rfl fun S _ ↦
      if_ctx_congr (and_congr (by rw [← hσi]; simp) (by rw [← hσj]; simp))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hcard_off : ((Finset.univ : Finset (Fin N)).offDiag.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_fin]; exact nat_cast_mul_sub_self N
  have htot : ((N : ℝ) * ((N : ℝ) - 1)) * (∑ S ∈ A, if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) =
      (A.card : ℝ) * ((M : ℝ) * ((M : ℝ) - 1)) := by
    rw [show ((N : ℝ) * ((N : ℝ) - 1)) * (∑ S ∈ A, if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) =
        ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
          ∑ S ∈ A, if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0 by
      rw [Finset.sum_congr rfl fun p hp ↦ hconst (Finset.mem_offDiag.mp hp).2.2,
        Finset.sum_const, nsmul_eq_mul, hcard_off], Finset.sum_comm,
      show (∑ S ∈ A, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
          if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) = ∑ _S ∈ A, (M : ℝ) * ((M : ℝ) - 1) from
        Finset.sum_congr rfl fun S hS ↦ by
          rw [← Finset.sum_filter, show ((Finset.univ : Finset (Fin N)).offDiag.filter
              fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) = S.offDiag by
                ext ⟨a, b⟩; simp [Finset.mem_offDiag]; tauto,
            Finset.sum_const, nsmul_eq_mul, mul_one, Finset.offDiag_card,
            (Finset.mem_powersetCard.mp hS).2]
          exact nat_cast_mul_sub_self M,
      Finset.sum_const, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  field_simp [hN0, hN1, hA0]; linarith

private lemma sum_subset_eq_sum_univ_mul_ite {N : ℕ} (S : Finset (Fin N)) (w : Fin N → ℝ) :
    ∑ i ∈ S, w i = ∑ i : Fin N, w i * (if i ∈ S then (1 : ℝ) else 0) := by
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

private lemma integral_sq_sampleMean_sub_mean_formula {N M : ℕ} (hN2 : 2 ≤ N)
    (hM1 : 1 ≤ M) (hMN : M ≤ N) (v : Fin N → ℝ) :
    let p : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v i
    let unifM := uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))
    ∫ S, ((M : ℝ)⁻¹ * (∑ i ∈ S, v i) - p) ^ 2 ∂unifM =
      (((N : ℝ) - (M : ℝ)) / ((M : ℝ) * (N : ℝ) * ((N : ℝ) - 1))) *
        ((∑ i : Fin N, v i ^ 2) - (N : ℝ) * p ^ 2) := by
  intro p unifM
  let _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure unifM := isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.coe_nonempty.mpr (powersetCard_nonempty hMN))
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hNp : ∑ i : Fin N, v i = (N : ℝ) * p := by dsimp only [p]; field_simp [hN0]
  have hmean : ∫ S, (M : ℝ)⁻¹ * (∑ i ∈ S, v i) ∂unifM = p := by
    simp_rw [sum_subset_eq_sum_univ_mul_ite _ v, integral_const_mul]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hterm (i : Fin N) : ∫ S, v i * (if i ∈ S then (1 : ℝ) else 0) ∂unifM =
        v i * ((M : ℝ) / (N : ℝ)) := by
      rw [integral_const_mul]; exact congrArg (v i * ·) (integral_mem_powersetCard hMN i)
    simp_rw [hterm, ← Finset.sum_mul, hNp]; field_simp [hM0, hN0]
  have hsq_exp (S : Finset (Fin N)) :
      ((M : ℝ)⁻¹ * (∑ i ∈ S, v i) - p) ^ 2 =
        (M : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, v i ^ 2 * (if i ∈ S then (1 : ℝ) else 0)) +
          ∑ q ∈ (Finset.univ : Finset (Fin N)).offDiag,
            (v q.1 * v q.2) * (if q.1 ∈ S ∧ q.2 ∈ S then (1 : ℝ) else 0)) -
          2 * p * ((M : ℝ)⁻¹ * ∑ i ∈ S, v i) + p ^ 2 := by
    have hsum_sq : (∑ i ∈ S, v i) ^ 2 =
        (∑ i : Fin N, v i ^ 2 * (if i ∈ S then (1 : ℝ) else 0)) +
          ∑ q ∈ (Finset.univ : Finset (Fin N)).offDiag,
            (v q.1 * v q.2) * (if q.1 ∈ S ∧ q.2 ∈ S then (1 : ℝ) else 0) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag S), Finset.sum_diag,
        show (∑ i ∈ S, v i * v i) = ∑ i ∈ S, v i ^ 2 from
          Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm, sum_subset_eq_sum_univ_mul_ite S]
      congr 1
      rw [show S.offDiag = (Finset.univ : Finset (Fin N)).offDiag.filter
          (fun q ↦ q.1 ∈ S ∧ q.2 ∈ S) by ext ⟨a, b⟩; simp [Finset.mem_offDiag]; tauto,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
    rw [sub_sq, mul_pow, hsum_sq]; ring
  simp_rw [hsq_exp]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, hmean, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_add Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hdiag (i : Fin N) :
      ∫ S, v i ^ 2 * (if i ∈ S then (1 : ℝ) else 0) ∂unifM = v i ^ 2 * ((M : ℝ) / (N : ℝ)) := by
    rw [integral_const_mul]; exact congrArg (v i ^ 2 * ·) (integral_mem_powersetCard hMN i)
  have hoff : ∀ q ∈ (Finset.univ : Finset (Fin N)).offDiag,
      ∫ S, (v q.1 * v q.2) * (if q.1 ∈ S ∧ q.2 ∈ S then (1 : ℝ) else 0) ∂unifM =
        (v q.1 * v q.2) * (((M : ℝ) * ((M : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) := fun q hq ↦ by
    rw [integral_const_mul]
    exact congrArg ((v q.1 * v q.2) * ·)
      (integral_mem_pair_powersetCard hN2 hMN (Finset.mem_offDiag.mp hq).2.2)
  simp_rw [hdiag]; rw [Finset.sum_congr rfl hoff, ← Finset.sum_mul, ← Finset.sum_mul]
  have hoff_sum : ∑ q ∈ (Finset.univ : Finset (Fin N)).offDiag, v q.1 * v q.2 =
      ((N : ℝ) * p) ^ 2 - ∑ i : Fin N, v i ^ 2 := by
    have htot_sq : (∑ i : Fin N, v i) ^ 2 = (∑ i : Fin N, v i ^ 2) +
        ∑ q ∈ (Finset.univ : Finset (Fin N)).offDiag, v q.1 * v q.2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ), Finset.sum_diag]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm
    rw [← hNp, htot_sq]; ring
  rw [hoff_sum]; field_simp [hM0, hN0, hN1]; ring

/-- Exact without-replacement (hypergeometric) second-moment identity: for $N \ge 2$,
$1 \le M \le N$, and any $\{0, 1\}$-valued vector `v : Fin N → ℝ` with mean `p`, the mean squared
deviation of the uniform $M$-sample average equals $p (1 - p) \frac{N - M}{N - 1} / M$. -/
theorem integral_sq_sampleMean_sub_mean_eq {N M : ℕ} (hN2 : 2 ≤ N)
    (hM1 : 1 ≤ M) (hMN : M ≤ N) {v : Fin N → ℝ} (hv : ∀ i, v i = 0 ∨ v i = 1) :
    let p : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v i
    let unifM := uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))
    ∫ S, ((M : ℝ)⁻¹ * (∑ i ∈ S, v i) - p) ^ 2 ∂unifM =
      p * (1 - p) * (((N : ℝ) - (M : ℝ)) / ((N : ℝ) - 1)) / (M : ℝ) := by
  intro p unifM
  have hform := integral_sq_sampleMean_sub_mean_formula hN2 hM1 hMN v
  dsimp only at hform; change ∫ S, ((M : ℝ)⁻¹ * (∑ i ∈ S, v i) - p) ^ 2 ∂unifM = _
  rw [show (N : ℝ)⁻¹ * (∑ i : Fin N, v i) = p from rfl] at hform; rw [hform]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hv_sq : ∑ i : Fin N, v i ^ 2 = (N : ℝ) * p := by
    rw [show (∑ i : Fin N, v i ^ 2) = ∑ i : Fin N, v i from
      Finset.sum_congr rfl fun i _ ↦ by rcases hv i with h | h <;> simp [h]]
    dsimp only [p]; field_simp [hN0]
  rw [hv_sq]; field_simp [hM0, hN1]

/-- Universal without-replacement variance bound: for all $N \ge 1$, $1 \le M \le N$, and any
$[0, 1]$-valued vector `v : Fin N → ℝ` with mean `p`, the mean squared deviation of the uniform
$M$-sample average is at most $p (1 - p) / M$. -/
theorem integral_sq_sampleMean_sub_mean_le {N M : ℕ} [NeZero N]
    (hM1 : 1 ≤ M) (hMN : M ≤ N) {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    let p : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v i
    let unifM := uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))
    ∫ S, ((M : ℝ)⁻¹ * (∑ i ∈ S, v i) - p) ^ 2 ∂unifM ≤ p * (1 - p) / (M : ℝ) := by
  intro p unifM
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp0 : 0 ≤ p := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (hv i).1)
  have hp1 : p ≤ 1 := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hv i).2)
    (by positivity)).trans_eq (by simp [inv_mul_cancel₀ hN0])
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  by_cases hN2 : 2 ≤ N
  · have hform := integral_sq_sampleMean_sub_mean_formula hN2 hM1 hMN v
    dsimp only at hform; change ∫ S, ((M : ℝ)⁻¹ * (∑ i ∈ S, v i) - p) ^ 2 ∂unifM ≤ _
    rw [show (N : ℝ)⁻¹ * (∑ i : Fin N, v i) = p from rfl] at hform; rw [hform]
    have hv_sq_le : ∑ i : Fin N, v i ^ 2 ≤ (N : ℝ) * p := by
      have hNp : (N : ℝ) * p = ∑ i : Fin N, v i := by dsimp only [p]; field_simp [hN0]
      rw [hNp]; exact Finset.sum_le_sum fun i _ ↦ by nlinarith [(hv i).1, (hv i).2]
    have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hNM_nn : 0 ≤ (N : ℝ) - (M : ℝ) := sub_nonneg.mpr (by exact_mod_cast hMN)
    calc (((N : ℝ) - (M : ℝ)) / ((M : ℝ) * (N : ℝ) * ((N : ℝ) - 1))) *
            ((∑ i : Fin N, v i ^ 2) - (N : ℝ) * p ^ 2)
        ≤ (((N : ℝ) - (M : ℝ)) / ((M : ℝ) * (N : ℝ) * ((N : ℝ) - 1))) *
            ((N : ℝ) * p - (N : ℝ) * p ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hNM_nn (by positivity))
      _ = p * (1 - p) * (((N : ℝ) - (M : ℝ)) / ((N : ℝ) - 1)) / (M : ℝ) := by
          have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hM_pos.ne', hN0, hN1]
      _ ≤ p * (1 - p) * 1 / (M : ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            (mul_nonneg hp0 (by linarith))) hM_pos.le
      _ = p * (1 - p) / (M : ℝ) := by ring
  · have hN1_eq : N = 1 := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
    have hM1_eq : M = 1 := by omega
    subst hN1_eq; subst hM1_eq
    rw [integral_uniformOn_finset (powersetCard_nonempty le_rfl)]
    rw [Finset.sum_eq_zero fun S hS ↦ by
      have hSu : S = Finset.univ := Finset.eq_of_subset_of_card_le
        (Finset.mem_powersetCard.mp hS).1 (by simp [(Finset.mem_powersetCard.mp hS).2])
      subst hSu; dsimp only [p]; simp, mul_zero]
    exact div_nonneg (mul_nonneg hp0 (by linarith)) (by norm_num)

end HypergeometricMoments

/-! ### Independence helpers and sample-based local error bounds -/

section SampleLocalErrorBounds

/-- If an indexed family `Y` is mutually independent and jointly independent of a background
variable `Z`, then any coordinate `Y i` outside a finite index set `s` is independent of
`((Y j)_{j ∈ s}, Z)`. -/
theorem indepFun_single_prefix_bg {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → Ω → α} (hYm : ∀ j, Measurable (Y j)) (hYi : iIndepFun Y P)
    {Z : Ω → β} (hZm : Measurable Z) (hYZ : IndepFun (fun ω j ↦ Y j ω) Z P)
    (s : Finset ι) {i : ι} (hi : i ∉ s) :
    IndepFun (Y i) (fun ω ↦ (fun j : s ↦ Y j.1 ω, Z ω)) P := by
  classical
  let Yall : Ω → ι → α := fun ω j ↦ Y j ω
  have hmY : Measurable Yall := measurable_pi_iff.mpr hYm
  let μY := P.map Yall; let μZ := P.map Z
  have hind_s : IndepFun (Y i) (fun ω (j : s) ↦ Y j.1 ω) P := by
    simpa [Function.comp_def] using
      (hYi.indepFun_finset {i} s (Finset.disjoint_singleton_left.mpr hi) hYm).comp
        (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩) measurable_id
  let π₁ : (ι → α) → α := fun y ↦ y i
  let π₂ : (ι → α) → (s → α) := fun y j ↦ y j.1
  have hπ₁ : Measurable π₁ := measurable_pi_apply i
  have hπ₂ : Measurable π₂ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
  have hmap_Y : μY.map (fun y ↦ (π₁ y, π₂ y)) = (μY.map π₁).prod (μY.map π₂) := by
    rw [Measure.map_map (hπ₁.prodMk hπ₂) hmY, Measure.map_map hπ₁ hmY, Measure.map_map hπ₂ hmY]
    exact hind_s.map_prod_eq_prod_map_map (hYm i).aemeasurable (hπ₂.comp hmY).aemeasurable
  have hmap_YZ : P.map (fun ω ↦ (Yall ω, Z ω)) = μY.prod μZ :=
    hYZ.map_prod_eq_prod_map_map hmY.aemeasurable hZm.aemeasurable
  have hpair_m : Measurable fun ω ↦ (fun j : s ↦ Y j.1 ω, Z ω) := (hπ₂.comp hmY).prodMk hZm
  refine (indepFun_iff_map_prod_eq_prod_map_map (hYm i).aemeasurable hpair_m.aemeasurable).mpr ?_
  let Φ : (ι → α) × β → α × ((s → α) × β) :=
    MeasurableEquiv.prodAssoc ∘ Prod.map (fun y ↦ (π₁ y, π₂ y)) id
  have hΦ : Measurable Φ :=
    MeasurableEquiv.prodAssoc.measurable.comp ((hπ₁.prodMk hπ₂).prodMap measurable_id)
  rw [show (fun ω ↦ (Y i ω, (fun j : s ↦ Y j.1 ω, Z ω))) = Φ ∘ (fun ω ↦ (Yall ω, Z ω)) from rfl,
    ← Measure.map_map hΦ (hmY.prodMk hZm), hmap_YZ,
    show (μY.prod μZ).map Φ =
      (((μY.prod μZ).map (Prod.map (fun y ↦ (π₁ y, π₂ y)) id)).map MeasurableEquiv.prodAssoc) from
      (Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hπ₁.prodMk hπ₂).prodMap measurable_id)).symm,
    ← Measure.map_prod_map _ _ (hπ₁.prodMk hπ₂) measurable_id, Measure.map_id, hmap_Y,
    (measurePreserving_prodAssoc _ _ _).map_eq,
    show P.map (Y i) = μY.map π₁ from (Measure.map_map hπ₁ hmY).symm,
    show (fun ω ↦ (fun j : s ↦ Y j.1 ω, Z ω)) = (Prod.map π₂ id) ∘ (fun ω ↦ (Yall ω, Z ω)) from rfl,
    ← Measure.map_map (hπ₂.prodMap measurable_id) (hmY.prodMk hZm), hmap_YZ,
    ← Measure.map_prod_map _ _ hπ₂ measurable_id, Measure.map_id]

private lemma integral_l1_le_sqrt_mul_sqrt_integral_sum_sq {Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → Fin K → ℝ} (hu : ∀ k, Measurable (fun ω ↦ u ω k))
    {C : ℝ} (hbdd : ∀ ω k, |u ω k| ≤ C) :
    ∫ ω, (∑ k : Fin K, |u ω k|) ∂P ≤
      Real.sqrt K * Real.sqrt (∫ ω, (∑ k : Fin K, u ω k ^ 2) ∂P) := by
  let D : ℝ := max C 0
  have hbdd' (ω : Ω) (k : Fin K) : |u ω k| ≤ D := (hbdd ω k).trans (le_max_left C 0)
  let f : Ω → ℝ := fun ω ↦ ∑ k : Fin K, |u ω k|
  let g : Ω → ℝ := fun ω ↦ ∑ k : Fin K, u ω k ^ 2
  have hf_m : Measurable f :=
    Finset.measurable_sum _ fun k _ ↦ continuous_abs.measurable.comp (hu k)
  have hf_bd (ω : Ω) : f ω ≤ (K : ℝ) * D := (Finset.sum_le_sum fun k _ ↦ hbdd' ω k).trans (by simp)
  have hf_nn (ω : Ω) : 0 ≤ f ω := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hf_int : Integrable f P := Integrable.of_bound hf_m.aestronglyMeasurable ((K : ℝ) * D)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]; exact hf_bd ω)
  have hf2_int : Integrable (fun ω ↦ f ω ^ 2) P :=
    Integrable.of_bound (hf_m.pow_const 2).aestronglyMeasurable (((K : ℝ) * D) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hf_nn ω) (hf_bd ω) 2)
  have hg_int : Integrable g P :=
    Integrable.of_bound (Finset.measurable_sum _ fun k _ ↦ (hu k).pow_const 2).aestronglyMeasurable
      ((K : ℝ) * D ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
        exact (Finset.sum_le_sum fun k _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbdd' ω k) 2).trans (by simp))
  let m : ℝ := ∫ ω, f ω ∂P
  have hm_sq : m ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
    have h0 : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hsub_int : Integrable (fun ω ↦ f ω ^ 2 - (2 * m) * f ω) P :=
      hf2_int.sub (hf_int.const_mul (2 * m))
    rw [show (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - (2 * m) * f ω) + m ^ 2 from
        funext fun ω ↦ by ring,
      integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at h0
    change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - (2 * m) * m + m ^ 2 at h0; linarith
  have hf2_le_Kg : ∫ ω, f ω ^ 2 ∂P ≤ (K : ℝ) * ∫ ω, g ω ∂P := by
    rw [← integral_const_mul]
    refine integral_mono hf2_int (hg_int.const_mul _) fun ω ↦ ?_
    have hsq := pow_le_pow_left₀ (communityL1Norm_nonneg (u ω))
      (communityL1Norm_le_sqrt_mul_sqrt_sum_sq (u ω)) 2
    rwa [communityL1Norm_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K),
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] at hsq
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq (integral_nonneg hf_nn)).symm
    _ ≤ Real.sqrt ((K : ℝ) * ∫ ω, g ω ∂P) := Real.sqrt_le_sqrt (hm_sq.trans hf2_le_Kg)
    _ = Real.sqrt K * Real.sqrt (∫ ω, g ω ∂P) := Real.sqrt_mul (Nat.cast_nonneg K) _

private abbrev BgSpace (N K M₀ : ℕ) : Type :=
  (Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2) × (ℕ × Fin N → Fin 2)

private lemma exists_sampleOpinion_factor {Ω ι : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (idx : ℕ → Fin N → ι) (I : ι → Ω → Finset (Fin N)) (X : ℕ → Fin N → Ω → Fin 2)
    (hX0_eq : ∀ n ω, X 0 n ω = (χ n ω).initOpinion)
    (hXsucc : ∀ t n ω, X (t + 1) n ω =
      if B t n ω = 1 then
        let p := sampleCommunityOpinion M (fun i ω' ↦ (χ i ω').community) (X t) (I (idx t n) ω) ω
        if opinionScore c (χ n ω) p (X0 t ω) > (χ n ω).threshold then 1 else 0
      else X t n ω)
    (s : ℕ → Finset ι) (hs_mono : ∀ t, s t ⊆ s (t + 1)) (hs_mem : ∀ t n, idx t n ∈ s (t + 1))
    (T : ℕ) :
    ∃ F : ((s T → Finset (Fin N)) × BgSpace N K M₀) → Fin N → Fin 2,
      Measurable F ∧ ∀ ω n, X T n ω =
        F (fun p : s T ↦ I p.1 ω, (fun i ↦ χ i ω, fun t ↦ X0 t ω, fun p ↦ B p.1 p.2 ω)) n := by
  induction T with
  | zero =>
      exact ⟨fun q n ↦ (q.2.1 n).initOpinion, measurable_pi_iff.mpr fun n ↦
        AgentFeatures.measurable_initOpinion.comp
          ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)), fun ω n ↦ hX0_eq n ω⟩
  | succ t ih =>
      obtain ⟨F, hFm, hFeq⟩ := ih
      let Q := (s (t + 1) → Finset (Fin N)) × BgSpace N K M₀
      let res : Q → ((s t → Finset (Fin N)) × BgSpace N K M₀) :=
        fun q ↦ (fun p ↦ q.1 ⟨p.1, hs_mono t p.2⟩, q.2)
      have hXp_m : Measurable (F ∘ res) := hFm.comp
        ((measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
          measurable_snd)
      let psamp (n : Fin N) : Q → Fin K → ℝ := fun q k ↦ (M : ℝ)⁻¹ * ∑ i : Fin N,
        if i ∈ q.1 ⟨idx t n, hs_mem t n⟩ then
          (if (q.2.1 i).community = k then opinionVal ((F ∘ res) q i) else 0) else 0
      have hps_m (n : Fin N) : Measurable (psamp n) := measurable_pi_iff.mpr fun k ↦
        measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
          ((measurableSet_mem_finset i).preimage ((measurable_pi_apply _).comp measurable_fst))
          (Measurable.ite (measurableSet_eq_fun (AgentFeatures.measurable_community.comp
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))) measurable_const)
            (measurable_opinionVal.comp ((measurable_pi_apply i).comp hXp_m)) measurable_const)
          measurable_const)
      refine ⟨fun q n ↦ if q.2.2.2 (t, n) = 1 then
          if opinionScore c (q.2.1 n) (psamp n q) (q.2.2.1 t) > (q.2.1 n).threshold then 1 else 0
        else (F ∘ res) q n, measurable_pi_iff.mpr fun n ↦ by
        have hfn : Measurable (fun q : Q ↦ q.2.1 n) :=
          (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
        exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply (t, n)).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))) measurable_const)
          (Measurable.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp hfn)
            (measurable_opinionScore c hfn (hps_m n) ((measurable_pi_apply t).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
            measurable_const measurable_const)
          ((measurable_pi_apply n).comp hXp_m), fun ω n ↦ ?_⟩
      rw [hXsucc t n ω]; dsimp only [Function.comp_apply, res]; rw [← hFeq ω n]; congr 1
      rw [show sampleCommunityOpinion M (fun i ω' ↦ (χ i ω').community) (X t)
          (I (idx t n) ω) ω = psamp n (fun p : s (t + 1) ↦ I p.1 ω,
          (fun i ↦ χ i ω, fun r ↦ X0 r ω, fun p ↦ B p.1 p.2 ω)) by
        ext k; simp only [sampleCommunityOpinion_def, psamp, Function.comp_apply, res]
        congr 1; rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hFeq ω i]]

private lemma sample_coord_bound {N K M₀ : ℕ} {M : ℕ} (hM1 : 1 ≤ M)
    (w : (Fin N → AgentFeatures K M₀) × (Fin N → Fin 2)) (S : Finset (Fin N)) (k : Fin K) :
    0 ≤ (M : ℝ)⁻¹ * (∑ i ∈ S, if (w.1 i).community = k then opinionVal (w.2 i) else 0) ∧
    (M : ℝ)⁻¹ * (∑ i ∈ S, if (w.1 i).community = k then opinionVal (w.2 i) else 0) ≤ N := by
  have hM_le1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM1)
  have hnn : ∀ i, 0 ≤ (if (w.1 i).community = k then opinionVal (w.2 i) else 0) := fun i ↦ by
    split_ifs <;> [exact opinionVal_nonneg _; exact le_rfl]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hnn i),
    (mul_le_mul hM_le1 ((Finset.sum_le_univ_sum_of_nonneg hnn).trans
      (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact opinionVal_le_one _; exact zero_le_one]))
      (Finset.sum_nonneg fun i _ ↦ hnn i) zero_le_one).trans (by simp)⟩

private lemma sample_sum_sq_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {χ : Fin N → Ω → AgentFeatures K M₀} (hχ : ∀ i, Measurable (χ i))
    {X : Fin N → Ω → Fin 2} (hX : ∀ i, Measurable (X i))
    {S : Ω → Finset (Fin N)} (hSm : Measurable S)
    (hSlaw : HasLaw S
      (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) P)
    (hind : IndepFun S (fun ω ↦ (fun i ↦ χ i ω, fun i ↦ X i ω)) P) :
    ∫ ω, (∑ k : Fin K,
        (sampleCommunityOpinion M (fun i ω' ↦ (χ i ω').community) X (S ω) ω k -
          empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k) ^ 2) ∂P ≤
      (M : ℝ)⁻¹ * ∫ ω, (∑ k : Fin K,
        empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k *
          (1 - empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k)) ∂P := by
  let unifM := uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))
  have _ : IsProbabilityMeasure unifM := isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.coe_nonempty.mpr (powersetCard_nonempty hMN))
  let WSpace := (Fin N → AgentFeatures K M₀) × (Fin N → Fin 2)
  let W : Ω → WSpace := fun ω ↦ (fun i ↦ χ i ω, fun i ↦ X i ω)
  have hWm : Measurable W := (measurable_pi_iff.mpr hχ).prodMk (measurable_pi_iff.mpr hX)
  let μW := P.map W
  let empW : WSpace → Fin K → ℝ := fun w k ↦
    (N : ℝ)⁻¹ * ∑ i : Fin N, if (w.1 i).community = k then opinionVal (w.2 i) else 0
  have hempW_m (k : Fin K) : Measurable fun w : WSpace ↦ empW w k :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_eq_fun (AgentFeatures.measurable_community.comp
        ((measurable_pi_apply i).comp measurable_fst)) measurable_const)
      (measurable_opinionVal.comp ((measurable_pi_apply i).comp measurable_snd)) measurable_const)
  let g : Finset (Fin N) × WSpace → ℝ := fun sw ↦ ∑ k : Fin K, ((M : ℝ)⁻¹ *
    (∑ i ∈ sw.1, if (sw.2.1 i).community = k then opinionVal (sw.2.2 i) else 0) - empW sw.2 k) ^ 2
  have hg_m : Measurable g := Finset.measurable_sum _ fun k _ ↦
    ((show Measurable fun sw : Finset (Fin N) × WSpace ↦ (M : ℝ)⁻¹ * ∑ i ∈ sw.1,
        if (sw.2.1 i).community = k then opinionVal (sw.2.2 i) else 0 by
      rw [show (fun sw : Finset (Fin N) × WSpace ↦ (M : ℝ)⁻¹ * ∑ i ∈ sw.1,
          if (sw.2.1 i).community = k then opinionVal (sw.2.2 i) else 0) =
          fun sw ↦ (M : ℝ)⁻¹ * ∑ i : Fin N, if i ∈ sw.1 then
            (if (sw.2.1 i).community = k then opinionVal (sw.2.2 i) else 0) else 0 from
          funext fun sw ↦ by congr 1; rw [Finset.sum_ite_mem, Finset.univ_inter]]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
        ((measurableSet_mem_finset i).preimage measurable_fst)
        (Measurable.ite (measurableSet_eq_fun (AgentFeatures.measurable_community.comp
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))) measurable_const)
          (measurable_opinionVal.comp
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))) measurable_const)
        measurable_const)).sub ((hempW_m k).comp measurable_snd)).pow_const 2
  have hg_int_prod : Integrable g (unifM.prod μW) :=
    Integrable.of_bound hg_m.aestronglyMeasurable ((K : ℝ) * ((N : ℝ) + 1) ^ 2)
      (Filter.Eventually.of_forall fun sw ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc g sw ≤ ∑ _k : Fin K, ((N : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
              obtain ⟨ha0, haN⟩ := sample_coord_bound hM1 sw.2 sw.1 k
              have hmem := empiricalCommunityOpinion_mem_communitySimplex
                (fun i (w' : WSpace) ↦ (w'.1 i).community) (fun i w' ↦ w'.2 i) sw.2
              have hb0 : 0 ≤ empW sw.2 k := hmem.1 k
              have hb1 : empW sw.2 k ≤ 1 := coord_le_one_of_mem_communitySimplex hmem k; nlinarith
          _ = (K : ℝ) * ((N : ℝ) + 1) ^ 2 := by simp)
  let rhsW : WSpace → ℝ := fun w ↦ (M : ℝ)⁻¹ * ∑ k : Fin K, empW w k * (1 - empW w k)
  have hrhs_m : Measurable rhsW := measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (hempW_m k).mul (measurable_const.sub (hempW_m k)))
  have hrhs_int : Integrable rhsW μW := Integrable.of_bound hrhs_m.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs]
      have hM_le1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM1)
      have hmem := empiricalCommunityOpinion_mem_communitySimplex
        (fun i (w' : WSpace) ↦ (w'.1 i).community) (fun i w' ↦ w'.2 i) w
      have hsum_nn : 0 ≤ ∑ k : Fin K, empW w k * (1 - empW w k) := Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hmem.1 k) (sub_nonneg.mpr (coord_le_one_of_mem_communitySimplex hmem k))
      rw [abs_of_nonneg (mul_nonneg (by positivity) hsum_nn)]
      exact (mul_le_mul hM_le1 (sum_mul_one_sub_le_one_of_mem_communitySimplex hmem)
        hsum_nn zero_le_one).trans_eq (one_mul 1))
  change ∫ ω, g (S ω, W ω) ∂P ≤ _
  rw [← integral_map (hSm.prodMk hWm).aemeasurable hg_m.aestronglyMeasurable,
    hind.map_prod_eq_prod_map_map hSm.aemeasurable hWm.aemeasurable, hSlaw.map_eq,
    integral_prod_symm _ hg_int_prod, ← integral_const_mul,
    show ∫ ω, (M : ℝ)⁻¹ * (∑ k : Fin K, empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) X ω k *
        (1 - empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k)) ∂P =
      ∫ w, rhsW w ∂μW from (integral_map hWm.aemeasurable hrhs_m.aestronglyMeasurable).symm]
  refine integral_mono hg_int_prod.integral_prod_right hrhs_int fun w ↦ ?_
  dsimp only [g, rhsW]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa only [empW, div_eq_inv_mul] using integral_sq_sampleMean_sub_mean_le hM1 hMN
    (v := fun i ↦ if (w.1 i).community = k then opinionVal (w.2 i) else 0) fun i ↦ by
      split_ifs <;> [exact ⟨opinionVal_nonneg _, opinionVal_le_one _⟩; exact ⟨le_rfl, zero_le_one⟩]

private lemma sample_localError_bound_of_sum_quad {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {χ : Fin N → Ω → AgentFeatures K M₀} (hχ : ∀ i, Measurable (χ i))
    {X : Fin N → Ω → Fin 2} (hX : ∀ i, Measurable (X i))
    {S : Ω → Finset (Fin N)} (hSm : Measurable S)
    (hSlaw : HasLaw S
      (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) P)
    (hind : IndepFun S (fun ω ↦ (fun i ↦ χ i ω, fun i ↦ X i ω)) P)
    {Q : ℝ} (hQ : ∀ p ∈ communitySimplex K, ∑ k : Fin K, p k * (1 - p k) ≤ Q) :
    ∫ ω, (∑ k : Fin K,
        |sampleCommunityOpinion M (fun i ω' ↦ (χ i ω').community) X (S ω) ω k -
          empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k|) ∂P ≤
      Real.sqrt K * Real.sqrt (Q / (M : ℝ)) := by
  have hcs := integral_l1_le_sqrt_mul_sqrt_integral_sum_sq (P := P)
    (u := fun ω k ↦ sampleCommunityOpinion M (fun i ω' ↦ (χ i ω').community) X (S ω) ω k -
      empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k)
    (fun k ↦ ((measurable_pi_apply k).comp (measurable_sampleCommunityOpinion M
      (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) hX hSm)).sub
      (measurable_empiricalCommunityOpinion_apply
        (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) hX k))
    (C := (N : ℝ) + 1) fun ω k ↦ by
      obtain ⟨ha0, haN⟩ := sample_coord_bound hM1 (fun i ↦ χ i ω, fun i ↦ X i ω) (S ω) k
      have hmem := empiricalCommunityOpinion_mem_communitySimplex
        (fun i ω' ↦ (χ i ω').community) X ω
      have hb0 := hmem.1 k; have hb1 := coord_le_one_of_mem_communitySimplex hmem k
      rw [sampleCommunityOpinion_def, abs_le]; constructor <;> linarith
  have hquad_int : Integrable (fun ω ↦ ∑ k : Fin K,
      empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k *
        (1 - empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k)) P :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (Finset.measurable_sum _ fun k _ ↦
      have he := measurable_empiricalCommunityOpinion_apply
        (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) hX k
      he.mul (measurable_const.sub he))) 1 (Filter.Eventually.of_forall fun ω ↦ by
        have hmem := empiricalCommunityOpinion_mem_communitySimplex
          (fun i ω' ↦ (χ i ω').community) X ω
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hmem.1 k)
          (sub_nonneg.mpr (coord_le_one_of_mem_communitySimplex hmem k)))]
        exact sum_mul_one_sub_le_one_of_mem_communitySimplex hmem)
  have hquad_le : (M : ℝ)⁻¹ * ∫ ω, (∑ k : Fin K,
        empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k *
          (1 - empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω k)) ∂P ≤
        Q / (M : ℝ) := by
    rw [div_eq_inv_mul]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (integral_mono hquad_int (integrable_const Q) fun ω ↦
      hQ _ (empiricalCommunityOpinion_mem_communitySimplex _ _ ω)).trans (by simp)
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ((sample_sum_sq_le hM1 hMN hχ hX hSm hSlaw hind).trans hquad_le))
    (Real.sqrt_nonneg K))

private lemma commonSample_indep_at_T {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hχ : ∀ i, Measurable (χ i)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t n, Measurable (B t n)) (hsamp : IsCommonUniformSample P M χ X0 B I) (T : ℕ) :
    IndepFun (I T) (fun ω ↦ (fun i ↦ χ i ω, fun i ↦ commonSampleOpinion M c χ X0 B I T i ω)) P := by
  let Z : Ω → BgSpace N K M₀ := fun ω ↦ (fun i ↦ χ i ω, fun t ↦ X0 t ω, fun p ↦ B p.1 p.2 ω)
  have hZm : Measurable Z := (measurable_pi_iff.mpr hχ).prodMk
    ((measurable_pi_iff.mpr hX0).prodMk (measurable_pi_iff.mpr fun p ↦ hB p.1 p.2))
  obtain ⟨F, hFm, hFeq⟩ := exists_sampleOpinion_factor M c χ X0 B (fun t _ ↦ t) I
    (commonSampleOpinion M c χ X0 B I) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) Finset.range
    (fun t _ ht ↦ Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp ht)))
    (fun t _ ↦ Finset.mem_range.mpr (Nat.lt_succ_self t)) T
  rw [show (fun ω ↦ (fun i ↦ χ i ω, fun i ↦ commonSampleOpinion M c χ X0 B I T i ω)) =
      (fun q ↦ (q.2.1, F q)) ∘ (fun ω ↦ (fun s : Finset.range T ↦ I s.1 ω, Z ω)) from
    funext fun ω ↦ Prod.ext rfl (funext fun n ↦ hFeq ω n)]
  exact (indepFun_single_prefix_bg hsamp.2.2.1 hsamp.2.2.2.1 hZm hsamp.2.2.2.2.2 (Finset.range T)
    (i := T) (by simp)).comp measurable_id ((measurable_fst.comp measurable_snd).prodMk hFm)

private lemma indepSample_indep_at_T {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hχ : ∀ i, Measurable (χ i)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t n, Measurable (B t n)) (hsamp : IsIndepUniformSample P M χ X0 B I) (T : ℕ)
    (n : Fin N) :
    IndepFun (I T n)
      (fun ω ↦ (fun i ↦ χ i ω, fun i ↦ indepSampleOpinion M c χ X0 B I T i ω)) P := by
  let Z : Ω → BgSpace N K M₀ := fun ω ↦ (fun i ↦ χ i ω, fun t ↦ X0 t ω, fun p ↦ B p.1 p.2 ω)
  have hZm : Measurable Z := (measurable_pi_iff.mpr hχ).prodMk
    ((measurable_pi_iff.mpr hX0).prodMk (measurable_pi_iff.mpr fun p ↦ hB p.1 p.2))
  let s (t : ℕ) : Finset (ℕ × Fin N) := (Finset.range t) ×ˢ (Finset.univ : Finset (Fin N))
  obtain ⟨F, hFm, hFeq⟩ := exists_sampleOpinion_factor M c χ X0 B Prod.mk
    (fun p ↦ I p.1 p.2) (indepSampleOpinion M c χ X0 B I) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) s
    (fun t p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_product.mp hp).1)), Finset.mem_univ _⟩)
    (fun t n' ↦ Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self t), Finset.mem_univ n'⟩) T
  rw [show (fun ω ↦ (fun i ↦ χ i ω, fun i ↦ indepSampleOpinion M c χ X0 B I T i ω)) =
      (fun q ↦ (q.2.1, F q)) ∘ (fun ω ↦ (fun p : s T ↦ I p.1.1 p.1.2 ω, Z ω)) from
    funext fun ω ↦ Prod.ext rfl (funext fun i ↦ hFeq ω i)]
  exact (indepFun_single_prefix_bg (Y := fun p : ℕ × Fin N ↦ I p.1 p.2)
    (fun p ↦ hsamp.2.2.1 p.1 p.2) hsamp.2.2.2.1 hZm hsamp.2.2.2.2.2 (s T) (i := (T, n))
    (by simp [s])).comp measurable_id ((measurable_fst.comp measurable_snd).prodMk hFm)

private lemma commonSample_localError_bound_of_sum_quad {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsCommonUniformSample P M χ X0 B I) (T : ℕ) {Q : ℝ}
    (hQ : ∀ p ∈ communitySimplex K, ∑ k : Fin K, p k * (1 - p k) ≤ Q) :
    localError P χ (commonSampleOpinion M c χ X0 B I) (commonSampleApprox M c χ X0 B I) T ≤
      Real.sqrt K * Real.sqrt (Q / (M : ℝ)) := by
  rw [localError_of_const_agent _ _ _ _ T fun _ ↦ rfl]; simp_rw [commonSampleApprox_def]
  exact sample_localError_bound_of_sum_quad hsamp.1 hsamp.2.1 hiid.1
    (measurable_commonSampleOpinion M c hiid.1 hiid.2.1 hclocks.2.1 hsamp.2.2.1 T)
    (hsamp.2.2.1 T) (hsamp.2.2.2.2.1 T)
    (commonSample_indep_at_T c hiid.1 hiid.2.1 hclocks.2.1 hsamp T) hQ

/-- Repaired general-$K$ local error bound for the common $M$-sample group approximation:
$\mathcal{I}^N_{\mathrm{loc}}(\tilde{\mathbf{P}}, T) \le \sqrt{K} / \sqrt{M}$. -/
theorem localError_commonSampleApprox_le {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsCommonUniformSample P M χ X0 B I) (T : ℕ) :
    localError P χ (commonSampleOpinion M c χ X0 B I) (commonSampleApprox M c χ X0 B I) T ≤
      Real.sqrt K / Real.sqrt M :=
  (commonSample_localError_bound_of_sum_quad c hiid hclocks hsamp T
    (fun _ hp ↦ sum_mul_one_sub_le_one_of_mem_communitySimplex hp)).trans_eq
    (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div])

/-- Sharp multi-community ($K \ge 2$) local error bound for the common $M$-sample group
approximation: $\mathcal{I}^N_{\mathrm{loc}}(\tilde{\mathbf{P}}, T) \le \sqrt{K - 1} / \sqrt{M}$. -/
theorem localError_commonSampleApprox_le_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (hK : 2 ≤ K) {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsCommonUniformSample P M χ X0 B I) (T : ℕ) :
    localError P χ (commonSampleOpinion M c χ X0 B I) (commonSampleApprox M c χ X0 B I) T ≤
      Real.sqrt ((K : ℝ) - 1) / Real.sqrt M :=
  (commonSample_localError_bound_of_sum_quad c hiid hclocks hsamp T
    (fun _ hp ↦ sum_mul_one_sub_le_of_two_le hK hp)).trans_eq (sqrt_mul_sqrt_sub_div_eq hK M)

/-- Exact single-community ($K = 1$) local error bound for the common $M$-sample group
approximation: $\mathcal{I}^N_{\mathrm{loc}}(\tilde{\mathbf{P}}, T) \le 1 / (2 \sqrt{M})$. -/
theorem localError_commonSampleApprox_one_le {Ω : Type*} [MeasurableSpace Ω]
    {N M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin 1) (Fin 1) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures 1 M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsCommonUniformSample P M χ X0 B I) (T : ℕ) :
    localError P χ (commonSampleOpinion M c χ X0 B I) (commonSampleApprox M c χ X0 B I) T ≤
      1 / (2 * Real.sqrt M) :=
  (commonSample_localError_bound_of_sum_quad c hiid hclocks hsamp T
    (fun p _ ↦ sum_mul_one_sub_fin_one_le_quarter p)).trans_eq (sqrt_one_mul_sqrt_quarter_div_eq M)

private lemma indepSample_localError_bound_of_sum_quad {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsIndepUniformSample P M χ X0 B I) (T : ℕ) {Q : ℝ}
    (hQ : ∀ p ∈ communitySimplex K, ∑ k : Fin K, p k * (1 - p k) ≤ Q) :
    localError P χ (indepSampleOpinion M c χ X0 B I) (indepSampleApprox M c χ X0 B I) T ≤
      Real.sqrt K * Real.sqrt (Q / (M : ℝ)) := by
  rw [localError_def, Finset.sup'_le_iff]; intro n _; simp_rw [indepSampleApprox_def]
  exact sample_localError_bound_of_sum_quad hsamp.1 hsamp.2.1 hiid.1
    (measurable_indepSampleOpinion M c hiid.1 hiid.2.1 hclocks.2.1 hsamp.2.2.1 T)
    (hsamp.2.2.1 T n) (hsamp.2.2.2.2.1 T n)
    (indepSample_indep_at_T c hiid.1 hiid.2.1 hclocks.2.1 hsamp T n) hQ

/-- Repaired general-$K$ local error bound for the independent $M$-sample group approximation:
$\mathcal{I}^N_{\mathrm{loc}}(\tilde{\mathbf{P}}, T) \le \sqrt{K} / \sqrt{M}$. -/
theorem localError_indepSampleApprox_le {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsIndepUniformSample P M χ X0 B I) (T : ℕ) :
    localError P χ (indepSampleOpinion M c χ X0 B I) (indepSampleApprox M c χ X0 B I) T ≤
      Real.sqrt K / Real.sqrt M :=
  (indepSample_localError_bound_of_sum_quad c hiid hclocks hsamp T
    (fun _ hp ↦ sum_mul_one_sub_le_one_of_mem_communitySimplex hp)).trans_eq
    (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div])

/-- Sharp multi-community ($K \ge 2$) local error bound for the independent $M$-sample group
approximation: $\mathcal{I}^N_{\mathrm{loc}}(\tilde{\mathbf{P}}, T) \le \sqrt{K - 1} / \sqrt{M}$. -/
theorem localError_indepSampleApprox_le_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (hK : 2 ≤ K) {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsIndepUniformSample P M χ X0 B I) (T : ℕ) :
    localError P χ (indepSampleOpinion M c χ X0 B I) (indepSampleApprox M c χ X0 B I) T ≤
      Real.sqrt ((K : ℝ) - 1) / Real.sqrt M :=
  (indepSample_localError_bound_of_sum_quad c hiid hclocks hsamp T
    (fun _ hp ↦ sum_mul_one_sub_le_of_two_le hK hp)).trans_eq (sqrt_mul_sqrt_sub_div_eq hK M)

/-- Exact single-community ($K = 1$) local error bound for the independent $M$-sample group
approximation: $\mathcal{I}^N_{\mathrm{loc}}(\tilde{\mathbf{P}}, T) \le 1 / (2 \sqrt{M})$. -/
theorem localError_indepSampleApprox_one_le {Ω : Type*} [MeasurableSpace Ω]
    {N M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin 1) (Fin 1) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures 1 M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsIndepUniformSample P M χ X0 B I) (T : ℕ) :
    localError P χ (indepSampleOpinion M c χ X0 B I) (indepSampleApprox M c χ X0 B I) T ≤
      1 / (2 * Real.sqrt M) :=
  (indepSample_localError_bound_of_sum_quad c hiid hclocks hsamp T
    (fun p _ ↦ sum_mul_one_sub_fin_one_le_quarter p)).trans_eq (sqrt_one_mul_sqrt_quarter_div_eq M)

end SampleLocalErrorBounds

/-! ### McKean--Vlasov local error bounds -/

section MkvLocalErrorBounds

private lemma mkv_agents_pairwise_indep_and_X0 {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (T : ℕ) :
    let U : Fin N → Ω → AgentFeatures K M₀ × (Fin T → Fin 2) :=
      fun i ω ↦ (χ i ω, fun s : Fin T ↦ B s.1 i ω)
    (∀ i j : Fin N, i ≠ j → IndepFun (U i) (U j) P) ∧
    IndepFun (fun ω i ↦ U i ω) (fun ω (s : Fin T) ↦ X0 s.1 ω) P := by
  intro U
  let Bfin : Fin N → Ω → (Fin T → Fin 2) := fun i ω s ↦ B s.1 i ω
  have hBm (i : Fin N) : Measurable (Bfin i) := measurable_pi_iff.mpr fun s ↦ hclocks.2.1 s.1 i
  have hmχ : Measurable fun ω i ↦ χ i ω := measurable_pi_iff.mpr hiid.1
  have hmX0 : Measurable fun ω s ↦ X0 s ω := measurable_pi_iff.mpr hiid.2.1
  have hmB : Measurable fun ω (p : ℕ × Fin N) ↦ B p.1 p.2 ω :=
    measurable_pi_iff.mpr fun p ↦ hclocks.2.1 p.1 p.2
  have hind_Bfin_pair (i j : Fin N) (hij : i ≠ j) : IndepFun (Bfin i) (Bfin j) P := by
    let Si : Finset (ℕ × Fin N) := (Finset.range T).image (fun s ↦ (s, i))
    let Sj : Finset (ℕ × Fin N) := (Finset.range T).image (fun s ↦ (s, j))
    have hdisj : Disjoint Si Sj := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
      exact hij (congrArg Prod.snd h2).symm
    exact (hclocks.2.2.1.indepFun_finset Si Sj hdisj (fun p ↦ hclocks.2.1 p.1 p.2)).comp
      (measurable_pi_iff.mpr fun s : Fin T ↦ measurable_pi_apply
        ⟨(s.1, i), Finset.mem_image.mpr ⟨s.1, Finset.mem_range.mpr s.isLt, rfl⟩⟩)
      (measurable_pi_iff.mpr fun s : Fin T ↦ measurable_pi_apply
        ⟨(s.1, j), Finset.mem_image.mpr ⟨s.1, Finset.mem_range.mpr s.isLt, rfl⟩⟩)
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · have hχ_B : IndepFun (fun ω ↦ (χ i ω, χ j ω)) (fun ω ↦ (Bfin i ω, Bfin j ω)) P :=
      hclocks.2.2.2.2.symm.comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_fst))
        ((measurable_pi_iff.mpr fun s : Fin T ↦ measurable_pi_apply (s.1, i)).prodMk
          (measurable_pi_iff.mpr fun s : Fin T ↦ measurable_pi_apply (s.1, j)))
    have hm1 := (hiid.1 i).prodMk (hiid.1 j); have hm2 := (hBm i).prodMk (hBm j)
    let μ1 := P.map (χ i); let μ2 := P.map (χ j); let ν1 := P.map (Bfin i); let ν2 := P.map (Bfin j)
    let sw : (AgentFeatures K M₀ × AgentFeatures K M₀) × ((Fin T → Fin 2) × (Fin T → Fin 2)) →
        (AgentFeatures K M₀ × (Fin T → Fin 2)) × (AgentFeatures K M₀ × (Fin T → Fin 2)) :=
      fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
    have hsw : Measurable sw :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have hmap_sw : ((μ1.prod μ2).prod (ν1.prod ν2)).map sw = (μ1.prod ν1).prod (μ2.prod ν2) := by
      refine Measure.ext_prod fun {A B'} hA hB' ↦ ?_
      rw [Measure.map_apply hsw (hA.prod hB'), Measure.prod_prod,
        Measure.prod_apply (hsw (hA.prod hB'))]
      simp_rw [show ∀ p : AgentFeatures K M₀ × AgentFeatures K M₀,
        (ν1.prod ν2) (Prod.mk p ⁻¹' (sw ⁻¹' (A ×ˢ B'))) =
          ν1 (Prod.mk p.1 ⁻¹' A) * ν2 (Prod.mk p.2 ⁻¹' B') from fun p ↦ by
            rw [show Prod.mk p ⁻¹' (sw ⁻¹' (A ×ˢ B')) =
                (Prod.mk p.1 ⁻¹' A) ×ˢ (Prod.mk p.2 ⁻¹' B') from rfl, Measure.prod_prod]]
      rw [lintegral_prod_mul (measurable_measure_prodMk_left hA).aemeasurable
        (measurable_measure_prodMk_left hB').aemeasurable,
        Measure.prod_apply hA, Measure.prod_apply hB']
    refine (indepFun_iff_map_prod_eq_prod_map_map
      ((hiid.1 i).prodMk (hBm i)).aemeasurable ((hiid.1 j).prodMk (hBm j)).aemeasurable).mpr ?_
    rw [show (fun ω ↦ (U i ω, U j ω)) =
        sw ∘ (fun ω ↦ ((χ i ω, χ j ω), (Bfin i ω, Bfin j ω))) from rfl,
      ← Measure.map_map hsw (hm1.prodMk hm2),
      hχ_B.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
      (hiid.2.2.1.indepFun hij).map_prod_eq_prod_map_map (hiid.1 i).aemeasurable
        (hiid.1 j).aemeasurable,
      (hind_Bfin_pair i j hij).map_prod_eq_prod_map_map (hBm i).aemeasurable (hBm j).aemeasurable,
      hmap_sw, (hχ_B.comp measurable_fst measurable_fst).map_prod_eq_prod_map_map
        (hiid.1 i).aemeasurable (hBm i).aemeasurable,
      (hχ_B.comp measurable_snd measurable_snd).map_prod_eq_prod_map_map
        (hiid.1 j).aemeasurable (hBm j).aemeasurable]
  · let μB := P.map fun ω (p : ℕ × Fin N) ↦ B p.1 p.2 ω
    let μχ := P.map fun ω i ↦ χ i ω; let μX0 := P.map fun ω s ↦ X0 s ω
    let Ψ : Ω → (ℕ × Fin N → Fin 2) × ((Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2)) :=
      fun ω ↦ (fun p : ℕ × Fin N ↦ B p.1 p.2 ω, (fun i ↦ χ i ω, fun s ↦ X0 s ω))
    have hΨm : Measurable Ψ := hmB.prodMk (hmχ.prodMk hmX0)
    let φ₁ : (ℕ × Fin N → Fin 2) × (Fin N → AgentFeatures K M₀) →
        (Fin N → AgentFeatures K M₀ × (Fin T → Fin 2)) := fun q i ↦ (q.2 i, fun s ↦ q.1 (s.1, i))
    let φ₂ : (ℕ → Fin M₀ → Fin 2) → (Fin T → Fin M₀ → Fin 2) := fun x s ↦ x s.1
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply (s.1, i)).comp measurable_fst)
    have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.1
    let eA := MeasurableEquiv.prodAssoc
      (α := ℕ × Fin N → Fin 2) (β := Fin N → AgentFeatures K M₀) (γ := ℕ → Fin M₀ → Fin 2)
    have hMP : MeasurePreserving (eA.symm ∘ Ψ) P ((μB.prod μχ).prod μX0) :=
      ⟨eA.symm.measurable.comp hΨm, by
        rw [← Measure.map_map eA.symm.measurable hΨm,
          hclocks.2.2.2.2.map_prod_eq_prod_map_map hmB.aemeasurable (hmχ.prodMk hmX0).aemeasurable,
          hiid.2.2.2.2.map_prod_eq_prod_map_map hmχ.aemeasurable hmX0.aemeasurable,
          ← (measurePreserving_prodAssoc μB μχ μX0).map_eq,
          Measure.map_map eA.symm.measurable eA.measurable]; simp⟩
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr fun i ↦ (hiid.1 i).prodMk (hBm i)).aemeasurable
      (measurable_pi_iff.mpr fun s : Fin T ↦ hiid.2.1 s.1).aemeasurable).mpr ?_
    change P.map ((Prod.map φ₁ φ₂) ∘ (eA.symm ∘ Ψ)) =
      (P.map ((φ₁ ∘ Prod.fst) ∘ (eA.symm ∘ Ψ))).prod (P.map ((φ₂ ∘ Prod.snd) ∘ (eA.symm ∘ Ψ)))
    rw [← Measure.map_map (hφ₁.prodMap hφ₂) hMP.measurable,
      ← Measure.map_map (hφ₁.comp measurable_fst) hMP.measurable,
      ← Measure.map_map (hφ₂.comp measurable_snd) hMP.measurable, hMP.map_eq]
    exact ((indepFun_prod measurable_id measurable_id).comp hφ₁ hφ₂).map_prod_eq_prod_map_map
      (hφ₁.comp measurable_fst).aemeasurable (hφ₂.comp measurable_snd).aemeasurable

private lemma fin2_eq_zero_or_one_loc (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- Exact community $L^2$ variance identity for the McKean--Vlasov approximation:
$\mathbb{E}\bigl[\sum_{k=1}^K (P^{\mathrm{MKV}}_k(T) - P^{\tilde{X}}_k(T))^2\bigr] =
\frac{1}{N} \mathbb{E}\bigl[\sum_{k=1}^K P^{\mathrm{MKV}}_k(T) (1 - P^{\mathrm{MKV}}_k(T))\bigr]$.
-/
theorem integral_sum_sq_mkvPublicOpinion_sub_empirical_eq {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (T : ℕ) :
    ∫ ω, (∑ k : Fin K,
        (mkvPublicOpinion P c χ X0 B T ω k -
          empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
            (mkvOpinion P c χ X0 B T) ω k) ^ 2) ∂P =
      (N : ℝ)⁻¹ * ∫ ω, (∑ k : Fin K,
        mkvPublicOpinion P c χ X0 B T ω k *
          (1 - mkvPublicOpinion P c χ X0 B T ω k)) ∂P := by
  let h_ui : unitInterval := hclocks.rateUnitInterval; let μ₀ := P.map (χ 0)
  let U : Fin N → Ω → AgentFeatures K M₀ × (Fin T → Fin 2) :=
    fun i ω ↦ (χ i ω, fun s : Fin T ↦ B s.1 i ω)
  let W : Ω → Fin T → Fin M₀ → Fin 2 := fun ω s ↦ X0 s.1 ω
  have hUm (i : Fin N) : Measurable (U i) :=
    (hiid.1 i).prodMk (measurable_pi_iff.mpr fun s ↦ hclocks.2.1 s.1 i)
  have hUall_m : Measurable fun ω i ↦ U i ω := measurable_pi_iff.mpr hUm
  have hWm : Measurable W := measurable_pi_iff.mpr fun s ↦ hiid.2.1 s.1
  obtain ⟨hU_pair, hU_W⟩ := mkv_agents_pairwise_indep_and_X0 hiid hclocks T
  let Z : (Fin T → Fin M₀ → Fin 2) → Fin K → (AgentFeatures K M₀ × (Fin T → Fin 2)) → ℝ :=
    fun w k fb ↦ if fb.1.community = k then
      opinionVal (mkvDetOpinion c μ₀ h_ui T (fb.1, fun s : Fin T ↦ (fb.2 s, w s))) else 0
  have hZm (w : Fin T → Fin M₀ → Fin 2) (k : Fin K) : Measurable (Z w k) :=
    Measurable.ite (measurableSet_eq_fun (AgentFeatures.measurable_community.comp measurable_fst)
      measurable_const) (measurable_opinionVal.comp ((measurable_mkvDetOpinion c μ₀ h_ui T).comp
        (measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
          ((measurable_pi_apply s).comp measurable_snd).prodMk measurable_const)))) measurable_const
  have hZ_01 (w : Fin T → Fin M₀ → Fin 2) (k : Fin K)
      (fb : AgentFeatures K M₀ × (Fin T → Fin 2)) : Z w k fb = 0 ∨ Z w k fb = 1 := by
    dsimp only [Z]; split_ifs
    · rcases fin2_eq_zero_or_one_loc
        (mkvDetOpinion c μ₀ h_ui T (fb.1, fun s : Fin T ↦ (fb.2 s, w s))) with h | h <;>
        [left; right] <;> simp [h]
    · left; rfl
  have hZ_mean (w : Fin T → Fin M₀ → Fin 2) (k : Fin K) (i : Fin N) :
      ∫ ω, Z w k (U i ω) ∂P = mkvDetPublicOpinion c μ₀ h_ui T w k := by
    obtain ⟨hlawi, _⟩ := hasLaw_agent_clocks_prefix hiid hclocks i T
    cases T with
    | zero =>
        rw [mkvDetPublicOpinion_zero]
        have hS : MeasurableSet {f : AgentFeatures K M₀ | f.initOpinion = 1 ∧ f.community = k} :=
          (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const).inter
            (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
        rw [show (fun ω ↦ Z w k (U i ω)) =
              (χ i ⁻¹' {f | f.initOpinion = 1 ∧ f.community = k}).indicator (fun _ ↦ (1 : ℝ)) from
            funext fun ω ↦ by
              simp only [Z, U, mkvDetOpinion_zero, Set.indicator, Set.mem_preimage,
                Set.mem_ofPred_eq]
              rcases fin2_eq_zero_or_one_loc (χ i ω).initOpinion with h0 | h1 <;>
                split_ifs <;> simp_all,
          integral_indicator ((hiid.1 i) hS), setIntegral_const, smul_eq_mul, mul_one,
          ← map_measureReal_apply (hiid.1 i) hS, (hiid.2.2.2.1 i 0).map_eq]
    | succ t =>
        rw [mkvDetPublicOpinion_succ]
        let S : Set (AgentFeatures K M₀ × (Fin (t + 1) → Fin 2)) :=
          {fb | mkvDetOpinion c μ₀ h_ui (t + 1) (fb.1, fun s ↦ (fb.2 s, w s)) = 1 ∧
            fb.1.community = k}
        have hS : MeasurableSet S :=
          (measurableSet_eq_fun ((measurable_mkvDetOpinion c μ₀ h_ui (t + 1)).comp
            (measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
              ((measurable_pi_apply s).comp measurable_snd).prodMk measurable_const)))
            measurable_const).inter
          (measurableSet_eq_fun
            (AgentFeatures.measurable_community.comp measurable_fst) measurable_const)
        rw [show (fun ω ↦ Z w k (U i ω)) = (U i ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) from
            funext fun ω ↦ by
              simp only [Z, U, S, Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq]
              rcases fin2_eq_zero_or_one_loc (mkvDetOpinion c μ₀ h_ui (t + 1)
                (χ i ω, fun s ↦ (B s.1 i ω, w s))) with h0 | h1 <;> split_ifs <;> simp_all,
          integral_indicator ((hUm i) hS), setIntegral_const, smul_eq_mul, mul_one,
          ← hlawi.measureReal_eq hS]; rfl
  have hae_lhs :
      (fun ω ↦ ∑ k : Fin K, (mkvPublicOpinion P c χ X0 B T ω k -
          empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
            (mkvOpinion P c χ X0 B T) ω k) ^ 2) =ᵐ[P]
      (fun ω ↦ ∑ k : Fin K, (mkvDetPublicOpinion c μ₀ h_ui T (W ω) k -
        (N : ℝ)⁻¹ * ∑ i : Fin N, Z (W ω) k (U i ω)) ^ 2) := by
    filter_upwards [mkvPublicOpinion_ae_eq_mkvDetPublicOpinion c hiid hclocks T,
      ae_all_iff.mpr (mkvOpinion_ae_eq_mkvDetOpinion c hiid hclocks T)] with ω hP hX
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hP]; congr 2; simp only [empiricalCommunityOpinion_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hX i]
  have hae_rhs :
      (fun ω ↦ ∑ k : Fin K,
        mkvPublicOpinion P c χ X0 B T ω k * (1 - mkvPublicOpinion P c χ X0 B T ω k)) =ᵐ[P]
      (fun ω ↦ ∑ k : Fin K, mkvDetPublicOpinion c μ₀ h_ui T (W ω) k *
        (1 - mkvDetPublicOpinion c μ₀ h_ui T (W ω) k)) := by
    filter_upwards [mkvPublicOpinion_ae_eq_mkvDetPublicOpinion c hiid hclocks T] with ω hP; rw [hP]
  rw [integral_congr_ae hae_lhs, integral_congr_ae hae_rhs]
  let μU := P.map fun ω i ↦ U i ω; let μW := P.map W
  let Q := (Fin N → AgentFeatures K M₀ × (Fin T → Fin 2)) × (Fin T → Fin M₀ → Fin 2)
  let G : Q → ℝ := fun uw ↦ ∑ k : Fin K,
    (mkvDetPublicOpinion c μ₀ h_ui T uw.2 k - (N : ℝ)⁻¹ * ∑ i : Fin N, Z uw.2 k (uw.1 i)) ^ 2
  have hG_m : Measurable G := Finset.measurable_sum _ fun k _ ↦
    (((Measurable.of_discrete (f := fun w ↦ mkvDetPublicOpinion c μ₀ h_ui T w k)).comp
      measurable_snd).sub (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
        (measurableSet_eq_fun (AgentFeatures.measurable_community.comp
          (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))) measurable_const)
        (measurable_opinionVal.comp ((measurable_mkvDetOpinion c μ₀ h_ui T).comp
          ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
            (measurable_pi_iff.mpr fun s ↦ ((measurable_pi_apply s).comp
              (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
              ((measurable_pi_apply s).comp measurable_snd))))) measurable_const))).pow_const 2
  have havg_le (w : Fin T → Fin M₀ → Fin 2) (k : Fin K)
      (u : Fin N → AgentFeatures K M₀ × (Fin T → Fin 2)) :
      0 ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, Z w k (u i)) ∧ (N : ℝ)⁻¹ * (∑ i : Fin N, Z w k (u i)) ≤ 1 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by
        rcases hZ_01 w k (u i) with h | h <;> linarith), ?_⟩
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, Z w k (u i)
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ by rcases hZ_01 w k (u i) with h | h <;> linarith)
          (by positivity)
      _ = 1 := by simp [inv_mul_cancel₀ hN0]
  have hG_int : Integrable G (μU.prod μW) := Integrable.of_bound hG_m.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun uw ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc G uw ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            have hp := mkvDetPublicOpinion_mem_communitySimplex c μ₀ h_ui T uw.2
            have ha0 := hp.1 k; have ha1 := coord_le_one_of_mem_communitySimplex hp k
            obtain ⟨hb0, hb1⟩ := havg_le uw.2 k uw.1; nlinarith
        _ = (K : ℝ) := by simp)
  have hlhs_fub :
      ∫ ω, (∑ k : Fin K, (mkvDetPublicOpinion c μ₀ h_ui T (W ω) k -
          (N : ℝ)⁻¹ * ∑ i : Fin N, Z (W ω) k (U i ω)) ^ 2) ∂P =
        ∫ w, (∫ u, G (u, w) ∂μU) ∂μW := by
    change ∫ ω, G (fun i ↦ U i ω, W ω) ∂P = _
    rw [← integral_map (hUall_m.prodMk hWm).aemeasurable hG_m.aestronglyMeasurable,
      hU_W.map_prod_eq_prod_map_map hUall_m.aemeasurable hWm.aemeasurable,
      integral_prod_symm _ hG_int]
  have hinner_eq (w : Fin T → Fin M₀ → Fin 2) :
      ∫ u, G (u, w) ∂μU = (N : ℝ)⁻¹ * ∑ k : Fin K,
        mkvDetPublicOpinion c μ₀ h_ui T w k * (1 - mkvDetPublicOpinion c μ₀ h_ui T w k) := by
    rw [show ∫ u, G (u, w) ∂μU = ∫ ω, G (fun i ↦ U i ω, w) ∂P from
      integral_map hUall_m.aemeasurable
        (hG_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]
    change ∫ ω, (∑ k : Fin K,
        (mkvDetPublicOpinion c μ₀ h_ui T w k - (N : ℝ)⁻¹ * ∑ i : Fin N, Z w k (U i ω)) ^ 2) ∂P = _
    have hint_k (k : Fin K) : Integrable (fun ω ↦
        (mkvDetPublicOpinion c μ₀ h_ui T w k - (N : ℝ)⁻¹ * ∑ i : Fin N, Z w k (U i ω)) ^ 2) P :=
      Integrable.of_bound ((measurable_const.sub (measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ (hZm w k).comp (hUm i)))).pow_const 2
        ).aestronglyMeasurable 4 (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hp := mkvDetPublicOpinion_mem_communitySimplex c μ₀ h_ui T w
          have ha0 := hp.1 k; have ha1 := coord_le_one_of_mem_communitySimplex hp k
          obtain ⟨hb0, hb1⟩ := havg_le w k (fun i ↦ U i ω); nlinarith)
    rw [integral_finsetSum _ fun k _ ↦ hint_k k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let p_k : ℝ := mkvDetPublicOpinion c μ₀ h_ui T w k
    let Y (i : Fin N) (ω : Ω) : ℝ := Z w k (U i ω) - p_k
    have hYm (i : Fin N) : Measurable (Y i) := ((hZm w k).comp (hUm i)).sub measurable_const
    have hY_bd (i : Fin N) (ω : Ω) : |Y i ω| ≤ 1 := by
      have hp := mkvDetPublicOpinion_mem_communitySimplex c μ₀ h_ui T w
      have ha0 := hp.1 k; have ha1 := coord_le_one_of_mem_communitySimplex hp k
      rw [abs_le]; rcases hZ_01 w k (U i ω) with h | h <;> dsimp only [Y, p_k] <;>
        constructor <;> linarith
    have hZi (i : Fin N) : Integrable (fun ω ↦ Z w k (U i ω)) P :=
      Integrable.of_bound ((hZm w k).comp (hUm i)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; rcases hZ_01 w k (U i ω) with h | h <;> simp [h])
    have hY_mean (i : Fin N) : ∫ ω, Y i ω ∂P = 0 := by
      rw [integral_sub (hZi i) (integrable_const p_k), hZ_mean w k i, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hfun_eq : (fun ω ↦ (p_k - (N : ℝ)⁻¹ * ∑ i : Fin N, Z w k (U i ω)) ^ 2) =
        fun ω ↦ (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, Y i ω * Y j ω := funext fun ω ↦ by
      have hlin : p_k - (N : ℝ)⁻¹ * ∑ i : Fin N, Z w k (U i ω) =
          -((N : ℝ)⁻¹ * ∑ i : Fin N, Y i ω) := by
        simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hN0]; ring
      rw [hlin, neg_sq, mul_pow, show (∑ i : Fin N, Y i ω) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, Y i ω * Y j ω by rw [sq, Finset.sum_mul_sum]]
    have hprod_int (i j : Fin N) : Integrable (fun ω ↦ Y i ω * Y j ω) P :=
      Integrable.of_bound ((hYm i).mul (hYm j)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [hY_bd i ω, hY_bd j ω, abs_nonneg (Y i ω), abs_nonneg (Y j ω)])
    rw [hfun_eq, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
    have hinner_sum (i : Fin N) : ∫ ω, (∑ j : Fin N, Y i ω * Y j ω) ∂P = p_k * (1 - p_k) := by
      rw [integral_finsetSum _ fun j _ ↦ hprod_int i j, Finset.sum_eq_single i]
      · simp_rw [show ∀ ω, Y i ω * Y i ω = Z w k (U i ω) * (1 - 2 * p_k) + p_k ^ 2 from fun ω ↦ by
          dsimp only [Y]; rcases hZ_01 w k (U i ω) with h | h <;> rw [h] <;> ring]
        rw [integral_add ((hZi i).mul_const _) (integrable_const _), integral_mul_const,
          hZ_mean w k i, integral_const, probReal_univ, smul_eq_mul, one_mul]
        dsimp only [p_k]; ring
      · intro j _ hji
        have hindY : IndepFun (Y i) (Y j) P :=
          (hU_pair i j hji.symm).comp ((hZm w k).sub measurable_const)
            ((hZm w k).sub measurable_const)
        change ∫ ω, (Y i * Y j) ω ∂P = 0
        rw [hindY.integral_mul_eq_mul_integral
          (hYm i).aestronglyMeasurable (hYm j).aestronglyMeasurable, hY_mean i, zero_mul]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    simp_rw [hinner_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    change (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (p_k * (1 - p_k))) = (N : ℝ)⁻¹ * (p_k * (1 - p_k))
    field_simp [hN0]
  rw [hlhs_fub]; simp_rw [hinner_eq]; rw [integral_const_mul]; congr 1
  exact integral_map hWm.aemeasurable (Measurable.of_discrete (f := fun w ↦ ∑ k : Fin K,
    mkvDetPublicOpinion c μ₀ h_ui T w k *
      (1 - mkvDetPublicOpinion c μ₀ h_ui T w k))).aestronglyMeasurable

private lemma mkv_localError_bound_of_sum_quad {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (T : ℕ) {Q : ℝ} (hQ : ∀ p ∈ communitySimplex K, ∑ k : Fin K, p k * (1 - p k) ≤ Q) :
    localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T ≤
      Real.sqrt K * Real.sqrt (Q / (N : ℝ)) := by
  rw [localError_of_const_agent _ _ _ _ T fun _ ↦ rfl]; simp_rw [mkvApprox_apply]
  let h_ui : unitInterval := hclocks.rateUnitInterval; let μ₀ := P.map (χ 0)
  let u : Ω → Fin K → ℝ := fun ω k ↦
    mkvDetPublicOpinion c μ₀ h_ui T (fun s : Fin T ↦ X0 s.1 ω) k -
      empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k
  have haeP := mkvPublicOpinion_ae_eq_mkvDetPublicOpinion c hiid hclocks T
  have hae1 : (fun ω ↦ ∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k -
      empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
        (mkvOpinion P c χ X0 B T) ω k|) =ᵐ[P]
      fun ω ↦ ∑ k : Fin K, |u ω k| := haeP.mono fun ω hP ↦ by dsimp only [u]; rw [hP]
  have hae2 : (fun ω ↦ ∑ k : Fin K, (mkvPublicOpinion P c χ X0 B T ω k -
      empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
        (mkvOpinion P c χ X0 B T) ω k) ^ 2) =ᵐ[P]
      fun ω ↦ ∑ k : Fin K, u ω k ^ 2 := haeP.mono fun ω hP ↦ by dsimp only [u]; rw [hP]
  rw [integral_congr_ae hae1]
  have hcs := integral_l1_le_sqrt_mul_sqrt_integral_sum_sq (P := P) (u := u)
    (fun k ↦ ((Measurable.of_discrete (f := fun w ↦ mkvDetPublicOpinion c μ₀ h_ui T w k)).comp
        (measurable_pi_iff.mpr fun s ↦ hiid.2.1 s.1)).sub
      (measurable_empiricalCommunityOpinion_apply
        (fun i ↦ AgentFeatures.measurable_community.comp (hiid.1 i))
        (measurable_mkvOpinion P c hiid.1 hiid.2.1 hclocks.2.1 T) k))
    (C := 1) fun ω k ↦ by
      have hp := mkvDetPublicOpinion_mem_communitySimplex c μ₀ h_ui T (fun s : Fin T ↦ X0 s.1 ω)
      have hq := empiricalCommunityOpinion_mem_communitySimplex
        (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω
      have ha0 := hp.1 k; have ha1 := coord_le_one_of_mem_communitySimplex hp k
      have hb0 := hq.1 k; have hb1 := coord_le_one_of_mem_communitySimplex hq k
      rw [abs_le]; constructor <;> linarith
  rw [← integral_congr_ae hae2,
    integral_sum_sq_mkvPublicOpinion_sub_empirical_eq c hiid hclocks T] at hcs
  have hquad_int : Integrable (fun ω ↦ ∑ k : Fin K,
      mkvDetPublicOpinion c μ₀ h_ui T (fun s : Fin T ↦ X0 s.1 ω) k *
        (1 - mkvDetPublicOpinion c μ₀ h_ui T (fun s : Fin T ↦ X0 s.1 ω) k)) P :=
    Integrable.of_bound ((Measurable.of_discrete (f := fun w ↦ ∑ k : Fin K,
        mkvDetPublicOpinion c μ₀ h_ui T w k * (1 - mkvDetPublicOpinion c μ₀ h_ui T w k))).comp
      (measurable_pi_iff.mpr fun s ↦ hiid.2.1 s.1)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        have hp := mkvDetPublicOpinion_mem_communitySimplex c μ₀ h_ui T (fun s : Fin T ↦ X0 s.1 ω)
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp.1 k)
          (sub_nonneg.mpr (coord_le_one_of_mem_communitySimplex hp k)))]
        exact sum_mul_one_sub_le_one_of_mem_communitySimplex hp)
  have hquad_le : (N : ℝ)⁻¹ * ∫ ω, (∑ k : Fin K,
        mkvPublicOpinion P c χ X0 B T ω k * (1 - mkvPublicOpinion P c χ X0 B T ω k)) ∂P ≤
        Q / (N : ℝ) := by
    rw [integral_congr_ae (haeP.mono fun ω hP ↦ by rw [hP]), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((integral_mono hquad_int (integrable_const Q) fun ω ↦
      hQ _ (mkvDetPublicOpinion_mem_communitySimplex c μ₀ h_ui T _)).trans (by simp))
      (by positivity)
  exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hquad_le) (Real.sqrt_nonneg K))

/-- Repaired general-$K$ local error bound for the McKean--Vlasov approximation:
$\mathcal{I}^N_{\mathrm{loc}}(\mathbf{P}^{\mathrm{MKV}}, T) \le \sqrt{K} / \sqrt{N}$. -/
theorem localError_mkvApprox_le {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (T : ℕ) :
    localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T ≤
      Real.sqrt K / Real.sqrt N :=
  (mkv_localError_bound_of_sum_quad c hiid hclocks T
    (fun _ hp ↦ sum_mul_one_sub_le_one_of_mem_communitySimplex hp)).trans_eq
    (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div])

/-- Sharp multi-community ($K \ge 2$) local error bound for the McKean--Vlasov approximation:
$\mathcal{I}^N_{\mathrm{loc}}(\mathbf{P}^{\mathrm{MKV}}, T) \le \sqrt{K - 1} / \sqrt{N}$. -/
theorem localError_mkvApprox_le_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (hK : 2 ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (T : ℕ) :
    localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T ≤
      Real.sqrt ((K : ℝ) - 1) / Real.sqrt N :=
  (mkv_localError_bound_of_sum_quad c hiid hclocks T
    (fun _ hp ↦ sum_mul_one_sub_le_of_two_le hK hp)).trans_eq (sqrt_mul_sqrt_sub_div_eq hK N)

/-- Exact single-community ($K = 1$) local error bound for the McKean--Vlasov approximation:
$\mathcal{I}^N_{\mathrm{loc}}(\mathbf{P}^{\mathrm{MKV}}, T) \le 1 / (2 \sqrt{N})$. -/
theorem localError_mkvApprox_one_le {Ω : Type*} [MeasurableSpace Ω]
    {N M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin 1) (Fin 1) ℝ) {h : ℝ} {χ : Fin N → Ω → AgentFeatures 1 M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (T : ℕ) :
    localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T ≤
      1 / (2 * Real.sqrt N) :=
  (mkv_localError_bound_of_sum_quad c hiid hclocks T
    (fun p _ ↦ sum_mul_one_sub_fin_one_le_quarter p)).trans_eq (sqrt_one_mul_sqrt_quarter_div_eq N)

end MkvLocalErrorBounds

end Papers.arxiv_2306_16553
