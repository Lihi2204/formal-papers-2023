module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Roth, Ying Cui, "On $O(n)$ Algorithms
   for Projection onto the Top-$k$-sum Sublevel Set", arXiv:2310.07224 (v2),
   https://arxiv.org/abs/2310.07224, DOI: https://doi.org/10.1007/s12532-024-00273-9. Original
   paper Copyright (c) 2024 Jake Roth, Ying Cui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07224.Defs
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Subdifferential of `topKSum`, Reduced ESGS KKT System, and Grid Difference Identities

Subdifferential structure of the top-$k$-sum operator, reduced $2 \times 2$ KKT candidate system,
and linking/contiguity/difference identities from Section 3.2, Appendix B.2, and Appendix C.2 of
Jake Roth and Ying Cui, *On $O(n)$ Algorithms for Projection onto the Top-$k$-sum Constraint*
(`arXiv:2310.07224v2`):

1. **Subdifferential of `topKSum` and KKT sufficiency**: characterizations of
   `TauCeti.subdifferential` of `topKSum` via `phiSet` and `(alphaIdx, betaIdx, gammaIdx)`, and KKT
   sufficiency for `projTopKSumBall`.
2. **Candidate primal-dual system and reduced KKT conditions**: `esgsRho`, `esgsTheta`,
   `esgsLambda`, `esgsThetaAddLambda`, `esgsCandidate`, `esgsDualMu`, unique $2 \times 2$
   solvability, KKT predicates `esgsKKT1`–`esgsKKT5` (`esgsKKTAll`), partial-sorting KKT
   sufficiency, and breakpoint uniqueness.
3. **Appendix B.2 initial, linking, contiguity, and difference identities**: initial KKT 1, 3, 4 at
   `(k - 1, k)`, linking/contiguity relations, polynomial difference identities, sharp sign
   equivalences, and `Fin 3` boundary counterexamples at `k₁ = k` and `k₀ = 0`.

## Main declarations

- `mem_subdifferential_topKSum_iff_mem_phiSet_and_inner_eq`,
  `permVec_mem_subdifferential_topKSum_iff`, `mem_subdifferential_topKSum_of_antitone_iff`,
  `mem_subdifferential_topKSum_iff`, `eq_projTopKSumBall_of_kkt`.
- `esgsRho`, `esgsTheta`, `esgsLambda`, `esgsThetaAddLambda`, `esgsCandidate`, `esgsDualMu`,
  `esgsLinearSystem_iff`, `esgsKKT1`–`esgsKKT5`, `esgsKKTAll`, `esgsCandidate_kkt_of_partial`,
  `esgsCandidate_eq_projTopKSumBall_of_esgsKKTAll`.
- `esgsInitial_kkt134`, `esgsLinking_not_kkt2_imp_kkt3`, `esgsLinking_kkt2_iff_not_kkt3_pred`,
  `esgsLinking_not_kkt4_imp_kkt5`, `esgsLinking_not_kkt5_iff_kkt4_succ`,
  `esgsContiguous_not_kkt2`, `esgsContiguous_kkt2`, `esgsContiguous_kkt3`,
  `esgsContiguous_not_kkt3`, `esgsBackward_not_kkt5_of_kkt4`, `esgsDelta_k0_theta`,
  `esgsDelta_k0_lambda`, `esgsDelta_k1_theta`, `esgsDelta_k1_lambda`,
  `esgsDelta_k1_thetaAddLambda`, `exists_esgsDelta_k0_lambda_nonpos_and_kkt2_at_eq`,
  `exists_esgsDelta_k1_theta_nonneg_and_kkt5_at_zero`.

## Source correspondence

Read against `topksum.tex` (`arXiv:2310.07224v2`):
- Section 3.2 & Appendix C.2:
  `mem_subdifferential_topKSum_of_antitone_iff`, `mem_subdifferential_topKSum_iff`,
  `eq_projTopKSumBall_of_kkt`, `esgsRho`, `esgsTheta`, `esgsLambda`, `esgsThetaAddLambda`,
  `esgsCandidate`, `esgsLinearSystem_iff`, `esgsKKT1`–`esgsKKT5`, `esgsKKTAll`,
  `esgsCandidate_eq_projTopKSumBall_of_esgsKKTAll`.
- Appendix B.2: `esgsInitial_kkt134`, `esgsLinking_*`,
  `esgsContiguous_*`, `esgsBackward_not_kkt5_of_kkt4`, `esgsDelta_*`,
  `exists_esgsDelta_k0_lambda_nonpos_and_kkt2_at_eq`,
  `exists_esgsDelta_k1_theta_nonneg_and_kkt5_at_zero`.

## Formalization Notes

- Boundary cases in Appendix B.2 (`topksum.tex`, Claim 4, lines
  1565–1629): item 2 divides by `k - k₁` (zero at `k₁ = k`,
  `exists_esgsDelta_k0_lambda_nonpos_and_kkt2_at_eq`) and item 3 cancels `k₀` (zero at `k₀ = 0`,
  `exists_esgsDelta_k1_theta_nonneg_and_kkt5_at_zero`); both `←` directions hold unconditionally
  and `↔` holds for `k < k₁` and `0 < k₀` respectively.
-/

public section

namespace Papers.arxiv_2310_07224

open Finset

/-! ### 1. Subdifferential of `topKSum` and KKT sufficiency -/

section Subdifferential
variable {n k : ℕ}
private def stdBasisVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ if j = i then (1 : ℝ) else 0)

/-- For `k ≤ n`, `μ` belongs to the convex subdifferential of `topKSum k` at `x₀` if and only if
`μ ∈ phiSet n k` and `inner ℝ μ x₀ = topKSum k x₀`. -/
theorem mem_subdifferential_topKSum_iff_mem_phiSet_and_inner_eq (hkn : k ≤ n)
    (x₀ μ : EuclideanSpace ℝ (Fin n)) :
    μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ (topKSum k x : EReal)) x₀ ↔
      μ ∈ phiSet n k ∧ inner ℝ μ x₀ = topKSum k x₀ := by
  rw [TauCeti.mem_subdifferential_coe_iff]; refine ⟨fun hsub ↦ ?_, fun ⟨hφ, heq⟩ x' ↦ ?_⟩
  · have h0 : topKSum k x₀ + inner ℝ ((0 : EuclideanSpace ℝ (Fin n)) - x₀) μ ≤
        topKSum k (0 : EuclideanSpace ℝ (Fin n)) := hsub 0
    rw [zero_sub, inner_neg_left, topKSum_zero_right, real_inner_comm] at h0
    have h2 : topKSum k x₀ + inner ℝ ((2 : ℝ) • x₀ - x₀) μ ≤ topKSum k ((2 : ℝ) • x₀) :=
      hsub ((2 : ℝ) • x₀)
    rw [show (2 : ℝ) • x₀ - x₀ = x₀ by ext i; simp; ring,
      topKSum_smul_nonneg k (by norm_num : (0 : ℝ) ≤ 2), real_inner_comm] at h2
    have heq : inner ℝ μ x₀ = topKSum k x₀ := by linarith
    have hle_all : ∀ z : EuclideanSpace ℝ (Fin n), inner ℝ μ z ≤ topKSum k z := fun z ↦ by
      have hz := hsub z
      rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm μ z, real_inner_comm μ x₀, heq] at hz
      linarith
    refine ⟨mem_phiSet_iff.mpr ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩, heq⟩
    · have hneg := hle_all (-stdBasisVec n i)
      have htop_neg : topKSum k (-stdBasisVec n i) ≤ 0 :=
        (topKSum_mono k fun j ↦ by
          simp only [stdBasisVec, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_zero, Pi.zero_apply]
          split_ifs <;> norm_num).trans_eq (topKSum_zero_right k)
      have hinn_neg : inner ℝ μ (-stdBasisVec n i) = -μ.ofLp i := by
        simp [stdBasisVec, PiLp.inner_apply]
      linarith
    · have hpos := hle_all (stdBasisVec n i)
      have htop_pos : topKSum k (stdBasisVec n i) ≤ 1 := by
        calc topKSum k (stdBasisVec n i)
            ≤ (k : ℝ) * 0 + ∑ j : Fin n, max ((stdBasisVec n i).ofLp j - 0) 0 :=
              topKSum_le_mul_add_sum_max hkn (stdBasisVec n i) 0
          _ = ∑ j : Fin n, if j = i then (1 : ℝ) else 0 := by
              rw [mul_zero, zero_add]
              exact sum_congr rfl fun j _ ↦ by
                simp only [stdBasisVec, sub_zero]; split_ifs <;> norm_num
          _ = 1 := by simp
      have hinn_pos : inner ℝ μ (stdBasisVec n i) = μ.ofLp i := by
        simp [stdBasisVec, PiLp.inner_apply]
      linarith
    · have h1 := hle_all (onesVec n); have h2' := hle_all (-onesVec n)
      have htop1 : topKSum k (onesVec n) = (k : ℝ) := by
        simpa using topKSum_add_smul_onesVec hkn (0 : EuclideanSpace ℝ (Fin n)) 1
      have htop2 : topKSum k (-onesVec n) = -(k : ℝ) := by
        simpa using topKSum_add_smul_onesVec hkn (0 : EuclideanSpace ℝ (Fin n)) (-1)
      rw [inner_onesVec_right, htop1] at h1; rw [inner_neg_right, inner_onesVec_right, htop2] at h2'
      linarith
  · rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm μ x', real_inner_comm μ x₀, heq]
    linarith [inner_le_topKSum_of_mem_phiSet hφ x']

/-- Coordinate permutation equivariance of the subdifferential of `topKSum k`. -/
theorem permVec_mem_subdifferential_topKSum_iff (π : Equiv.Perm (Fin n))
    (x₀ μ : EuclideanSpace ℝ (Fin n)) :
    permVec π μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ (topKSum k x : EReal)) (permVec π x₀) ↔
      μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ (topKSum k x : EReal)) x₀ := by
  simp only [TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply, topKSum_permVec]
  refine ⟨fun h x' ↦ by
    simpa [← permVec_sub, inner_permVec, topKSum_permVec] using h (permVec π x'), fun h x' ↦ ?_⟩
  rw [show x' - permVec π x₀ = permVec π (permVec π.symm x' - x₀) by
    rw [permVec_sub, permVec_permVec_symm], inner_permVec]
  simpa [topKSum_permVec] using h (permVec π.symm x')

/-- Decomposition of `topKSum k x - inner ℝ μ x` around `kthSortedVal k hk hkn x` when
`∑ i, μ_i = k`. -/
theorem topKSum_sub_inner_eq_sum (hk : 1 ≤ k) (hkn : k ≤ n)
    (x μ : EuclideanSpace ℝ (Fin n)) (hsum : ∑ i : Fin n, μ.ofLp i = (k : ℝ)) :
    let θ := kthSortedVal k hk hkn x
    topKSum k x - inner ℝ μ x =
      ∑ i : Fin n, (max (x.ofLp i - θ) 0 - μ.ofLp i * (x.ofLp i - θ)) := by
  intro θ
  have htop : topKSum k x = (k : ℝ) * θ + ∑ i : Fin n, max (x.ofLp i - θ) 0 := by
    simpa [θ, kthSortedVal_def] using topKSum_eq_mul_kthSortedVal_add_sum_max hk hkn x
  have hinn : inner ℝ μ x = (k : ℝ) * θ + ∑ i : Fin n, μ.ofLp i * (x.ofLp i - θ) := by
    rw [← hsum, PiLp.inner_apply, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [htop, hinn, sum_sub_distrib]; ring

/-- Exact three-block characterization of the subdifferential of `topKSum k` at a nonincreasingly
ordered vector `x₀` (`Antitone x₀.ofLp`) for `1 ≤ k` and `k ≤ n`. -/
theorem mem_subdifferential_topKSum_of_antitone_iff (hk : 1 ≤ k) (hkn : k ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp) (μ : EuclideanSpace ℝ (Fin n)) :
    μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ (topKSum k x : EReal)) x₀ ↔
      (∀ i ∈ alphaIdx n (breakK0 k hk hkn x₀), μ.ofLp i = 1) ∧
        (∀ i ∈ betaIdx n (breakK0 k hk hkn x₀) (breakK1 k hk hkn x₀),
          0 ≤ μ.ofLp i ∧ μ.ofLp i ≤ 1) ∧
        (∑ i ∈ betaIdx n (breakK0 k hk hkn x₀) (breakK1 k hk hkn x₀), μ.ofLp i =
          ((k - breakK0 k hk hkn x₀ : ℕ) : ℝ)) ∧
        (∀ i ∈ gammaIdx n (breakK1 k hk hkn x₀), μ.ofLp i = 0) := by
  rw [mem_subdifferential_topKSum_iff_mem_phiSet_and_inner_eq hkn]
  set k₀ := breakK0 k hk hkn x₀; set k₁ := breakK1 k hk hkn x₀; set θ := kthSortedVal k hk hkn x₀
  have hsort : sortedVec x₀ = x₀ := sortedVec_eq_self_of_antitone hx₀
  have hk₀k : k₀ < k := breakK0_lt k hk hkn x₀
  have hk₀k₁ : k₀ ≤ k₁ := (breakK0_lt_breakK1 k hk hkn x₀).le
  have hk₀n : k₀ ≤ n := hk₀k.le.trans hkn
  have hα_gt : ∀ i ∈ alphaIdx n k₀, θ < x₀.ofLp i := fun i hi ↦ by
    simpa [θ, hsort] using (lt_breakK0_iff k hk hkn x₀ i).mp (mem_alphaIdx_iff.mp hi)
  have hβ_eq : ∀ i ∈ betaIdx n k₀ k₁, x₀.ofLp i = θ := fun i hi ↦ by
    simpa [θ, hsort] using (mem_beta_break_iff k hk hkn x₀ i).mp (mem_betaIdx_iff.mp hi)
  have hγ_lt : ∀ i ∈ gammaIdx n k₁, x₀.ofLp i < θ := fun i hi ↦ by
    simpa [θ, hsort] using (breakK1_le_iff k hk hkn x₀ i).mp (mem_gammaIdx_iff.mp hi)
  have hgap : ∀ hsum : ∑ i : Fin n, μ.ofLp i = (k : ℝ), topKSum k x₀ - inner ℝ μ x₀ =
      (∑ i ∈ alphaIdx n k₀, (1 - μ.ofLp i) * (x₀.ofLp i - θ)) +
        ∑ i ∈ gammaIdx n k₁, μ.ofLp i * (θ - x₀.ofLp i) := fun hsum ↦ by
    rw [topKSum_sub_inner_eq_sum hk hkn x₀ μ hsum]
    change ∑ i : Fin n, (max (x₀.ofLp i - θ) 0 - μ.ofLp i * (x₀.ofLp i - θ)) = _
    rw [sum_univ_eq_add_alpha_beta_gamma hk₀k₁]
    have hα_s : ∑ i ∈ alphaIdx n k₀, (max (x₀.ofLp i - θ) 0 - μ.ofLp i * (x₀.ofLp i - θ)) =
        ∑ i ∈ alphaIdx n k₀, (1 - μ.ofLp i) * (x₀.ofLp i - θ) :=
      sum_congr rfl fun i hi ↦ by rw [max_eq_left (sub_nonneg.mpr (hα_gt i hi).le)]; ring
    have hβ_s : ∑ i ∈ betaIdx n k₀ k₁, (max (x₀.ofLp i - θ) 0 - μ.ofLp i * (x₀.ofLp i - θ)) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hβ_eq i hi]; simp
    have hγ_s : ∑ i ∈ gammaIdx n k₁, (max (x₀.ofLp i - θ) 0 - μ.ofLp i * (x₀.ofLp i - θ)) =
        ∑ i ∈ gammaIdx n k₁, μ.ofLp i * (θ - x₀.ofLp i) :=
      sum_congr rfl fun i hi ↦ by rw [max_eq_right (sub_nonpos.mpr (hγ_lt i hi).le)]; ring
    rw [hα_s, hβ_s, hγ_s, add_zero]
  refine ⟨fun ⟨hφ, heq⟩ ↦ ?_, fun ⟨hα, hβ, hβsum, hγ⟩ ↦ ?_⟩
  · rcases mem_phiSet_iff.mp hφ with ⟨hbnd, hsum⟩
    have hα_nn : ∀ i ∈ alphaIdx n k₀, 0 ≤ (1 - μ.ofLp i) * (x₀.ofLp i - θ) := fun i hi ↦
      mul_nonneg (sub_nonneg.mpr (hbnd i).2) (sub_nonneg.mpr (hα_gt i hi).le)
    have hγ_nn : ∀ i ∈ gammaIdx n k₁, 0 ≤ μ.ofLp i * (θ - x₀.ofLp i) := fun i hi ↦
      mul_nonneg (hbnd i).1 (sub_nonneg.mpr (hγ_lt i hi).le)
    have hα0 : ∑ i ∈ alphaIdx n k₀, (1 - μ.ofLp i) * (x₀.ofLp i - θ) = 0 :=
      le_antisymm (by linarith [hgap hsum, sum_nonneg hγ_nn]) (sum_nonneg hα_nn)
    have hγ0 : ∑ i ∈ gammaIdx n k₁, μ.ofLp i * (θ - x₀.ofLp i) = 0 :=
      le_antisymm (by linarith [hgap hsum, sum_nonneg hα_nn]) (sum_nonneg hγ_nn)
    have hα_one : ∀ i ∈ alphaIdx n k₀, μ.ofLp i = 1 := fun i hi ↦ by
      rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hα_nn).mp hα0 i hi) with h | h
      · linarith
      · linarith [hα_gt i hi]
    have hγ_zero : ∀ i ∈ gammaIdx n k₁, μ.ofLp i = 0 := fun i hi ↦ by
      rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hγ_nn).mp hγ0 i hi) with h | h
      · exact h
      · linarith [hγ_lt i hi]
    refine ⟨hα_one, fun i hi ↦ hbnd i, ?_, hγ_zero⟩
    have hsplit := sum_univ_eq_add_alpha_beta_gamma hk₀k₁ μ.ofLp
    rw [hsum, sum_congr rfl hα_one, sum_const, card_alphaIdx hk₀n, nsmul_eq_mul, mul_one,
      sum_eq_zero hγ_zero, add_zero] at hsplit
    rw [Nat.cast_sub hk₀k.le]; linarith
  · have hbnd : ∀ i : Fin n, 0 ≤ μ.ofLp i ∧ μ.ofLp i ≤ 1 := fun i ↦ by
      rcases lt_or_ge i.1 k₀ with hiα | hiα
      · rw [hα i (mem_alphaIdx_iff.mpr hiα)]; norm_num
      · rcases lt_or_ge i.1 k₁ with hiβ | hiγ
        · exact hβ i (mem_betaIdx_iff.mpr ⟨hiα, hiβ⟩)
        · rw [hγ i (mem_gammaIdx_iff.mpr hiγ)]; norm_num
    have hsum : ∑ i : Fin n, μ.ofLp i = (k : ℝ) := by
      rw [sum_univ_eq_add_alpha_beta_gamma hk₀k₁, sum_congr rfl hα, sum_const, card_alphaIdx hk₀n,
        nsmul_eq_mul, mul_one, hβsum, sum_eq_zero hγ, add_zero, Nat.cast_sub hk₀k.le]; ring
    refine ⟨mem_phiSet_iff.mpr ⟨hbnd, hsum⟩, ?_⟩
    have hα0 : ∑ i ∈ alphaIdx n k₀, (1 - μ.ofLp i) * (x₀.ofLp i - θ) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hα i hi]; ring
    have hγ0 : ∑ i ∈ gammaIdx n k₁, μ.ofLp i * (θ - x₀.ofLp i) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hγ i hi]; ring
    linarith [hgap hsum]

/-- General three-block characterization of the subdifferential of `topKSum k` at an arbitrary
(possibly unsorted) vector `x₀ : EuclideanSpace ℝ (Fin n)` via `Tuple.sortDesc x₀.ofLp`. -/
theorem mem_subdifferential_topKSum_iff (hk : 1 ≤ k) (hkn : k ≤ n)
    (x₀ μ : EuclideanSpace ℝ (Fin n)) :
    μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ (topKSum k x : EReal)) x₀ ↔
      let π := Tuple.sortDesc x₀.ofLp
      (∀ i ∈ alphaIdx n (breakK0 k hk hkn x₀), (permVec π μ).ofLp i = 1) ∧
        (∀ i ∈ betaIdx n (breakK0 k hk hkn x₀) (breakK1 k hk hkn x₀),
          0 ≤ (permVec π μ).ofLp i ∧ (permVec π μ).ofLp i ≤ 1) ∧
        (∑ i ∈ betaIdx n (breakK0 k hk hkn x₀) (breakK1 k hk hkn x₀), (permVec π μ).ofLp i =
          ((k - breakK0 k hk hkn x₀ : ℕ) : ℝ)) ∧
        (∀ i ∈ gammaIdx n (breakK1 k hk hkn x₀), (permVec π μ).ofLp i = 0) := by
  dsimp only; rw [← permVec_mem_subdifferential_topKSum_iff (Tuple.sortDesc x₀.ofLp),
    ← sortedVec_eq_permVec_sortDesc,
    mem_subdifferential_topKSum_of_antitone_iff hk hkn (antitone_sortedVec x₀),
    breakK0_sortedVec, breakK1_sortedVec]

/-- Sufficiency of the KKT conditions for Euclidean projection onto `topKSumBall n k r`. -/
theorem eq_projTopKSumBall_of_kkt (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ xbar : EuclideanSpace ℝ (Fin n)} (hfeas : topKSum k xbar ≤ r) {lam : ℝ} (hlam : 0 ≤ lam)
    {μ : EuclideanSpace ℝ (Fin n)}
    (hμ : μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ (topKSum k x : EReal)) xbar)
    (hstat : xbar = x₀ - lam • μ) (hcomp : lam * (r - topKSum k xbar) = 0) :
    xbar = projTopKSumBall hk hkn r x₀ := by
  rw [eq_projTopKSumBall_iff hk hkn]; refine ⟨hfeas, fun y hy ↦ ?_⟩
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin n)))
    (topKSum k)).mp hμ y
  simp only [innerₗ_apply_apply] at hsub
  have hinn : inner ℝ μ (y - xbar) ≤ r - topKSum k xbar := by
    rw [real_inner_comm]; linarith [mem_topKSumBall_iff.mp hy]
  rw [show x₀ - xbar = lam • μ by rw [hstat]; abel, real_inner_smul_left]
  exact (mul_le_mul_of_nonneg_left hinn hlam).trans_eq hcomp
end Subdifferential

/-! ### 2. Candidate primal-dual linear system and reduced KKT conditions -/

section CandidateAndKKT
variable {n : ℕ}
/-- Determinant `k₀ * (k₁ - k₀) + (k - k₀)^2` of the $2 \times 2$ ESGS primal-dual linear system
associated with index pair `(k₀, k₁)`. -/
def esgsRho (k k₀ k₁ : ℕ) : ℝ := (k₀ : ℝ) * ((k₁ : ℝ) - (k₀ : ℝ)) + ((k : ℝ) - (k₀ : ℝ)) ^ 2
theorem esgsRho_def (k k₀ k₁ : ℕ) :
    esgsRho k k₀ k₁ = (k₀ : ℝ) * ((k₁ : ℝ) - (k₀ : ℝ)) + ((k : ℝ) - (k₀ : ℝ)) ^ 2 := by rfl

/-- Strict positivity of `esgsRho k k₀ k₁` for every valid candidate pair `k₀ < k` and `k ≤ k₁`. -/
theorem esgsRho_pos {k k₀ k₁ : ℕ} (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) : 0 < esgsRho k k₀ k₁ := by
  rw [esgsRho_def]
  nlinarith [Nat.cast_nonneg (α := ℝ) k₀, sub_pos.mpr (Nat.cast_lt (α := ℝ).mpr hk₀),
    sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr (hk₀.le.trans hk₁))]

/-- At the initial candidate pair `(k - 1, k)` (`1 ≤ k`), `esgsRho k (k - 1) k = k`. -/
@[simp] theorem esgsRho_init {k : ℕ} (hk : 1 ≤ k) : esgsRho k (k - 1) k = (k : ℝ) := by
  rw [esgsRho_def, Nat.cast_sub hk]; ring

/-- Primal tie-value candidate `θ(k₀, k₁)` solving the $2 \times 2$ ESGS linear system. -/
noncomputable def esgsTheta (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) : ℝ :=
  ((k₀ : ℝ) * (∑ i ∈ betaIdx n k₀ k₁, x₀.ofLp i) -
    ((k : ℝ) - (k₀ : ℝ)) * ((∑ i ∈ alphaIdx n k₀, x₀.ofLp i) - r)) / esgsRho k k₀ k₁
theorem esgsTheta_def (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) :
    esgsTheta r x₀ k k₀ k₁ =
      ((k₀ : ℝ) * (∑ i ∈ betaIdx n k₀ k₁, x₀.ofLp i) -
        ((k : ℝ) - (k₀ : ℝ)) * ((∑ i ∈ alphaIdx n k₀, x₀.ofLp i) - r)) / esgsRho k k₀ k₁ := by rfl

/-- Dual multiplier candidate `λ(k₀, k₁)` solving the $2 \times 2$ ESGS linear system. -/
noncomputable def esgsLambda (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) : ℝ :=
  (((k : ℝ) - (k₀ : ℝ)) * (∑ i ∈ betaIdx n k₀ k₁, x₀.ofLp i) +
    ((k₁ : ℝ) - (k₀ : ℝ)) * ((∑ i ∈ alphaIdx n k₀, x₀.ofLp i) - r)) / esgsRho k k₀ k₁
theorem esgsLambda_def (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) :
    esgsLambda r x₀ k k₀ k₁ =
      (((k : ℝ) - (k₀ : ℝ)) * (∑ i ∈ betaIdx n k₀ k₁, x₀.ofLp i) +
        ((k₁ : ℝ) - (k₀ : ℝ)) * ((∑ i ∈ alphaIdx n k₀, x₀.ofLp i) - r)) / esgsRho k k₀ k₁ := by rfl

/-- Combined threshold `(θ + λ)(k₀, k₁)` computed directly in each ESGS iteration. -/
noncomputable def esgsThetaAddLambda (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) : ℝ :=
  ((k : ℝ) * (∑ i ∈ betaIdx n k₀ k₁, x₀.ofLp i) +
    ((k₁ : ℝ) - (k : ℝ)) * ((∑ i ∈ alphaIdx n k₀, x₀.ofLp i) - r)) / esgsRho k k₀ k₁
theorem esgsThetaAddLambda_def (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) :
    esgsThetaAddLambda r x₀ k k₀ k₁ =
      ((k : ℝ) * (∑ i ∈ betaIdx n k₀ k₁, x₀.ofLp i) +
        ((k₁ : ℝ) - (k : ℝ)) * ((∑ i ∈ alphaIdx n k₀, x₀.ofLp i) - r)) / esgsRho k k₀ k₁ := by rfl

/-- `esgsThetaAddLambda` equals `esgsTheta + esgsLambda`. -/
@[simp, grind =] theorem esgsThetaAddLambda_eq_add (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k k₀ k₁ : ℕ) :
    esgsThetaAddLambda r x₀ k k₀ k₁ = esgsTheta r x₀ k k₀ k₁ + esgsLambda r x₀ k k₀ k₁ := by
  rw [esgsThetaAddLambda_def, esgsTheta_def, esgsLambda_def, ← add_div]; congr 1; ring

/-- Candidate primal vector `x'(k₀, k₁)` with entries `x₀_i - λ` on `alphaIdx n k₀`, `θ` on
`betaIdx n k₀ k₁`, and `x₀_i` on `gammaIdx n k₁`. -/
noncomputable def esgsCandidate (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if i.1 < k₀ then x₀.ofLp i - esgsLambda r x₀ k k₀ k₁
    else if i.1 < k₁ then esgsTheta r x₀ k k₀ k₁ else x₀.ofLp i
theorem esgsCandidate_def (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) :
    esgsCandidate r x₀ k k₀ k₁ = WithLp.toLp 2 fun i : Fin n ↦
      if i.1 < k₀ then x₀.ofLp i - esgsLambda r x₀ k k₀ k₁
      else if i.1 < k₁ then esgsTheta r x₀ k k₀ k₁ else x₀.ofLp i := by rfl
@[simp, grind =] theorem esgsCandidate_ofLp_apply (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k k₀ k₁ : ℕ) (i : Fin n) :
    (esgsCandidate r x₀ k k₀ k₁).ofLp i =
      if i.1 < k₀ then x₀.ofLp i - esgsLambda r x₀ k k₀ k₁
      else if i.1 < k₁ then esgsTheta r x₀ k k₀ k₁ else x₀.ofLp i := by rfl

theorem esgsCandidate_ofLp_of_mem_alphaIdx (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ)
    {i : Fin n} (hi : i ∈ alphaIdx n k₀) :
    (esgsCandidate r x₀ k k₀ k₁).ofLp i = x₀.ofLp i - esgsLambda r x₀ k k₀ k₁ := by
  simp [esgsCandidate_ofLp_apply, mem_alphaIdx_iff.mp hi]
theorem esgsCandidate_ofLp_of_mem_betaIdx (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ)
    {i : Fin n} (hi : i ∈ betaIdx n k₀ k₁) :
    (esgsCandidate r x₀ k k₀ k₁).ofLp i = esgsTheta r x₀ k k₀ k₁ := by
  rcases mem_betaIdx_iff.mp hi with ⟨hge, hlt⟩
  simp [esgsCandidate_ofLp_apply, show ¬ i.1 < k₀ by omega, hlt]
theorem esgsCandidate_ofLp_of_mem_gammaIdx (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    {k₀ k₁ : ℕ} (hk₀₁ : k₀ ≤ k₁) {i : Fin n} (hi : i ∈ gammaIdx n k₁) :
    (esgsCandidate r x₀ k k₀ k₁).ofLp i = x₀.ofLp i := by
  have hge := mem_gammaIdx_iff.mp hi
  simp [esgsCandidate_ofLp_apply, show ¬ i.1 < k₀ by omega, show ¬ i.1 < k₁ by omega]

/-- Unique solvability of the $2 \times 2$ ESGS linear system for `(lam, theta)` when `k₀ < k` and
`k ≤ k₁`. -/
theorem esgsLinearSystem_iff (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k k₀ k₁ : ℕ}
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (lam theta : ℝ) :
    ((k₀ : ℝ) * lam = (∑ i ∈ alphaIdx n k₀, x₀.ofLp i) - r + theta * ((k : ℝ) - (k₀ : ℝ)) ∧
      ((k₁ : ℝ) - (k₀ : ℝ)) * theta =
        (∑ i ∈ betaIdx n k₀ k₁, x₀.ofLp i) - lam * ((k : ℝ) - (k₀ : ℝ))) ↔
      lam = esgsLambda r x₀ k k₀ k₁ ∧ theta = esgsTheta r x₀ k k₀ k₁ := by
  have hρ_ne : esgsRho k k₀ k₁ ≠ 0 := (esgsRho_pos hk₀ hk₁).ne'
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlam, htheta⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [esgsLambda_def, eq_div_iff hρ_ne, esgsRho_def]
    linear_combination ((k₁ : ℝ) - (k₀ : ℝ)) * h1 + ((k : ℝ) - (k₀ : ℝ)) * h2
  · rw [esgsTheta_def, eq_div_iff hρ_ne, esgsRho_def]
    linear_combination (k₀ : ℝ) * h2 - ((k : ℝ) - (k₀ : ℝ)) * h1
  · rw [hlam, htheta, esgsLambda_def, esgsTheta_def]; field_simp [hρ_ne]; rw [esgsRho_def]; ring
  · rw [hlam, htheta, esgsLambda_def, esgsTheta_def]; field_simp [hρ_ne]; rw [esgsRho_def]; ring

/-- First reduced ESGS KKT condition: `0 < esgsLambda r x₀ k k₀ k₁`. -/
def esgsKKT1 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) : Prop :=
  0 < esgsLambda r x₀ k k₀ k₁
@[simp, grind =] theorem esgsKKT1_iff (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) :
    esgsKKT1 r x₀ k k₀ k₁ ↔ 0 < esgsLambda r x₀ k k₀ k₁ := by rfl

/-- Second reduced ESGS KKT condition: `esgsTheta + esgsLambda < x₀_{k₀ - 1}` for `1 ≤ k₀`, and
`True` at `k₀ = 0` under the sentinel convention `x⁰_0 = +∞`. -/
def esgsKKT2 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) (hk₀n : k₀ ≤ n) : Prop :=
  ∀ h : 1 ≤ k₀, esgsTheta r x₀ k k₀ k₁ + esgsLambda r x₀ k k₀ k₁ < x₀.ofLp ⟨k₀ - 1, by omega⟩
@[simp, grind =] theorem esgsKKT2_iff (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ)
    (hk₀n : k₀ ≤ n) :
    esgsKKT2 r x₀ k k₀ k₁ hk₀n ↔ ∀ h : 1 ≤ k₀,
      esgsTheta r x₀ k k₀ k₁ + esgsLambda r x₀ k k₀ k₁ < x₀.ofLp ⟨k₀ - 1, by omega⟩ := by rfl
/-- At `k₀ = 0`, `esgsKKT2` holds unconditionally under the sentinel convention `x⁰_0 = +∞`. -/
theorem esgsKKT2_zero (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₁ : ℕ) :
    esgsKKT2 r x₀ k 0 k₁ (Nat.zero_le n) := fun h ↦ absurd h (by omega)

/-- Third reduced ESGS KKT condition: `x₀_{k₀} ≤ esgsTheta + esgsLambda`. -/
def esgsKKT3 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) (hk₀ : k₀ < n) : Prop :=
  x₀.ofLp ⟨k₀, hk₀⟩ ≤ esgsTheta r x₀ k k₀ k₁ + esgsLambda r x₀ k k₀ k₁
@[simp, grind =] theorem esgsKKT3_iff (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ)
    (hk₀ : k₀ < n) :
    esgsKKT3 r x₀ k k₀ k₁ hk₀ ↔
      x₀.ofLp ⟨k₀, hk₀⟩ ≤ esgsTheta r x₀ k k₀ k₁ + esgsLambda r x₀ k k₀ k₁ := by rfl

/-- Fourth reduced ESGS KKT condition: `esgsTheta ≤ x₀_{k₁ - 1}`. -/
def esgsKKT4 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) (hk₁ : 1 ≤ k₁)
    (hk₁n : k₁ ≤ n) : Prop :=
  esgsTheta r x₀ k k₀ k₁ ≤ x₀.ofLp ⟨k₁ - 1, by omega⟩
@[simp, grind =] theorem esgsKKT4_iff (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₁n : k₁ ≤ n) :
    esgsKKT4 r x₀ k k₀ k₁ hk₁ hk₁n ↔ esgsTheta r x₀ k k₀ k₁ ≤ x₀.ofLp ⟨k₁ - 1, by omega⟩ := by rfl

/-- Fifth reduced ESGS KKT condition: `x₀_{k₁} < esgsTheta` for `k₁ < n`, and `True` at `k₁ = n`
under the sentinel convention `x⁰_{n + 1} = -∞`. -/
def esgsKKT5 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) : Prop :=
  ∀ h : k₁ < n, x₀.ofLp ⟨k₁, h⟩ < esgsTheta r x₀ k k₀ k₁
@[simp, grind =] theorem esgsKKT5_iff (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) :
    esgsKKT5 r x₀ k k₀ k₁ ↔ ∀ h : k₁ < n, x₀.ofLp ⟨k₁, h⟩ < esgsTheta r x₀ k k₀ k₁ := by rfl
/-- At `k₁ = n`, `esgsKKT5` holds under the sentinel convention `x⁰_{n + 1} = -∞`. -/
theorem esgsKKT5_full (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ : ℕ) :
    esgsKKT5 r x₀ k k₀ n := fun h ↦ absurd h (lt_irrefl n)

/-- Conjunction of all five reduced ESGS KKT conditions at a candidate pair `k₀ < k ≤ k₁ ≤ n`. -/
def esgsKKTAll (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k k₀ k₁ : ℕ} (hk₀ : k₀ < k)
    (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) : Prop :=
  esgsKKT1 r x₀ k k₀ k₁ ∧ esgsKKT2 r x₀ k k₀ k₁ (by omega) ∧ esgsKKT3 r x₀ k k₀ k₁ (by omega) ∧
    esgsKKT4 r x₀ k k₀ k₁ (by omega) hk₁n ∧ esgsKKT5 r x₀ k k₀ k₁
@[simp, grind =] theorem esgsKKTAll_iff (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k k₀ k₁ : ℕ}
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) :
    esgsKKTAll r x₀ hk₀ hk₁ hk₁n ↔
      esgsKKT1 r x₀ k k₀ k₁ ∧ esgsKKT2 r x₀ k k₀ k₁ (by omega) ∧
        esgsKKT3 r x₀ k k₀ k₁ (by omega) ∧ esgsKKT4 r x₀ k k₀ k₁ (by omega) hk₁n ∧
        esgsKKT5 r x₀ k k₀ k₁ := by rfl

/-- Candidate subgradient `μ(k₀, k₁)` associated with the ESGS primal-dual pair
`(esgsTheta, esgsLambda)`. -/
noncomputable def esgsDualMu (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if i.1 < k₀ then (1 : ℝ)
    else if i.1 < k₁ then (x₀.ofLp i - esgsTheta r x₀ k k₀ k₁) / esgsLambda r x₀ k k₀ k₁ else 0

/-- Sufficiency of reduced KKT conditions 1–4 and tail separation under partial sorting on the
first `k₁` coordinates. -/
theorem esgsCandidate_kkt_of_partial {k k₀ k₁ : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hhead : ∀ ⦃i j : Fin n⦄, i.1 ≤ j.1 → j.1 < k₁ → x₀.ofLp j ≤ x₀.ofLp i)
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n)
    (hkkt1 : esgsKKT1 r x₀ k k₀ k₁) (hkkt2 : esgsKKT2 r x₀ k k₀ k₁ (by omega))
    (hkkt3 : esgsKKT3 r x₀ k k₀ k₁ (by omega)) (hkkt4 : esgsKKT4 r x₀ k k₀ k₁ (by omega) hk₁n)
    (htail : ∀ i : Fin n, k₁ ≤ i.1 → x₀.ofLp i < esgsTheta r x₀ k k₀ k₁) :
    let x' := esgsCandidate r x₀ k k₀ k₁
    let μ := esgsDualMu r x₀ k k₀ k₁
    topKSum k x' = r ∧
      μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ (topKSum k x : EReal)) x' ∧
      x' = x₀ - esgsLambda r x₀ k k₀ k₁ • μ ∧ x' = projTopKSumBall hk hkn r x₀ := by
  rw [esgsKKT1_iff] at hkkt1
  set lam := esgsLambda r x₀ k k₀ k₁; set θ := esgsTheta r x₀ k k₀ k₁
  set x' := esgsCandidate r x₀ k k₀ k₁; set μ := esgsDualMu r x₀ k k₀ k₁
  have hlam_ne : lam ≠ 0 := hkkt1.ne'
  have hk₀₁ : k₀ ≤ k₁ := hk₀.le.trans hk₁
  have hk₀n : k₀ ≤ n := hk₀₁.trans hk₁n
  have hlin := (esgsLinearSystem_iff r x₀ hk₀ hk₁ lam θ).mpr ⟨rfl, rfl⟩
  have hα_gt : ∀ i ∈ alphaIdx n k₀, θ < x'.ofLp i := fun i hi ↦ by
    have hi_lt := mem_alphaIdx_iff.mp hi
    have hmono := hhead (j := ⟨k₀ - 1, by omega⟩) (show i.1 ≤ k₀ - 1 by omega)
      (show k₀ - 1 < k₁ by omega)
    rw [esgsCandidate_ofLp_of_mem_alphaIdx r x₀ k k₀ k₁ hi]; linarith [hkkt2 (by omega)]
  have hβ_eq : ∀ i ∈ betaIdx n k₀ k₁, x'.ofLp i = θ := fun i hi ↦
    esgsCandidate_ofLp_of_mem_betaIdx r x₀ k k₀ k₁ hi
  have hγ_lt : ∀ i ∈ gammaIdx n k₁, x'.ofLp i < θ := fun i hi ↦ by
    rw [esgsCandidate_ofLp_of_mem_gammaIdx r x₀ k hk₀₁ hi]; exact htail i (mem_gammaIdx_iff.mp hi)
  have hbnd : ∀ i : Fin n, 0 ≤ μ.ofLp i ∧ μ.ofLp i ≤ 1 := fun i ↦ by
    rcases lt_or_ge i.1 k₀ with hiα | hiα
    · simp [μ, esgsDualMu, hiα]
    · rcases lt_or_ge i.1 k₁ with hiβ | hiγ
      · have hμi : μ.ofLp i = (x₀.ofLp i - θ) / lam := by
          simp [μ, esgsDualMu, show ¬ i.1 < k₀ by omega, hiβ]; rfl
        have hm1 := hhead (j := ⟨k₁ - 1, by omega⟩) (show i.1 ≤ k₁ - 1 by omega)
          (show k₁ - 1 < k₁ by omega)
        have hm2 := hhead (i := ⟨k₀, by omega⟩) hiα hiβ
        rw [hμi]; exact ⟨div_nonneg (by linarith [esgsKKT4_iff _ _ _ _ _ _ _ |>.mp hkkt4]) hkkt1.le,
          (div_le_one hkkt1).mpr (by linarith [esgsKKT3_iff _ _ _ _ _ _ |>.mp hkkt3])⟩
      · simp [μ, esgsDualMu, show ¬ i.1 < k₀ by omega, show ¬ i.1 < k₁ by omega]
  have hβsum : ∑ i ∈ betaIdx n k₀ k₁, μ.ofLp i = (k : ℝ) - (k₀ : ℝ) := by
    have hcongr : ∑ i ∈ betaIdx n k₀ k₁, μ.ofLp i = ∑ i ∈ betaIdx n k₀ k₁, (x₀.ofLp i - θ) / lam :=
      sum_congr rfl fun i hi ↦ by
        rcases mem_betaIdx_iff.mp hi with ⟨_, hlt⟩
        simp [μ, esgsDualMu, show ¬ i.1 < k₀ by omega, hlt]; rfl
    rw [hcongr, ← sum_div, sum_sub_distrib, sum_const, card_betaIdx hk₀₁ hk₁n, nsmul_eq_mul,
      Nat.cast_sub hk₀₁, div_eq_iff hlam_ne]; linarith [hlin.2]
  have hγ_μ0 : ∀ i ∈ gammaIdx n k₁, μ.ofLp i = 0 := fun i hi ↦ by
    have := mem_gammaIdx_iff.mp hi
    simp [μ, esgsDualMu, show ¬ i.1 < k₀ by omega, show ¬ i.1 < k₁ by omega]
  have hφ : μ ∈ phiSet n k := by
    refine mem_phiSet_iff.mpr ⟨hbnd, ?_⟩
    have hc : ∑ i ∈ alphaIdx n k₀, μ.ofLp i = ∑ _i ∈ alphaIdx n k₀, (1 : ℝ) :=
      sum_congr rfl fun i hi ↦ by simp [μ, esgsDualMu, mem_alphaIdx_iff.mp hi]
    rw [sum_univ_eq_add_alpha_beta_gamma hk₀₁, hc, sum_const, card_alphaIdx hk₀n, nsmul_eq_mul,
      mul_one, hβsum, sum_eq_zero hγ_μ0]; ring
  have hsumα_x' : ∑ i ∈ alphaIdx n k₀, x'.ofLp i =
      (∑ i ∈ alphaIdx n k₀, x₀.ofLp i) - (k₀ : ℝ) * lam := by
    have hc : ∑ i ∈ alphaIdx n k₀, x'.ofLp i = ∑ i ∈ alphaIdx n k₀, (x₀.ofLp i - lam) :=
      sum_congr rfl fun i hi ↦ esgsCandidate_ofLp_of_mem_alphaIdx r x₀ k k₀ k₁ hi
    rw [hc, sum_sub_distrib, sum_const, card_alphaIdx hk₀n, nsmul_eq_mul]
  have hinn_r : inner ℝ μ x' = r := by
    have hαs : ∑ i ∈ alphaIdx n k₀, inner ℝ (μ.ofLp i) (x'.ofLp i) =
        ∑ i ∈ alphaIdx n k₀, x'.ofLp i :=
      sum_congr rfl fun i hi ↦ by simp [μ, esgsDualMu, mem_alphaIdx_iff.mp hi]
    have hβs : ∑ i ∈ betaIdx n k₀ k₁, inner ℝ (μ.ofLp i) (x'.ofLp i) =
        ((k : ℝ) - (k₀ : ℝ)) * θ := by
      have hc : ∑ i ∈ betaIdx n k₀ k₁, inner ℝ (μ.ofLp i) (x'.ofLp i) =
          ∑ i ∈ betaIdx n k₀ k₁, μ.ofLp i * θ :=
        sum_congr rfl fun i hi ↦ by rw [hβ_eq i hi]; simp [mul_comm]
      rw [hc, ← sum_mul, hβsum]
    have hγs : ∑ i ∈ gammaIdx n k₁, inner ℝ (μ.ofLp i) (x'.ofLp i) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hγ_μ0 i hi]; simp
    rw [PiLp.inner_apply, sum_univ_eq_add_alpha_beta_gamma hk₀₁, hαs, hsumα_x', hβs, hγs]
    linarith [hlin.1]
  have htop_le : topKSum k x' ≤ r := by
    have hαm : ∑ i ∈ alphaIdx n k₀, max (x'.ofLp i - θ) 0 = ∑ i ∈ alphaIdx n k₀, (x'.ofLp i - θ) :=
      sum_congr rfl fun i hi ↦ max_eq_left (sub_nonneg.mpr (hα_gt i hi).le)
    have hβm : ∑ i ∈ betaIdx n k₀ k₁, max (x'.ofLp i - θ) 0 = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hβ_eq i hi]; simp
    have hγm : ∑ i ∈ gammaIdx n k₁, max (x'.ofLp i - θ) 0 = 0 :=
      sum_eq_zero fun i hi ↦ max_eq_right (sub_nonpos.mpr (hγ_lt i hi).le)
    refine (topKSum_le_mul_add_sum_max hkn x' θ).trans_eq ?_
    rw [sum_univ_eq_add_alpha_beta_gamma hk₀₁, hαm, hβm, hγm, add_zero, add_zero,
      sum_sub_distrib, hsumα_x', sum_const, card_alphaIdx hk₀n, nsmul_eq_mul]; linarith [hlin.1]
  have htop_eq := le_antisymm htop_le (hinn_r ▸ inner_le_topKSum_of_mem_phiSet hφ x')
  have hμ_sub := (mem_subdifferential_topKSum_iff_mem_phiSet_and_inner_eq hkn x' μ).mpr
    ⟨hφ, hinn_r.trans htop_eq.symm⟩
  have hstat : x' = x₀ - lam • μ := by
    ext i; simp only [x', esgsCandidate_ofLp_apply, μ, esgsDualMu, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h1 h2
    · ring
    · change θ = x₀.ofLp i - lam * ((x₀.ofLp i - θ) / lam); rw [mul_div_cancel₀ _ hlam_ne]; ring
    · ring
  exact ⟨htop_eq, hμ_sub, hstat, eq_projTopKSumBall_of_kkt hk hkn htop_eq.le hkkt1.le hμ_sub hstat
    (by rw [htop_eq, sub_self, mul_zero])⟩

/-- Sufficiency of `esgsKKTAll` and breakpoint uniqueness: if `x₀` is ordered nonincreasingly and
`esgsKKTAll` holds at `(k₀, k₁)` (`k₀ < k ≤ k₁ ≤ n`), then `esgsCandidate r x₀ k k₀ k₁` is
nonincreasing, equals `projTopKSumBall hk hkn r x₀` with tight budget `topKSum = r`, and recovers
`k₀ = breakK0` and `k₁ = breakK1`. -/
theorem esgsCandidate_eq_projTopKSumBall_of_esgsKKTAll {k k₀ k₁ : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp)
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) (hkkt : esgsKKTAll r x₀ hk₀ hk₁ hk₁n) :
    let x' := esgsCandidate r x₀ k k₀ k₁
    Antitone x'.ofLp ∧ x' = projTopKSumBall hk hkn r x₀ ∧
      k₀ = breakK0 k hk hkn (projTopKSumBall hk hkn r x₀) ∧
      k₁ = breakK1 k hk hkn (projTopKSumBall hk hkn r x₀) := by
  rcases hkkt with ⟨hkkt1, hkkt2, hkkt3, hkkt4, hkkt5⟩
  set θ := esgsTheta r x₀ k k₀ k₁; set x' := esgsCandidate r x₀ k k₀ k₁
  have hk₀₁ : k₀ ≤ k₁ := hk₀.le.trans hk₁
  have htail : ∀ i : Fin n, k₁ ≤ i.1 → x₀.ofLp i < θ := fun i hi ↦
    (hx₀ (Fin.le_def.mpr hi)).trans_lt (hkkt5 (lt_of_le_of_lt hi i.isLt))
  obtain ⟨_, _, _, hproj⟩ := esgsCandidate_kkt_of_partial hk hkn
    (fun _ _ hij _ ↦ hx₀ (Fin.le_def.mpr hij)) hk₀ hk₁ hk₁n hkkt1 hkkt2 hkkt3 hkkt4 htail
  have hα_gt : ∀ i ∈ alphaIdx n k₀, θ < x'.ofLp i := fun i hi ↦ by
    have hi_lt := mem_alphaIdx_iff.mp hi
    have hmono : x₀.ofLp ⟨k₀ - 1, by omega⟩ ≤ x₀.ofLp i :=
      hx₀ (Fin.le_def.mpr (show i.1 ≤ k₀ - 1 by omega))
    rw [esgsCandidate_ofLp_of_mem_alphaIdx r x₀ k k₀ k₁ hi]; linarith [hkkt2 (by omega)]
  have hβ_eq : ∀ i ∈ betaIdx n k₀ k₁, x'.ofLp i = θ := fun i hi ↦
    esgsCandidate_ofLp_of_mem_betaIdx r x₀ k k₀ k₁ hi
  have hγ_lt : ∀ i ∈ gammaIdx n k₁, x'.ofLp i < θ := fun i hi ↦ by
    rw [esgsCandidate_ofLp_of_mem_gammaIdx r x₀ k hk₀₁ hi]; exact htail i (mem_gammaIdx_iff.mp hi)
  have hanti : Antitone x'.ofLp := fun i j hij ↦ by
    have hij_val := Fin.le_def.mp hij
    rcases lt_or_ge i.1 k₀ with hiα | hiα <;> rcases lt_or_ge j.1 k₀ with hjα | hjα
    · rw [esgsCandidate_ofLp_of_mem_alphaIdx r x₀ k k₀ k₁ (mem_alphaIdx_iff.mpr hiα),
        esgsCandidate_ofLp_of_mem_alphaIdx r x₀ k k₀ k₁ (mem_alphaIdx_iff.mpr hjα)]
      linarith [hx₀ hij]
    · rcases lt_or_ge j.1 k₁ with hjβ | hjγ
      · rw [hβ_eq j (mem_betaIdx_iff.mpr ⟨hjα, hjβ⟩)]; exact (hα_gt i (mem_alphaIdx_iff.mpr hiα)).le
      · exact (hγ_lt j (mem_gammaIdx_iff.mpr hjγ)).le.trans (hα_gt i (mem_alphaIdx_iff.mpr hiα)).le
    · omega
    · rcases lt_or_ge i.1 k₁ with hiβ | hiγ <;> rcases lt_or_ge j.1 k₁ with hjβ | hjγ
      · rw [hβ_eq i (mem_betaIdx_iff.mpr ⟨hiα, hiβ⟩), hβ_eq j (mem_betaIdx_iff.mpr ⟨hjα, hjβ⟩)]
      · rw [hβ_eq i (mem_betaIdx_iff.mpr ⟨hiα, hiβ⟩)]; exact (hγ_lt j (mem_gammaIdx_iff.mpr hjγ)).le
      · omega
      · rw [esgsCandidate_ofLp_of_mem_gammaIdx r x₀ k hk₀₁ (mem_gammaIdx_iff.mpr hiγ),
          esgsCandidate_ofLp_of_mem_gammaIdx r x₀ k hk₀₁ (mem_gammaIdx_iff.mpr hjγ)]; exact hx₀ hij
  have hsort_x' := sortedVec_eq_self_of_antitone hanti
  obtain ⟨_, hk₀_eq, hk₁_eq⟩ := eq_breakK0_and_eq_breakK1_of_order_structure hk hkn x' hk₀ hk₁ hk₁n
    (by simpa [hsort_x'] using hα_gt) (by simpa [hsort_x'] using hβ_eq)
    (by simpa [hsort_x'] using hγ_lt)
  exact ⟨hanti, hproj, hproj ▸ hk₀_eq, hproj ▸ hk₁_eq⟩

end CandidateAndKKT

/-! ### 3. Appendix B.2: Initial KKT validity, linking, contiguity, and difference identities -/

section AppendixB2

variable {n : ℕ}

/-- Splitting off the `(k₀ - 1)`-th entry from a sum over `alphaIdx n k₀`. -/
theorem sum_alphaIdx_pred {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hk₀n : k₀ ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∑ i ∈ alphaIdx n k₀, x₀.ofLp i =
      (∑ i ∈ alphaIdx n (k₀ - 1), x₀.ofLp i) + x₀.ofLp ⟨k₀ - 1, by omega⟩ := by
  let idx : Fin n := ⟨k₀ - 1, by omega⟩
  have heq : alphaIdx n k₀ = insert idx (alphaIdx n (k₀ - 1)) := by
    ext i; simp only [mem_alphaIdx_iff, mem_insert, Fin.ext_iff, idx]; omega
  rw [heq, sum_insert (by simp [mem_alphaIdx_iff, idx]), add_comm]

/-- Splitting off the `(k₀ - 1)`-th entry from a sum over `betaIdx n (k₀ - 1) k₁`. -/
theorem sum_betaIdx_pred_left {k₀ k₁ : ℕ} (hk₀ : 1 ≤ k₀) (hk₀₁ : k₀ ≤ k₁) (hk₁n : k₁ ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∑ i ∈ betaIdx n (k₀ - 1) k₁, x₀.ofLp i =
      (∑ i ∈ betaIdx n k₀ k₁, x₀.ofLp i) + x₀.ofLp ⟨k₀ - 1, by omega⟩ := by
  let idx : Fin n := ⟨k₀ - 1, by omega⟩
  have heq : betaIdx n (k₀ - 1) k₁ = insert idx (betaIdx n k₀ k₁) := by
    ext i; simp only [mem_betaIdx_iff, mem_insert, Fin.ext_iff, idx]; omega
  rw [heq, sum_insert (by simp [mem_betaIdx_iff, idx]; omega), add_comm]

private lemma sum_betaIdx_succ_right {k₀ k₁ : ℕ} (hk₀₁ : k₀ ≤ k₁) (hk₁n : k₁ < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∑ i ∈ betaIdx n k₀ (k₁ + 1), x₀.ofLp i =
      (∑ i ∈ betaIdx n k₀ k₁, x₀.ofLp i) + x₀.ofLp ⟨k₁, hk₁n⟩ := by
  let idx : Fin n := ⟨k₁, hk₁n⟩
  have heq : betaIdx n k₀ (k₁ + 1) = insert idx (betaIdx n k₀ k₁) := by
    ext i; simp only [mem_betaIdx_iff, mem_insert, Fin.ext_iff, idx]; omega
  rw [heq, sum_insert (by simp [mem_betaIdx_iff, idx]), add_comm]

/-- Initial KKT validity at `(k - 1, k)`: for `1 ≤ k`, `k ≤ n`, `Antitone x₀.ofLp`, and
`r < topKSum k x₀`, reduced KKT conditions 1, 3, and 4 hold at `(k - 1, k)`. -/
theorem esgsInitial_kkt134 {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp) (hr : r < topKSum k x₀) :
    esgsKKT1 r x₀ k (k - 1) k ∧ esgsKKT3 r x₀ k (k - 1) k (by omega) ∧
      esgsKKT4 r x₀ k (k - 1) k hk hkn := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hSβ : ∑ i ∈ betaIdx n (k - 1) k, x₀.ofLp i = x₀.ofLp ⟨k - 1, by omega⟩ := by
    rw [sum_betaIdx_pred_left hk le_rfl hkn, betaIdx_self, sum_empty, zero_add]
  have htop : (∑ i ∈ alphaIdx n (k - 1), x₀.ofLp i) + x₀.ofLp ⟨k - 1, by omega⟩ = topKSum k x₀ := by
    rw [← sum_alphaIdx_pred hk hkn, topKSum_of_antitone hx₀ k, alphaIdx_def, sum_filter]
  have hlam : esgsLambda r x₀ k (k - 1) k = (topKSum k x₀ - r) / (k : ℝ) := by
    rw [esgsLambda_def, esgsRho_init hk, hSβ, Nat.cast_sub hk, Nat.cast_one]; congr 1; linarith
  have htl : esgsTheta r x₀ k (k - 1) k + esgsLambda r x₀ k (k - 1) k =
      x₀.ofLp ⟨k - 1, by omega⟩ := by
    rw [← esgsThetaAddLambda_eq_add, esgsThetaAddLambda_def, esgsRho_init hk, hSβ, sub_self,
      zero_mul, add_zero, mul_div_cancel_left₀ _ hk_pos.ne']
  have hpos : 0 < esgsLambda r x₀ k (k - 1) k := by rw [hlam]; exact div_pos (by linarith) hk_pos
  exact ⟨esgsKKT1_iff _ _ _ _ _ |>.mpr hpos, esgsKKT3_iff _ _ _ _ _ _ |>.mpr htl.ge,
    esgsKKT4_iff _ _ _ _ _ _ _ |>.mpr (by linarith)⟩

/-- Linking relation (1): for a nonincreasing `x₀`, `¬ esgsKKT2` at `(k₀, k₁)` implies `esgsKKT3` at
`(k₀, k₁)`. -/
theorem esgsLinking_not_kkt2_imp_kkt3 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : Antitone x₀.ofLp) {k k₀ k₁ : ℕ} (hk₀ : k₀ < n)
    (hnot2 : ¬ esgsKKT2 r x₀ k k₀ k₁ hk₀.le) :
    esgsKKT3 r x₀ k k₀ k₁ hk₀ := by
  rw [esgsKKT2_iff] at hnot2; push Not at hnot2; rcases hnot2 with ⟨h1, hge⟩
  exact esgsKKT3_iff _ _ _ _ _ _ |>.mpr
    ((hx₀ (Fin.le_def.mpr (show k₀ - 1 ≤ k₀ by omega))).trans hge)

/-- Linking relation (2): for `1 ≤ k₀ < k ≤ k₁`, `esgsKKT2` at `(k₀, k₁)` holds if and only if
`¬ esgsKKT3` holds at `(k₀ - 1, k₁)`. -/
theorem esgsLinking_kkt2_iff_not_kkt3_pred (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) :
    esgsKKT2 r x₀ k k₀ k₁ (by omega) ↔ ¬ esgsKKT3 r x₀ k (k₀ - 1) k₁ (by omega) := by
  have hρ_pos := esgsRho_pos hk₀ hk₁
  have hρ'_pos := esgsRho_pos (by omega : k₀ - 1 < k) hk₁
  let v := x₀.ofLp ⟨k₀ - 1, by omega⟩
  have hident : esgsRho k (k₀ - 1) k₁ * (esgsThetaAddLambda r x₀ k (k₀ - 1) k₁ - v) =
      esgsRho k k₀ k₁ * (esgsThetaAddLambda r x₀ k k₀ k₁ - v) := by
    rw [esgsThetaAddLambda_def, esgsThetaAddLambda_def]; field_simp [hρ'_pos.ne', hρ_pos.ne']
    rw [sum_alphaIdx_pred hk₀1 (by omega), sum_betaIdx_pred_left hk₀1 (hk₀.le.trans hk₁) hk₁n,
      esgsRho_def, esgsRho_def, Nat.cast_sub hk₀1, Nat.cast_one]; ring
  rw [esgsKKT2_iff, esgsKKT3_iff, not_le, ← esgsThetaAddLambda_eq_add, ← esgsThetaAddLambda_eq_add]
  refine ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right
    (hident ▸ mul_neg_of_pos_of_neg hρ_pos (sub_neg.mpr (h hk₀1))) hρ'_pos.le),
    fun h _ ↦ sub_neg.mp (neg_of_mul_neg_right
      (hident.symm ▸ mul_neg_of_pos_of_neg hρ'_pos (sub_neg.mpr h)) hρ_pos.le)⟩

/-- Linking relation (3): for a nonincreasing `x₀`, `¬ esgsKKT4` at `(k₀, k₁)` implies `esgsKKT5` at
`(k₀, k₁)`. -/
theorem esgsLinking_not_kkt4_imp_kkt5 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : Antitone x₀.ofLp) {k k₀ k₁ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁n : k₁ ≤ n)
    (hnot4 : ¬ esgsKKT4 r x₀ k k₀ k₁ hk₁ hk₁n) :
    esgsKKT5 r x₀ k k₀ k₁ := by
  rw [esgsKKT4_iff, not_le] at hnot4
  exact fun hlt ↦ (hx₀ (Fin.le_def.mpr (show k₁ - 1 ≤ k₁ by omega))).trans_lt hnot4

/-- Linking relation (4): for `k₀ < k ≤ k₁ < n`, `¬ esgsKKT5` at `(k₀, k₁)` holds if and only if
`esgsKKT4` holds at `(k₀, k₁ + 1)`. -/
theorem esgsLinking_not_kkt5_iff_kkt4_succ (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ < n) :
    ¬ esgsKKT5 r x₀ k k₀ k₁ ↔ esgsKKT4 r x₀ k k₀ (k₁ + 1) (by omega) (by omega) := by
  have hρ_pos := esgsRho_pos hk₀ hk₁
  have hρ'_pos := esgsRho_pos hk₀ (by omega : k ≤ k₁ + 1)
  let w := x₀.ofLp ⟨k₁, hk₁n⟩
  have hident : esgsRho k k₀ (k₁ + 1) * (w - esgsTheta r x₀ k k₀ (k₁ + 1)) =
      esgsRho k k₀ k₁ * (w - esgsTheta r x₀ k k₀ k₁) := by
    rw [esgsTheta_def, esgsTheta_def]; field_simp [hρ'_pos.ne', hρ_pos.ne']
    rw [sum_betaIdx_succ_right (hk₀.le.trans hk₁) hk₁n, esgsRho_def, esgsRho_def, Nat.cast_add,
      Nat.cast_one]; ring
  have hnot5 : ¬ esgsKKT5 r x₀ k k₀ k₁ ↔ esgsTheta r x₀ k k₀ k₁ ≤ w := by
    rw [esgsKKT5_iff]; push Not; exact ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨hk₁n, hle⟩⟩
  rw [hnot5, esgsKKT4_iff]
  change esgsTheta r x₀ k k₀ k₁ ≤ w ↔ esgsTheta r x₀ k k₀ (k₁ + 1) ≤ w
  rw [← sub_nonneg (a := w), ← sub_nonneg (a := w)]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (hident ▸ mul_nonneg hρ_pos.le h) hρ'_pos,
    fun h ↦ nonneg_of_mul_nonneg_right (hident.symm ▸ mul_nonneg hρ'_pos.le h) hρ_pos⟩

/-- Contiguity property (1) in `k₀`: if `¬ esgsKKT2` holds at `(k₀, k₁)`, then `¬ esgsKKT2` holds at
`(k₀', k₁)` for every `k₀ ≤ k₀' < k`. -/
theorem esgsContiguous_not_kkt2 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp)
    {k k₀ k₀' k₁ : ℕ} (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) (hle : k₀ ≤ k₀') (hk₀' : k₀' < k)
    (hnot2 : ¬ esgsKKT2 r x₀ k k₀ k₁ (by omega)) :
    ¬ esgsKKT2 r x₀ k k₀' k₁ (by omega) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using hnot2
  | succ d ih =>
    have hk3 := esgsLinking_not_kkt2_imp_kkt3 hx₀ (by omega)
      (ih (Nat.le_add_right k₀ d) (by omega) hnot2)
    exact fun h2 ↦ (esgsLinking_kkt2_iff_not_kkt3_pred r x₀ (by omega) hk₀' hk₁ hk₁n).mp h2 hk3

/-- Contiguity property (2) in `k₀`: if `esgsKKT2` holds at `(k₀, k₁)`, then `esgsKKT2` holds at
`(k₀', k₁)` for every `k₀' ≤ k₀`. -/
theorem esgsContiguous_kkt2 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp)
    {k k₀ k₀' k₁ : ℕ} (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) (hle : k₀' ≤ k₀)
    (hk2 : esgsKKT2 r x₀ k k₀ k₁ (by omega)) :
    esgsKKT2 r x₀ k k₀' k₁ (by omega) := by
  by_contra hnot2; exact esgsContiguous_not_kkt2 hx₀ hk₁ hk₁n hle hk₀ hnot2 hk2

/-- Contiguity property (4) in `k₀`: if `esgsKKT3` holds at `(k₀, k₁)`, then `esgsKKT3` holds at
`(k₀', k₁)` for every `k₀ ≤ k₀' < k`. -/
theorem esgsContiguous_kkt3 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp)
    {k k₀ k₀' k₁ : ℕ} (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) (hle : k₀ ≤ k₀') (hk₀' : k₀' < k)
    (hk3 : esgsKKT3 r x₀ k k₀ k₁ (by omega)) :
    esgsKKT3 r x₀ k k₀' k₁ (by omega) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hk3
  · have hnot2_succ : ¬ esgsKKT2 r x₀ k (k₀ + 1) k₁ (by omega) := fun h2 ↦
      (esgsLinking_kkt2_iff_not_kkt3_pred r x₀ (by omega) (by omega) hk₁ hk₁n).mp h2 hk3
    exact esgsLinking_not_kkt2_imp_kkt3 hx₀ (by omega)
      (esgsContiguous_not_kkt2 hx₀ hk₁ hk₁n (by omega) hk₀' hnot2_succ)

/-- Contiguity property (3) in `k₀`: if `¬ esgsKKT3` holds at `(k₀, k₁)`, then `¬ esgsKKT3` holds at
`(k₀', k₁)` for every `k₀' ≤ k₀`. -/
theorem esgsContiguous_not_kkt3 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp)
    {k k₀ k₀' k₁ : ℕ} (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) (hle : k₀' ≤ k₀)
    (hnot3 : ¬ esgsKKT3 r x₀ k k₀ k₁ (by omega)) :
    ¬ esgsKKT3 r x₀ k k₀' k₁ (by omega) :=
  fun hk3' ↦ hnot3 (esgsContiguous_kkt3 hx₀ hk₁ hk₁n hle hk₀ hk3')

/-- Backward propagation in `k₁`: if `esgsKKT4` holds at `(k₀, k₁')` and `k ≤ j < k₁' ≤ n`, then
`¬ esgsKKT5` holds at `(k₀, j)`. -/
theorem esgsBackward_not_kkt5_of_kkt4 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : Antitone x₀.ofLp) {k k₀ j k₁' : ℕ} (hk₀ : k₀ < k) (hj : k ≤ j) (hjk₁ : j < k₁')
    (hk₁'n : k₁' ≤ n) (hk4 : esgsKKT4 r x₀ k k₀ k₁' (by omega) hk₁'n) :
    ¬ esgsKKT5 r x₀ k k₀ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk₁
  induction d with
  | zero => exact (esgsLinking_not_kkt5_iff_kkt4_succ r x₀ hk₀ hj (by omega)).mpr hk4
  | succ d ih =>
    have hnot5_top := (esgsLinking_not_kkt5_iff_kkt4_succ r x₀ hk₀ (by omega) (by omega)).mpr hk4
    exact ih (by omega) (by omega) (by
      by_contra h4; exact hnot5_top (esgsLinking_not_kkt4_imp_kkt5 hx₀ (by omega) (by omega) h4))

/-- Exact polynomial difference identity (1) for `Δ_{k₀} θ(k₀ - 1, k₁)`. -/
theorem esgsDelta_k0_theta (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k k₀ k₁ : ℕ}
    (hk₀1 : 1 ≤ k₀) (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) :
    esgsRho k (k₀ - 1) k₁ * (esgsTheta r x₀ k k₀ k₁ - esgsTheta r x₀ k (k₀ - 1) k₁) =
      (k : ℝ) * (esgsTheta r x₀ k k₀ k₁ + esgsLambda r x₀ k k₀ k₁ -
        x₀.ofLp ⟨k₀ - 1, by omega⟩) := by
  have hρ := (esgsRho_pos hk₀ hk₁).ne'; have hρ' := (esgsRho_pos (by omega : k₀ - 1 < k) hk₁).ne'
  apply mul_left_cancel₀ hρ
  rw [← esgsThetaAddLambda_eq_add, esgsTheta_def, esgsTheta_def, esgsThetaAddLambda_def]
  field_simp [hρ, hρ']
  rw [sum_alphaIdx_pred hk₀1 (by omega), sum_betaIdx_pred_left hk₀1 (hk₀.le.trans hk₁) hk₁n,
    esgsRho_def, esgsRho_def, Nat.cast_sub hk₀1]; ring

/-- Exact polynomial difference identity (2) for `Δ_{k₀} λ(k₀ - 1, k₁)`. -/
theorem esgsDelta_k0_lambda (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k k₀ k₁ : ℕ}
    (hk₀1 : 1 ≤ k₀) (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) :
    esgsRho k (k₀ - 1) k₁ * (esgsLambda r x₀ k k₀ k₁ - esgsLambda r x₀ k (k₀ - 1) k₁) =
      ((k : ℝ) - (k₁ : ℝ)) * (esgsTheta r x₀ k k₀ k₁ + esgsLambda r x₀ k k₀ k₁ -
        x₀.ofLp ⟨k₀ - 1, by omega⟩) := by
  have hρ := (esgsRho_pos hk₀ hk₁).ne'; have hρ' := (esgsRho_pos (by omega : k₀ - 1 < k) hk₁).ne'
  apply mul_left_cancel₀ hρ
  rw [← esgsThetaAddLambda_eq_add, esgsLambda_def, esgsLambda_def, esgsThetaAddLambda_def]
  field_simp [hρ, hρ']
  rw [sum_alphaIdx_pred hk₀1 (by omega), sum_betaIdx_pred_left hk₀1 (hk₀.le.trans hk₁) hk₁n,
    esgsRho_def, esgsRho_def, Nat.cast_sub hk₀1]; ring

/-- Exact polynomial difference identity (3) for `Δ_{k₁} θ(k₀, k₁)`. -/
theorem esgsDelta_k1_theta (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k k₀ k₁ : ℕ}
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ < n) :
    esgsRho k k₀ (k₁ + 1) * (esgsTheta r x₀ k k₀ (k₁ + 1) - esgsTheta r x₀ k k₀ k₁) =
      (k₀ : ℝ) * (x₀.ofLp ⟨k₁, hk₁n⟩ - esgsTheta r x₀ k k₀ k₁) := by
  have hρ := (esgsRho_pos hk₀ hk₁).ne'; have hρ' := (esgsRho_pos hk₀ (by omega : k ≤ k₁ + 1)).ne'
  apply mul_left_cancel₀ hρ; rw [esgsTheta_def, esgsTheta_def]; field_simp [hρ, hρ']
  rw [sum_betaIdx_succ_right (hk₀.le.trans hk₁) hk₁n, esgsRho_def, esgsRho_def, Nat.cast_add,
    Nat.cast_one]; ring

/-- Exact polynomial difference identity (4) for `Δ_{k₁} λ(k₀, k₁)`. -/
theorem esgsDelta_k1_lambda (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k k₀ k₁ : ℕ}
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ < n) :
    esgsRho k k₀ (k₁ + 1) * (esgsLambda r x₀ k k₀ (k₁ + 1) - esgsLambda r x₀ k k₀ k₁) =
      ((k : ℝ) - (k₀ : ℝ)) * (x₀.ofLp ⟨k₁, hk₁n⟩ - esgsTheta r x₀ k k₀ k₁) := by
  have hρ := (esgsRho_pos hk₀ hk₁).ne'; have hρ' := (esgsRho_pos hk₀ (by omega : k ≤ k₁ + 1)).ne'
  apply mul_left_cancel₀ hρ
  rw [esgsLambda_def, esgsLambda_def, esgsTheta_def]; field_simp [hρ, hρ']
  rw [sum_betaIdx_succ_right (hk₀.le.trans hk₁) hk₁n, esgsRho_def, esgsRho_def, Nat.cast_add,
    Nat.cast_one]; ring

/-- Exact polynomial difference identity (5) for `Δ_{k₁} (θ + λ)(k₀, k₁)`. -/
theorem esgsDelta_k1_thetaAddLambda (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k k₀ k₁ : ℕ}
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ < n) :
    esgsRho k k₀ (k₁ + 1) *
        (esgsThetaAddLambda r x₀ k k₀ (k₁ + 1) - esgsThetaAddLambda r x₀ k k₀ k₁) =
      (k : ℝ) * (x₀.ofLp ⟨k₁, hk₁n⟩ - esgsTheta r x₀ k k₀ k₁) := by
  rw [esgsThetaAddLambda_eq_add, esgsThetaAddLambda_eq_add]
  linear_combination esgsDelta_k1_theta r x₀ hk₀ hk₁ hk₁n + esgsDelta_k1_lambda r x₀ hk₀ hk₁ hk₁n

private lemma nonneg_iff_of_pos_mul_eq {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (heq : a * b = c * d) : 0 ≤ b ↔ 0 ≤ d :=
  ⟨fun h ↦ nonneg_of_mul_nonneg_right (heq ▸ mul_nonneg ha.le h) hc,
   fun h ↦ nonneg_of_mul_nonneg_right (heq.symm ▸ mul_nonneg hc.le h) ha⟩

/-- Unconditional sign equivalence (1): `0 ≤ esgsTheta(k₀, k₁) - esgsTheta(k₀ - 1, k₁)` iff
`¬ esgsKKT2(k₀, k₁)`. -/
theorem esgsDelta_k0_theta_nonneg_iff_not_kkt2 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) :
    0 ≤ esgsTheta r x₀ k k₀ k₁ - esgsTheta r x₀ k (k₀ - 1) k₁ ↔
      ¬ esgsKKT2 r x₀ k k₀ k₁ (by omega) := by
  have hnot2 : ¬ esgsKKT2 r x₀ k k₀ k₁ (by omega) ↔
      0 ≤ esgsTheta r x₀ k k₀ k₁ + esgsLambda r x₀ k k₀ k₁ - x₀.ofLp ⟨k₀ - 1, by omega⟩ := by
    rw [esgsKKT2_iff]; push Not
    exact ⟨fun ⟨_, h⟩ ↦ sub_nonneg.mpr h, fun h ↦ ⟨hk₀1, sub_nonneg.mp h⟩⟩
  rw [hnot2]
  exact nonneg_iff_of_pos_mul_eq (esgsRho_pos (by omega) hk₁) (Nat.cast_pos.mpr (by omega))
    (esgsDelta_k0_theta r x₀ hk₀1 hk₀ hk₁ hk₁n)

/-- Unconditional implication (2, `←`): `¬ esgsKKT2(k₀, k₁)` implies
`esgsLambda(k₀, k₁) - esgsLambda(k₀ - 1, k₁) ≤ 0`. -/
theorem esgsDelta_k0_lambda_nonpos_of_not_kkt2 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n)
    (hnot2 : ¬ esgsKKT2 r x₀ k k₀ k₁ (by omega)) :
    esgsLambda r x₀ k k₀ k₁ - esgsLambda r x₀ k (k₀ - 1) k₁ ≤ 0 := by
  rw [esgsKKT2_iff] at hnot2; push Not at hnot2; rcases hnot2 with ⟨_, hle⟩
  refine nonpos_of_mul_nonpos_right ?_ (esgsRho_pos (by omega : k₀ - 1 < k) hk₁)
  rw [esgsDelta_k0_lambda r x₀ hk₀1 hk₀ hk₁ hk₁n]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hk₁)) (sub_nonneg.mpr hle)

/-- Sharp sign equivalence (2) under `k < k₁`: `esgsLambda(k₀, k₁) - esgsLambda(k₀ - 1, k₁) ≤ 0`
iff `¬ esgsKKT2(k₀, k₁)`. -/
theorem esgsDelta_k0_lambda_nonpos_iff_not_kkt2_of_lt (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀ : k₀ < k) (hk₁ : k < k₁) (hk₁n : k₁ ≤ n) :
    esgsLambda r x₀ k k₀ k₁ - esgsLambda r x₀ k (k₀ - 1) k₁ ≤ 0 ↔
      ¬ esgsKKT2 r x₀ k k₀ k₁ (by omega) := by
  refine ⟨fun hle h2 ↦ ?_, esgsDelta_k0_lambda_nonpos_of_not_kkt2 r x₀ hk₀1 hk₀ hk₁.le hk₁n⟩
  have hρ_pos := esgsRho_pos (by omega : k₀ - 1 < k) hk₁.le
  have hpos : 0 < esgsRho k (k₀ - 1) k₁ *
      (esgsLambda r x₀ k k₀ k₁ - esgsLambda r x₀ k (k₀ - 1) k₁) := by
    rw [esgsDelta_k0_lambda r x₀ hk₀1 hk₀ hk₁.le hk₁n]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hk₁)) (sub_neg.mpr (h2 hk₀1))
  linarith [mul_nonpos_of_nonneg_of_nonpos hρ_pos.le hle]

/-- Unconditional implication (3, `←`): `¬ esgsKKT5(k₀, k₁)` implies
`0 ≤ esgsTheta(k₀, k₁ + 1) - esgsTheta(k₀, k₁)`. -/
theorem esgsDelta_k1_theta_nonneg_of_not_kkt5 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ < n)
    (hnot5 : ¬ esgsKKT5 r x₀ k k₀ k₁) :
    0 ≤ esgsTheta r x₀ k k₀ (k₁ + 1) - esgsTheta r x₀ k k₀ k₁ := by
  rw [esgsKKT5_iff] at hnot5; push Not at hnot5; rcases hnot5 with ⟨_, hle⟩
  refine nonneg_of_mul_nonneg_right ?_ (esgsRho_pos hk₀ (by omega : k ≤ k₁ + 1))
  rw [esgsDelta_k1_theta r x₀ hk₀ hk₁ hk₁n]
  exact mul_nonneg (Nat.cast_nonneg k₀) (sub_nonneg.mpr hle)

/-- Sharp sign equivalence (3) under `0 < k₀`: `0 ≤ esgsTheta(k₀, k₁ + 1) - esgsTheta(k₀, k₁)` iff
`¬ esgsKKT5(k₀, k₁)`. -/
theorem esgsDelta_k1_theta_nonneg_iff_not_kkt5_of_pos (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀0 : 0 < k₀) (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ < n) :
    0 ≤ esgsTheta r x₀ k k₀ (k₁ + 1) - esgsTheta r x₀ k k₀ k₁ ↔ ¬ esgsKKT5 r x₀ k k₀ k₁ := by
  refine ⟨fun hge h5 ↦ ?_, esgsDelta_k1_theta_nonneg_of_not_kkt5 r x₀ hk₀ hk₁ hk₁n⟩
  have hρ_pos := esgsRho_pos hk₀ (by omega : k ≤ k₁ + 1)
  have hneg : esgsRho k k₀ (k₁ + 1) *
      (esgsTheta r x₀ k k₀ (k₁ + 1) - esgsTheta r x₀ k k₀ k₁) < 0 := by
    rw [esgsDelta_k1_theta r x₀ hk₀ hk₁ hk₁n]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hk₀0) (sub_neg.mpr (h5 hk₁n))
  linarith [mul_nonneg hρ_pos.le hge]

/-- Unconditional sign equivalence (4): `0 ≤ esgsLambda(k₀, k₁ + 1) - esgsLambda(k₀, k₁)` iff
`¬ esgsKKT5(k₀, k₁)`. -/
theorem esgsDelta_k1_lambda_nonneg_iff_not_kkt5 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ < n) :
    0 ≤ esgsLambda r x₀ k k₀ (k₁ + 1) - esgsLambda r x₀ k k₀ k₁ ↔ ¬ esgsKKT5 r x₀ k k₀ k₁ := by
  have hnot5 : ¬ esgsKKT5 r x₀ k k₀ k₁ ↔ 0 ≤ x₀.ofLp ⟨k₁, hk₁n⟩ - esgsTheta r x₀ k k₀ k₁ := by
    rw [esgsKKT5_iff]; push Not
    exact ⟨fun ⟨_, h⟩ ↦ sub_nonneg.mpr h, fun h ↦ ⟨hk₁n, sub_nonneg.mp h⟩⟩
  rw [hnot5]
  exact nonneg_iff_of_pos_mul_eq (esgsRho_pos hk₀ (by omega))
    (sub_pos.mpr (Nat.cast_lt.mpr hk₀)) (esgsDelta_k1_lambda r x₀ hk₀ hk₁ hk₁n)

/-- Unconditional sign equivalence (5):
`0 ≤ esgsThetaAddLambda(k₀, k₁ + 1) - esgsThetaAddLambda(k₀, k₁)` iff `¬ esgsKKT5(k₀, k₁)`. -/
theorem esgsDelta_k1_thetaAddLambda_nonneg_iff_not_kkt5 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ < n) :
    0 ≤ esgsThetaAddLambda r x₀ k k₀ (k₁ + 1) - esgsThetaAddLambda r x₀ k k₀ k₁ ↔
      ¬ esgsKKT5 r x₀ k k₀ k₁ := by
  have hnot5 : ¬ esgsKKT5 r x₀ k k₀ k₁ ↔ 0 ≤ x₀.ofLp ⟨k₁, hk₁n⟩ - esgsTheta r x₀ k k₀ k₁ := by
    rw [esgsKKT5_iff]; push Not
    exact ⟨fun ⟨_, h⟩ ↦ sub_nonneg.mpr h, fun h ↦ ⟨hk₁n, sub_nonneg.mp h⟩⟩
  rw [hnot5]
  exact nonneg_iff_of_pos_mul_eq (esgsRho_pos hk₀ (by omega))
    (Nat.cast_pos.mpr (by omega)) (esgsDelta_k1_thetaAddLambda r x₀ hk₀ hk₁ hk₁n)

/-- Concrete `Fin 3` counterexample (`k = 2, r = 0, x₀ = (4, 1, 0), k₀ = 1, k₁ = 2`) showing that
at the boundary `k₁ = k`, `esgsLambda(k₀, k₁) - esgsLambda(k₀ - 1, k₁) ≤ 0` holds (with equality
`0`) while `esgsKKT2` also holds (so `¬ esgsKKT2` fails). -/
theorem exists_esgsDelta_k0_lambda_nonpos_and_kkt2_at_eq :
    ∃ x₀ : EuclideanSpace ℝ (Fin 3), Antitone x₀.ofLp ∧ 0 < topKSum 2 x₀ ∧
      esgsLambda 0 x₀ 2 1 2 - esgsLambda 0 x₀ 2 0 2 ≤ 0 ∧ esgsKKT2 0 x₀ 2 1 2 (by omega) := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 1, 0]
  have hx₀ : Antitone x₀.ofLp := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x₀] at hij ⊢
  refine ⟨x₀, hx₀, by rw [topKSum_of_antitone hx₀ 2]; norm_num [Fin.sum_univ_three, x₀], ?_, ?_⟩
  · have h0 :=
      esgsDelta_k0_lambda 0 x₀ (k := 2) (k₀ := 1) (k₁ := 2) le_rfl (by omega) le_rfl (by omega)
    rw [sub_self, zero_mul] at h0
    linarith [(mul_eq_zero.mp h0).resolve_left (esgsRho_pos (k₀ := 0) (by omega) le_rfl).ne']
  · rw [esgsKKT2_iff]; intro _
    have hβ : ∑ i ∈ betaIdx 3 1 2, x₀.ofLp i = 1 := by
      rw [sum_betaIdx_pred_left (k₀ := 2) (k₁ := 2) (by omega) le_rfl (by omega), betaIdx_self,
        sum_empty, zero_add]; simp [x₀]
    rw [← esgsThetaAddLambda_eq_add, esgsThetaAddLambda_def, esgsRho_init (by omega : 1 ≤ 2), hβ]
    simp [x₀]

/-- Concrete `Fin 3` counterexample (`k = 2, r = 2, x₀ = (2, 2, 0), k₀ = 0, k₁ = 2`) showing that
at the boundary `k₀ = 0`, `0 ≤ esgsTheta(k₀, k₁ + 1) - esgsTheta(k₀, k₁)` holds (with equality `0`)
while `esgsKKT5` also holds (so `¬ esgsKKT5` fails). -/
theorem exists_esgsDelta_k1_theta_nonneg_and_kkt5_at_zero :
    ∃ x₀ : EuclideanSpace ℝ (Fin 3), Antitone x₀.ofLp ∧ 2 < topKSum 2 x₀ ∧
      0 ≤ esgsTheta 2 x₀ 2 0 3 - esgsTheta 2 x₀ 2 0 2 ∧ esgsKKT5 2 x₀ 2 0 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 0]
  have hx₀ : Antitone x₀.ofLp := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x₀] at hij ⊢
  refine ⟨x₀, hx₀, by rw [topKSum_of_antitone hx₀ 2]; norm_num [Fin.sum_univ_three, x₀], ?_, ?_⟩
  · have h0 := esgsDelta_k1_theta 2 x₀ (k := 2) (k₀ := 0) (k₁ := 2) (by omega) le_rfl (by omega)
    rw [Nat.cast_zero, zero_mul] at h0
    linarith [(mul_eq_zero.mp h0).resolve_left (esgsRho_pos (k₀ := 0) (by omega) (by omega)).ne']
  · rw [esgsKKT5_iff]; intro _
    rw [esgsTheta_def, esgsRho_def, alphaIdx_zero, sum_empty]; norm_num [x₀]
end AppendixB2

end Papers.arxiv_2310_07224
