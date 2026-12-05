module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara and Khadija Mabrouk,
"Bessel sequences in Hilbert C*-modules", arXiv:2312.17618 (v1),
https://arxiv.org/abs/2312.17618. Original paper copyright (c) 2023 Abdelilah Karara and
Khadija Mabrouk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2312_17618.Defs

/-!
# Compact-Tight and Finite-Rank-Tight Frames in Hilbert `C*`-Modules

This module formalizes Section 3 (lines 229–377) of Karara and Mabrouk, *Bessel sequences in
Hilbert `C*`-modules* (arXiv:2312.17618v1):

1. Module-orthonormal Bessel inequality, coordinate decay `‖K (e k)‖ → 0` for compact operators on
   a `ℕ`-indexed orthonormal basis, non-compactness of `1` over `[Nontrivial A]`, and operator-norm
   convergent diagonal compact operators `diagonalCompactOp`.
2. Frame and compact-tight criteria when `S = T + ξ • 1` with `T` diagonalized along an orthonormal
   basis and `(⨅ k, α k) + ξ > 0`.
3. Uniqueness and non-uniqueness of `(ξ, K)` decompositions `S = K + ξ • 1`: an explicit
   counterexample on the infinite-dimensional singly generated self-module
   `C(Set.Icc (0 : ℝ) 1, ℂ)`, sharp `1 ∉ compactIdeal A H` / `1 ∉ finiteRankIdeal A H`
   characterizations, and automatic uniqueness when `H` admits a `ℕ`-indexed orthonormal basis over
   `[Nontrivial A]`.
4. Rescaled-basis compact-tight frames `{√(l k) • e k}` with bounds `(ξ, ⨆ k, l k)`, specialized to
   `1 + exp (-k² / 2)` (`0`- and `1`-indexed), finite-multiplicity basis-repetition
   finite-rank-tight frames, canonical dual preservation of compact-tightness and
   finite-rank-tightness, and a non-commutative witness on `M₂(ℂ)`-`ℓ²`.

## Main declarations

* `Papers.arxiv_2312_17618.sum_inner_mul_inner_le_of_isModuleOrthonormal`,
  `Papers.arxiv_2312_17618.tendsto_norm_apply_of_mem_compactIdeal`,
  `Papers.arxiv_2312_17618.one_notMem_compactIdeal_of_isModuleOrthonormalBasis_nat`,
  `Papers.arxiv_2312_17618.diagonalCompactOp`,
  `Papers.arxiv_2312_17618.diagonalCompactOp_mem_compactIdeal`,
  `Papers.arxiv_2312_17618.isSelfAdjoint_diagonalCompactOp`,
  `Papers.arxiv_2312_17618.hasSum_diagonalCompactOp`.
* `Papers.arxiv_2312_17618.bddBelow_eigenvalues_of_hasSum_rankOne`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_diagonal_frameOp`,
  `Papers.arxiv_2312_17618.isFrame_of_diagonal_frameOp`,
  `Papers.arxiv_2312_17618.isCompactTightFrame_of_diagonal_frameOp`.
* `Papers.arxiv_2312_17618.exists_infiniteDim_selfModule_compactTight_nonunique`,
  `Papers.arxiv_2312_17618.compactTight_decomp_unique_iff_one_notMem_compactIdeal`,
  `Papers.arxiv_2312_17618.finiteRankTight_decomp_unique_iff_one_notMem_finiteRankIdeal`,
  `Papers.arxiv_2312_17618.compactTight_decomp_unique`,
  `Papers.arxiv_2312_17618.compactTight_decomp_unique_of_orthonormalBasis_nat`.
* `Papers.arxiv_2312_17618.isCompactTightFrame_sqrt_smul_orthonormalBasis`,
  `Papers.arxiv_2312_17618.gaussianPerturbSeq`,
  `Papers.arxiv_2312_17618.isCompactTightFrame_gaussianPerturbSeq`,
  `Papers.arxiv_2312_17618.gaussianPerturbSeqSucc`,
  `Papers.arxiv_2312_17618.isCompactTightFrame_gaussianPerturbSeqSucc`,
  `Papers.arxiv_2312_17618.isFiniteRankTightFrame_of_repeated_orthonormalBasis`,
  `Papers.arxiv_2312_17618.repeatBasisFirstN`,
  `Papers.arxiv_2312_17618.isFiniteRankTightFrame_repeatBasisFirstN`,
  `Papers.arxiv_2312_17618.isCompactTightFrame_canonicalDual`,
  `Papers.arxiv_2312_17618.isFiniteRankTightFrame_canonicalDual`,
  `Papers.arxiv_2312_17618.exists_noncomm_witness_section3_compactTight`.

## Source correspondence

* Section 3, Equation (3.1) and Theorem 3.1 (lines 230–265) —
  `Papers.arxiv_2312_17618.diagonalCompactOp`,
  `Papers.arxiv_2312_17618.bddBelow_eigenvalues_of_hasSum_rankOne`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_diagonal_frameOp`,
  `Papers.arxiv_2312_17618.isFrame_of_diagonal_frameOp`,
  `Papers.arxiv_2312_17618.isCompactTightFrame_of_diagonal_frameOp`.
* Section 3, Proposition 3.3 (Equation (3.3), lines 275–288) —
  `Papers.arxiv_2312_17618.exists_infiniteDim_selfModule_compactTight_nonunique`,
  `Papers.arxiv_2312_17618.compactTight_decomp_unique_iff_one_notMem_compactIdeal`,
  `Papers.arxiv_2312_17618.finiteRankTight_decomp_unique_iff_one_notMem_finiteRankIdeal`,
  `Papers.arxiv_2312_17618.compactTight_decomp_unique`,
  `Papers.arxiv_2312_17618.compactTight_decomp_unique_of_orthonormalBasis_nat`.
* Section 3, Theorem 3.4 (lines 289–318) and Example 3.5 (lines 319–334) —
  `Papers.arxiv_2312_17618.isCompactTightFrame_sqrt_smul_orthonormalBasis`,
  `Papers.arxiv_2312_17618.gaussianPerturbSeq`,
  `Papers.arxiv_2312_17618.isCompactTightFrame_gaussianPerturbSeq`,
  `Papers.arxiv_2312_17618.gaussianPerturbSeqSucc`,
  `Papers.arxiv_2312_17618.isCompactTightFrame_gaussianPerturbSeqSucc`.
* Section 3, Proposition 3.6 (lines 336–353) and Theorem 3.7 (lines 355–377) —
  `Papers.arxiv_2312_17618.isFiniteRankTightFrame_of_repeated_orthonormalBasis`,
  `Papers.arxiv_2312_17618.repeatBasisFirstN`,
  `Papers.arxiv_2312_17618.isFiniteRankTightFrame_repeatBasisFirstN`,
  `Papers.arxiv_2312_17618.isCompactTightFrameWith_canonicalDual_of_ne_zero`,
  `Papers.arxiv_2312_17618.isCompactTightFrame_canonicalDual`,
  `Papers.arxiv_2312_17618.isFiniteRankTightFrame_canonicalDual`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology CStarModule

namespace Papers.arxiv_2312_17618

/-! ### Orthonormal Bessel Inequality, Compact Decay, and Diagonal Compact Operators -/

section OrthonormalNorms
variable {A H ι : Type*} [CStarAlgebra A] [PartialOrder A]
  [AddCommGroup H] [Module ℂ H] [SMul A H] [Norm H] [CStarModule A H]

private lemma smul_inner_self_nonneg' {c : ℝ} (hc : 0 ≤ c) (x : H) : 0 ≤ c • ⟪x, x⟫_A := by
  have heq : c • ⟪x, x⟫_A = ⟪(√c : ℂ) • x, (√c : ℂ) • x⟫_A := by
    rw [inner_smul_left_complex, inner_smul_right_complex, Complex.star_def, Complex.conj_ofReal,
      smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc, Complex.coe_smul]
  exact heq ▸ inner_self_nonneg

private lemma norm_op_smul_basis_eq {e : ι → H} (he : IsModuleOrthonormal A e) (a : A) (k : ι) :
    ‖a • e k‖ = ‖a‖ := by
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A), inner_op_smul_right, inner_op_smul_left,
    he.1 k, one_mul, CStarRing.norm_self_mul_star, Real.sqrt_mul_self (norm_nonneg a)]

private lemma norm_basis_le_one {e : ι → H} (he : IsModuleOrthonormal A e) (k : ι) : ‖e k‖ ≤ 1 := by
  rw [← one_op_smul (A := A) (e k), norm_op_smul_basis_eq he]
  rcases subsingleton_or_nontrivial A with _ | _
  · rw [Subsingleton.elim (1 : A) 0, norm_zero]; exact zero_le_one
  · rw [norm_one]

private lemma norm_basis_eq_one [Nontrivial A] {e : ι → H} (he : IsModuleOrthonormal A e) (k : ι) :
    ‖e k‖ = 1 := by rw [← one_op_smul (A := A) (e k), norm_op_smul_basis_eq he, norm_one]

private lemma inner_sum_op_smul_self_of_isModuleOrthonormal {e : ι → H}
    (he : IsModuleOrthonormal A e) (s : Finset ι) (a : ι → A) :
    ⟪∑ j ∈ s, a j • e j, ∑ k ∈ s, a k • e k⟫_A = ∑ j ∈ s, a j * star (a j) := by
  classical
  rw [inner_sum_right]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum_left, Finset.sum_eq_single k]
  · rw [inner_op_smul_right, inner_op_smul_left, he.1 k, one_mul]
  · intro j _ hjk; rw [inner_op_smul_right, inner_op_smul_left, he.2 j k hjk, zero_mul, mul_zero]
  · intro hk'; exact absurd hk hk'

private lemma inner_projection_remainder_of_isModuleOrthonormal {e : ι → H}
    (he : IsModuleOrthonormal A e) (s : Finset ι) (x : H) :
    ⟪x - ∑ k ∈ s, ⟪e k, x⟫_A • e k, x - ∑ k ∈ s, ⟪e k, x⟫_A • e k⟫_A =
      ⟪x, x⟫_A - ∑ k ∈ s, ⟪e k, x⟫_A * ⟪x, e k⟫_A := by
  let p : H := ∑ k ∈ s, ⟪e k, x⟫_A • e k
  have hxp : ⟪x, p⟫_A = ∑ k ∈ s, ⟪e k, x⟫_A * ⟪x, e k⟫_A := by simp [p]
  have hpx : ⟪p, x⟫_A = ∑ k ∈ s, ⟪e k, x⟫_A * ⟪x, e k⟫_A := by
    dsimp [p]; rw [inner_sum_left]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_op_smul_left, star_inner]
  have hpp : ⟪p, p⟫_A = ∑ k ∈ s, ⟪e k, x⟫_A * ⟪x, e k⟫_A := by
    dsimp [p]; rw [inner_sum_op_smul_self_of_isModuleOrthonormal he s]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [star_inner]
  change ⟪x - p, x - p⟫_A = ⟪x, x⟫_A - ∑ k ∈ s, ⟪e k, x⟫_A * ⟪x, e k⟫_A
  rw [CStarModule.inner_sub_left, CStarModule.inner_sub_right, CStarModule.inner_sub_right,
    hxp, hpx, hpp]; abel

variable [StarOrderedRing A]

private lemma smul_mul_star_self_nonneg {c : ℝ} (hc : 0 ≤ c) (b : A) :
    0 ≤ c • (b * star b) := by
  have heq : c • (b * star b) = ((√c : ℂ) • b) * star ((√c : ℂ) • b) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc, Complex.coe_smul]
  exact heq ▸ mul_star_self_nonneg _

private lemma smul_mul_star_self_mono {c d : ℝ} (hcd : c ≤ d) (b : A) :
    c • (b * star b) ≤ d • (b * star b) := by
  rw [← sub_nonneg, ← sub_smul]; exact smul_mul_star_self_nonneg (sub_nonneg.mpr hcd) b

/-- Finite Bessel inequality `∑ k ∈ s, ⟪e k, x⟫_A * ⟪x, e k⟫_A ≤ ⟪x, x⟫_A` for any
module-orthonormal family `e : ι → H` and finite index set `s : Finset ι`. -/
theorem sum_inner_mul_inner_le_of_isModuleOrthonormal {e : ι → H}
    (he : IsModuleOrthonormal A e) (s : Finset ι) (x : H) :
    ∑ k ∈ s, ⟪e k, x⟫_A * ⟪x, e k⟫_A ≤ ⟪x, x⟫_A := by
  rw [← sub_nonneg, ← inner_projection_remainder_of_isModuleOrthonormal he s x]
  exact inner_self_nonneg

end OrthonormalNorms

section CompactAndDiagonal
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

private lemma sum_adjointableEnd_apply {ι : Type*} (s : Finset ι)
    (F : ι → AdjointableEnd A H) (x : H) : (∑ k ∈ s, F k) x = ∑ k ∈ s, F k x := by
  simpa only [AdjointableMap.toContinuousLinearMapAddHom_apply, FunLike.coe_sum, Finset.sum_apply,
    AdjointableMap.coe_toContinuousLinearMap] using
    DFunLike.congr_fun (map_sum AdjointableMap.toContinuousLinearMapAddHom F s) x

private lemma apply_basis_eq_of_hasSum_rankOne {e : ℕ → H} (he : IsModuleOrthonormal A e)
    {T : AdjointableEnd A H} {αseq : ℕ → ℝ}
    (hT_diag : ∀ x : H, HasSum (fun k ↦ (αseq k : ℂ) • (⟪e k, x⟫_A • e k)) (T x)) (j : ℕ) :
    T (e j) = (αseq j : ℂ) • e j := by
  have hsingle : HasSum (fun k ↦ (αseq k : ℂ) • (⟪e k, e j⟫_A • e k)) ((αseq j : ℂ) • e j) := by
    have heq : (fun k ↦ (αseq k : ℂ) • (⟪e k, e j⟫_A • e k)) =
        fun k ↦ if k = j then (αseq j : ℂ) • e j else 0 := funext fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; rw [ite_eq_left rfl, he.1 k, one_op_smul]
      · rw [ite_eq_right hkj, he.2 k j hkj, zero_op_smul, smul_zero]
    rw [heq]; exact hasSum_ite_eq j ((αseq j : ℂ) • e j)
  exact (hT_diag (e j)).unique hsingle

/-- Over a nontrivial `C*`-algebra `A`, the real eigenvalue sequence `αseq` of any adjointable
operator `T` expanding diagonally along a module-orthonormal sequence `e : ℕ → H` is bounded below
by `-‖T‖` (guarding `⨅ k, αseq k`). -/
theorem bddBelow_eigenvalues_of_hasSum_rankOne [Nontrivial A] {e : ℕ → H}
    (he : IsModuleOrthonormal A e) {T : AdjointableEnd A H} {αseq : ℕ → ℝ}
    (hT_diag : ∀ x : H, HasSum (fun k ↦ (αseq k : ℂ) • (⟪e k, x⟫_A • e k)) (T x)) :
    BddBelow (Set.range αseq) := by
  refine ⟨-‖T‖, ?_⟩; rintro _ ⟨j, rfl⟩
  have hnorm : |αseq j| ≤ ‖T‖ := calc
    |αseq j| = ‖(αseq j : ℂ)‖ * ‖e j‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, norm_basis_eq_one he j, mul_one]
    _ = ‖(αseq j : ℂ) • e j‖ := (norm_smul (αseq j : ℂ) (e j)).symm
    _ = ‖T (e j)‖ := by rw [apply_basis_eq_of_hasSum_rankOne he hT_diag j]
    _ ≤ ‖T‖ * ‖e j‖ := T.le_opNorm (e j)
    _ = ‖T‖ := by rw [norm_basis_eq_one he j, mul_one]
  exact (abs_le.mp hnorm).1

variable [StarOrderedRing A]

private lemma hasSum_le_of_le {ι : Type*} {u v : ι → A} {a b : A}
    (hu : HasSum u a) (hv : HasSum v b) (hle : ∀ i, u i ≤ v i) : a ≤ b := by
  rw [← sub_nonneg, ← (hv.sub hu).tsum_eq]; exact tsum_nonneg fun i ↦ sub_nonneg.mpr (hle i)

private lemma hasSum_inner_of_hasSum_rankOne {e : ℕ → H} {c : ℕ → ℝ} {y x : H}
    (h : HasSum (fun k ↦ (c k : ℂ) • (⟪e k, x⟫_A • e k)) y) :
    HasSum (fun k ↦ c k • (⟪e k, x⟫_A * ⟪x, e k⟫_A)) ⟪x, y⟫_A := by
  have hmap := h.map (innerSL (A := A) x) (innerSL (A := A) x).continuous
  have hfun : (⇑(innerSL (A := A) x) ∘ fun k ↦ (c k : ℂ) • (⟪e k, x⟫_A • e k)) =
      fun k ↦ c k • (⟪e k, x⟫_A * ⟪x, e k⟫_A) := funext fun k ↦ by
    rw [Function.comp_apply, innerSL_apply, inner_smul_right_complex, inner_op_smul_right,
      Complex.coe_smul]
  rwa [hfun] at hmap

/-- Along any `ℕ`-indexed module orthonormal basis `e`, every compact operator
`K ∈ AdjointableEnd.compactIdeal A H` satisfies `‖K (e k)‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_apply_of_mem_compactIdeal {e : ℕ → H}
    (he : IsModuleOrthonormalBasis A e) {K : AdjointableEnd A H}
    (hK : K ∈ AdjointableEnd.compactIdeal A H) : Tendsto (fun k ↦ ‖K (e k)‖) atTop (𝓝 0) := by
  have hinner_zero : ∀ y : H, Tendsto (fun k ↦ ‖⟪y, e k⟫_A‖) atTop (𝓝 0) := fun y ↦ by
    have h1 : Tendsto (fun k ↦ ‖⟪e k, y⟫_A • e k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (he.2 y).summable.tendsto_atTop_zero
    have heq : (fun k ↦ ‖⟪e k, y⟫_A • e k‖) = fun k ↦ ‖⟪y, e k⟫_A‖ := funext fun k ↦ by
      rw [norm_op_smul_basis_eq he.1, ← star_inner (A := A) (e k) y, norm_star]
    rwa [heq] at h1
  have hfin : ∀ F ∈ AdjointableEnd.finiteRankSubmodule A H,
      Tendsto (fun k ↦ F (e k)) atTop (𝓝 0) := fun F hF ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simpa only [AdjointableMap.add_apply, add_zero] using h₁.add h₂)
      (fun c _ _ h₁ ↦ by simpa only [AdjointableMap.smul_apply', smul_zero] using h₁.const_smul c)
      hF
    rintro _ ⟨⟨ξ, η⟩, rfl⟩; rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ CStarModule.norm_op_smul_le ⟪η, e k⟫_A ξ)
      (by simpa only [zero_mul] using (hinner_zero η).mul_const ‖ξ‖)
  rw [AdjointableEnd.mem_compactIdeal_iff] at hK; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨F, hF_mem, hKF⟩ := Metric.mem_closure_iff.mp hK (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hKF
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hfin F hF_mem) (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hFk : ‖F (e k)‖ < ε / 2 := by simpa only [dist_zero_right] using hN k hk
  have hdiff : ‖(K - F) (e k)‖ ≤ ‖K - F‖ := ((K - F).le_opNorm (e k)).trans <|
    (mul_le_mul_of_nonneg_left (norm_basis_le_one he.1 k) (norm_nonneg _)).trans_eq (mul_one _)
  calc ‖K (e k)‖ = ‖(K - F) (e k) + F (e k)‖ := by rw [AdjointableMap.sub_apply', sub_add_cancel]
    _ ≤ ‖(K - F) (e k)‖ + ‖F (e k)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hdiff.trans_lt hKF) hFk
    _ = ε := add_halves ε

/-- Over a nontrivial `C*`-algebra `A`, if `H` admits a `ℕ`-indexed module orthonormal basis, then
`(1 : AdjointableEnd A H) ∉ AdjointableEnd.compactIdeal A H`. -/
theorem one_notMem_compactIdeal_of_isModuleOrthonormalBasis_nat [Nontrivial A] {e : ℕ → H}
    (he : IsModuleOrthonormalBasis A e) :
    (1 : AdjointableEnd A H) ∉ AdjointableEnd.compactIdeal A H := by
  intro h1; have hlim := tendsto_norm_apply_of_mem_compactIdeal he h1
  have hconst : (fun k ↦ ‖(1 : AdjointableEnd A H) (e k)‖) = fun _ ↦ (1 : ℝ) :=
    funext fun k ↦ by rw [AdjointableMap.one_apply, norm_basis_eq_one he.1 k]
  rw [hconst] at hlim; exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Over a nontrivial `C*`-algebra `A`, if `H` admits a `ℕ`-indexed module orthonormal basis, then
`(1 : AdjointableEnd A H) ∉ AdjointableEnd.finiteRankIdeal A H`. -/
theorem one_notMem_finiteRankIdeal_of_isModuleOrthonormalBasis_nat [Nontrivial A] {e : ℕ → H}
    (he : IsModuleOrthonormalBasis A e) :
    (1 : AdjointableEnd A H) ∉ AdjointableEnd.finiteRankIdeal A H :=
  fun h1 ↦ one_notMem_compactIdeal_of_isModuleOrthonormalBasis_nat he
    (AdjointableEnd.finiteRank_le_compactIdeal h1)

private lemma norm_sum_smul_rankOne_le {ι : Type*} {e : ι → H}
    (he : IsModuleOrthonormal A e) (s : Finset ι) (c : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ k ∈ s, |c k| ≤ M) :
    ‖∑ k ∈ s, (c k : ℂ) • AdjointableMap.rankOne A (e k) (e k)‖ ≤ M := by
  let Ts : AdjointableEnd A H := ∑ k ∈ s, (c k : ℂ) • AdjointableMap.rankOne A (e k) (e k)
  refine AdjointableMap.opNorm_le_bound Ts hM fun x ↦ ?_
  have hTs_apply : Ts x = ∑ k ∈ s, ((c k : ℂ) • ⟪e k, x⟫_A) • e k := by
    rw [sum_adjointableEnd_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [AdjointableMap.smul_apply', AdjointableMap.rankOne_apply, complex_smul_op_smul]
  have hinner : ⟪Ts x, Ts x⟫_A ≤ (M ^ 2) • ⟪x, x⟫_A := by
    rw [hTs_apply, inner_sum_op_smul_self_of_isModuleOrthonormal he s]
    have hle1 : ∑ k ∈ s, ((c k : ℂ) • ⟪e k, x⟫_A) * star ((c k : ℂ) • ⟪e k, x⟫_A) ≤
        ∑ k ∈ s, (M ^ 2) • (⟪e k, x⟫_A * star ⟪e k, x⟫_A) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
        ← Complex.ofReal_mul, ← sq, Complex.coe_smul]
      exact smul_mul_star_self_mono
        (sq_abs (c k) ▸ pow_le_pow_left₀ (abs_nonneg _) (hc k hk) 2) ⟪e k, x⟫_A
    have hle2 : ∑ k ∈ s, (M ^ 2) • (⟪e k, x⟫_A * star ⟪e k, x⟫_A) ≤ (M ^ 2) • ⟪x, x⟫_A := by
      rw [← Finset.smul_sum, ← sub_nonneg, ← smul_sub]
      have hstar : (∑ k ∈ s, ⟪e k, x⟫_A * star ⟪e k, x⟫_A) =
          ∑ k ∈ s, ⟪e k, x⟫_A * ⟪x, e k⟫_A := Finset.sum_congr rfl fun k _ ↦ by rw [star_inner]
      rw [hstar, ← inner_projection_remainder_of_isModuleOrthonormal he s x]
      exact smul_inner_self_nonneg' (sq_nonneg M) _
    exact hle1.trans hle2
  have hsq : ‖Ts x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := calc
    ‖Ts x‖ ^ 2 = ‖⟪Ts x, Ts x⟫_A‖ := CStarModule.norm_sq_eq A
    _ ≤ ‖(M ^ 2) • ⟪x, x⟫_A‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hinner inner_self_nonneg
    _ = (M * ‖x‖) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg M), ← CStarModule.norm_sq_eq A, mul_pow]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x)) two_ne_zero).mp hsq

variable [CompleteSpace H]

/-- Unconditional operator-norm summability of `k ↦ (c k : ℂ) • rankOne A (e k) (e k)` whenever
`e : ℕ → H` is module-orthonormal and `c k → 0`. -/
theorem summable_smul_rankOne_of_tendsto_zero {e : ℕ → H} (he : IsModuleOrthonormal A e)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Summable (fun k ↦ (c k : ℂ) • AdjointableMap.rankOne A (e k) (e k)) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (half_pos hε)
  refine ⟨Finset.range N, fun t ht ↦ ?_⟩
  have hbound : ∀ k ∈ t, |c k| ≤ ε / 2 := fun k hk ↦ by
    have hkN : N ≤ k := Nat.le_of_not_lt fun hlt ↦
      Finset.disjoint_left.mp ht hk (Finset.mem_range.mpr hlt)
    exact (by simpa only [Real.dist_0_eq_abs] using hN k hkN : |c k| < ε / 2).le
  exact (norm_sum_smul_rankOne_le he t c (half_pos hε).le hbound).trans_lt (half_lt_self hε)

variable (A) in
/-- Diagonal compact operator `∑' k, (c k : ℂ) • rankOne A (e k) (e k)` associated with a
module-orthonormal sequence `e : ℕ → H` and null real eigenvalue sequence `c k → 0`. -/
noncomputable def diagonalCompactOp (e : ℕ → H) (he : IsModuleOrthonormal A e)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) : AdjointableEnd A H :=
  (summable_smul_rankOne_of_tendsto_zero (A := A) he hc).choose

lemma diagonalCompactOp_def (e : ℕ → H) (he : IsModuleOrthonormal A e)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    diagonalCompactOp A e he c hc =
      (summable_smul_rankOne_of_tendsto_zero (A := A) he hc).choose := rfl

/-- Unconditional operator-norm convergence of `(c k : ℂ) • rankOne A (e k) (e k)` to
`diagonalCompactOp A e he c hc`. -/
theorem hasSum_rankOne_diagonalCompactOp (e : ℕ → H) (he : IsModuleOrthonormal A e)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    HasSum (fun k ↦ (c k : ℂ) • AdjointableMap.rankOne A (e k) (e k))
      (diagonalCompactOp A e he c hc) :=
  (summable_smul_rankOne_of_tendsto_zero (A := A) he hc).choose_spec

/-- Operator-norm convergence of partial sums `∑ k ∈ range N, (c k : ℂ) • rankOne A (e k) (e k)`
to `diagonalCompactOp A e he c hc`. -/
theorem tendsto_sum_range_diagonalCompactOp (e : ℕ → H) (he : IsModuleOrthonormal A e)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (c k : ℂ) • AdjointableMap.rankOne A (e k) (e k))
      atTop (𝓝 (diagonalCompactOp A e he c hc)) :=
  (hasSum_rankOne_diagonalCompactOp e he c hc).tendsto_sum_nat

/-- The partial sums `∑ k ∈ range N, (c k : ℂ) • rankOne A (e k) (e k)` form a Cauchy sequence in
operator norm when `e` is module-orthonormal and `c k → 0`. -/
theorem cauchySeq_sum_range_rankOne {e : ℕ → H} (he : IsModuleOrthonormal A e)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    CauchySeq (fun N ↦ ∑ k ∈ Finset.range N, (c k : ℂ) • AdjointableMap.rankOne A (e k) (e k)) :=
  (tendsto_sum_range_diagonalCompactOp e he c hc).cauchySeq

/-- Every `diagonalCompactOp A e he c hc` belongs to `AdjointableEnd.compactIdeal A H`. -/
theorem diagonalCompactOp_mem_compactIdeal (e : ℕ → H) (he : IsModuleOrthonormal A e)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    diagonalCompactOp A e he c hc ∈ AdjointableEnd.compactIdeal A H := by
  rw [AdjointableEnd.mem_compactIdeal_iff]
  refine mem_closure_of_tendsto (hasSum_rankOne_diagonalCompactOp e he c hc)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun k _ ↦ ?_)
  exact Submodule.smul_mem _ _ (AdjointableEnd.rankOne_mem_finiteRankSubmodule (e k) (e k))

/-- Every `diagonalCompactOp A e he c hc` with real coefficients `c : ℕ → ℝ` is self-adjoint. -/
theorem isSelfAdjoint_diagonalCompactOp (e : ℕ → H) (he : IsModuleOrthonormal A e)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    IsSelfAdjoint (diagonalCompactOp A e he c hc) := by
  rw [IsSelfAdjoint]
  have hcont_star : Continuous (starAddEquiv : AdjointableEnd A H ≃+ AdjointableEnd A H) :=
    AddMonoidHomClass.continuous_of_bound
      (starAddEquiv : AdjointableEnd A H ≃+ AdjointableEnd A H).toAddMonoidHom 1 fun T ↦ by
      change ‖T.symm‖ ≤ 1 * ‖T‖; rw [one_mul, AdjointableMap.norm_symm]
  have hmap := (hasSum_rankOne_diagonalCompactOp e he c hc).map
    (starAddEquiv : AdjointableEnd A H ≃+ AdjointableEnd A H).toAddMonoidHom hcont_star
  have hterm : (⇑(starAddEquiv : AdjointableEnd A H ≃+ AdjointableEnd A H).toAddMonoidHom ∘
        fun k ↦ (c k : ℂ) • AdjointableMap.rankOne A (e k) (e k)) =
      fun k ↦ (c k : ℂ) • AdjointableMap.rankOne A (e k) (e k) := funext fun k ↦ by
    change star ((c k : ℂ) • AdjointableMap.rankOne A (e k) (e k)) = _
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, AdjointableMap.star_rankOne]
  rw [hterm] at hmap; exact hmap.unique (hasSum_rankOne_diagonalCompactOp e he c hc)

/-- Pointwise unconditional expansion of `diagonalCompactOp A e he c hc x`. -/
theorem hasSum_diagonalCompactOp (e : ℕ → H) (he : IsModuleOrthonormal A e)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (x : H) :
    HasSum (fun k ↦ (c k : ℂ) • (⟪e k, x⟫_A • e k)) (diagonalCompactOp A e he c hc x) := by
  let ev : AdjointableEnd A H →+ H := AddMonoidHom.mk' (fun T ↦ T x) fun _ _ ↦ rfl
  have hcont : Continuous ev := AddMonoidHomClass.continuous_of_bound ev ‖x‖ fun T ↦
    (T.le_opNorm x).trans_eq (mul_comm _ _)
  simpa only [ev, Function.comp_def, AddMonoidHom.mk'_apply, AdjointableMap.smul_apply',
    AdjointableMap.rankOne_apply] using (hasSum_rankOne_diagonalCompactOp e he c hc).map ev hcont

end CompactAndDiagonal

/-! ### Diagonal Frame Criteria, Decomposition Uniqueness, Constructions, and Duals -/

section CompleteModuleTheory
variable {A H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]

/-- If `f : ι → H` is a Bessel sequence with bound `B` whose frame operator splits as
`frameOp A f _ = T + ξ • 1` where `T` expands diagonally with real eigenvalues `αseq` along a
`ℕ`-indexed orthonormal basis `e` and `0 < (⨅ k, αseq k) + ξ`, then `f` is a frame with bounds
`((⨅ k, αseq k) + ξ, B)`. -/
theorem isFrameWithBounds_of_diagonal_frameOp [Nontrivial A] {f : ι → H} {B : ℝ}
    (hf : IsBesselWithBound A f B) {e : ℕ → H} (he : IsModuleOrthonormalBasis A e)
    {T : AdjointableEnd A H} {αseq : ℕ → ℝ} {ξ : ℝ}
    (hS : frameOp A f hf.isBesselSequence = T + algebraMap ℝ (AdjointableEnd A H) ξ)
    (hT_diag : ∀ x : H, HasSum (fun k ↦ (αseq k : ℂ) • (⟪e k, x⟫_A • e k)) (T x))
    (hα : 0 < (⨅ k, αseq k) + ξ) :
    IsFrameWithBounds A f ((⨅ k, αseq k) + ξ) B := by
  have hbdd : BddBelow (Set.range αseq) := bddBelow_eigenvalues_of_hasSum_rankOne he.1 hT_diag
  refine ⟨hα, hf.pos, fun x ↦ ⟨hf.summable x, ?_, hf.tsum_le x⟩⟩
  have hadd := (hasSum_inner_of_hasSum_rankOne (hT_diag x)).add
    ((he.hasSum_inner_mul_inner x).const_smul ξ)
  simp_rw [← add_smul] at hadd
  have hrhs : ⟪x, T x⟫_A + ξ • ⟪x, x⟫_A = ∑' j, ⟪f j, x⟫_A * ⟪x, f j⟫_A := by
    rw [← inner_frameOp_self hf.isBesselSequence x, hS, AdjointableMap.add_apply,
      algebraMap_real_apply, CStarModule.inner_add_right, inner_smul_right_real]
  rw [hrhs] at hadd
  refine hasSum_le_of_le ((he.hasSum_inner_mul_inner x).const_smul ((⨅ j, αseq j) + ξ)) hadd
    fun k ↦ ?_
  rw [← star_inner (A := A) (e k) x]
  exact smul_mul_star_self_mono (by gcongr; exact ciInf_le hbdd k) ⟪e k, x⟫_A

/-- If `f : ι → H` is a Bessel sequence whose frame operator splits as `frameOp A f hf = T + ξ • 1`
where `T` expands diagonally with real eigenvalues `αseq` along a `ℕ`-indexed orthonormal basis `e`
and `0 < (⨅ k, αseq k) + ξ`, then `f` is a frame. -/
theorem isFrame_of_diagonal_frameOp [Nontrivial A] {f : ι → H}
    (hf : IsBesselSequence A f) {e : ℕ → H} (he : IsModuleOrthonormalBasis A e)
    {T : AdjointableEnd A H} {αseq : ℕ → ℝ} {ξ : ℝ}
    (hS : frameOp A f hf = T + algebraMap ℝ (AdjointableEnd A H) ξ)
    (hT_diag : ∀ x : H, HasSum (fun k ↦ (αseq k : ℂ) • (⟪e k, x⟫_A • e k)) (T x))
    (hα : 0 < (⨅ k, αseq k) + ξ) : IsFrame A f :=
  let ⟨_, hB⟩ := hf; (isFrameWithBounds_of_diagonal_frameOp hB he hS hT_diag hα).isFrame

/-- `(ξ, T)`-compact-tight frame criterion for a Bessel sequence with `frameOp = T + ξ • 1`,
`T ∈ compactIdeal A H` diagonalized along `e`, and `0 < (⨅ k, αseq k) + ξ`. -/
theorem isCompactTightFrameWith_of_diagonal_frameOp [Nontrivial A] {f : ι → H}
    (hf : IsBesselSequence A f) {e : ℕ → H} (he : IsModuleOrthonormalBasis A e)
    {T : AdjointableEnd A H} (hT_comp : T ∈ AdjointableEnd.compactIdeal A H)
    {αseq : ℕ → ℝ} {ξ : ℝ}
    (hS : frameOp A f hf = T + algebraMap ℝ (AdjointableEnd A H) ξ)
    (hT_diag : ∀ x : H, HasSum (fun k ↦ (αseq k : ℂ) • (⟪e k, x⟫_A • e k)) (T x))
    (hα : 0 < (⨅ k, αseq k) + ξ) : IsCompactTightFrameWith A f ξ T :=
  ⟨isFrame_of_diagonal_frameOp hf he hS hT_diag hα, hT_comp, hS⟩

/-- Compact-tight frame criterion for a Bessel sequence whose frame operator is `T + ξ • 1` with
compact diagonalizable `T` satisfying `0 < (⨅ k, αseq k) + ξ`. -/
theorem isCompactTightFrame_of_diagonal_frameOp [Nontrivial A] {f : ι → H}
    (hf : IsBesselSequence A f) {e : ℕ → H} (he : IsModuleOrthonormalBasis A e)
    {T : AdjointableEnd A H} (hT_comp : T ∈ AdjointableEnd.compactIdeal A H)
    {αseq : ℕ → ℝ} {ξ : ℝ}
    (hS : frameOp A f hf = T + algebraMap ℝ (AdjointableEnd A H) ξ)
    (hT_diag : ∀ x : H, HasSum (fun k ↦ (αseq k : ℂ) • (⟪e k, x⟫_A • e k)) (T x))
    (hα : 0 < (⨅ k, αseq k) + ξ) : IsCompactTightFrame A f :=
  ⟨ξ, T, isCompactTightFrameWith_of_diagonal_frameOp hf he hT_comp hS hT_diag hα⟩

omit [StarOrderedRing A] [CompleteSpace H] in
private lemma ideal_decomp_unique {I : TwoSidedIdeal (AdjointableEnd A H)}
    (h1 : (1 : AdjointableEnd A H) ∉ I) {ξ₁ ξ₂ : ℝ} {K₁ K₂ : AdjointableEnd A H}
    (hK₁ : K₁ ∈ I) (hK₂ : K₂ ∈ I)
    (heq : K₁ + algebraMap ℝ (AdjointableEnd A H) ξ₁ =
      K₂ + algebraMap ℝ (AdjointableEnd A H) ξ₂) : ξ₁ = ξ₂ ∧ K₁ = K₂ := by
  have hdiff_mem : algebraMap ℝ (AdjointableEnd A H) (ξ₁ - ξ₂) ∈ I := by
    have hsub : algebraMap ℝ (AdjointableEnd A H) (ξ₁ - ξ₂) = K₂ - K₁ := by
      rw [map_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ K₁, heq, add_comm])
    exact hsub ▸ I.sub_mem hK₂ hK₁
  have hξ : ξ₁ = ξ₂ := by
    by_contra hne
    have hone : (1 : AdjointableEnd A H) =
        algebraMap ℝ (AdjointableEnd A H) (ξ₁ - ξ₂)⁻¹ *
          algebraMap ℝ (AdjointableEnd A H) (ξ₁ - ξ₂) := by
      rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one]
    exact h1 (hone ▸ I.mul_mem_left _ _ hdiff_mem)
  subst hξ; exact ⟨rfl, add_right_cancel heq⟩

/-- Whenever `(1 : AdjointableEnd A H) ∉ AdjointableEnd.compactIdeal A H`, the `(ξ, K)` parameters
in `IsCompactTightFrameWith A f ξ K` are uniquely determined by `f`. -/
theorem compactTight_decomp_unique
    (h1 : (1 : AdjointableEnd A H) ∉ AdjointableEnd.compactIdeal A H)
    {f : ι → H} {ξ₁ ξ₂ : ℝ} {K₁ K₂ : AdjointableEnd A H}
    (h₁ : IsCompactTightFrameWith A f ξ₁ K₁) (h₂ : IsCompactTightFrameWith A f ξ₂ K₂) :
    ξ₁ = ξ₂ ∧ K₁ = K₂ :=
  let ⟨_, hK₁, hS₁⟩ := h₁; let ⟨_, hK₂, hS₂⟩ := h₂
  ideal_decomp_unique h1 hK₁ hK₂ (hS₁.symm.trans hS₂)

/-- Sharp characterization: for any compact-tight frame `f : ι → H`, its `(ξ, K)`-compact-tight
decomposition is unique iff `(1 : AdjointableEnd A H) ∉ AdjointableEnd.compactIdeal A H`. -/
theorem compactTight_decomp_unique_iff_one_notMem_compactIdeal {f : ι → H}
    (hf : IsCompactTightFrame A f) :
    (∀ ξ₁ ξ₂ : ℝ, ∀ K₁ K₂ : AdjointableEnd A H,
      IsCompactTightFrameWith A f ξ₁ K₁ → IsCompactTightFrameWith A f ξ₂ K₂ →
        ξ₁ = ξ₂ ∧ K₁ = K₂) ↔
      (1 : AdjointableEnd A H) ∉ AdjointableEnd.compactIdeal A H := by
  refine ⟨fun huniq h1 ↦ ?_, fun h1 _ _ _ _ h₁ h₂ ↦ compactTight_decomp_unique h1 h₁ h₂⟩
  obtain ⟨ξ, K, hfr, hK, hS⟩ := hf
  have h₂ : IsCompactTightFrameWith A f (ξ + 1) (K - 1) :=
    ⟨hfr, (AdjointableEnd.compactIdeal A H).sub_mem hK h1, by rw [hS, map_add, map_one]; abel⟩
  linarith [(huniq ξ (ξ + 1) K (K - 1) ⟨hfr, hK, hS⟩ h₂).1]

/-- Whenever `H` admits a `ℕ`-indexed module orthonormal basis over `[Nontrivial A]`, every
compact-tight frame in `H` has a unique `(ξ, K)`-compact-tight decomposition. -/
theorem compactTight_decomp_unique_of_orthonormalBasis_nat [Nontrivial A] {e : ℕ → H}
    (he : IsModuleOrthonormalBasis A e) {f : ι → H} {ξ₁ ξ₂ : ℝ} {K₁ K₂ : AdjointableEnd A H}
    (h₁ : IsCompactTightFrameWith A f ξ₁ K₁) (h₂ : IsCompactTightFrameWith A f ξ₂ K₂) :
    ξ₁ = ξ₂ ∧ K₁ = K₂ :=
  compactTight_decomp_unique (one_notMem_compactIdeal_of_isModuleOrthonormalBasis_nat he) h₁ h₂

/-- Whenever `(1 : AdjointableEnd A H) ∉ AdjointableEnd.finiteRankIdeal A H`, the `(ξ, K)`
parameters in `IsFiniteRankTightFrameWith A f ξ K` are uniquely determined by `f`. -/
theorem finiteRankTight_decomp_unique
    (h1 : (1 : AdjointableEnd A H) ∉ AdjointableEnd.finiteRankIdeal A H)
    {f : ι → H} {ξ₁ ξ₂ : ℝ} {K₁ K₂ : AdjointableEnd A H}
    (h₁ : IsFiniteRankTightFrameWith A f ξ₁ K₁) (h₂ : IsFiniteRankTightFrameWith A f ξ₂ K₂) :
    ξ₁ = ξ₂ ∧ K₁ = K₂ :=
  let ⟨_, hK₁, hS₁⟩ := h₁; let ⟨_, hK₂, hS₂⟩ := h₂
  ideal_decomp_unique h1 hK₁ hK₂ (hS₁.symm.trans hS₂)

/-- Sharp characterization: for any finite-rank-tight frame `f : ι → H`, its
`(ξ, K)`-finite-rank-tight decomposition is unique iff
`(1 : AdjointableEnd A H) ∉ AdjointableEnd.finiteRankIdeal A H`. -/
theorem finiteRankTight_decomp_unique_iff_one_notMem_finiteRankIdeal {f : ι → H}
    (hf : IsFiniteRankTightFrame A f) :
    (∀ ξ₁ ξ₂ : ℝ, ∀ K₁ K₂ : AdjointableEnd A H,
      IsFiniteRankTightFrameWith A f ξ₁ K₁ → IsFiniteRankTightFrameWith A f ξ₂ K₂ →
        ξ₁ = ξ₂ ∧ K₁ = K₂) ↔
      (1 : AdjointableEnd A H) ∉ AdjointableEnd.finiteRankIdeal A H := by
  refine ⟨fun huniq h1 ↦ ?_, fun h1 _ _ _ _ h₁ h₂ ↦ finiteRankTight_decomp_unique h1 h₁ h₂⟩
  obtain ⟨ξ, K, hfr, hK, hS⟩ := hf
  have h₂ : IsFiniteRankTightFrameWith A f (ξ + 1) (K - 1) :=
    ⟨hfr, (AdjointableEnd.finiteRankIdeal A H).sub_mem hK h1, by rw [hS, map_add, map_one]; abel⟩
  linarith [(huniq ξ (ξ + 1) K (K - 1) ⟨hfr, hK, hS⟩ h₂).1]

/-- Whenever `H` admits a `ℕ`-indexed module orthonormal basis over `[Nontrivial A]`, every
finite-rank-tight frame in `H` has a unique `(ξ, K)`-finite-rank-tight decomposition. -/
theorem finiteRankTight_decomp_unique_of_orthonormalBasis_nat [Nontrivial A] {e : ℕ → H}
    (he : IsModuleOrthonormalBasis A e) {f : ι → H} {ξ₁ ξ₂ : ℝ} {K₁ K₂ : AdjointableEnd A H}
    (h₁ : IsFiniteRankTightFrameWith A f ξ₁ K₁) (h₂ : IsFiniteRankTightFrameWith A f ξ₂ K₂) :
    ξ₁ = ξ₂ ∧ K₁ = K₂ :=
  finiteRankTight_decomp_unique (one_notMem_finiteRankIdeal_of_isModuleOrthonormalBasis_nat he)
    h₁ h₂

/-- Every convergent real sequence `l : ℕ → ℝ` is bounded above (guarding `⨆ k, l k`). -/
theorem bddAbove_range_of_tendsto_atTop {l : ℕ → ℝ} {ξ : ℝ} (hl : Tendsto l atTop (𝓝 ξ)) :
    BddAbove (Set.range l) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl 1 one_pos
  refine ⟨max (ξ + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ l), ?_⟩
  rintro _ ⟨k, rfl⟩; by_cases hk : k < N + 1
  · exact (Finset.le_sup' l (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
  · have hlt : |l k - ξ| < 1 := by simpa only [Real.dist_eq] using hN k (by omega)
    exact (by linarith [(abs_lt.mp hlt).2] : l k ≤ ξ + 1).trans (le_max_left _ _)

/-- Explicit `(ξ, diagonalCompactOp ...)`-compact-tight frame construction for `{√(l k) • e k}`
from any `ℕ`-indexed orthonormal basis `e` and sequence `l` with `0 < ξ < l k` and `l k → ξ`. -/
theorem isCompactTightFrameWith_sqrt_smul_orthonormalBasis
    {ξ : ℝ} (hξ : 0 < ξ) {l : ℕ → ℝ} (hl_gt : ∀ k, ξ < l k)
    (hl_lim : Tendsto l atTop (𝓝 ξ)) {e : ℕ → H} (he : IsModuleOrthonormalBasis A e)
    (hc : Tendsto (fun k ↦ l k - ξ) atTop (𝓝 0)) :
    IsFrameWithBounds A (fun k ↦ (√(l k) : ℂ) • e k) ξ (⨆ k, l k) ∧
      IsCompactTightFrameWith A (fun k ↦ (√(l k) : ℂ) • e k) ξ
        (diagonalCompactOp A e he.1 (fun k ↦ l k - ξ) hc) := by
  let K : AdjointableEnd A H := diagonalCompactOp A e he.1 (fun k ↦ l k - ξ) hc
  let g : ℕ → H := fun k ↦ (√(l k) : ℂ) • e k
  have hbdd : BddAbove (Set.range l) := bddAbove_range_of_tendsto_atTop hl_lim
  have hsup_pos : 0 < ⨆ k, l k := (hξ.trans (hl_gt 0)).trans_le (le_ciSup hbdd 0)
  have hl_nonneg : ∀ k, 0 ≤ l k := fun k ↦ (hξ.trans (hl_gt k)).le
  have hterm_inner : ∀ (x : H) (k : ℕ),
      ⟪g k, x⟫_A * ⟪x, g k⟫_A = l k • (⟪e k, x⟫_A * ⟪x, e k⟫_A) := fun x k ↦ by
    change ⟪(√(l k) : ℂ) • e k, x⟫_A * ⟪x, (√(l k) : ℂ) • e k⟫_A = _
    rw [inner_smul_left_complex, inner_smul_right_complex, Complex.star_def, Complex.conj_ofReal,
      smul_mul_smul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (hl_nonneg k), Complex.coe_smul]
  have hhasSum_g_inner : ∀ x : H,
      HasSum (fun k ↦ ⟪g k, x⟫_A * ⟪x, g k⟫_A) (⟪x, K x⟫_A + ξ • ⟪x, x⟫_A) := fun x ↦ by
    have hadd := (hasSum_inner_of_hasSum_rankOne
      (hasSum_diagonalCompactOp e he.1 (fun k ↦ l k - ξ) hc x)).add
      ((he.hasSum_inner_mul_inner x).const_smul ξ)
    have hfun : (fun k ↦ (l k - ξ) • (⟪e k, x⟫_A * ⟪x, e k⟫_A) +
          ξ • (⟪e k, x⟫_A * ⟪x, e k⟫_A)) = fun k ↦ ⟪g k, x⟫_A * ⟪x, g k⟫_A :=
      funext fun k ↦ by rw [← add_smul, sub_add_cancel, hterm_inner]
    rwa [hfun] at hadd
  have hfwb : IsFrameWithBounds A g ξ (⨆ k, l k) := by
    refine ⟨hξ, hsup_pos, fun x ↦ ⟨(hhasSum_g_inner x).summable, ?_, ?_⟩⟩
    · refine hasSum_le_of_le ((he.hasSum_inner_mul_inner x).const_smul ξ)
        (hhasSum_g_inner x).summable.hasSum fun k ↦ ?_
      rw [hterm_inner, ← star_inner (A := A) (e k) x]
      exact smul_mul_star_self_mono (hl_gt k).le ⟪e k, x⟫_A
    · refine hasSum_le_of_le (hhasSum_g_inner x).summable.hasSum
        ((he.hasSum_inner_mul_inner x).const_smul (⨆ j, l j)) fun k ↦ ?_
      rw [hterm_inner, ← star_inner (A := A) (e k) x]
      exact smul_mul_star_self_mono (le_ciSup hbdd k) ⟪e k, x⟫_A
  refine ⟨hfwb, hfwb.isFrame, diagonalCompactOp_mem_compactIdeal e he.1 _ hc, ?_⟩
  ext x
  have hK_vec := (hasSum_diagonalCompactOp e he.1 (fun k ↦ l k - ξ) hc x).add
    ((he.2 x).const_smul (ξ : ℂ))
  have hvec_eq : (fun k ↦ ((l k - ξ : ℝ) : ℂ) • (⟪e k, x⟫_A • e k) +
        (ξ : ℂ) • (⟪e k, x⟫_A • e k)) = fun k ↦ ⟪g k, x⟫_A • g k := funext fun k ↦ by
    change ((l k - ξ : ℝ) : ℂ) • (⟪e k, x⟫_A • e k) + (ξ : ℂ) • (⟪e k, x⟫_A • e k) =
      ⟪(√(l k) : ℂ) • e k, x⟫_A • ((√(l k) : ℂ) • e k)
    rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel, inner_smul_left_complex,
      Complex.star_def, Complex.conj_ofReal, complex_smul_op_smul, op_smul_comm_complex, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hl_nonneg k)]
  rw [hvec_eq] at hK_vec
  rw [AdjointableMap.add_apply, algebraMap_real_apply, ← Complex.coe_smul]
  exact (hasSum_frameOp _ x).unique hK_vec

/-- If `0 < ξ`, `ξ < l k` for every `k : ℕ`, `l k → ξ` as `k → ∞`, and `e : ℕ → H` is a module
orthonormal basis, then `k ↦ √(l k) • e k` is a compact-tight frame with bounds `(ξ, ⨆ k, l k)`. -/
theorem isCompactTightFrame_sqrt_smul_orthonormalBasis
    {ξ : ℝ} (hξ : 0 < ξ) {l : ℕ → ℝ} (hl_gt : ∀ k, ξ < l k)
    (hl_lim : Tendsto l atTop (𝓝 ξ)) {e : ℕ → H} (he : IsModuleOrthonormalBasis A e) :
    IsFrameWithBounds A (fun k ↦ (√(l k) : ℂ) • e k) ξ (⨆ k, l k) ∧
      IsCompactTightFrame A (fun k ↦ (√(l k) : ℂ) • e k) := by
  have hc : Tendsto (fun k ↦ l k - ξ) atTop (𝓝 0) := by
    simpa only [sub_self] using hl_lim.sub (tendsto_const_nhds (x := ξ))
  obtain ⟨hfwb, hct⟩ := isCompactTightFrameWith_sqrt_smul_orthonormalBasis hξ hl_gt hl_lim he hc
  exact ⟨hfwb, _, _, hct⟩

/-- Gaussian-perturbed multiplier sequence `l k = 1 + exp (-k² / 2)` (`0`-indexed). -/
noncomputable def gaussianPerturbSeq (k : ℕ) : ℝ := 1 + Real.exp (-((k : ℝ) ^ 2 / 2))

lemma gaussianPerturbSeq_def (k : ℕ) :
    gaussianPerturbSeq k = 1 + Real.exp (-((k : ℝ) ^ 2 / 2)) := rfl
@[simp, grind =] lemma gaussianPerturbSeq_zero : gaussianPerturbSeq 0 = 2 := by
  norm_num [gaussianPerturbSeq]

/-- Every term of `gaussianPerturbSeq` is strictly greater than `1`. -/
theorem one_lt_gaussianPerturbSeq (k : ℕ) : 1 < gaussianPerturbSeq k := by
  rw [gaussianPerturbSeq_def]; linarith [Real.exp_pos (-((k : ℝ) ^ 2 / 2))]

/-- Every term of `gaussianPerturbSeq` is at most `2`. -/
theorem gaussianPerturbSeq_le_two (k : ℕ) : gaussianPerturbSeq k ≤ 2 := by
  rw [gaussianPerturbSeq_def]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2 / 2))]

/-- `gaussianPerturbSeq k → 1` as `k → ∞`. -/
theorem tendsto_gaussianPerturbSeq : Tendsto gaussianPerturbSeq atTop (𝓝 1) := by
  have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      two_pos
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-((k : ℝ) ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  rw [funext gaussianPerturbSeq_def]
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hexp

/-- Exact supremum `(⨆ k, gaussianPerturbSeq k) = 2`. -/
@[simp, grind =] theorem ciSup_gaussianPerturbSeq : (⨆ k, gaussianPerturbSeq k) = 2 :=
  le_antisymm (ciSup_le gaussianPerturbSeq_le_two)
    (gaussianPerturbSeq_zero ▸
      le_ciSup (bddAbove_range_of_tendsto_atTop tendsto_gaussianPerturbSeq) 0)

/-- For any `ℕ`-indexed orthonormal basis `e`, `k ↦ √(1 + exp (-k² / 2)) • e k` (`0`-indexed) is a
compact-tight frame with bounds `1` and `2`. -/
theorem isCompactTightFrame_gaussianPerturbSeq {e : ℕ → H} (he : IsModuleOrthonormalBasis A e) :
    IsFrameWithBounds A (fun k ↦ (√(gaussianPerturbSeq k) : ℂ) • e k) 1 2 ∧
      IsCompactTightFrame A (fun k ↦ (√(gaussianPerturbSeq k) : ℂ) • e k) := by
  simpa only [ciSup_gaussianPerturbSeq] using
    isCompactTightFrame_sqrt_smul_orthonormalBasis one_pos one_lt_gaussianPerturbSeq
      tendsto_gaussianPerturbSeq he

/-- Shifted (`1`-indexed) Gaussian-perturbed multiplier sequence `1 + exp (-(k + 1)² / 2)`. -/
noncomputable def gaussianPerturbSeqSucc (k : ℕ) : ℝ := gaussianPerturbSeq (k + 1)

lemma gaussianPerturbSeqSucc_def (k : ℕ) :
    gaussianPerturbSeqSucc k = gaussianPerturbSeq (k + 1) := rfl

/-- Every term of `gaussianPerturbSeqSucc` is strictly greater than `1`. -/
theorem one_lt_gaussianPerturbSeqSucc (k : ℕ) : 1 < gaussianPerturbSeqSucc k :=
  one_lt_gaussianPerturbSeq (k + 1)

/-- `gaussianPerturbSeqSucc k → 1` as `k → ∞`. -/
theorem tendsto_gaussianPerturbSeqSucc : Tendsto gaussianPerturbSeqSucc atTop (𝓝 1) :=
  tendsto_gaussianPerturbSeq.comp (tendsto_add_atTop_nat 1)

/-- Upper bound `(⨆ k, gaussianPerturbSeqSucc k) ≤ 2`. -/
theorem ciSup_gaussianPerturbSeqSucc_le_two : (⨆ k, gaussianPerturbSeqSucc k) ≤ 2 :=
  ciSup_le fun k ↦ gaussianPerturbSeq_le_two (k + 1)

/-- For any `ℕ`-indexed orthonormal basis `e`, `k ↦ √(1 + exp (-(k + 1)² / 2)) • e k` is a
compact-tight frame with bounds `1` and `2`. -/
theorem isCompactTightFrame_gaussianPerturbSeqSucc {e : ℕ → H}
    (he : IsModuleOrthonormalBasis A e) :
    IsFrameWithBounds A (fun k ↦ (√(gaussianPerturbSeqSucc k) : ℂ) • e k) 1 2 ∧
      IsCompactTightFrame A (fun k ↦ (√(gaussianPerturbSeqSucc k) : ℂ) • e k) := by
  obtain ⟨hfwb, hct⟩ := isCompactTightFrame_sqrt_smul_orthonormalBasis one_pos
    one_lt_gaussianPerturbSeqSucc tendsto_gaussianPerturbSeqSucc he
  exact ⟨hfwb.mono one_pos le_rfl ciSup_gaussianPerturbSeqSucc_le_two, hct⟩

private lemma hasSum_comp_of_finite_fibers {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {I K : Type*} {p : K → I}
    (hfin : ∀ i : I, (p ⁻¹' {i}).Finite ∧ (p ⁻¹' {i}).Nonempty)
    (hrep : {i : I | 1 < (p ⁻¹' {i}).ncard}.Finite)
    {φ : I → E} {a : E} (hφ : HasSum φ a) :
    HasSum (fun k ↦ φ (p k)) (a + ∑ i ∈ hrep.toFinset, ((p ⁻¹' {i}).ncard - 1) • φ i) := by
  classical
  let σ : I → K := fun i ↦ (hfin i).2.some
  have hpσ : ∀ i : I, p (σ i) = i := fun i ↦ (hfin i).2.some_mem
  have hσ_inj : Function.Injective σ := fun i₁ i₂ h ↦ by rw [← hpσ i₁, h, hpσ i₂]
  have hmem_range : ∀ k : K, k ∈ Set.range σ ↔ k = σ (p k) := fun k ↦
    ⟨by rintro ⟨i, rfl⟩; rw [hpσ], fun hk ↦ ⟨p k, hk.symm⟩⟩
  let K_extra : Set K := {k : K | k ≠ σ (p k)}
  have hmaps : ∀ k ∈ K_extra, p k ∈ hrep.toFinset := fun k hk ↦ by
    rw [hrep.mem_toFinset, Set.mem_ofPred_eq]
    have hsub : ({k, σ (p k)} : Set K) ⊆ p ⁻¹' {p k} := fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · rfl
      · rw [Set.mem_singleton_iff.mp hz']; exact hpσ (p k)
    have hle2 : 2 ≤ (p ⁻¹' {p k}).ncard :=
      Set.ncard_pair hk ▸ Set.ncard_le_ncard hsub (hfin (p k)).1
    omega
  have hK_extra_fin : K_extra.Finite :=
    (hrep.biUnion fun i _ ↦ (hfin i).1).subset fun k hk ↦
      Set.mem_biUnion (hrep.mem_toFinset.mp (hmaps k hk)) rfl
  let F_main : K → E := fun k ↦ if k = σ (p k) then φ (p k) else 0
  let F_extra : K → E := fun k ↦ if k ≠ σ (p k) then φ (p k) else 0
  have hmain : HasSum F_main a := by
    refine (Function.Injective.hasSum_iff hσ_inj fun k hk ↦ ?_).mp ?_
    · rw [hmem_range] at hk; exact ite_eq_right hk
    · have heq : (F_main ∘ σ) = φ := funext fun i ↦ by dsimp [F_main]; rw [hpσ i, ite_eq_left rfl]
      rwa [heq]
  have hextra : HasSum F_extra (∑ i ∈ hrep.toFinset, ((p ⁻¹' {i}).ncard - 1) • φ i) := by
    have hsum_fin : HasSum F_extra (∑ k ∈ hK_extra_fin.toFinset, F_extra k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right (hK_extra_fin.mem_toFinset.not.mp hk)
    have hval : ∑ k ∈ hK_extra_fin.toFinset, F_extra k =
        ∑ i ∈ hrep.toFinset, ((p ⁻¹' {i}).ncard - 1) • φ i := by
      have h1 : ∑ k ∈ hK_extra_fin.toFinset, F_extra k = ∑ k ∈ hK_extra_fin.toFinset, φ (p k) :=
        Finset.sum_congr rfl fun k hk ↦ ite_eq_left (hK_extra_fin.mem_toFinset.mp hk)
      rw [h1, ← Finset.sum_fiberwise_of_maps_to
        (fun k hk ↦ hmaps k (hK_extra_fin.mem_toFinset.mp hk))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfib : {k ∈ hK_extra_fin.toFinset | p k = i} = (hfin i).1.toFinset.erase (σ i) := by
        ext k; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_erase,
          Set.mem_preimage, Set.mem_singleton_iff, K_extra, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hne, hpk⟩ ↦ ⟨by rwa [hpk] at hne, hpk⟩, fun ⟨hne, hpk⟩ ↦ ⟨by rwa [hpk], hpk⟩⟩
      have hcard : ({k ∈ hK_extra_fin.toFinset | p k = i}).card = (p ⁻¹' {i}).ncard - 1 := by
        rw [hfib, Finset.card_erase_of_mem ((hfin i).1.mem_toFinset.mpr (hpσ i)),
          ← Set.ncard_eq_toFinset_card _ (hfin i).1]
      calc ∑ k ∈ {k ∈ hK_extra_fin.toFinset | p k = i}, φ (p k)
          = ∑ _k ∈ {k ∈ hK_extra_fin.toFinset | p k = i}, φ i :=
            Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
        _ = ((p ⁻¹' {i}).ncard - 1) • φ i := by rw [Finset.sum_const, hcard]
    rwa [hval] at hsum_fin
  have hfun : (fun k ↦ F_main k + F_extra k) = fun k ↦ φ (p k) := funext fun k ↦ by
    dsimp [F_main, F_extra]
    by_cases hk : k = σ (p k)
    · rw [ite_eq_left hk, ite_eq_right (not_not.mpr hk), add_zero]
    · rw [ite_eq_right hk, ite_eq_left hk, zero_add]
  simpa only [hfun] using hmain.add hextra

/-- Repeating elements of a module orthonormal basis `e : I → H` along `p : K → I`, where every
basis index appears a positive finite number of times and only finitely many indices have
multiplicity `> 1`, yields a frame that is `(1, K₀)`-finite-rank-tight with
`K₀ = ∑ i ∈ hrep.toFinset, ((p ⁻¹' {i}).ncard - 1) • rankOne A (e i) (e i)`. -/
theorem isFiniteRankTightFrame_of_repeated_orthonormalBasis {I K : Type*}
    {e : I → H} (he : IsModuleOrthonormalBasis A e) {p : K → I} {g : K → H}
    (hg : ∀ k, g k = e (p k)) (hfin : ∀ i : I, (p ⁻¹' {i}).Finite ∧ (p ⁻¹' {i}).Nonempty)
    (hrep : {i : I | 1 < (p ⁻¹' {i}).ncard}.Finite) :
    IsFrame A g ∧
      IsFiniteRankTightFrameWith A g 1
        (∑ i ∈ hrep.toFinset,
          (((p ⁻¹' {i}).ncard - 1 : ℕ) : ℂ) • AdjointableMap.rankOne A (e i) (e i)) ∧
      IsFiniteRankTightFrame A g := by
  let S_rep : Finset I := hrep.toFinset
  let M : ℝ := 1 + ∑ i ∈ S_rep, (((p ⁻¹' {i}).ncard - 1 : ℕ) : ℝ)
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hframe_bounds : IsFrameWithBounds A g 1 M := by
    refine ⟨one_pos, hM_pos, fun x ↦ ?_⟩
    have hsum := hasSum_comp_of_finite_fibers hfin hrep (he.hasSum_inner_mul_inner x)
    have hfun : (fun k ↦ ⟪e (p k), x⟫_A * ⟪x, e (p k)⟫_A) =
        fun k ↦ ⟪g k, x⟫_A * ⟪x, g k⟫_A := funext fun k ↦ by rw [hg k]
    rw [hfun] at hsum; refine ⟨hsum.summable, ?_, ?_⟩
    · rw [hsum.tsum_eq, one_smul]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_)
      rw [← star_inner (A := A) (e i) x, ← Nat.cast_smul_eq_nsmul ℝ]
      exact smul_mul_star_self_nonneg (Nat.cast_nonneg _) ⟪e i, x⟫_A
    · rw [hsum.tsum_eq, show M • ⟪x, x⟫_A =
          ⟪x, x⟫_A + (∑ i ∈ S_rep, (((p ⁻¹' {i}).ncard - 1 : ℕ) : ℝ)) • ⟪x, x⟫_A by
        dsimp [M]; rw [add_smul, one_smul]]
      refine add_le_add_right ?_ ⟪x, x⟫_A; rw [Finset.sum_smul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← sub_nonneg, ← smul_sub]
      have hrem := inner_projection_remainder_of_isModuleOrthonormal he.1 ({i} : Finset I) x
      simp only [Finset.sum_singleton] at hrem
      exact hrem ▸ smul_inner_self_nonneg' (Nat.cast_nonneg _) _
  let K₀ : AdjointableEnd A H :=
    ∑ i ∈ S_rep, (((p ⁻¹' {i}).ncard - 1 : ℕ) : ℂ) • AdjointableMap.rankOne A (e i) (e i)
  have hK₀_mem : K₀ ∈ AdjointableEnd.finiteRankIdeal A H := by
    rw [AdjointableEnd.mem_finiteRankIdeal]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (AdjointableEnd.rankOne_mem_finiteRankSubmodule (e i) (e i))
  have hS : frameOp A g hframe_bounds.isFrame.isBesselSequence =
      K₀ + algebraMap ℝ (AdjointableEnd A H) 1 := by
    ext x
    have hvec := hasSum_comp_of_finite_fibers hfin hrep (he.2 x)
    have hfun : (fun k ↦ ⟪e (p k), x⟫_A • e (p k)) = fun k ↦ ⟪g k, x⟫_A • g k :=
      funext fun k ↦ by rw [hg k]
    rw [hfun] at hvec
    rw [AdjointableMap.add_apply, map_one, AdjointableMap.one_apply, add_comm,
      sum_adjointableEnd_apply]
    have hrhs : ∑ i ∈ S_rep,
          ((((p ⁻¹' {i}).ncard - 1 : ℕ) : ℂ) • AdjointableMap.rankOne A (e i) (e i)) x =
        ∑ i ∈ S_rep, ((p ⁻¹' {i}).ncard - 1) • (⟪e i, x⟫_A • e i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [AdjointableMap.smul_apply', AdjointableMap.rankOne_apply, Nat.cast_smul_eq_nsmul]
    rw [hrhs]; exact (hasSum_frameOp _ x).unique hvec
  have hfrw : IsFiniteRankTightFrameWith A g 1 K₀ := ⟨hframe_bounds.isFrame, hK₀_mem, hS⟩
  exact ⟨hframe_bounds.isFrame, hfrw, 1, K₀, hfrw⟩

/-- Explicit `ℕ`-indexed sequence `e 0, ..., e (n - 1), e 0, e 1, e 2, ...` repeating the first
`n` elements of `e : ℕ → H` twice and keeping all remaining elements once. -/
def repeatBasisFirstN {E : Type*} (e : ℕ → E) (n k : ℕ) : E := if k < n then e k else e (k - n)

lemma repeatBasisFirstN_def {E : Type*} (e : ℕ → E) (n k : ℕ) :
    repeatBasisFirstN e n k = if k < n then e k else e (k - n) := rfl
@[simp, grind =] lemma repeatBasisFirstN_of_lt {E : Type*} (e : ℕ → E) {n k : ℕ} (hk : k < n) :
    repeatBasisFirstN e n k = e k := ite_eq_left hk
@[simp, grind =] lemma repeatBasisFirstN_add {E : Type*} (e : ℕ → E) (n k : ℕ) :
    repeatBasisFirstN e n (k + n) = e k := by
  rw [repeatBasisFirstN_def, ite_eq_right (by omega), Nat.add_sub_cancel]

/-- For any `ℕ`-indexed orthonormal basis `e` and `n : ℕ`, `repeatBasisFirstN e n` is a frame with
bounds `(1, 2)` and a `(1, ∑ i ∈ range n, rankOne A (e i) (e i))`-finite-rank-tight frame. -/
theorem isFiniteRankTightFrame_repeatBasisFirstN {e : ℕ → H}
    (he : IsModuleOrthonormalBasis A e) (n : ℕ) :
    IsFrameWithBounds A (repeatBasisFirstN e n) 1 2 ∧
      IsFiniteRankTightFrameWith A (repeatBasisFirstN e n) 1
        (∑ i ∈ Finset.range n, AdjointableMap.rankOne A (e i) (e i)) ∧
      IsFiniteRankTightFrame A (repeatBasisFirstN e n) := by
  have hfwb : IsFrameWithBounds A (repeatBasisFirstN e n) 1 2 := by
    refine ⟨one_pos, two_pos, fun x ↦ ?_⟩
    let F : ℕ → A := fun k ↦ ⟪repeatBasisFirstN e n k, x⟫_A * ⟪x, repeatBasisFirstN e n k⟫_A
    have hinit : ∑ i ∈ Finset.range n, F i = ∑ i ∈ Finset.range n, ⟪e i, x⟫_A * ⟪x, e i⟫_A :=
      Finset.sum_congr rfl fun i hi ↦ by simp [F, Finset.mem_range.mp hi]
    have htot : HasSum F (⟪x, x⟫_A + ∑ i ∈ Finset.range n, ⟪e i, x⟫_A * ⟪x, e i⟫_A) :=
      (hasSum_nat_add_iff' n).mp <| by
        rw [hinit, add_sub_cancel_right]
        simpa only [F, repeatBasisFirstN_add] using he.hasSum_inner_mul_inner x
    refine ⟨htot.summable, ?_, ?_⟩
    · rw [htot.tsum_eq, one_smul]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by
        rw [← star_inner (A := A) (e i) x]; exact mul_star_self_nonneg _)
    · rw [htot.tsum_eq, two_smul]
      exact add_le_add_right
        (sum_inner_mul_inner_le_of_isModuleOrthonormal he.1 (Finset.range n) x) _
  let K₀ : AdjointableEnd A H := ∑ i ∈ Finset.range n, AdjointableMap.rankOne A (e i) (e i)
  have hK₀_mem : K₀ ∈ AdjointableEnd.finiteRankIdeal A H := by
    rw [AdjointableEnd.mem_finiteRankIdeal]
    exact Submodule.sum_mem _ fun i _ ↦ AdjointableEnd.rankOne_mem_finiteRankSubmodule (e i) (e i)
  have hS : frameOp A (repeatBasisFirstN e n) hfwb.isFrame.isBesselSequence =
      K₀ + algebraMap ℝ (AdjointableEnd A H) 1 := by
    ext x
    let G : ℕ → H := fun k ↦ ⟪repeatBasisFirstN e n k, x⟫_A • repeatBasisFirstN e n k
    have hinit : ∑ i ∈ Finset.range n, G i = ∑ i ∈ Finset.range n, ⟪e i, x⟫_A • e i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [G, Finset.mem_range.mp hi]
    have htot : HasSum G (x + ∑ i ∈ Finset.range n, ⟪e i, x⟫_A • e i) :=
      (hasSum_nat_add_iff' n).mp <| by
        rw [hinit, add_sub_cancel_right]
        simpa only [G, repeatBasisFirstN_add] using he.2 x
    rw [AdjointableMap.add_apply, map_one, AdjointableMap.one_apply, add_comm,
      sum_adjointableEnd_apply]
    simpa only [AdjointableMap.rankOne_apply] using (hasSum_frameOp _ x).unique htot
  have hfrw : IsFiniteRankTightFrameWith A (repeatBasisFirstN e n) 1 K₀ :=
    ⟨hfwb.isFrame, hK₀_mem, hS⟩
  exact ⟨hfwb, hfrw, 1, K₀, hfrw⟩

omit [StarOrderedRing A] [CompleteSpace H] in
private lemma inv_eq_smul_mul_add_algebraMap {S K S_inv : AdjointableEnd A H}
    {ξ : ℝ} (hξ : ξ ≠ 0) (hmul : S * S_inv = 1)
    (hS : S = K + algebraMap ℝ (AdjointableEnd A H) ξ) :
    S_inv = (-ξ⁻¹ : ℂ) • (K * S_inv) + algebraMap ℝ (AdjointableEnd A H) ξ⁻¹ := by
  have h1 : K * S_inv + algebraMap ℝ (AdjointableEnd A H) ξ * S_inv = 1 := by
    rwa [hS, add_mul] at hmul
  have h2 := congrArg (algebraMap ℝ (AdjointableEnd A H) ξ⁻¹ * ·) h1
  simp only [mul_add, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hξ, map_one, one_mul] at h2
  have hsmul : algebraMap ℝ (AdjointableEnd A H) ξ⁻¹ * K * S_inv =
      (ξ⁻¹ : ℂ) • (K * S_inv) := by
    rw [mul_assoc, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, smul_mul_assoc, one_mul,
      Complex.ofReal_inv]
  rw [hsmul] at h2
  calc S_inv = -((ξ⁻¹ : ℂ) • (K * S_inv)) + ((ξ⁻¹ : ℂ) • (K * S_inv) + S_inv) :=
          (neg_add_cancel_left _ _).symm
    _ = (-ξ⁻¹ : ℂ) • (K * S_inv) + algebraMap ℝ (AdjointableEnd A H) ξ⁻¹ := by
        rw [h2, Complex.ofReal_inv]
        exact congrArg (· + algebraMap ℝ (AdjointableEnd A H) ξ⁻¹) (neg_smul _ _).symm

omit [StarOrderedRing A] [CompleteSpace H] in
private lemma smul_mul_mem_ideal (I : TwoSidedIdeal (AdjointableEnd A H)) (c : ℂ)
    {K T : AdjointableEnd A H} (hK : K ∈ I) : c • (K * T) ∈ I := by
  have heq : c • (K * T) = (c • (1 : AdjointableEnd A H)) * (K * T) := by ext x; rfl
  exact heq ▸ I.mul_mem_left (c • (1 : AdjointableEnd A H)) (K * T) (I.mul_mem_right K T hK)

/-- If `f` is a `(ξ, K)`-compact-tight frame with `ξ ≠ 0`, then its canonical dual frame is a
`(ξ⁻¹, (-ξ⁻¹ : ℂ) • (K * frameInv A f h.isFrame))`-compact-tight frame. -/
theorem isCompactTightFrameWith_canonicalDual_of_ne_zero {f : ι → H} {ξ : ℝ}
    {K : AdjointableEnd A H} (h : IsCompactTightFrameWith A f ξ K) (hξ : ξ ≠ 0) :
    IsCompactTightFrameWith A (canonicalDual A f h.isFrame) ξ⁻¹
      ((-ξ⁻¹ : ℂ) • (K * frameInv A f h.isFrame)) := by
  obtain ⟨hf, hK, hS⟩ := h
  refine ⟨isFrame_canonicalDual hf, smul_mul_mem_ideal _ _ hK, ?_⟩
  rw [frameOp_canonicalDual hf]
  exact inv_eq_smul_mul_add_algebraMap hξ (frameOp_mul_frameInv hf) hS

/-- The canonical dual `canonicalDual A f h.isFrame` of any compact-tight frame `f` is again a
compact-tight frame. -/
theorem isCompactTightFrame_canonicalDual {f : ι → H} (h : IsCompactTightFrame A f) :
    IsCompactTightFrame A (canonicalDual A f h.isFrame) := by
  obtain ⟨ξ, K, hK⟩ := h
  by_cases hξ : ξ = 0
  · obtain ⟨hf, hK_mem, hS⟩ := hK; subst hξ; rw [map_zero, add_zero] at hS
    refine ⟨0, K * frameInv A f hf * frameInv A f hf, isFrame_canonicalDual hf,
      (AdjointableEnd.compactIdeal A H).mul_mem_right _ _
        ((AdjointableEnd.compactIdeal A H).mul_mem_right _ _ hK_mem), ?_⟩
    rw [frameOp_canonicalDual hf, map_zero, add_zero, ← hS, frameOp_mul_frameInv hf, one_mul]
  · exact ⟨_, _, isCompactTightFrameWith_canonicalDual_of_ne_zero hK hξ⟩

/-- Underlying `IsFrame` witness of a `(ξ, K)`-finite-rank-tight frame. -/
lemma IsFiniteRankTightFrameWith.isFrame {f : ι → H} {ξ : ℝ} {K : AdjointableEnd A H}
    (h : IsFiniteRankTightFrameWith A f ξ K) : IsFrame A f := h.isCompactTightFrameWith.isFrame

/-- Underlying `IsFrame` witness of a finite-rank-tight frame. -/
lemma IsFiniteRankTightFrame.isFrame {f : ι → H} (h : IsFiniteRankTightFrame A f) :
    IsFrame A f := h.isCompactTightFrame.isFrame

/-- If `f` is a `(ξ, K)`-finite-rank-tight frame with `ξ ≠ 0`, then its canonical dual frame is a
`(ξ⁻¹, (-ξ⁻¹ : ℂ) • (K * frameInv A f h.isFrame))`-finite-rank-tight frame. -/
theorem isFiniteRankTightFrameWith_canonicalDual_of_ne_zero {f : ι → H} {ξ : ℝ}
    {K : AdjointableEnd A H} (h : IsFiniteRankTightFrameWith A f ξ K) (hξ : ξ ≠ 0) :
    IsFiniteRankTightFrameWith A (canonicalDual A f h.isFrame) ξ⁻¹
      ((-ξ⁻¹ : ℂ) • (K * frameInv A f h.isFrame)) := by
  obtain ⟨hf, hK, hS⟩ := h
  refine ⟨isFrame_canonicalDual hf, smul_mul_mem_ideal _ _ hK, ?_⟩
  rw [frameOp_canonicalDual hf]
  exact inv_eq_smul_mul_add_algebraMap hξ (frameOp_mul_frameInv hf) hS

/-- The canonical dual `canonicalDual A f h.isFrame` of any finite-rank-tight frame `f` is again a
finite-rank-tight frame. -/
theorem isFiniteRankTightFrame_canonicalDual {f : ι → H} (h : IsFiniteRankTightFrame A f) :
    IsFiniteRankTightFrame A (canonicalDual A f h.isFrame) := by
  obtain ⟨ξ, K, hK⟩ := h
  by_cases hξ : ξ = 0
  · obtain ⟨hf, hK_mem, hS⟩ := hK; subst hξ; rw [map_zero, add_zero] at hS
    refine ⟨0, K * frameInv A f hf * frameInv A f hf, isFrame_canonicalDual hf,
      (AdjointableEnd.finiteRankIdeal A H).mul_mem_right _ _
        ((AdjointableEnd.finiteRankIdeal A H).mul_mem_right _ _ hK_mem), ?_⟩
    rw [frameOp_canonicalDual hf, map_zero, add_zero, ← hS, frameOp_mul_frameInv hf, one_mul]
  · exact ⟨_, _, isFiniteRankTightFrameWith_canonicalDual_of_ne_zero hK hξ⟩

end CompleteModuleTheory

/-! ### Self-Module Counterexample and Non-Commutative Witness -/

section ConcreteWitnesses

/-- The commutative unital `C*`-algebra `C(Set.Icc (0 : ℝ) 1, ℂ)` is infinite-dimensional over
`ℂ`. -/
theorem not_finiteDimensional_unitInterval_continuousMap :
    ¬ FiniteDimensional ℂ C(Set.Icc (0 : ℝ) 1, ℂ) := by
  intro hfin
  let m : ℕ := Module.finrank ℂ C(Set.Icc (0 : ℝ) 1, ℂ) + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  let pt : Fin m → Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨(j : ℝ) / m, div_nonneg (Nat.cast_nonneg _) hm_pos.le,
      (div_le_one hm_pos).mpr (by exact_mod_cast j.is_lt.le)⟩
  let ψ : Fin m → C(Set.Icc (0 : ℝ) 1, ℂ) := fun i ↦
    ⟨fun x ↦ ((max (0 : ℝ) (1 - (m : ℝ) * |x.1 - (i : ℝ) / m|) : ℝ) : ℂ), by fun_prop⟩
  have hψ_eval : ∀ i j : Fin m, ψ i (pt j) = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [ψ, pt]
    · rw [ite_eq_right hij]
      have hge1 : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Ne.symm hij)) with hlt | hgt
        · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hmul : (1 : ℝ) ≤ (m : ℝ) * |(pt j).1 - (i : ℝ) / m| := by
        dsimp [pt]; rwa [← sub_div, abs_div, abs_of_pos hm_pos, mul_div_cancel₀ _ hm_pos.ne']
      simp [ψ, max_eq_left (by linarith : 1 - (m : ℝ) * |(pt j).1 - (i : ℝ) / m| ≤ 0)]
  have hli : LinearIndependent ℂ ψ := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    simpa [ContinuousMap.coe_sum, Finset.sum_apply, hψ_eval] using DFunLike.congr_fun hc (pt j)
  have hle : m ≤ Module.finrank ℂ C(Set.Icc (0 : ℝ) 1, ℂ) := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

/-- Single-generator sequence `(1, 0, 0, ...)` on the self-module `C(Set.Icc (0 : ℝ) 1, ℂ)`. -/
noncomputable def unitIntervalSelfFrame (k : ℕ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  if k = 0 then 1 else 0

lemma unitIntervalSelfFrame_def (k : ℕ) :
    unitIntervalSelfFrame k = if k = 0 then 1 else 0 := rfl
@[simp, grind =] lemma unitIntervalSelfFrame_zero : unitIntervalSelfFrame 0 = 1 := rfl
@[simp, grind =] lemma unitIntervalSelfFrame_succ (k : ℕ) : unitIntervalSelfFrame (k + 1) = 0 := rfl

/-- Counterexample on the infinite-dimensional singly generated Hilbert `C*`-self-module
`A = H = C(Set.Icc (0 : ℝ) 1, ℂ)`: `unitIntervalSelfFrame` is a Parseval frame with `frameOp = 1`
admitting two distinct finite-rank-tight (hence compact-tight) decompositions `(1, 0)` and
`(2, -1)` (`1 ≠ 2` and `0 ≠ -1`). -/
theorem exists_infiniteDim_selfModule_compactTight_nonunique :
    ¬ FiniteDimensional ℂ C(Set.Icc (0 : ℝ) 1, ℂ) ∧
      IsParsevalFrame C(Set.Icc (0 : ℝ) 1, ℂ) unitIntervalSelfFrame ∧
      IsFiniteRankTightFrameWith C(Set.Icc (0 : ℝ) 1, ℂ) unitIntervalSelfFrame 1 0 ∧
      IsFiniteRankTightFrameWith C(Set.Icc (0 : ℝ) 1, ℂ) unitIntervalSelfFrame 2 (-1) ∧
      IsCompactTightFrameWith C(Set.Icc (0 : ℝ) 1, ℂ) unitIntervalSelfFrame 1 0 ∧
      IsCompactTightFrameWith C(Set.Icc (0 : ℝ) 1, ℂ) unitIntervalSelfFrame 2 (-1) ∧
      (1 : ℝ) ≠ 2 ∧
      (0 : AdjointableEnd C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ)) ≠ -1 := by
  let A := C(Set.Icc (0 : ℝ) 1, ℂ)
  have hparseval : IsParsevalFrame A unitIntervalSelfFrame := by
    rw [isParsevalFrame_iff]; intro x
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hk; simp [unitIntervalSelfFrame, hk]
    · rw [tsum_eq_single 0 (fun k hk ↦ by simp [unitIntervalSelfFrame, hk])]
      simp [WithCStarModule.inner_def]
  have hS : frameOp A unitIntervalSelfFrame hparseval.isBesselSequence = 1 := by
    ext x; rw [frameOp_apply, tsum_eq_single 0 (fun k hk ↦ by simp [unitIntervalSelfFrame, hk])]
    simp [WithCStarModule.inner_def]
  have hone_mem : (1 : AdjointableEnd A A) ∈ AdjointableEnd.finiteRankIdeal A A := by
    have hone_eq : (1 : AdjointableEnd A A) = AdjointableMap.rankOne A 1 1 := by
      ext x; simp [WithCStarModule.inner_def]
    rw [hone_eq, AdjointableEnd.mem_finiteRankIdeal]
    exact AdjointableEnd.rankOne_mem_finiteRankSubmodule 1 1
  have hfr1 : IsFiniteRankTightFrameWith A unitIntervalSelfFrame 1 0 :=
    ⟨hparseval.isFrame, (AdjointableEnd.finiteRankIdeal A A).zero_mem,
      by rw [hS, map_one, zero_add]⟩
  have hfr2 : IsFiniteRankTightFrameWith A unitIntervalSelfFrame 2 (-1) :=
    ⟨hparseval.isFrame, (AdjointableEnd.finiteRankIdeal A A).neg_mem hone_mem,
      by rw [hS, show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; abel⟩
  have h0_ne : (0 : AdjointableEnd A A) ≠ -1 := fun h0 ↦ by
    have h1 := congrArg (fun f : A ↦ f ⟨0, le_rfl, zero_le_one⟩) (DFunLike.congr_fun h0 (1 : A))
    rw [AdjointableMap.zero_apply, AdjointableMap.neg_apply, AdjointableMap.one_apply,
      ContinuousMap.zero_apply, ContinuousMap.neg_apply, ContinuousMap.one_apply] at h1
    norm_num at h1
  exact ⟨not_finiteDimensional_unitInterval_continuousMap, hparseval, hfr1, hfr2,
    hfr1.isCompactTightFrameWith, hfr2.isCompactTightFrameWith, by norm_num, h0_ne⟩

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- Joint non-vacuity witness on the infinite-dimensional Hilbert `C*`-module
`StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ` over the non-commutative unital `C*`-algebra
`M₂(ℂ)`: exhibits non-commutativity of the scalar `C*`-algebra, non-compactness of the identity
operator, a `(1, K)`-compact-tight frame with bounds `(1, 2)` whose `(ξ, K)` decomposition is
unique and whose canonical dual is compact-tight, and a finite-rank-tight basis-repetition frame. -/
theorem exists_noncomm_witness_section3_compactTight :
    (∃ a b : Matrix (Fin 2) (Fin 2) ℂ, a * b ≠ b * a) ∧
      (1 : AdjointableEnd (Matrix (Fin 2) (Fin 2) ℂ)
          (StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ)) ∉
        AdjointableEnd.compactIdeal (Matrix (Fin 2) (Fin 2) ℂ)
          (StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ) ∧
      ∃ f : ℕ → StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ,
        IsFrameWithBounds (Matrix (Fin 2) (Fin 2) ℂ) f 1 2 ∧
        (∃ hct : IsCompactTightFrame (Matrix (Fin 2) (Fin 2) ℂ) f,
          IsCompactTightFrame (Matrix (Fin 2) (Fin 2) ℂ) (canonicalDual _ f hct.isFrame) ∧
          ∀ ξ₁ ξ₂ K₁ K₂,
            IsCompactTightFrameWith (Matrix (Fin 2) (Fin 2) ℂ) f ξ₁ K₁ →
            IsCompactTightFrameWith (Matrix (Fin 2) (Fin 2) ℂ) f ξ₂ K₂ →
              ξ₁ = ξ₂ ∧ K₁ = K₂) ∧
        IsFiniteRankTightFrame (Matrix (Fin 2) (Fin 2) ℂ)
          (repeatBasisFirstN (StandardModule.stdBasis (Matrix (Fin 2) (Fin 2) ℂ) ℕ) 2) := by
  let A := Matrix (Fin 2) (Fin 2) ℂ
  let a : A := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : A := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hnoncomm : ∃ x y : A, x * y ≠ y * x := ⟨a, b, fun h ↦ by
    have h00 := congrArg (fun M : A ↦ M 0 0) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    norm_num [a, b] at h00⟩
  let e := StandardModule.stdBasis A ℕ
  have he : IsModuleOrthonormalBasis A e := isModuleOrthonormalBasis_stdBasis A ℕ
  obtain ⟨hfwb, hct⟩ := isCompactTightFrame_gaussianPerturbSeq he
  exact ⟨hnoncomm, one_notMem_compactIdeal_of_isModuleOrthonormalBasis_nat he, _, hfwb,
    ⟨hct, isCompactTightFrame_canonicalDual hct,
      fun _ _ _ _ h₁ h₂ ↦ compactTight_decomp_unique_of_orthonormalBasis_nat he h₁ h₂⟩,
    (isFiniteRankTightFrame_repeatBasisFirstN he 2).2.2⟩

end ConcreteWitnesses

end Papers.arxiv_2312_17618
