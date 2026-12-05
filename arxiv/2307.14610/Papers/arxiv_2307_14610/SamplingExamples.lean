module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Pesenson, "Exact positive cubature
   formulas via generalized sampling on combinatorial graphs", arXiv:2307.14610,
   https://arxiv.org/abs/2307.14610. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14610.Cubature

/-!
# Positive Cluster Sampling Families and Intended-Domain Cubature Witness

This module formalizes the Section 1 sampling examples (`main.tex` lines 57–61) and provides a
complete, non-degenerate intended-domain witness verifying the joint consistency of the hypotheses
and conclusions of Theorem 6.3 from Isaac Pesenson's paper *Exact positive
cubature formulas via generalized sampling on combinatorial graphs* (`arXiv:2307.14610`):

1. **Dirac cluster sampling** (`diracClusterSampling`, `isNonnegClusterSampling_dirac`,
   `main.tex` line 57): sampling at a single representative vertex `v_j ∈ S_j` in each cluster.
2. **Cluster-subset average sampling** (`subsetAverageClusterSampling`,
   `isNonnegClusterSampling_subsetAverage`, `main.tex` line 61): averaging over a nonempty subset
   `A_j ⊆ S_j` in each cluster.
3. **Joint intended-domain cubature witness** (`exists_concrete_community_cubature_witness`): on the
   connected two-community graph `communityGraph 2 (63 / 1984)` (`4` vertices, `2` clusters of size
   `2`) with Dirac cluster sampling and cutoff `ω = 1 / 32`, verifies connectedness, cluster
   connectedness, functional positivity, `√ω * C_Ξ < 1 / 2`, non-triviality of `G.paleyWiener ω`
   (containing a non-constant eigenfunction of eigenvalue `1 / 32`), and existence of strictly
   positive cubature weights `ϖ : Fin 2 → ℝ`.

## Main declarations

- `Papers.arxiv_2307_14610.diracClusterSampling`,
  `Papers.arxiv_2307_14610.isNonnegClusterSampling_dirac`: Dirac point sampling on clusters.
- `Papers.arxiv_2307_14610.subsetAverageClusterSampling`,
  `Papers.arxiv_2307_14610.isNonnegClusterSampling_subsetAverage`: subset-average cluster
  sampling.
- `Papers.arxiv_2307_14610.exists_concrete_community_cubature_witness`: concrete non-degenerate
  witness for Theorem 6.3.

## Source correspondence

- Section 1 (`main.tex` lines 57–61): `diracClusterSampling`, `subsetAverageClusterSampling`.
- Section 6: `exists_concrete_community_cubature_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Real

namespace Papers.arxiv_2307_14610

section ConcreteExamples

variable {V J : Type*} [Fintype V] [Fintype J]

/-- **Dirac cluster sampling (`main.tex` line 57)**: sample at a chosen representative vertex
`choose j ∈ P.cluster j` in each cluster (`ψ_j = δ_{choose j}`). -/
noncomputable def diracClusterSampling (P : ClusterPartition V J) [DecidableEq V]
    (choose : ∀ j : J, P.cluster j) : ClusterSampling P where
  ψ j := WithLp.toLp 2 fun u : P.cluster j ↦ if u = choose j then (1 : ℂ) else 0
  inner_zeroEigenfunction_ne_zero j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (choose j)]
    · simp only [↓reduceIte, RCLike.inner_apply, map_one, zeroEigenfunction_apply,
        Fintype.card_coe, mul_one]
      have h2 := P.two_le_card j
      have hcard_pos : (0 : ℝ) < ((P.cluster j).card : ℝ) := Nat.cast_pos.mpr (by omega)
      exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hcard_pos))
    · intro u _ hu
      simp [hu]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- Dirac cluster sampling satisfies `IsNonnegClusterSampling`. -/
theorem isNonnegClusterSampling_dirac (P : ClusterPartition V J) [DecidableEq V]
    (choose : ∀ j : J, P.cluster j) :
    IsNonnegClusterSampling P (diracClusterSampling P choose) := by
  intro j f hf
  rw [inner_normalizedSampleVec_eq]
  have h2 := P.two_le_card j
  have hcard_pos : (0 : ℝ) < ((P.cluster j).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt ((P.cluster j).card : ℝ) := Real.sqrt_pos.mpr hcard_pos
  have hnum : ⟪(diracClusterSampling P choose).ψ j, restrictToCluster P j f⟫_ℂ =
      f (choose j).1 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (choose j)]
    · dsimp only [diracClusterSampling]
      simp
    · intro u _ hu
      dsimp only [diracClusterSampling]
      simp [hu]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hden : ⟪(diracClusterSampling P choose).ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ =
      ((1 / Real.sqrt ((P.cluster j).card : ℝ) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (choose j)]
    · dsimp only [diracClusterSampling]
      simp [zeroEigenfunction_apply, Fintype.card_coe]
    · intro u _ hu
      dsimp only [diracClusterSampling]
      simp [hu]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hnum, hden, ← Complex.ofReal_mul, mul_one_div_cancel hsqrt_pos.ne', Complex.ofReal_one,
    div_one]
  exact hf (choose j).1

/-- **Cluster-subset average sampling (`main.tex` line 61)**: average over a nonempty subset
`A j ⊆ P.cluster j` in each cluster (`ψ_j = 1_{A_j}`). -/
noncomputable def subsetAverageClusterSampling (P : ClusterPartition V J)
    (A : ∀ j : J, Finset (P.cluster j)) (hA : ∀ j : J, (A j).Nonempty) : ClusterSampling P where
  ψ j := by
    classical
    exact WithLp.toLp 2 fun u : P.cluster j ↦ if u ∈ A j then (1 : ℂ) else 0
  inner_zeroEigenfunction_ne_zero j := by
    classical
    rw [PiLp.inner_apply]
    have hsum : (∑ u : P.cluster j,
        ⟪(if u ∈ A j then (1 : ℂ) else 0), zeroEigenfunction (P.cluster j) u⟫_ℂ) =
        ((A j).card : ℂ) * ((1 / Real.sqrt ((P.cluster j).card : ℝ) : ℝ) : ℂ) := by
      simp_rw [zeroEigenfunction_apply, Fintype.card_coe]
      have hterm : ∀ u : P.cluster j,
          ⟪(if u ∈ A j then (1 : ℂ) else 0),
            ((1 / Real.sqrt ((P.cluster j).card : ℝ) : ℝ) : ℂ)⟫_ℂ =
            if u ∈ A j then ((1 / Real.sqrt ((P.cluster j).card : ℝ) : ℝ) : ℂ) else 0 :=
        fun u ↦ by by_cases hu : u ∈ A j <;> simp [hu]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
    rw [hsum]
    have hA_ne : ((A j).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hA j)).ne'
    have h2 := P.two_le_card j
    have hcard_pos : (0 : ℝ) < ((P.cluster j).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_ne : ((1 / Real.sqrt ((P.cluster j).card : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hcard_pos))
    exact mul_ne_zero hA_ne hsqrt_ne

/-- Cluster-subset average sampling satisfies `IsNonnegClusterSampling`. -/
theorem isNonnegClusterSampling_subsetAverage (P : ClusterPartition V J)
    (A : ∀ j : J, Finset (P.cluster j)) (hA : ∀ j : J, (A j).Nonempty) :
    IsNonnegClusterSampling P (subsetAverageClusterSampling P A hA) := by
  classical
  intro j f hf
  rw [inner_normalizedSampleVec_eq]
  have h2 := P.two_le_card j
  have hcard_pos : (0 : ℝ) < ((P.cluster j).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt ((P.cluster j).card : ℝ) := Real.sqrt_pos.mpr hcard_pos
  have hnum : ⟪(subsetAverageClusterSampling P A hA).ψ j, restrictToCluster P j f⟫_ℂ =
      ∑ u ∈ A j, f u.1 := by
    rw [PiLp.inner_apply]
    have hterm : ∀ u : P.cluster j,
        ⟪(subsetAverageClusterSampling P A hA).ψ j u, restrictToCluster P j f u⟫_ℂ =
          if u ∈ A j then f u.1 else 0 := fun u ↦ by
      dsimp only [subsetAverageClusterSampling]
      by_cases hu : u ∈ A j <;> simp [hu]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hden : ⟪(subsetAverageClusterSampling P A hA).ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ =
      ((A j).card : ℂ) * ((1 / Real.sqrt ((P.cluster j).card : ℝ) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    have hterm : ∀ u : P.cluster j,
        ⟪(subsetAverageClusterSampling P A hA).ψ j u, zeroEigenfunction (P.cluster j) u⟫_ℂ =
          if u ∈ A j then ((1 / Real.sqrt ((P.cluster j).card : ℝ) : ℝ) : ℂ) else 0 :=
      fun u ↦ by
        dsimp only [subsetAverageClusterSampling]
        by_cases hu : u ∈ A j <;>
          simp [zeroEigenfunction_apply, Fintype.card_coe, hu]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
  have hdenom_simpl :
      (Real.sqrt ((P.cluster j).card : ℝ) : ℂ) *
        (((A j).card : ℂ) * ((1 / Real.sqrt ((P.cluster j).card : ℝ) : ℝ) : ℂ)) =
        ((A j).card : ℂ) := by
    calc (Real.sqrt ((P.cluster j).card : ℝ) : ℂ) *
            (((A j).card : ℂ) * ((1 / Real.sqrt ((P.cluster j).card : ℝ) : ℝ) : ℂ))
        = ((A j).card : ℂ) *
            (((Real.sqrt ((P.cluster j).card : ℝ) *
              (1 / Real.sqrt ((P.cluster j).card : ℝ)) : ℝ) : ℂ)) := by
            push_cast
            ring
      _ = ((A j).card : ℂ) := by
            rw [mul_one_div_cancel hsqrt_pos.ne', Complex.ofReal_one, mul_one]
  rw [hnum, hden, hdenom_simpl, div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    mul_comm]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.mul_re, sub_zero]
  refine ⟨?_, ?_⟩
  · have hsum_im : (∑ u ∈ A j, f u.1).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun u _ ↦ (hf u.1).1
    rw [hsum_im, mul_zero]
  · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun u _ ↦ (hf u.1).2

/-- **Non-degenerate intended-domain witness**: on the connected two-community graph
`G = communityGraph 2 (63 / 1984)` (`4` vertices, `2` clusters of size `2`) with Dirac cluster
sampling `Ξ` and bandwidth `ω = 1 / 32`, all hypotheses of Theorem 6.3 hold
jointly, `G.paleyWiener (1 / 32)` contains non-constant signals (specifically an eigenfunction
with eigenvalue `1 / 32`), and there exist strictly positive cubature weights `ϖ : Fin 2 → ℝ`
(`0 < ϖ i`) exact on `G.paleyWiener (1 / 32)`. -/
theorem exists_concrete_community_cubature_witness :
    let G := communityGraph 2 (63 / 1984) (by norm_num)
    let P := communityPartition 2
    let Ξ := diracClusterSampling P fun i : Fin 2 ↦ ⟨(i, 0), by simp [P]⟩
    let ω : ℝ := 1 / 32
    G.Connected ∧
      IsConnectedPartition G P ∧
      IsNonnegClusterSampling P Ξ ∧
      Real.sqrt ω * clusterL1Const P G Ξ < 1 / 2 ∧
      (∃ f ∈ G.paleyWiener ω, ∀ c : ℂ, f ≠ WithLp.toLp 2 fun _ ↦ c) ∧
      ∃ ϖ : Fin 2 → ℝ,
        (∀ i : Fin 2, 0 < ϖ i) ∧
        ∀ f ∈ G.paleyWiener ω,
          ∑ v : Fin 2 × Fin 2, f v = ∑ i : Fin 2, (ϖ i : ℂ) * ⟪normalizedSampleVec P Ξ i, f⟫_ℂ := by
  intro G P Ξ ω
  have hconnG : G.Connected := connected_communityGraph (by decide) (by norm_num)
  have hconnP : IsConnectedPartition G P :=
    isConnectedPartition_communityGraph 2 (63 / 1984) (by norm_num)
  have hpos : IsNonnegClusterSampling P Ξ := isNonnegClusterSampling_dirac P _
  -- Step 1: Bound `clusterL1Const P G Ξ ≤ 2` via `λ_{1, i} ≥ 2` on each 2-vertex cluster.
  have hlambda_ge : ∀ i : Fin 2,
      2 ≤ (G.inducedSubgraph (P.cluster i)).firstNonzeroEigenvalue := fun i ↦ by
    have hcard_i : Fintype.card (P.cluster i) = 2 := by
      rw [Fintype.card_coe]
      have hsub : P.cluster i = {(i, 0), (i, 1)} := communityPartition_cluster_eq 2 i
      have hne : ((i, (0 : Fin 2)) : Fin 2 × Fin 2) ≠ (i, 1) := fun h ↦ by simp at h
      rw [hsub, Finset.card_pair hne]
    have h2 : 2 ≤ Fintype.card (P.cluster i) := by omega
    have hpos_ev := (G.inducedSubgraph (P.cluster i)).firstNonzeroEigenvalue_pos (hconnP i) h2
    rw [WeightedGraph.firstNonzeroEigenvalue_of_two_le _ h2] at hpos_ev ⊢
    let k : Fin (Fintype.card (P.cluster i)) := ⟨Fintype.card (P.cluster i) - 2, by omega⟩
    let φ := (G.inducedSubgraph (P.cluster i)).isSymmetric_laplacian.eigenvectorBasis
      finrank_euclideanSpace k
    have hφ_norm : ‖φ‖ = 1 :=
      ((G.inducedSubgraph (P.cluster i)).isSymmetric_laplacian.eigenvectorBasis
        finrank_euclideanSpace).orthonormal.1 k
    have hev_eq :
        (G.inducedSubgraph (P.cluster i)).isSymmetric_laplacian.eigenvalues
          finrank_euclideanSpace k =
          (G.inducedSubgraph (P.cluster i)).gradEnergy φ := by
      have h1 := (G.inducedSubgraph (P.cluster i)).re_inner_laplacian_self_eq_gradEnergy φ
      have hlap : (G.inducedSubgraph (P.cluster i)).laplacian φ =
          (((G.inducedSubgraph (P.cluster i)).isSymmetric_laplacian.eigenvalues
            finrank_euclideanSpace k : ℝ) : ℂ) • φ :=
        (G.inducedSubgraph (P.cluster i)).isSymmetric_laplacian.apply_eigenvectorBasis
          finrank_euclideanSpace k
      rw [hlap, inner_smul_left, inner_self_eq_norm_sq_to_K, hφ_norm] at h1
      simpa [Complex.conj_ofReal] using h1
    have horth0 : ⟪zeroEigenfunction (P.cluster i), φ⟫_ℂ = 0 := by
      have hlap0 : (G.inducedSubgraph (P.cluster i)).laplacian
          (zeroEigenfunction (P.cluster i)) = 0 :=
        (G.inducedSubgraph (P.cluster i)).laplacian_zeroEigenfunction
      have hlapk : (G.inducedSubgraph (P.cluster i)).laplacian φ =
          (((G.inducedSubgraph (P.cluster i)).isSymmetric_laplacian.eigenvalues
            finrank_euclideanSpace k : ℝ) : ℂ) • φ :=
        (G.inducedSubgraph (P.cluster i)).isSymmetric_laplacian.apply_eigenvectorBasis
          finrank_euclideanSpace k
      have hsym := (G.inducedSubgraph (P.cluster i)).isSymmetric_laplacian
        (zeroEigenfunction (P.cluster i)) φ
      rw [hlap0, hlapk, inner_zero_left, inner_smul_right] at hsym
      have hne_ev :
          (((G.inducedSubgraph (P.cluster i)).isSymmetric_laplacian.eigenvalues
            finrank_euclideanSpace k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hpos_ev.ne'
      exact (mul_eq_zero.mp hsym.symm).resolve_left hne_ev
    let u0 : P.cluster i := ⟨(i, 0), by simp [P]⟩
    let u1 : P.cluster i := ⟨(i, 1), by simp [P]⟩
    have hu_eq : ∀ u : P.cluster i, u = u0 ∨ u = u1 := fun ⟨⟨a, b⟩, hu⟩ ↦ by
      have ha : a = i := (mem_communityPartition_cluster_iff 2 i (a, b)).mp hu
      subst ha
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hu01 : u0 ≠ u1 := fun h ↦ by
      have hv := congrArg (fun x : P.cluster i ↦ x.1.2) h
      simp [u0, u1] at hv
    have huniv : (Finset.univ : Finset (P.cluster i)) = {u0, u1} := by
      ext u
      simp [hu_eq u]
    have hsum_zero : φ u0 + φ u1 = 0 := by
      rw [PiLp.inner_apply, huniv, Finset.sum_pair hu01] at horth0
      simp only [zeroEigenfunction_apply, RCLike.inner_apply, Complex.conj_ofReal] at horth0
      have hsqrt_ne : ((1 / Real.sqrt (Fintype.card (P.cluster i) : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr
          (Nat.cast_pos.mpr (by omega))))
      have hmul : (φ u0 + φ u1) *
          ((1 / Real.sqrt (Fintype.card (P.cluster i) : ℝ) : ℝ) : ℂ) = 0 := by
        linear_combination horth0
      exact (mul_eq_zero.mp hmul).resolve_right hsqrt_ne
    have hnorm_sum : ‖φ u0‖ ^ 2 + ‖φ u1‖ ^ 2 = 1 := by
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hφ_norm
      rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_pair hu01] at hsq
      simpa using hsq
    have hw01 : (G.inducedSubgraph (P.cluster i)).weight u0 u1 = 1 := by
      simp [G, u0, u1]
    have hdiff01 : φ u0 - φ u1 = 2 * φ u0 := by
      have h1 : φ u1 = -φ u0 := eq_neg_of_add_eq_zero_right hsum_zero
      rw [h1]
      ring
    have hnorm01 : ‖φ u0‖ = ‖φ u1‖ := by
      have h1 : φ u1 = -φ u0 := eq_neg_of_add_eq_zero_right hsum_zero
      rw [h1, norm_neg]
    have hsq0 : ‖φ u0‖ ^ 2 = 1 / 2 := by
      rw [← hnorm01] at hnorm_sum
      linarith
    rw [hev_eq, WeightedGraph.gradEnergy_def, huniv, Finset.sum_pair hu01,
      Finset.sum_pair hu01, Finset.sum_pair hu01]
    have hw10 : (G.inducedSubgraph (P.cluster i)).weight u1 u0 = 1 := by
      rw [(G.inducedSubgraph (P.cluster i)).weight_symm, hw01]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_add, add_zero, hw01, hw10, mul_one, hdiff01, norm_mul, Complex.norm_ofNat]
    rw [norm_sub_rev, hdiff01, norm_mul, Complex.norm_ofNat]
    nlinarith
  have hC_le : clusterL1Const P G Ξ ≤ 2 := by
    rw [clusterL1Const_def, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hcardJ : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    rw [hcardJ]
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
        ((P.cluster i).card : ℝ) * clusterTheta P G Ξ i) ≤ 2 := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hcard_i : ((P.cluster i).card : ℝ) = 2 := by
        have hsub : P.cluster i = {(i, 0), (i, 1)} := communityPartition_cluster_eq 2 i
        have hne : ((i, (0 : Fin 2)) : Fin 2 × Fin 2) ≠ (i, 1) := fun h ↦ by simp at h
        rw [hsub, Finset.card_pair hne]
        norm_num
      have hratio_i : clusterPoincareRatio P Ξ i = 2 := by
        rw [clusterPoincareRatio_def, poincareRatio_def]
        have hψ_sq : ‖Ξ.ψ i‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨(i, 0), by simp [P]⟩]
          · dsimp only [Ξ, diracClusterSampling]
            simp
          · intro u _ hu
            dsimp only [Ξ, diracClusterSampling]
            simp [hu]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        have hden_sq : ‖⟪Ξ.ψ i, zeroEigenfunction (P.cluster i)⟫_ℂ‖ ^ 2 = 1 / 2 := by
          rw [PiLp.inner_apply, Finset.sum_eq_single ⟨(i, 0), by simp [P]⟩]
          · dsimp only [Ξ, diracClusterSampling]
            simp [zeroEigenfunction_apply, Fintype.card_coe, hcard_i, norm_inv]
          · intro u _ hu
            dsimp only [Ξ, diracClusterSampling]
            simp [hu]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        rw [hψ_sq, hden_sq]
        norm_num
      have htheta_i : clusterTheta P G Ξ i ≤ 1 := by
        rw [clusterTheta_def, hratio_i]
        exact div_le_one_of_le₀ (hlambda_ge i) (by linarith [hlambda_ge i])
      rw [hcard_i]
      linarith
    linarith
  have hγ_half : Real.sqrt ω * clusterL1Const P G Ξ < 1 / 2 := by
    have hsqrt_lt : Real.sqrt ω < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      dsimp only [ω]
      norm_num
    calc Real.sqrt ω * clusterL1Const P G Ξ
        ≤ Real.sqrt ω * 2 := mul_le_mul_of_nonneg_left hC_le (Real.sqrt_nonneg _)
      _ < (1 / 4) * 2 := by linarith
      _ = 1 / 2 := by norm_num
  -- Step 2: Construct an explicit non-constant eigenfunction in `G.paleyWiener (1 / 32)` with
  -- eigenvalue `1 / 32` (`L f = (1 / 32) • f`).
  let f₀ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun u : Fin 2 × Fin 2 ↦
      (if u.1 = 0 then (1 : ℂ) else -1) * (if u.2 = 0 then (31 / 32 : ℂ) else 1)
  have hf₀_eig : G.laplacian f₀ = ((1 / 32 : ℝ) : ℂ) • f₀ := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      · simp only [WeightedGraph.laplacian_apply, f₀, G, communityGraph_weight, PiLp.smul_apply,
          smul_eq_mul]
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, Fin.isValue, Prod.mk.injEq, one_ne_zero, ↓reduceIte]
        norm_num
  have hf₀_mem : f₀ ∈ G.paleyWiener (1 / 32) := by
    rw [WeightedGraph.paleyWiener_def, Module.End.pointSpectralSubspace_eq_span]
    refine Submodule.subset_span ⟨1 / 32, Set.mem_Iic.mpr le_rfl,
      Module.End.mem_genEigenspace_one.mpr hf₀_eig, fun h0 ↦ ?_⟩
    have hv := congrFun (congrArg WithLp.ofLp h0) (0, 1)
    simp [f₀] at hv
  have hf₀_nonconst : ∀ c : ℂ, f₀ ≠ WithLp.toLp 2 fun _ ↦ c := fun c hc ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp hc) (0, 1)
    have h1 := congrFun (congrArg WithLp.ofLp hc) (1, 1)
    dsimp only [f₀] at h0 h1
    norm_num at h0 h1
    rw [← h0] at h1
    norm_num at h1
  -- Step 3: Apply Theorem 6.3 (`exists_positive_cubature_weights`) for strictly positive weights.
  obtain ⟨ϖ, hϖ_bounds, hϖ_exact⟩ :=
    exists_positive_cubature_weights G P hconnP Ξ hpos (by dsimp [ω]; norm_num) hγ_half
  refine ⟨hconnG, hconnP, hpos, hγ_half, ⟨f₀, hf₀_mem, hf₀_nonconst⟩, ϖ, fun i ↦ ?_, hϖ_exact⟩
  have hlo := (hϖ_bounds i).1
  have h2 := P.two_le_card i
  have hcard_pos : (0 : ℝ) < ((P.cluster i).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoeff_pos : 0 < (1 - 2 * (Real.sqrt ω * clusterL1Const P G Ξ)) /
      (1 - Real.sqrt ω * clusterL1Const P G Ξ) :=
    div_pos (by linarith) (by linarith)
  exact lt_of_lt_of_le (mul_pos hcoeff_pos hcard_pos) hlo

end ConcreteExamples

end Papers.arxiv_2307_14610
