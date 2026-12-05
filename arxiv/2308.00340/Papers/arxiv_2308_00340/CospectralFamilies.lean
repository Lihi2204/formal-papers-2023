module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mandal, "A short note on cospectral
   and integral chain graphs for Seidel matrix", arXiv:2308.00340 (v1),
   https://arxiv.org/abs/2308.00340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import Papers.arxiv_2308_00340.Quotient

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seidel Cospectral Chain Graph Families and Equiangular Line Constructions

Formalizes the Lint–Seidel equiangular line construction from a graph's Seidel matrix
(`main.tex:70-72`) and Section 2 (`main.tex:123-217`) of `arXiv:2308.00340v1` (*"A short note on
cospectral and integral chain graphs for Seidel matrix"*, Santanu Mandal): switching-inequivalence
of binary-string chain graphs `0 1^{a₁} 0^{a₁} 1^{b₁}` and `0 1^{a₂} 0^{a₂} 1^{b₂}` (`a₁ ≠ a₂`),
the infinite family of Seidel-cospectral switching-inequivalent chain graphs `0 1^m 0^m 1^{2m+r}`
and `0 1^{2m} 0^{2m} 1^r` (`2m = 3(r + 1)`, `r` odd), distinct Seidel eigenvalue counts, spectral
radius and simple least eigenvalue formulas, resulting equiangular line systems in `ℝ^{4m+r}`, and
all ten explicit cospectral pairs in Table 1 (`n = 14, 28, …, 140`). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_00340.minEigenvalue_seidelMatrix_le_neg_one`,
  `Papers.arxiv_2308_00340.exists_isEquiangular_of_seidelMatrix`.
* `Papers.arxiv_2308_00340.not_isSeidelSwitchingIso_chainGraph_one_a_a_b`.
* `Papers.arxiv_2308_00340.charpoly_seidelMatrix_one_m_m_two_m_add_r`,
  `Papers.arxiv_2308_00340.charpoly_seidelMatrix_one_two_m_two_m_r`,
  `Papers.arxiv_2308_00340.areSeidelCospectral_th1_iff`,
  `Papers.arxiv_2308_00340.odd_and_pos_of_two_mul_eq_three_mul_succ`,
  `Papers.arxiv_2308_00340.charpoly_seidelMatrix_th1_left`,
  `Papers.arxiv_2308_00340.charpoly_seidelMatrix_th1_right`,
  `Papers.arxiv_2308_00340.areSeidelCospectral_th1`.
* `Papers.arxiv_2308_00340.distinctSeidelEigenvalues_th1_left`,
  `Papers.arxiv_2308_00340.distinctSeidelEigenvalues_th1_right`,
  `Papers.arxiv_2308_00340.distinctSeidelEigenvalues_counterexample_one_three_three_twentyfour`,
  `Papers.arxiv_2308_00340.not_iso_th1_counterexample_one_three_three_twentyfour`.
* `Papers.arxiv_2308_00340.realSpectralRadius_seidelMatrix_th1_left`,
  `Papers.arxiv_2308_00340.realSpectralRadius_seidelMatrix_th1_right`,
  `Papers.arxiv_2308_00340.minEigenvalue_seidelMatrix_th1_left`,
  `Papers.arxiv_2308_00340.minEigenvalue_seidelMatrix_th1_right`,
  `Papers.arxiv_2308_00340.exists_isEquiangular_th1_left`,
  `Papers.arxiv_2308_00340.exists_isEquiangular_th1_right`.
* `Papers.arxiv_2308_00340.table1_family`, `Papers.arxiv_2308_00340.table1_row_14` ..
  `Papers.arxiv_2308_00340.table1_row_140`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.00340v1`):
* Subsection 1.1 (`main.tex:70-72`): `exists_isEquiangular_of_seidelMatrix`.
* Section 2 Lemma 2.1 (`main.tex:125-146`): `not_isSeidelSwitchingIso_chainGraph_one_a_a_b`.
* Section 2 Theorem 2.2 (`\label{th1}`, `main.tex:148-172`): `areSeidelCospectral_th1`,
  `areSeidelCospectral_th1_iff`, `charpoly_seidelMatrix_th1_left`,
  `charpoly_seidelMatrix_th1_right`.
* Section 2 Remark 2.3 (`main.tex:173-175`): `distinctSeidelEigenvalues_th1_left`,
  `distinctSeidelEigenvalues_th1_right`,
  `distinctSeidelEigenvalues_counterexample_one_three_three_twentyfour`,
  `not_iso_th1_counterexample_one_three_three_twentyfour`.
* Section 2 Corollaries 2.4–2.5 & Example 2.6 (`main.tex:176-185`):
  `realSpectralRadius_seidelMatrix_th1_left`, `realSpectralRadius_seidelMatrix_th1_right`,
  `minEigenvalue_seidelMatrix_th1_left`, `minEigenvalue_seidelMatrix_th1_right`,
  `exists_isEquiangular_th1_left`, `exists_isEquiangular_th1_right`.
* Section 2 Table 1 (`\label{chain_table1}`, `main.tex:187-216`): `table1_family`,
  `table1_row_14` .. `table1_row_140`.

## Formalization Notes

* Section 2 Remark (`main.tex:173-175`): within the `0 1^m 0^m 1^{2m+r}` / `0 1^{2m} 0^{2m} 1^r`
  ansatz, `areSeidelCospectral_th1_iff` characterizes all cospectral pairs (each having four
  distinct Seidel eigenvalues). Read literally over all chain graphs, however, not every chain
  graph with four distinct Seidel eigenvalues arises from this family: `chainGraph ![1, 3] ![3, 24]`
  (`0 1^3 0^3 1^{24}` on `31` vertices) has Seidel spectrum `{-6, -1^{28}, 5, 29}` and hence four
  distinct Seidel eigenvalues
  (`distinctSeidelEigenvalues_counterexample_one_three_three_twentyfour`), whereas every graph in
  the `2m = 3(r + 1)` family has vertex count `4m + r + 1` divisible by `14`. See
  `README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2308_00340

/-! ### 1. Lint–Seidel Equiangular Line Construction from a Seidel Matrix -/

section LintSeidelEquiangular

private lemma roots_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hprod_ne : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Finset.prod_insert ha,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hprod_ne),
      Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons,
      Multiset.singleton_add]

private lemma count_roots_charpoly_symm {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (μ₀ : ℝ) :
    A.charpoly.roots.count μ₀ =
      (Finset.univ.filter fun i : V ↦
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = μ₀).card := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [hH.charpoly_eq, roots_prod_X_sub_C, Multiset.count_map]
  simpa [Finset.card_def, Finset.filter_val] using
    congrArg Multiset.card (Multiset.filter_congr (p := fun i ↦ μ₀ = hH.eigenvalues i)
      (q := fun i ↦ hH.eigenvalues i = μ₀) fun _ _ ↦ eq_comm)

/-- Every finite simple graph on at least two vertices has least Seidel eigenvalue at most `-1`
(and in particular strictly negative). -/
theorem minEigenvalue_seidelMatrix_le_neg_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.isSymm_seidelMatrix ℝ).minEigenvalue ≤ -1 := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let sgn : ℝ := if G.Adj u v then 1 else -1
  let w : V → ℝ := fun x ↦ if x = u then 1 else if x = v then sgn else 0
  have hle := (G.isSymm_seidelMatrix ℝ).minEigenvalue_mul_dotProduct_le w
  have hsupp : ∀ x : V, x ∉ ({u, v} : Finset V) → w x = 0 := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [w, hx.1, hx.2]
  have hww : w ⬝ᵥ w = 2 := by
    change ∑ x : V, w x * w x = 2
    rw [← Finset.sum_subset (Finset.subset_univ {u, v}) fun x _ hx ↦ by simp [hsupp x hx]]
    rw [Finset.sum_pair huv]
    by_cases hadj : G.Adj u v <;> simp [w, sgn, huv.symm, hadj] <;> norm_num
  have hSw : w ⬝ᵥ (G.seidelMatrix ℝ *ᵥ w) = -2 := by
    change ∑ x : V, w x * (∑ y : V, G.seidelMatrix ℝ x y * w y) = -2
    rw [← Finset.sum_subset (Finset.subset_univ {u, v}) fun x _ hx ↦ by simp [hsupp x hx]]
    rw [Finset.sum_pair huv]
    have hinner (x : V) : ∑ y : V, G.seidelMatrix ℝ x y * w y =
        G.seidelMatrix ℝ x u * w u + G.seidelMatrix ℝ x v * w v := by
      rw [← Finset.sum_subset (Finset.subset_univ {u, v}) fun y _ hy ↦ by simp [hsupp y hy]]
      exact Finset.sum_pair huv
    rw [hinner u, hinner v]
    have hadj_symm : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
    by_cases hadj : G.Adj u v <;>
      simp [w, sgn, huv, huv.symm, hadj_symm, hadj, SimpleGraph.seidelMatrix_apply] <;> norm_num
  rw [hww, hSw] at hle
  linarith

/-- **Lint–Seidel equiangular line construction**: if `G` is a finite simple graph whose real
Seidel matrix `S = G.seidelMatrix ℝ` has least eigenvalue `μ_min < 0` with multiplicity `n - d`,
then there exists a synthesis matrix `Φ : Matrix (Fin d) V ℝ` whose columns are unit vectors
spanning `ℝ^d` with Gram matrix `Φᵀ * Φ = I - μ_min⁻¹ • S`, forming an equiangular line system in
`ℝ^d` with common coherence `-1 / μ_min = 1 / |μ_min|` and pairwise off-diagonal inner products
`-(S j k / μ_min)`. -/
theorem exists_isEquiangular_of_seidelMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneg : (G.isSymm_seidelMatrix ℝ).minEigenvalue < 0) :
    let μ_min := (G.isSymm_seidelMatrix ℝ).minEigenvalue
    let d := Fintype.card V - (G.seidelMatrix ℝ).charpoly.roots.count μ_min
    ∃ Φ : Matrix (Fin d) V ℝ,
      Φᵀ * Φ = 1 - μ_min⁻¹ • G.seidelMatrix ℝ ∧
      LinearMap.range Φ.mulVecLin = ⊤ ∧
      Matrix.IsEquiangular Φ 1 (-1 / μ_min) ∧
      (∀ j k : V, j ≠ k →
        ⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_ℝ = -(G.seidelMatrix ℝ j k / μ_min)) := by
  intro μ_min d
  let S := G.seidelMatrix ℝ
  let hS := G.isSymm_seidelMatrix ℝ
  let hH := Matrix.isHermitian_iff_isSymm.mpr hS
  let b := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  have hμ_ge (i : V) : μ_min ≤ μ i := by
    have hv : (⇑(b i) : V → ℝ) ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (b.orthonormal.ne_zero i)
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv (hH.mulVec_eigenvectorBasis i)).1
  let c : V → ℝ := fun i ↦ 1 - μ_min⁻¹ * μ i
  have hc_eq (i : V) : c i = (μ i - μ_min) / (-μ_min) := by
    have hne : μ_min ≠ 0 := hneg.ne
    dsimp only [c]
    field_simp
    ring
  have hc_nonneg (i : V) : 0 ≤ c i := by
    rw [hc_eq i]
    exact div_nonneg (sub_nonneg.mpr (hμ_ge i)) (neg_nonneg.mpr hneg.le)
  have hc_pos_of_ne {i : V} (hi : μ i ≠ μ_min) : 0 < c i := by
    rw [hc_eq i]
    exact div_pos (sub_pos.mpr ((hμ_ge i).lt_of_ne hi.symm)) (neg_pos.mpr hneg)
  have hc_zero_of_eq {i : V} (hi : μ i = μ_min) : c i = 0 := by
    rw [hc_eq i, hi, sub_self, zero_div]
  have hcard_sub : Fintype.card {i : V // μ i ≠ μ_min} = d := by
    rw [Fintype.card_subtype]
    change (Finset.univ.filter fun a : V ↦ ¬ μ a = μ_min).card = d
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : V ↦ μ i = μ_min)
    have hcnt : S.charpoly.roots.count μ_min =
        (Finset.univ.filter fun i : V ↦ μ i = μ_min).card := count_roots_charpoly_symm hS μ_min
    rw [← hcnt, Finset.card_univ] at hpart
    dsimp only [d, S] at hpart ⊢
    omega
  let e : Fin d ≃ {i : V // μ i ≠ μ_min} :=
    (Fintype.equivOfCardEq (hcard_sub.trans (Fintype.card_fin d).symm)).symm
  let Φ : Matrix (Fin d) V ℝ := Matrix.of fun k j ↦ √(c (e k).1) * b (e k).1 j
  let B : Matrix V V ℝ := Matrix.of fun i j ↦ b i j
  have hBBt : B * Bᵀ = 1 := by
    ext i₁ i₂
    have horth := orthonormal_iff_ite.mp b.orthonormal i₁ i₂
    rw [PiLp.inner_apply] at horth
    calc (B * Bᵀ) i₁ i₂ = ∑ j : V, b i₁ j * b i₂ j := by
          simp [B, Matrix.mul_apply]
      _ = ∑ j : V, inner ℝ (b i₁ j) (b i₂ j) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      _ = (1 : Matrix V V ℝ) i₁ i₂ := by rw [horth, Matrix.one_apply]
  have hBtB : Bᵀ * B = 1 := mul_eq_one_comm.mp hBBt
  have hSBt : S * Bᵀ = Bᵀ * Matrix.diagonal μ := by
    ext j i
    have heig := congrFun (hH.mulVec_eigenvectorBasis i) j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    calc (S * Bᵀ) j i = ∑ k : V, S j k * b i k := by simp [B, Matrix.mul_apply]
      _ = μ i * b i j := heig
      _ = (Bᵀ * Matrix.diagonal μ) j i := by simp [B, Matrix.mul_diagonal, mul_comm]
  have hspec : S = (Bᵀ * Matrix.diagonal μ) * B := by
    calc S = S * 1 := (Matrix.mul_one S).symm
      _ = S * (Bᵀ * B) := by rw [hBtB]
      _ = (S * Bᵀ) * B := (Matrix.mul_assoc S Bᵀ B).symm
      _ = (Bᵀ * Matrix.diagonal μ) * B := by rw [hSBt]
  have hgram : Φᵀ * Φ = 1 - μ_min⁻¹ • S := by
    ext j₁ j₂
    have hsum_sub : (Φᵀ * Φ) j₁ j₂ = ∑ i : V, c i * b i j₁ * b i j₂ := by
      calc (Φᵀ * Φ) j₁ j₂
          = ∑ k : Fin d, (√(c (e k).1) * b (e k).1 j₁) * (√(c (e k).1) * b (e k).1 j₂) := by
            simp [Φ, Matrix.mul_apply]
        _ = ∑ k : Fin d, c (e k).1 * b (e k).1 j₁ * b (e k).1 j₂ :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hsq : √(c (e k).1) * √(c (e k).1) = c (e k).1 :=
                Real.mul_self_sqrt (hc_nonneg (e k).1)
              calc (√(c (e k).1) * b (e k).1 j₁) * (√(c (e k).1) * b (e k).1 j₂)
                  = (√(c (e k).1) * √(c (e k).1)) * b (e k).1 j₁ * b (e k).1 j₂ := by ring
                _ = c (e k).1 * b (e k).1 j₁ * b (e k).1 j₂ := by rw [hsq]
        _ = ∑ x : {i : V // μ i ≠ μ_min}, c x.1 * b x.1 j₁ * b x.1 j₂ :=
            Equiv.sum_comp e fun x ↦ c x.1 * b x.1 j₁ * b x.1 j₂
        _ = ∑ i ∈ Finset.univ.filter (fun i : V ↦ μ i ≠ μ_min), c i * b i j₁ * b i j₂ :=
            (Finset.sum_subtype (Finset.univ.filter fun i : V ↦ μ i ≠ μ_min)
              (fun _ ↦ by simp) fun i ↦ c i * b i j₁ * b i j₂).symm
        _ = ∑ i : V, c i * b i j₁ * b i j₂ := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            rw [hc_zero_of_eq hi, zero_mul, zero_mul]
    have h1_entry : ∑ i : V, b i j₁ * b i j₂ = (1 : Matrix V V ℝ) j₁ j₂ := by
      simpa [B, Matrix.mul_apply] using congrFun (congrFun hBtB j₁) j₂
    have hS_entry : ∑ i : V, μ i * (b i j₁ * b i j₂) = S j₁ j₂ := by
      have hs := congrFun (congrFun hspec j₁) j₂
      rw [Matrix.mul_apply] at hs
      rw [hs]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [B, Matrix.mul_diagonal]; ring
    rw [hsum_sub]
    calc ∑ i : V, (1 - μ_min⁻¹ * μ i) * b i j₁ * b i j₂
        = (∑ i : V, b i j₁ * b i j₂) - μ_min⁻¹ * ∑ i : V, μ i * (b i j₁ * b i j₂) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (1 - μ_min⁻¹ • S) j₁ j₂ := by
          rw [h1_entry, hS_entry, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hrange : LinearMap.range Φ.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    let v : Fin d → (V → ℝ) := fun k j ↦ (√(c (e k).1))⁻¹ * b (e k).1 j
    have hv_apply (k k' : Fin d) : (Φ *ᵥ v k) k' = if k' = k then 1 else 0 := by
      have hpos : 0 < √(c (e k).1) := Real.sqrt_pos.mpr (hc_pos_of_ne (e k).2)
      have horth : ∑ j : V, b (e k').1 j * b (e k).1 j = if k' = k then 1 else 0 := by
        have h := congrFun (congrFun hBBt (e k').1) (e k).1
        simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
          Subtype.val_injective.eq_iff, e.injective.eq_iff] at h
        exact h
      calc (Φ *ᵥ v k) k'
          = ∑ j : V, (√(c (e k').1) * b (e k').1 j) * ((√(c (e k).1))⁻¹ * b (e k).1 j) := by
            simp [Φ, v, Matrix.mulVec, dotProduct]
        _ = √(c (e k').1) * (√(c (e k).1))⁻¹ * ∑ j : V, b (e k').1 j * b (e k).1 j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = if k' = k then 1 else 0 := by
            rw [horth]
            by_cases hk : k' = k
            · subst hk; simp [mul_inv_cancel₀ hpos.ne']
            · simp [hk]
    refine ⟨∑ k : Fin d, y k • v k, ?_⟩
    ext k'
    simp only [Matrix.mulVecLin_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    change ∑ k : Fin d, y k * (Φ *ᵥ v k) k' = y k'
    simp_rw [hv_apply]
    simp
  have hinner (j k : V) : ⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_ℝ = (Φᵀ * Φ) j k := by
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hoff (j k : V) (hjk : j ≠ k) :
      ⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_ℝ = -(S j k / μ_min) := by
    rw [hinner, hgram, Matrix.sub_apply, Matrix.one_apply_ne hjk, Matrix.smul_apply, smul_eq_mul,
      zero_sub, div_eq_inv_mul]
  refine ⟨Φ, hgram, hrange, ?_, hoff⟩
  rw [Matrix.isEquiangular_iff]
  refine ⟨zero_lt_one, div_nonneg_of_nonpos (by norm_num) hneg.le, fun j ↦ ?_,
    fun j k hjk ↦ ?_⟩
  · rw [← real_inner_self_eq_norm_sq, hinner, hgram, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, show S j j = 0 from SimpleGraph.seidelMatrix_apply_self G ℝ j, smul_zero,
      sub_zero]
  · rw [hoff j k hjk, Real.norm_eq_abs, abs_neg, abs_div, abs_of_neg hneg]
    have hS_abs : |S j k| = 1 := by
      simp only [S, SimpleGraph.seidelMatrix_apply, hjk, ↓reduceIte]
      split_ifs <;> norm_num
    rw [hS_abs]
    ring

end LintSeidelEquiangular

/-! ### 2. Two-Graph Twin Classes and Switching-Inequivalence of `0 1^a 0^a 1^b` -/

section SwitchingInequivalence

private def isSwitchingTwin {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ z : V, z ≠ x → z ≠ y → (¬ G.Adj x y ↔ (G.Adj x z ↔ G.Adj y z))

private lemma isSwitchingTwin_refl {V : Type*} (G : SimpleGraph V) (x : V) :
    isSwitchingTwin G x x :=
  fun _ _ _ ↦ ⟨fun _ ↦ Iff.rfl, fun _ ↦ G.loopless.irrefl x⟩

private lemma isSwitchingTwin_symm {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : isSwitchingTwin G x y) : isSwitchingTwin G y x := by
  intro z hzy hzx
  have hz := h z hzx hzy
  rw [G.adj_comm y x]
  tauto

private lemma isSwitchingTwin_trans {V : Type*} {G : SimpleGraph V} {x y w : V}
    (hxy : isSwitchingTwin G x y) (hyw : isSwitchingTwin G y w) :
    isSwitchingTwin G x w := by
  by_cases hxw : x = w
  · subst hxw; exact isSwitchingTwin_refl G x
  by_cases hxy_eq : x = y
  · subst hxy_eq; exact hyw
  by_cases hyw_eq : y = w
  · subst hyw_eq; exact hxy
  intro z hzx hzw
  by_cases hzy : z = y
  · rw [hzy]
    have h1 := hxy w (Ne.symm hxw) (Ne.symm hyw_eq)
    have hcomm : G.Adj w y ↔ G.Adj y w := G.adj_comm w y
    tauto
  · have h1 := hxy z hzx hzy
    have h2 := hyw z hzy hzw
    have h3 := hxy w (Ne.symm hxw) (Ne.symm hyw_eq)
    tauto

private lemma isSwitchingTwin_congr_seidelSwitchIso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {U : Set V} (e : G.seidelSwitch U ≃g H) (x y : V) :
    isSwitchingTwin G x y ↔ isSwitchingTwin H (e x) (e y) := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨fun _ ↦ isSwitchingTwin_refl H (e x), fun _ ↦ isSwitchingTwin_refl G x⟩
  have hexy : e x ≠ e y := e.injective.ne hxy
  have hstep (z : V) (hzx : z ≠ x) (hzy : z ≠ y) :
      (¬ G.Adj x y ↔ (G.Adj x z ↔ G.Adj y z)) ↔
        (¬ H.Adj (e x) (e y) ↔ (H.Adj (e x) (e z) ↔ H.Adj (e y) (e z))) := by
    rw [e.map_adj_iff, e.map_adj_iff, e.map_adj_iff]
    simp only [SimpleGraph.seidelSwitch_adj, hxy, hzx.symm, hzy.symm, ne_eq, not_false_eq_true,
      true_and]
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> by_cases hz : z ∈ U <;>
      simp [hx, hy, hz] <;> tauto
  refine ⟨fun h w hwx hwy ↦ ?_, fun h z hzx hzy ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective w
    exact (hstep z (fun h0 ↦ hwx (congrArg e h0)) (fun h0 ↦ hwy (congrArg e h0))).mp
      (h z (fun h0 ↦ hwx (congrArg e h0)) (fun h0 ↦ hwy (congrArg e h0)))
  · exact (hstep z hzx hzy).mpr (h (e z) (e.injective.ne hzx) (e.injective.ne hzy))

private noncomputable def switchingTwinCard {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    ℕ := by
  classical
  exact (Finset.univ.filter fun y : V ↦ isSwitchingTwin G x y).card

private lemma switchingTwinCard_eq_of_isSwitchingTwin {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x y : V} (hxy : isSwitchingTwin G x y) :
    switchingTwinCard G x = switchingTwinCard G y := by
  classical
  dsimp only [switchingTwinCard]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hxz ↦ isSwitchingTwin_trans (isSwitchingTwin_symm hxy) hxz,
    fun hyz ↦ isSwitchingTwin_trans hxy hyz⟩

private lemma switchingTwinCard_congr_seidelSwitchIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {U : Set V} (e : G.seidelSwitch U ≃g H) (x : V) :
    switchingTwinCard G x = switchingTwinCard H (e x) := by
  classical
  dsimp only [switchingTwinCard]
  refine Finset.card_bij (fun y _ ↦ e y)
    (fun y hy ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isSwitchingTwin_congr_seidelSwitchIso e x y).mp
        (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩)
  have hw' := (Finset.mem_filter.mp hw).2
  rw [← e.apply_symm_apply w] at hw'
  exact (isSwitchingTwin_congr_seidelSwitchIso e x (e.symm w)).mpr hw'

private lemma doubleNestedVert_two_cases {s₀ s₁ t₀ t₁ : ℕ}
    {P : SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁] → Prop}
    (hL0 : ∀ u : Fin s₀, P (.inl ⟨0, u⟩))
    (hL1 : ∀ u : Fin s₁, P (.inl ⟨1, u⟩))
    (hR0 : ∀ w : Fin t₀, P (.inr ⟨0, w⟩))
    (hR1 : ∀ w : Fin t₁, P (.inr ⟨1, w⟩))
    (x : SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁]) : P x := by
  rcases x with ⟨i, u⟩ | ⟨j, w⟩
  · revert u
    refine Fin.cases hL0 (fun i ↦ ?_) i
    exact Fin.cases hL1 (fun i ↦ i.elim0) i
  · revert w
    refine Fin.cases hR0 (fun j ↦ ?_) j
    exact Fin.cases hR1 (fun j ↦ j.elim0) j

private lemma switchingTwinCard_chainGraph_one_a_a_b {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let G := chainGraph ![1, a] ![a, b]
    switchingTwinCard G (.inl ⟨0, ⟨0, zero_lt_one⟩⟩) = 1 + b ∧
    switchingTwinCard G (.inr ⟨0, ⟨0, ha⟩⟩) = a ∧
    (∀ x : SimpleGraph.DoubleNestedVert ![1, a] ![a, b],
      switchingTwinCard G x = a ∨ switchingTwinCard G x = 1 + b) := by
  classical
  intro G
  let v₁ : SimpleGraph.DoubleNestedVert ![1, a] ![a, b] := .inl ⟨0, ⟨0, zero_lt_one⟩⟩
  let v₂ : SimpleGraph.DoubleNestedVert ![1, a] ![a, b] := .inr ⟨0, ⟨0, ha⟩⟩
  let v₃ : SimpleGraph.DoubleNestedVert ![1, a] ![a, b] := .inl ⟨1, ⟨0, ha⟩⟩
  let v₄ : SimpleGraph.DoubleNestedVert ![1, a] ![a, b] := .inr ⟨1, ⟨0, hb⟩⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfst_ne {P : Prop} {x y : SimpleGraph.DoubleNestedVert ![1, a] ![a, b]} (h : x = y)
      (hne : Sum.elim Sigma.fst Sigma.fst x ≠ Sum.elim Sigma.fst Sigma.fst y) : P :=
    (hne (congrArg (Sum.elim Sigma.fst Sigma.fst) h)).elim
  have htwin_v₁_v₄ (w : Fin b) : isSwitchingTwin G v₁ (.inr ⟨1, w⟩) := by
    intro z
    induction z using doubleNestedVert_two_cases with
    | hL0 u => intro hzv₁ _; exact absurd (by rw [Fin.eq_zero u]; rfl) hzv₁
    | hL1 _ => intro _ _; simp [G, v₁]
    | hR0 _ => intro _ _; simp [G, v₁]
    | hR1 _ => intro _ _; simp [G, v₁]
  have hnot_v₁_v₃ (u : Fin a) : ¬ isSwitchingTwin G v₁ (.inl ⟨1, u⟩) := by
    intro h
    have hz := h v₂ nofun nofun
    simp [G, v₁, v₂] at hz
  have hnot_v₁_v₂ (w : Fin a) : ¬ isSwitchingTwin G v₁ (.inr ⟨0, w⟩) := by
    intro h
    have hz := h v₃ (fun h0 ↦ hfst_ne h0 h10) nofun
    simp [G, v₁, v₃] at hz
  have hnot_v₂_v₃ (w : Fin a) (u : Fin a) : ¬ isSwitchingTwin G (.inr ⟨0, w⟩) (.inl ⟨1, u⟩) := by
    intro h
    have hz := h v₄ (fun h0 ↦ hfst_ne h0 h10) nofun
    simp [G, v₄] at hz
  have htwin_v₂ (w₁ w₂ : Fin a) : isSwitchingTwin G (.inr ⟨0, w₁⟩) (.inr ⟨0, w₂⟩) := by
    intro z _ _
    rcases z with ⟨i, u⟩ | ⟨j, u⟩ <;> simp [G]
  have htwin_v₃ (u₁ u₂ : Fin a) : isSwitchingTwin G (.inl ⟨1, u₁⟩) (.inl ⟨1, u₂⟩) := by
    intro z _ _
    rcases z with ⟨i, u⟩ | ⟨j, u⟩ <;> simp [G]
  have hcard_v₁ : switchingTwinCard G v₁ = 1 + b := by
    dsimp only [switchingTwinCard]
    let S₁ : Finset (SimpleGraph.DoubleNestedVert ![1, a] ![a, b]) :=
      {v₁} ∪ Finset.univ.map
        ⟨fun w : Fin b ↦ .inr ⟨1, w⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩
    have hfilt : (Finset.univ.filter fun y ↦ isSwitchingTwin G v₁ y) = S₁ := by
      ext y
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_map]
      induction y using doubleNestedVert_two_cases with
      | hL0 u =>
        rw [show (Sum.inl ⟨0, u⟩ : SimpleGraph.DoubleNestedVert ![1, a] ![a, b]) = v₁ by
          rw [Fin.eq_zero u]; rfl]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isSwitchingTwin_refl G v₁⟩
      | hL1 u =>
        refine ⟨fun h ↦ absurd h (hnot_v₁_v₃ u), ?_⟩
        rintro (h0 | ⟨_, h0⟩)
        · exact hfst_ne h0 h10
        · exact nomatch h0
      | hR0 w =>
        refine ⟨fun h ↦ absurd h (hnot_v₁_v₂ w), ?_⟩
        rintro (h0 | ⟨_, h0⟩)
        · exact nomatch h0
        · exact hfst_ne h0 h10
      | hR1 w =>
        exact ⟨fun _ ↦ Or.inr ⟨w, rfl⟩, fun _ ↦ htwin_v₁_v₄ w⟩
    rw [hfilt, Finset.card_union_of_disjoint]
    · simp
    · simp [v₁]
  have hcard_v₂ : switchingTwinCard G v₂ = a := by
    dsimp only [switchingTwinCard]
    let S₂ : Finset (SimpleGraph.DoubleNestedVert ![1, a] ![a, b]) :=
      Finset.univ.map
        ⟨fun w : Fin a ↦ .inr ⟨0, w⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩
    have hfilt : (Finset.univ.filter fun y ↦ isSwitchingTwin G v₂ y) = S₂ := by
      ext y
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      induction y using doubleNestedVert_two_cases with
      | hL0 u =>
        rw [show (Sum.inl ⟨0, u⟩ : SimpleGraph.DoubleNestedVert ![1, a] ![a, b]) = v₁ by
          rw [Fin.eq_zero u]; rfl]
        exact ⟨fun h ↦ absurd (isSwitchingTwin_symm h) (hnot_v₁_v₂ ⟨0, ha⟩),
          fun ⟨_, h0⟩ ↦ nomatch h0⟩
      | hL1 u =>
        exact ⟨fun h ↦ absurd h (hnot_v₂_v₃ ⟨0, ha⟩ u), fun ⟨_, h0⟩ ↦ nomatch h0⟩
      | hR0 w =>
        exact ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ htwin_v₂ ⟨0, ha⟩ w⟩
      | hR1 w =>
        exact ⟨fun h ↦ absurd (isSwitchingTwin_trans (htwin_v₁_v₄ w) (isSwitchingTwin_symm h))
          (hnot_v₁_v₂ ⟨0, ha⟩), fun ⟨_, h0⟩ ↦ hfst_ne h0 h10.symm⟩
    rw [hfilt, Finset.card_map, Finset.card_fin]
  have hcard_v₃ : switchingTwinCard G v₃ = a := by
    dsimp only [switchingTwinCard]
    let S₃ : Finset (SimpleGraph.DoubleNestedVert ![1, a] ![a, b]) :=
      Finset.univ.map
        ⟨fun u : Fin a ↦ .inl ⟨1, u⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩
    have hfilt : (Finset.univ.filter fun y ↦ isSwitchingTwin G v₃ y) = S₃ := by
      ext y
      simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      induction y using doubleNestedVert_two_cases with
      | hL0 u =>
        rw [show (Sum.inl ⟨0, u⟩ : SimpleGraph.DoubleNestedVert ![1, a] ![a, b]) = v₁ by
          rw [Fin.eq_zero u]; rfl]
        exact ⟨fun h ↦ absurd (isSwitchingTwin_symm h) (hnot_v₁_v₃ ⟨0, ha⟩),
          fun ⟨_, h0⟩ ↦ hfst_ne h0 h10⟩
      | hL1 u =>
        exact ⟨fun _ ↦ ⟨u, rfl⟩, fun _ ↦ htwin_v₃ ⟨0, ha⟩ u⟩
      | hR0 w =>
        exact ⟨fun h ↦ absurd (isSwitchingTwin_symm h) (hnot_v₂_v₃ w ⟨0, ha⟩),
          fun ⟨_, h0⟩ ↦ nomatch h0⟩
      | hR1 w =>
        exact ⟨fun h ↦ absurd (isSwitchingTwin_trans (htwin_v₁_v₄ w) (isSwitchingTwin_symm h))
          (hnot_v₁_v₃ ⟨0, ha⟩), fun ⟨_, h0⟩ ↦ nomatch h0⟩
    rw [hfilt, Finset.card_map, Finset.card_fin]
  refine ⟨hcard_v₁, hcard_v₂, fun x ↦ ?_⟩
  induction x using doubleNestedVert_two_cases with
  | hL0 u =>
    rw [show (Sum.inl ⟨0, u⟩ : SimpleGraph.DoubleNestedVert ![1, a] ![a, b]) = v₁ by
      rw [Fin.eq_zero u]; rfl, hcard_v₁]
    exact Or.inr rfl
  | hL1 u =>
    rw [← switchingTwinCard_eq_of_isSwitchingTwin (htwin_v₃ ⟨0, ha⟩ u)]
    exact Or.inl hcard_v₃
  | hR0 w =>
    rw [← switchingTwinCard_eq_of_isSwitchingTwin (htwin_v₂ ⟨0, ha⟩ w)]
    exact Or.inl hcard_v₂
  | hR1 w =>
    rw [← switchingTwinCard_eq_of_isSwitchingTwin (htwin_v₁_v₄ w)]
    exact Or.inr hcard_v₁

/-- Binary-string chain graphs `0 1^{a₁} 0^{a₁} 1^{b₁}` and `0 1^{a₂} 0^{a₂} 1^{b₂}` of equal
order (`2 a₁ + b₁ = 2 a₂ + b₂`) with positive block sizes (`1 ≤ a₁, b₁, a₂, b₂`) and `a₁ ≠ a₂`
are not Seidel switching equivalent up to graph isomorphism. -/
theorem not_isSeidelSwitchingIso_chainGraph_one_a_a_b
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) (ha₂ : 1 ≤ a₂) (hb₂ : 1 ≤ b₂)
    (hne : a₁ ≠ a₂) (hsum : 2 * a₁ + b₁ = 2 * a₂ + b₂) :
    ¬ IsSeidelSwitchingIso (chainGraph ![1, a₁] ![a₁, b₁]) (chainGraph ![1, a₂] ![a₂, b₂]) := by
  rw [isSeidelSwitchingIso_iff]
  rintro ⟨U, ⟨e⟩⟩
  obtain ⟨_, hv₂_1, hall_1⟩ := switchingTwinCard_chainGraph_one_a_a_b ha₁ hb₁
  obtain ⟨_, hv₂_2, hall_2⟩ := switchingTwinCard_chainGraph_one_a_a_b ha₂ hb₂
  have hmem₁ : a₁ = a₂ ∨ a₁ = 1 + b₂ := by
    rw [← hv₂_1, switchingTwinCard_congr_seidelSwitchIso e]
    exact hall_2 _
  have hmem₂ : a₂ = a₁ ∨ a₂ = 1 + b₁ := by
    have hsym := switchingTwinCard_congr_seidelSwitchIso e
      (e.symm (.inr ⟨0, ⟨0, ha₂⟩⟩))
    rw [e.apply_symm_apply, hv₂_2] at hsym
    rw [← hsym]
    exact hall_1 _
  have ha₁_eq : a₁ = 1 + b₂ := hmem₁.resolve_left hne
  have ha₂_eq : a₂ = 1 + b₁ := hmem₂.resolve_left hne.symm
  omega

end SwitchingInequivalence

/-! ### 3. Seidel Cospectral Chain Graph Family, Spectrum, and Equiangular Lines -/

section CospectralFamily

private lemma mul_X_sub_C_X_sub_C (u v : ℝ) :
    (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v) =
      Polynomial.X ^ 2 - Polynomial.C (u + v) * Polynomial.X + Polynomial.C (u * v) := by
  simp only [map_add, map_mul]
  ring

/-- Explicit factored Seidel characteristic polynomial of `0 1^m 0^m 1^{2m+r}` for arbitrary
positive integers `m` and `r`. -/
theorem charpoly_seidelMatrix_one_m_m_two_m_add_r {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let Δ : ℝ := 20 * (m : ℝ) ^ 2 + 12 * (m : ℝ) * (r : ℝ) + 12 * (m : ℝ) +
      (r : ℝ) ^ 2 + 2 * (r : ℝ) + 1
    ((chainGraph ![1, m] ![m, 2 * m + r]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (4 * m + r - 2) *
        (Polynomial.X - Polynomial.C (2 * (m : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C ((2 * (m : ℝ) + (r : ℝ) - 1 + √Δ) / 2)) *
        (Polynomial.X - Polynomial.C ((2 * (m : ℝ) + (r : ℝ) - 1 - √Δ) / 2)) := by
  intro Δ
  have hbr : 1 ≤ 2 * m + r := Nat.le_add_left_of_le hr
  rw [charpoly_seidelMatrix_one_a_a_b hm hbr]
  have hexp : 2 * m + (2 * m + r) - 2 = 4 * m + r - 2 := by omega
  let u := (2 * (m : ℝ) + (r : ℝ) - 1 + √Δ) / 2
  let v := (2 * (m : ℝ) + (r : ℝ) - 1 - √Δ) / 2
  have hsum : u + v = 2 * (m : ℝ) + (r : ℝ) - 1 := by dsimp only [u, v]; ring
  have hmul : u * v =
      -(4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) * (r : ℝ) + 4 * (m : ℝ) + (r : ℝ)) := by
    have hsq : √Δ ^ 2 = Δ := Real.sq_sqrt (by dsimp only [Δ]; positivity)
    calc u * v = ((2 * (m : ℝ) + (r : ℝ) - 1) ^ 2 - √Δ ^ 2) / 4 := by dsimp only [u, v]; ring
      _ = ((2 * (m : ℝ) + (r : ℝ) - 1) ^ 2 - Δ) / 4 := by rw [hsq]
      _ = -(4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) * (r : ℝ) + 4 * (m : ℝ) + (r : ℝ)) := by
        dsimp only [Δ]; ring
  rw [hexp, mul_assoc (_ * _), mul_X_sub_C_X_sub_C u v, hsum, hmul]
  congr 1
  push_cast
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
  ring

/-- Explicit factored Seidel characteristic polynomial of `0 1^{2m} 0^{2m} 1^r` for arbitrary
positive integers `m` and `r`. -/
theorem charpoly_seidelMatrix_one_two_m_two_m_r {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let Δ : ℝ := 16 * (m : ℝ) * (r : ℝ) + 16 * (m : ℝ) + (r : ℝ) ^ 2 + 2 * (r : ℝ) + 1
    ((chainGraph ![1, 2 * m] ![2 * m, r]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (4 * m + r - 2) *
        (Polynomial.X - Polynomial.C (4 * (m : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (((r : ℝ) - 1 + √Δ) / 2)) *
        (Polynomial.X - Polynomial.C (((r : ℝ) - 1 - √Δ) / 2)) := by
  intro Δ
  have h2m : 1 ≤ 2 * m := by omega
  rw [charpoly_seidelMatrix_one_a_a_b h2m hr]
  have hexp : 2 * (2 * m) + r - 2 = 4 * m + r - 2 := by omega
  have hlin : 2 * ((2 * m : ℕ) : ℝ) - 1 = 4 * (m : ℝ) - 1 := by push_cast; ring
  let u := ((r : ℝ) - 1 + √Δ) / 2
  let v := ((r : ℝ) - 1 - √Δ) / 2
  have hsum : u + v = (r : ℝ) - 1 := by dsimp only [u, v]; ring
  have hmul : u * v = -(4 * (m : ℝ) * (r : ℝ) + 4 * (m : ℝ) + (r : ℝ)) := by
    have hsq : √Δ ^ 2 = Δ := Real.sq_sqrt (by dsimp only [Δ]; positivity)
    calc u * v = (((r : ℝ) - 1) ^ 2 - √Δ ^ 2) / 4 := by dsimp only [u, v]; ring
      _ = (((r : ℝ) - 1) ^ 2 - Δ) / 4 := by rw [hsq]
      _ = -(4 * (m : ℝ) * (r : ℝ) + 4 * (m : ℝ) + (r : ℝ)) := by
        dsimp only [Δ]; ring
  rw [hexp, hlin, mul_assoc (_ * _), mul_X_sub_C_X_sub_C u v, hsum, hmul]
  congr 1
  push_cast
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
  ring

/-- Necessary and sufficient arithmetic condition for Seidel cospectrality of `0 1^m 0^m 1^{2m+r}`
and `0 1^{2m} 0^{2m} 1^r` (`1 ≤ m, r`): `2 m = 3 (r + 1)` (which forces `r` to be odd). -/
theorem areSeidelCospectral_th1_iff {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    AreSeidelCospectral (chainGraph ![1, m] ![m, 2 * m + r])
      (chainGraph ![1, 2 * m] ![2 * m, r]) ↔
    2 * m = 3 * (r + 1) ∧ Odd r := by
  rw [areSeidelCospectral_iff]
  have hbr : 1 ≤ 2 * m + r := Nat.le_add_left_of_le hr
  have h2m : 1 ≤ 2 * m := by omega
  rw [charpoly_seidelMatrix_chainGraph_two (Nat.le_refl 1) hm hm hbr,
    charpoly_seidelMatrix_chainGraph_two (Nat.le_refl 1) h2m h2m hr]
  have hexp₁ : 1 + m + m + (2 * m + r) - 3 = 4 * m + r - 2 := by omega
  have hexp₂ : 1 + 2 * m + 2 * m + r - 3 = 4 * m + r - 2 := by omega
  have hsum₁ : 1 + m + m + (2 * m + r) = 4 * m + r + 1 := by omega
  have hsum₂ : 1 + 2 * m + 2 * m + r = 4 * m + r + 1 := by omega
  rw [hexp₁, hexp₂, hsum₁, hsum₂]
  have hpow_ne : ((Polynomial.X + 1 : ℝ[X]) ^ (4 * m + r - 2)) ≠ 0 :=
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow _).ne_zero
  rw [mul_right_inj' hpow_ne, add_right_inj, Polynomial.C_inj, Nat.cast_inj]
  refine ⟨fun hmul ↦ ?_, fun ⟨hmr, _⟩ ↦ ?_⟩
  · have hpos : 0 < 4 * m * m := by positivity
    have hrhs : 4 * (2 * m) * (2 * m) * (1 + r) = 4 * m * m * (4 * (r + 1)) := by ring
    rw [hrhs] at hmul
    have hlin : 1 + (2 * m + r) = 4 * (r + 1) := Nat.eq_of_mul_eq_mul_left hpos hmul
    refine ⟨by omega, ?_⟩
    rw [Nat.odd_iff]
    omega
  · calc 4 * m * m * (1 + (2 * m + r))
        = 4 * m * m * (2 * m + (r + 1)) := by ring
      _ = 4 * m * m * (3 * (r + 1) + (r + 1)) := by rw [hmr]
      _ = 4 * (2 * m) * (2 * m) * (1 + r) := by ring

/-- For natural numbers `m` and `r`, the cospectrality relation `2 * m = 3 * (r + 1)` automatically
forces `r` to be odd, `1 ≤ r`, and `3 ≤ m`. -/
theorem odd_and_pos_of_two_mul_eq_three_mul_succ {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    Odd r ∧ 1 ≤ r ∧ 3 ≤ m := by
  refine ⟨?_, by omega, by omega⟩
  rw [Nat.odd_iff]
  omega

/-- Complete linear factorization of the Seidel characteristic polynomial of `0 1^m 0^m 1^{2m+r}`
when `2 * m = 3 * (r + 1)`. -/
theorem charpoly_seidelMatrix_th1_left {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    ((chainGraph ![1, m] ![m, 2 * m + r]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (4 * m + r - 2) *
        (Polynomial.X - Polynomial.C (-((2 * (m : ℝ)) - (r : ℝ)))) *
        (Polynomial.X - Polynomial.C (2 * (m : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (4 * (m : ℝ) - 1)) := by
  obtain ⟨_, hr, hm⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  rw [charpoly_seidelMatrix_one_a_a_b (by omega) (by omega)]
  have hexp : 2 * m + (2 * m + r) - 2 = 4 * m + r - 2 := by omega
  have hmrR : 2 * (m : ℝ) = 3 * ((r : ℝ) + 1) := by exact_mod_cast hmr
  have hzero : Polynomial.C ((m : ℝ) * (2 * (m : ℝ) - 3 * ((r : ℝ) + 1))) = 0 := by
    rw [hmrR, sub_self, mul_zero, map_zero]
  rw [hexp, mul_assoc, mul_assoc ((Polynomial.X + 1) ^ (4 * m + r - 2)),
    mul_assoc ((Polynomial.X + 1) ^ (4 * m + r - 2))]
  congr 1
  push_cast
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat] at hzero ⊢
  linear_combination (2 * Polynomial.X - 4 * Polynomial.C (m : ℝ) + 2) * hzero

/-- Complete linear factorization of the Seidel characteristic polynomial of `0 1^{2m} 0^{2m} 1^r`
when `2 * m = 3 * (r + 1)`. -/
theorem charpoly_seidelMatrix_th1_right {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    ((chainGraph ![1, 2 * m] ![2 * m, r]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (4 * m + r - 2) *
        (Polynomial.X - Polynomial.C (-((2 * (m : ℝ)) - (r : ℝ)))) *
        (Polynomial.X - Polynomial.C (2 * (m : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (4 * (m : ℝ) - 1)) := by
  obtain ⟨hodd, hr, hm⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  have hcospec := (areSeidelCospectral_th1_iff (by omega) hr).mpr ⟨hmr, hodd⟩
  rw [← areSeidelCospectral_iff.mp hcospec]
  exact charpoly_seidelMatrix_th1_left hmr

/-- If `r` is an odd positive integer and `m = (3 / 2) * (r + 1)`, then the binary-string chain
graphs `0 1^m 0^m 1^{2m+r}` and `0 1^{2m} 0^{2m} 1^r` are Seidel cospectral and Seidel switching
inequivalent. -/
theorem areSeidelCospectral_th1 {m r : ℕ} (hr_odd : Odd r) (hr : 1 ≤ r)
    (hm : (m : ℝ) = (3 / 2 : ℝ) * ((r : ℝ) + 1)) :
    AreSeidelCospectral (chainGraph ![1, m] ![m, 2 * m + r])
      (chainGraph ![1, 2 * m] ![2 * m, r]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, m] ![m, 2 * m + r])
      (chainGraph ![1, 2 * m] ![2 * m, r]) := by
  obtain ⟨k, hk⟩ := hr_odd
  have hm_eq : m = 3 * (k + 1) := by
    have hR : (m : ℝ) = ((3 * (k + 1) : ℕ) : ℝ) := by
      rw [hm, hk]
      push_cast
      ring
    exact Nat.cast_injective hR
  have hmr : 2 * m = 3 * (r + 1) := by omega
  have hm_pos : 1 ≤ m := by omega
  refine ⟨(areSeidelCospectral_th1_iff hm_pos hr).mpr ⟨hmr, ⟨k, hk⟩⟩, ?_⟩
  exact not_isSeidelSwitchingIso_chainGraph_one_a_a_b hm_pos (Nat.le_add_left_of_le hr)
    (by omega) hr (by omega) (by ring)

private lemma roots_four_linear_factors (k : ℕ) (r₁ r₂ r₃ : ℝ) :
    ((Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃)).roots =
      k • ({(-1 : ℝ)} : Multiset ℝ) + {r₁} + {r₂} + {r₃} := by
  have hX1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1) := by
    simp [sub_neg_eq_add]
  have h1_ne : (Polynomial.X + 1 : ℝ[X]) ^ k ≠ 0 :=
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow k).ne_zero
  have hr₁_ne : (Polynomial.X - Polynomial.C r₁) ≠ 0 := Polynomial.X_sub_C_ne_zero r₁
  have hr₂_ne : (Polynomial.X - Polynomial.C r₂) ≠ 0 := Polynomial.X_sub_C_ne_zero r₂
  have hr₃_ne : (Polynomial.X - Polynomial.C r₃) ≠ 0 := Polynomial.X_sub_C_ne_zero r₃
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1_ne hr₁_ne) hr₂_ne) hr₃_ne),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1_ne hr₁_ne) hr₂_ne),
    Polynomial.roots_mul (mul_ne_zero h1_ne hr₁_ne),
    Polynomial.roots_pow, hX1, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

private lemma card_toFinset_roots_four_factors {k : ℕ} (hk : 1 ≤ k) {r₁ r₂ r₃ : ℝ}
    (h₁ : r₁ < -1) (h₂ : -1 < r₂) (h₃ : r₂ < r₃) :
    ((Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃)).roots.toFinset.card =
      4 := by
  rw [roots_four_linear_factors]
  have hk_ne : k ≠ 0 := by omega
  have hset : (k • ({(-1 : ℝ)} : Multiset ℝ) + {r₁} + {r₂} + {r₃}).toFinset =
      {-1, r₁, r₂, r₃} := by
    ext x
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_nsmul,
      Multiset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp; linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; constructor <;> linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨by linarith, by linarith, by linarith⟩

/-- When `2 * m = 3 * (r + 1)`, the chain graph `0 1^m 0^m 1^{2m+r}` has exactly `4` distinct
real Seidel eigenvalues. -/
theorem distinctSeidelEigenvalues_th1_left {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    distinctSeidelEigenvalues (chainGraph ![1, m] ![m, 2 * m + r]) = 4 := by
  obtain ⟨_, hr, hm⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  have hmrR : 2 * (m : ℝ) = 3 * ((r : ℝ) + 1) := by exact_mod_cast hmr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [distinctSeidelEigenvalues_eq_card_toFinset_roots, charpoly_seidelMatrix_th1_left hmr]
  exact card_toFinset_roots_four_factors (by omega) (by linarith) (by linarith) (by linarith)

/-- When `2 * m = 3 * (r + 1)`, the chain graph `0 1^{2m} 0^{2m} 1^r` has exactly `4` distinct
real Seidel eigenvalues. -/
theorem distinctSeidelEigenvalues_th1_right {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    distinctSeidelEigenvalues (chainGraph ![1, 2 * m] ![2 * m, r]) = 4 := by
  obtain ⟨_, hr, hm⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  have hmrR : 2 * (m : ℝ) = 3 * ((r : ℝ) + 1) := by exact_mod_cast hmr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [distinctSeidelEigenvalues_eq_card_toFinset_roots, charpoly_seidelMatrix_th1_right hmr]
  exact card_toFinset_roots_four_factors (by omega) (by linarith) (by linarith) (by linarith)

/-- Genuine-carrier counterexample showing that not every chain graph with four distinct Seidel
eigenvalues arises from the `2 * m = 3 * (r + 1)` cospectral family: `0 1^3 0^3 1^{24}` has `31`
vertices (not divisible by `14`) and exactly `4` distinct Seidel eigenvalues (`{-6, -1, 5, 29}`). -/
theorem distinctSeidelEigenvalues_counterexample_one_three_three_twentyfour :
    distinctSeidelEigenvalues (chainGraph ![1, 3] ![3, 24]) = 4 ∧
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 3] ![3, 24]) = 31 ∧
    (∀ m r : ℕ, 2 * m = 3 * (r + 1) →
      14 ∣ Fintype.card (SimpleGraph.DoubleNestedVert ![1, m] ![m, 2 * m + r]) ∧
      14 ∣ Fintype.card (SimpleGraph.DoubleNestedVert ![1, 2 * m] ![2 * m, r])) := by
  refine ⟨?_, ?_, fun m r hmr ↦ ?_⟩
  · rw [distinctSeidelEigenvalues_eq_card_toFinset_roots]
    have hcp : ((chainGraph ![1, 3] ![3, 24]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 28 * (Polynomial.X - Polynomial.C (-6 : ℝ)) *
          (Polynomial.X - Polynomial.C (5 : ℝ)) * (Polynomial.X - Polynomial.C (29 : ℝ)) := by
      rw [charpoly_seidelMatrix_one_a_a_b (by decide) (by decide)]
      change (Polynomial.X + 1) ^ 28 * _ * _ = _
      rw [mul_assoc, mul_assoc ((Polynomial.X + 1) ^ 28), mul_assoc ((Polynomial.X + 1) ^ 28)]
      congr 1
      push_cast
      simp only [map_neg, map_sub, map_add, map_mul, map_one, map_ofNat]
      ring
    rw [hcp]
    exact card_toFinset_roots_four_factors (by decide) (by norm_num) (by norm_num) (by norm_num)
  · simp [Fin.sum_univ_two]
  · obtain ⟨⟨k, rfl⟩, _, _⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
    simp only [SimpleGraph.card_doubleNestedVert, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨k + 1, by omega⟩, ⟨k + 1, by omega⟩⟩

/-- Full standing-hypothesis witness for `0 1^3 0^3 1^{24}`: it is a connected chain graph on
`31` vertices with `4` distinct Seidel eigenvalues and is not isomorphic to either member of the
`2 * m = 3 * (r + 1)` cospectral family. -/
theorem not_iso_th1_counterexample_one_three_three_twentyfour :
    (chainGraph ![1, 3] ![3, 24]).IsChainGraph ∧
    (chainGraph ![1, 3] ![3, 24]).Connected ∧
    distinctSeidelEigenvalues (chainGraph ![1, 3] ![3, 24]) = 4 ∧
    (∀ m r : ℕ, 2 * m = 3 * (r + 1) →
      IsEmpty (chainGraph ![1, 3] ![3, 24] ≃g chainGraph ![1, m] ![m, 2 * m + r]) ∧
      IsEmpty (chainGraph ![1, 3] ![3, 24] ≃g chainGraph ![1, 2 * m] ![2 * m, r])) := by
  obtain ⟨h4, hcard, hdiv⟩ := distinctSeidelEigenvalues_counterexample_one_three_three_twentyfour
  refine ⟨isChainGraph_chainGraph _ _,
    connected_chainGraph _ _ (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun j ↦ by fin_cases j <;> decide),
    h4, fun m r hmr ↦ ?_⟩
  obtain ⟨hd₁, hd₂⟩ := hdiv m r hmr
  refine ⟨⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have hEq : Fintype.card (SimpleGraph.DoubleNestedVert ![1, 3] ![3, 24]) =
        Fintype.card (SimpleGraph.DoubleNestedVert ![1, m] ![m, 2 * m + r]) :=
      Fintype.card_congr e.toEquiv
    rw [hcard] at hEq
    omega
  · have hEq : Fintype.card (SimpleGraph.DoubleNestedVert ![1, 3] ![3, 24]) =
        Fintype.card (SimpleGraph.DoubleNestedVert ![1, 2 * m] ![2 * m, r]) :=
      Fintype.card_congr e.toEquiv
    rw [hcard] at hEq
    omega

/-- When `2 * m = 3 * (r + 1)`, the smallest Seidel eigenvalue of `0 1^m 0^m 1^{2m+r}` is
`-(2m - r)` and occurs with algebraic multiplicity `1`. -/
theorem minEigenvalue_seidelMatrix_th1_left {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    ((chainGraph ![1, m] ![m, 2 * m + r]).isSymm_seidelMatrix ℝ).minEigenvalue =
      -((2 * (m : ℝ)) - (r : ℝ)) ∧
    ((chainGraph ![1, m] ![m, 2 * m + r]).seidelMatrix ℝ).charpoly.roots.count
      (-((2 * (m : ℝ)) - (r : ℝ))) = 1 := by
  obtain ⟨_, hr, _⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  have hmrR : 2 * (m : ℝ) = 3 * ((r : ℝ) + 1) := by exact_mod_cast hmr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hroots : ((chainGraph ![1, m] ![m, 2 * m + r]).seidelMatrix ℝ).charpoly.roots =
      (4 * m + r - 2) • ({(-1 : ℝ)} : Multiset ℝ) + {-((2 * (m : ℝ)) - (r : ℝ))} +
        {2 * (m : ℝ) - 1} + {4 * (m : ℝ) - 1} := by
    rw [charpoly_seidelMatrix_th1_left hmr, roots_four_linear_factors]
  refine ⟨minEigenvalue_eq_of_mem_roots ((chainGraph ![1, m] ![m, 2 * m + r]).isSymm_seidelMatrix ℝ)
    (by rw [hroots]; simp) (fun x hx ↦ ?_), ?_⟩
  · rw [hroots] at hx
    simp only [Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_singleton] at hx
    rcases hx with ((⟨_, rfl⟩ | rfl) | rfl) | rfl <;> linarith
  · rw [hroots]
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self,
      Multiset.count_singleton]
    split_ifs <;> first | rfl | linarith

/-- When `2 * m = 3 * (r + 1)`, the smallest Seidel eigenvalue of `0 1^{2m} 0^{2m} 1^r` is
`-(2m - r)` and occurs with algebraic multiplicity `1`. -/
theorem minEigenvalue_seidelMatrix_th1_right {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    ((chainGraph ![1, 2 * m] ![2 * m, r]).isSymm_seidelMatrix ℝ).minEigenvalue =
      -((2 * (m : ℝ)) - (r : ℝ)) ∧
    ((chainGraph ![1, 2 * m] ![2 * m, r]).seidelMatrix ℝ).charpoly.roots.count
      (-((2 * (m : ℝ)) - (r : ℝ))) = 1 := by
  obtain ⟨_, hr, _⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  have hmrR : 2 * (m : ℝ) = 3 * ((r : ℝ) + 1) := by exact_mod_cast hmr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hroots : ((chainGraph ![1, 2 * m] ![2 * m, r]).seidelMatrix ℝ).charpoly.roots =
      (4 * m + r - 2) • ({(-1 : ℝ)} : Multiset ℝ) + {-((2 * (m : ℝ)) - (r : ℝ))} +
        {2 * (m : ℝ) - 1} + {4 * (m : ℝ) - 1} := by
    rw [charpoly_seidelMatrix_th1_right hmr, roots_four_linear_factors]
  refine ⟨minEigenvalue_eq_of_mem_roots ((chainGraph ![1, 2 * m] ![2 * m, r]).isSymm_seidelMatrix ℝ)
    (by rw [hroots]; simp) (fun x hx ↦ ?_), ?_⟩
  · rw [hroots] at hx
    simp only [Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_singleton] at hx
    rcases hx with ((⟨_, rfl⟩ | rfl) | rfl) | rfl <;> linarith
  · rw [hroots]
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self,
      Multiset.count_singleton]
    split_ifs <;> first | rfl | linarith

/-- When `2 * m = 3 * (r + 1)`, the Seidel spectral radius of `0 1^m 0^m 1^{2m+r}` (on
`n = 4m + r + 1` vertices) equals `n - (r + 2)`. -/
theorem realSpectralRadius_seidelMatrix_th1_left {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    ((chainGraph ![1, m] ![m, 2 * m + r]).seidelMatrix ℝ).realSpectralRadius =
      ((4 * m + r + 1 : ℕ) : ℝ) - ((r : ℝ) + 2) := by
  obtain ⟨_, hr, _⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  have hmrR : 2 * (m : ℝ) = 3 * ((r : ℝ) + 1) := by exact_mod_cast hmr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have : Nonempty (SimpleGraph.DoubleNestedVert ![1, m] ![m, 2 * m + r]) :=
    ⟨.inl ⟨0, ⟨0, zero_lt_one⟩⟩⟩
  let hS := (chainGraph ![1, m] ![m, 2 * m + r]).isSymm_seidelMatrix ℝ
  have hmax : hS.maxEigenvalue = 4 * (m : ℝ) - 1 := by
    have hroots : ((chainGraph ![1, m] ![m, 2 * m + r]).seidelMatrix ℝ).charpoly.roots =
        (4 * m + r - 2) • ({(-1 : ℝ)} : Multiset ℝ) + {-((2 * (m : ℝ)) - (r : ℝ))} +
          {2 * (m : ℝ) - 1} + {4 * (m : ℝ) - 1} := by
      rw [charpoly_seidelMatrix_th1_left hmr, roots_four_linear_factors]
    refine maxEigenvalue_eq_of_mem_roots hS (by rw [hroots]; simp) fun x hx ↦ ?_
    rw [hroots] at hx
    simp only [Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_singleton] at hx
    rcases hx with ((⟨_, rfl⟩ | rfl) | rfl) | rfl <;> linarith
  rw [hS.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue, hmax,
    (minEigenvalue_seidelMatrix_th1_left hmr).1, neg_neg, max_eq_left (by linarith)]
  push_cast
  ring

/-- When `2 * m = 3 * (r + 1)`, the Seidel spectral radius of `0 1^{2m} 0^{2m} 1^r` (on
`n = 4m + r + 1` vertices) equals `n - (r + 2)`. -/
theorem realSpectralRadius_seidelMatrix_th1_right {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    ((chainGraph ![1, 2 * m] ![2 * m, r]).seidelMatrix ℝ).realSpectralRadius =
      ((4 * m + r + 1 : ℕ) : ℝ) - ((r : ℝ) + 2) := by
  obtain ⟨_, hr, _⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  have hmrR : 2 * (m : ℝ) = 3 * ((r : ℝ) + 1) := by exact_mod_cast hmr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have : Nonempty (SimpleGraph.DoubleNestedVert ![1, 2 * m] ![2 * m, r]) :=
    ⟨.inl ⟨0, ⟨0, zero_lt_one⟩⟩⟩
  let hS := (chainGraph ![1, 2 * m] ![2 * m, r]).isSymm_seidelMatrix ℝ
  have hmax : hS.maxEigenvalue = 4 * (m : ℝ) - 1 := by
    have hroots : ((chainGraph ![1, 2 * m] ![2 * m, r]).seidelMatrix ℝ).charpoly.roots =
        (4 * m + r - 2) • ({(-1 : ℝ)} : Multiset ℝ) + {-((2 * (m : ℝ)) - (r : ℝ))} +
          {2 * (m : ℝ) - 1} + {4 * (m : ℝ) - 1} := by
      rw [charpoly_seidelMatrix_th1_right hmr, roots_four_linear_factors]
    refine maxEigenvalue_eq_of_mem_roots hS (by rw [hroots]; simp) fun x hx ↦ ?_
    rw [hroots] at hx
    simp only [Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_singleton] at hx
    rcases hx with ((⟨_, rfl⟩ | rfl) | rfl) | rfl <;> linarith
  rw [hS.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue, hmax,
    (minEigenvalue_seidelMatrix_th1_right hmr).1, neg_neg, max_eq_left (by linarith)]
  push_cast
  ring

private lemma reindex_rows_isEquiangular {d₁ d₂ : ℕ} {V : Type*} [Fintype V] (hd : d₁ = d₂)
    {Φ : Matrix (Fin d₁) V ℝ} {b a : ℝ} (hΦ : Matrix.IsEquiangular Φ b a)
    (hrange : LinearMap.range Φ.mulVecLin = ⊤) :
    LinearMap.range (Φ.submatrix (finCongr hd.symm) id).mulVecLin = ⊤ ∧
      Matrix.IsEquiangular (Φ.submatrix (finCongr hd.symm) id) b a := by
  subst hd
  simpa [finCongr_refl] using ⟨hrange, hΦ⟩

/-- When `2 * m = 3 * (r + 1)`, the Seidel matrix of `0 1^m 0^m 1^{2m+r}` realizes `4m + r + 1`
unit vectors spanning `ℝ^{4m+r}` with pairwise inner-product magnitude `1 / (2m - r)`. -/
theorem exists_isEquiangular_th1_left {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    ∃ Φ : Matrix (Fin (4 * m + r)) (SimpleGraph.DoubleNestedVert ![1, m] ![m, 2 * m + r]) ℝ,
      LinearMap.range Φ.mulVecLin = ⊤ ∧
      Matrix.IsEquiangular Φ 1 (1 / ((2 * (m : ℝ)) - (r : ℝ))) := by
  obtain ⟨_, hr, _⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  have hmrR : 2 * (m : ℝ) = 3 * ((r : ℝ) + 1) := by exact_mod_cast hmr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hmin, hcnt⟩ := minEigenvalue_seidelMatrix_th1_left hmr
  have hneg : ((chainGraph ![1, m] ![m, 2 * m + r]).isSymm_seidelMatrix ℝ).minEigenvalue < 0 := by
    rw [hmin]; linarith
  obtain ⟨Φ₀, -, hrange₀, heq₀, -⟩ :=
    exists_isEquiangular_of_seidelMatrix (chainGraph ![1, m] ![m, 2 * m + r]) hneg
  have hd : Fintype.card (SimpleGraph.DoubleNestedVert ![1, m] ![m, 2 * m + r]) -
      ((chainGraph ![1, m] ![m, 2 * m + r]).seidelMatrix ℝ).charpoly.roots.count
        ((chainGraph ![1, m] ![m, 2 * m + r]).isSymm_seidelMatrix ℝ).minEigenvalue =
      4 * m + r := by
    rw [hmin, hcnt, SimpleGraph.card_doubleNestedVert, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  have hcoh : -1 / ((chainGraph ![1, m] ![m, 2 * m + r]).isSymm_seidelMatrix ℝ).minEigenvalue =
      1 / ((2 * (m : ℝ)) - (r : ℝ)) := by
    have hpos : (2 * (m : ℝ)) - (r : ℝ) ≠ 0 := by linarith
    rw [hmin]
    field_simp
  rw [hcoh] at heq₀
  exact ⟨Φ₀.submatrix (finCongr hd.symm) id, reindex_rows_isEquiangular hd heq₀ hrange₀⟩

/-- When `2 * m = 3 * (r + 1)`, the Seidel matrix of `0 1^{2m} 0^{2m} 1^r` realizes `4m + r + 1`
unit vectors spanning `ℝ^{4m+r}` with pairwise inner-product magnitude `1 / (2m - r)`. -/
theorem exists_isEquiangular_th1_right {m r : ℕ} (hmr : 2 * m = 3 * (r + 1)) :
    ∃ Φ : Matrix (Fin (4 * m + r)) (SimpleGraph.DoubleNestedVert ![1, 2 * m] ![2 * m, r]) ℝ,
      LinearMap.range Φ.mulVecLin = ⊤ ∧
      Matrix.IsEquiangular Φ 1 (1 / ((2 * (m : ℝ)) - (r : ℝ))) := by
  obtain ⟨_, hr, _⟩ := odd_and_pos_of_two_mul_eq_three_mul_succ hmr
  have hmrR : 2 * (m : ℝ) = 3 * ((r : ℝ) + 1) := by exact_mod_cast hmr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hmin, hcnt⟩ := minEigenvalue_seidelMatrix_th1_right hmr
  have hneg : ((chainGraph ![1, 2 * m] ![2 * m, r]).isSymm_seidelMatrix ℝ).minEigenvalue < 0 := by
    rw [hmin]; linarith
  obtain ⟨Φ₀, -, hrange₀, heq₀, -⟩ :=
    exists_isEquiangular_of_seidelMatrix (chainGraph ![1, 2 * m] ![2 * m, r]) hneg
  have hd : Fintype.card (SimpleGraph.DoubleNestedVert ![1, 2 * m] ![2 * m, r]) -
      ((chainGraph ![1, 2 * m] ![2 * m, r]).seidelMatrix ℝ).charpoly.roots.count
        ((chainGraph ![1, 2 * m] ![2 * m, r]).isSymm_seidelMatrix ℝ).minEigenvalue =
      4 * m + r := by
    rw [hmin, hcnt, SimpleGraph.card_doubleNestedVert, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  have hcoh : -1 / ((chainGraph ![1, 2 * m] ![2 * m, r]).isSymm_seidelMatrix ℝ).minEigenvalue =
      1 / ((2 * (m : ℝ)) - (r : ℝ)) := by
    have hpos : (2 * (m : ℝ)) - (r : ℝ) ≠ 0 := by linarith
    rw [hmin]
    field_simp
  rw [hcoh] at heq₀
  exact ⟨Φ₀.submatrix (finCongr hd.symm) id, reindex_rows_isEquiangular hd heq₀ hrange₀⟩

end CospectralFamily

/-! ### 4. Parameterized Cospectral Family and Explicit Verification of Tabulated Pairs -/

section TabulatedPairs

/-- Parameterized infinite family (`j : ℕ`, with `r = 2j + 1` and `m = 3(j + 1)`) of Seidel
cospectral, switching-inequivalent chain graphs `0 1^{3(j+1)} 0^{3(j+1)} 1^{8j+7}` and
`0 1^{6(j+1)} 0^{6(j+1)} 1^{2j+1}` on `14(j + 1)` vertices with Seidel eigenvalue multiset
`(-1)^{14j+11}, -(4j + 5), 6j + 5, 12j + 11`. -/
theorem table1_family (j : ℕ) :
    let G₁ := chainGraph ![1, 3 * (j + 1)] ![3 * (j + 1), 8 * j + 7]
    let G₂ := chainGraph ![1, 6 * (j + 1)] ![6 * (j + 1), 2 * j + 1]
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 3 * (j + 1)] ![3 * (j + 1), 8 * j + 7]) =
      14 * (j + 1) ∧
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 6 * (j + 1)] ![6 * (j + 1), 2 * j + 1]) =
      14 * (j + 1) ∧
    AreSeidelCospectral G₁ G₂ ∧
    ¬ IsSeidelSwitchingIso G₁ G₂ ∧
    (G₁.seidelMatrix ℝ).charpoly.roots =
      (14 * j + 11) • ({(-1 : ℝ)} : Multiset ℝ) + {-(4 * (j : ℝ) + 5)} +
        {6 * (j : ℝ) + 5} + {12 * (j : ℝ) + 11} := by
  intro G₁ G₂
  have h2mr : 2 * (3 * (j + 1)) + (2 * j + 1) = 8 * j + 7 := by ring
  have h6 : 2 * (3 * (j + 1)) = 6 * (j + 1) := by ring
  have hmr : 2 * (3 * (j + 1)) = 3 * ((2 * j + 1) + 1) := by ring
  have hm_real : ((3 * (j + 1) : ℕ) : ℝ) = (3 / 2 : ℝ) * (((2 * j + 1 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  obtain ⟨hcospec, hnotiso⟩ := areSeidelCospectral_th1 ⟨j, rfl⟩ (by omega) hm_real
  rw [h2mr, h6] at hcospec hnotiso
  refine ⟨?_, ?_, hcospec, hnotiso, ?_⟩
  · simp only [SimpleGraph.card_doubleNestedVert, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  · simp only [SimpleGraph.card_doubleNestedVert, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  · dsimp only [G₁]
    rw [← h2mr, charpoly_seidelMatrix_th1_left hmr, roots_four_linear_factors]
    have hexp : 4 * (3 * (j + 1)) + (2 * j + 1) - 2 = 14 * j + 11 := by omega
    rw [hexp]
    push_cast
    ring_nf

/-- Explicit `14`-vertex cospectral switching-inequivalent pair `0 1^3 0^3 1^7` and `0 1^6 0^6 1`
with Seidel eigenvalues `-1^{11}, -5, 5, 11`. -/
theorem table1_row_14 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 3] ![3, 7]) = 14 ∧
    AreSeidelCospectral (chainGraph ![1, 3] ![3, 7]) (chainGraph ![1, 6] ![6, 1]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 3] ![3, 7]) (chainGraph ![1, 6] ![6, 1]) ∧
    ((chainGraph ![1, 3] ![3, 7]).seidelMatrix ℝ).charpoly.roots =
      11 • ({(-1 : ℝ)} : Multiset ℝ) + {-5} + {5} + {11} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 0
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

/-- Explicit `28`-vertex cospectral switching-inequivalent pair `0 1^6 0^6 1^{15}` and
`0 1^{12} 0^{12} 1^3` with Seidel eigenvalues `-1^{25}, -9, 11, 23`. -/
theorem table1_row_28 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 6] ![6, 15]) = 28 ∧
    AreSeidelCospectral (chainGraph ![1, 6] ![6, 15]) (chainGraph ![1, 12] ![12, 3]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 6] ![6, 15]) (chainGraph ![1, 12] ![12, 3]) ∧
    ((chainGraph ![1, 6] ![6, 15]).seidelMatrix ℝ).charpoly.roots =
      25 • ({(-1 : ℝ)} : Multiset ℝ) + {-9} + {11} + {23} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 1
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

/-- Explicit `42`-vertex cospectral switching-inequivalent pair `0 1^9 0^9 1^{23}` and
`0 1^{18} 0^{18} 1^5` with Seidel eigenvalues `-1^{39}, -13, 17, 35`. -/
theorem table1_row_42 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 9] ![9, 23]) = 42 ∧
    AreSeidelCospectral (chainGraph ![1, 9] ![9, 23]) (chainGraph ![1, 18] ![18, 5]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 9] ![9, 23]) (chainGraph ![1, 18] ![18, 5]) ∧
    ((chainGraph ![1, 9] ![9, 23]).seidelMatrix ℝ).charpoly.roots =
      39 • ({(-1 : ℝ)} : Multiset ℝ) + {-13} + {17} + {35} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 2
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

/-- Explicit `56`-vertex cospectral switching-inequivalent pair `0 1^{12} 0^{12} 1^{31}` and
`0 1^{24} 0^{24} 1^7` with Seidel eigenvalues `-1^{53}, -17, 23, 47`. -/
theorem table1_row_56 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 12] ![12, 31]) = 56 ∧
    AreSeidelCospectral (chainGraph ![1, 12] ![12, 31]) (chainGraph ![1, 24] ![24, 7]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 12] ![12, 31]) (chainGraph ![1, 24] ![24, 7]) ∧
    ((chainGraph ![1, 12] ![12, 31]).seidelMatrix ℝ).charpoly.roots =
      53 • ({(-1 : ℝ)} : Multiset ℝ) + {-17} + {23} + {47} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 3
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

/-- Explicit `70`-vertex cospectral switching-inequivalent pair `0 1^{15} 0^{15} 1^{39}` and
`0 1^{30} 0^{30} 1^9` with Seidel eigenvalues `-1^{67}, -21, 29, 59`. -/
theorem table1_row_70 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 15] ![15, 39]) = 70 ∧
    AreSeidelCospectral (chainGraph ![1, 15] ![15, 39]) (chainGraph ![1, 30] ![30, 9]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 15] ![15, 39]) (chainGraph ![1, 30] ![30, 9]) ∧
    ((chainGraph ![1, 15] ![15, 39]).seidelMatrix ℝ).charpoly.roots =
      67 • ({(-1 : ℝ)} : Multiset ℝ) + {-21} + {29} + {59} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 4
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

/-- Explicit `84`-vertex cospectral switching-inequivalent pair `0 1^{18} 0^{18} 1^{47}` and
`0 1^{36} 0^{36} 1^{11}` with Seidel eigenvalues `-1^{81}, -25, 35, 71`. -/
theorem table1_row_84 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 18] ![18, 47]) = 84 ∧
    AreSeidelCospectral (chainGraph ![1, 18] ![18, 47]) (chainGraph ![1, 36] ![36, 11]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 18] ![18, 47]) (chainGraph ![1, 36] ![36, 11]) ∧
    ((chainGraph ![1, 18] ![18, 47]).seidelMatrix ℝ).charpoly.roots =
      81 • ({(-1 : ℝ)} : Multiset ℝ) + {-25} + {35} + {71} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 5
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

/-- Explicit `98`-vertex cospectral switching-inequivalent pair `0 1^{21} 0^{21} 1^{55}` and
`0 1^{42} 0^{42} 1^{13}` with Seidel eigenvalues `-1^{95}, -29, 41, 83`. -/
theorem table1_row_98 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 21] ![21, 55]) = 98 ∧
    AreSeidelCospectral (chainGraph ![1, 21] ![21, 55]) (chainGraph ![1, 42] ![42, 13]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 21] ![21, 55]) (chainGraph ![1, 42] ![42, 13]) ∧
    ((chainGraph ![1, 21] ![21, 55]).seidelMatrix ℝ).charpoly.roots =
      95 • ({(-1 : ℝ)} : Multiset ℝ) + {-29} + {41} + {83} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 6
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

/-- Explicit `112`-vertex cospectral switching-inequivalent pair `0 1^{24} 0^{24} 1^{63}` and
`0 1^{48} 0^{48} 1^{15}` with Seidel eigenvalues `-1^{109}, -33, 47, 95`. -/
theorem table1_row_112 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 24] ![24, 63]) = 112 ∧
    AreSeidelCospectral (chainGraph ![1, 24] ![24, 63]) (chainGraph ![1, 48] ![48, 15]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 24] ![24, 63]) (chainGraph ![1, 48] ![48, 15]) ∧
    ((chainGraph ![1, 24] ![24, 63]).seidelMatrix ℝ).charpoly.roots =
      109 • ({(-1 : ℝ)} : Multiset ℝ) + {-33} + {47} + {95} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 7
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

/-- Explicit `126`-vertex cospectral switching-inequivalent pair `0 1^{27} 0^{27} 1^{71}` and
`0 1^{54} 0^{54} 1^{17}` with Seidel eigenvalues `-1^{123}, -37, 53, 107`. -/
theorem table1_row_126 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 27] ![27, 71]) = 126 ∧
    AreSeidelCospectral (chainGraph ![1, 27] ![27, 71]) (chainGraph ![1, 54] ![54, 17]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 27] ![27, 71]) (chainGraph ![1, 54] ![54, 17]) ∧
    ((chainGraph ![1, 27] ![27, 71]).seidelMatrix ℝ).charpoly.roots =
      123 • ({(-1 : ℝ)} : Multiset ℝ) + {-37} + {53} + {107} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 8
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

/-- Explicit `140`-vertex cospectral switching-inequivalent pair `0 1^{30} 0^{30} 1^{79}` and
`0 1^{60} 0^{60} 1^{19}` with Seidel eigenvalues `-1^{137}, -41, 59, 119`. -/
theorem table1_row_140 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 30] ![30, 79]) = 140 ∧
    AreSeidelCospectral (chainGraph ![1, 30] ![30, 79]) (chainGraph ![1, 60] ![60, 19]) ∧
    ¬ IsSeidelSwitchingIso (chainGraph ![1, 30] ![30, 79]) (chainGraph ![1, 60] ![60, 19]) ∧
    ((chainGraph ![1, 30] ![30, 79]).seidelMatrix ℝ).charpoly.roots =
      137 • ({(-1 : ℝ)} : Multiset ℝ) + {-41} + {59} + {119} := by
  obtain ⟨hc, _, hco, hni, hr⟩ := table1_family 9
  exact ⟨hc, hco, hni, hr.trans (by norm_num)⟩

end TabulatedPairs

end Papers.arxiv_2308_00340
