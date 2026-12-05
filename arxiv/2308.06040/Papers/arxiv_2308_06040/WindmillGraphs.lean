module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Algebraic connectivity of Kronecker products of line graphs", arXiv:2308.06040,
   https://arxiv.org/abs/2308.06040, DOI: https://doi.org/10.1142/S1793830923500751. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.GeneralizedComplete
public import Papers.arxiv_2308_06040.Defs
public import Papers.arxiv_2308_06040.Isomorphisms
public import Papers.arxiv_2308_06040.KroneckerSpectrum

import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectra and Algebraic Connectivity of Windmill and Extended Windmill Kronecker Products

This module formalizes the explicit Laplacian and generalized signless Laplacian spectra and
algebraic connectivity formulas for the windmill graph `W(η, μ)` (modeled via canonical
`SimpleGraph.generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)`) and extended windmill graph
`W'(η, μ)` from `main.tex` (`Section 3`, lines 736--821) under
standard Lean axioms:

- **Windmill graphs (`thm:SpecW(n,u)`, `main.tex:736-785`)**:
  `charpoly_smul_lapMatrix_windmillGraph`, `charpoly_lapMatrix_windmillGraph`,
  `charpoly_genSignlessLapMatrix_windmillGraph`,
  `charpoly_lapMatrix_windmillGraph_tensorProd_top`, and
  `algebraicConnectivity_windmillGraph_tensorProd_top`.
- **Extended windmill graphs (`thm:specW'(n,u)`, `main.tex:787-818`)**:
  `windRoot1`, `windRoot3`, `windRoot5`, `charpoly_smul_lapMatrix_extendedWindmillGraph`,
  `charpoly_lapMatrix_extendedWindmillGraph`, `charpoly_genSignlessLapMatrix_extendedWindmillGraph`,
  `charpoly_lapMatrix_extendedWindmillGraph_tensorProd_top`,
  `algebraicConnectivity_extendedWindmillGraph_eq_windRoot1`, and
  `algebraicConnectivity_extendedWindmillGraph_tensorProd_top`.
- **Remark (`W'(η, 2) × K_2`, `main.tex:819-821`)**:
  `windRoot3_two_two_lt_windRoot1`, `windRoot3_two_two_lt_windRoot5`,
  `windRoot5_sub_windRoot3_lt_one`,
  `algebraicConnectivity_extendedWindmillGraph_two_tensorProd_two`, and the bipartite base case
  `algebraicConnectivity_extendedWindmillGraph_two_two_tensorProd_two`.
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open Matrix SimpleGraph PaperLib.SimpleGraph Polynomial
open scoped Matrix InnerProductSpace

/-! ### 1. Orthonormal Block-Diagonal Spectral Helpers and Quadratic Root Bounds -/

section Helpers

private lemma adj_add_deg_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) (x : V → ℝ) (v : V) :
    ((α • G.adjMatrix ℝ + β • G.degMatrix ℝ) *ᵥ x) v =
      α * (∑ u ∈ G.neighborFinset v, x u) + β * (G.degree v : ℝ) * x v := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, adjMatrix_mulVec_apply, degMatrix_mulVec_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc]

private lemma smul_lapMatrix_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) :
    c • G.lapMatrix ℝ = (-c) • G.adjMatrix ℝ + c • G.degMatrix ℝ := by
  rw [lapMatrix, smul_sub, sub_eq_add_neg, add_comm, ← neg_smul]

private noncomputable def unitConstBasis (k : ℕ) (hk : 1 ≤ k) :
    {b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) //
      b ⟨0, hk⟩ = (1 / Real.sqrt (k : ℝ)) • WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ))} := by
  let i0 : Fin k := ⟨0, hk⟩
  let u0 : EuclideanSpace ℝ (Fin k) :=
    (1 / Real.sqrt (k : ℝ)) • WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hu0_norm : ‖u0‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ))‖ = Real.sqrt (k : ℝ) := by
      rw [EuclideanSpace.norm_eq]; simp
    rw [h1, one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hk_pos)]
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun _ ↦ u0
  have hv : Orthonormal ℝ (({i0} : Set (Fin k)).domRestrict v) := by
    rw [orthonormal_iff_ite]; intro a b
    have hab : a = b :=
      Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)
    subst hab; simp [Set.domRestrict_apply, v, hu0_norm]
  have hex := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨Classical.choose hex, Classical.choose_spec hex i0 (Set.mem_singleton i0)⟩

private lemma unitConstBasis_zero_apply {k : ℕ} (hk : 1 ≤ k) (x : Fin k) :
    ((unitConstBasis k hk).1 ⟨0, hk⟩ : EuclideanSpace ℝ (Fin k)) x = 1 / Real.sqrt (k : ℝ) := by
  rw [(unitConstBasis k hk).2]; simp

private lemma sum_unitConstBasis_zero {k : ℕ} (hk : 1 ≤ k) :
    ∑ x : Fin k, ((unitConstBasis k hk).1 ⟨0, hk⟩ : EuclideanSpace ℝ (Fin k)) x =
      Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp_rw [unitConstBasis_zero_apply hk]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  calc (k : ℝ) / Real.sqrt (k : ℝ)
      = Real.sqrt (k : ℝ) ^ 2 / Real.sqrt (k : ℝ) := by rw [Real.sq_sqrt hk_pos.le]
    _ = Real.sqrt (k : ℝ) := by rw [sq, mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hk_pos)]

private lemma sum_unitConstBasis_ne_zero {k : ℕ} (hk : 1 ≤ k) {j : Fin k} (hj : j ≠ ⟨0, hk⟩) :
    ∑ y : Fin k, ((unitConstBasis k hk).1 j : EuclideanSpace ℝ (Fin k)) y = 0 := by
  have horth : ⟪(unitConstBasis k hk).1 ⟨0, hk⟩, (unitConstBasis k hk).1 j⟫_ℝ = 0 :=
    (unitConstBasis k hk).1.orthonormal.2 hj.symm
  rw [(unitConstBasis k hk).2, inner_smul_left, PiLp.inner_apply] at horth
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at horth
  exact (mul_eq_zero.mp horth).resolve_left (by positivity)

private lemma sum_unitConstBasis_mul {k : ℕ} (hk : 1 ≤ k) (a b : Fin k) :
    ∑ x : Fin k, ((unitConstBasis k hk).1 a : EuclideanSpace ℝ (Fin k)) x *
        ((unitConstBasis k hk).1 b : EuclideanSpace ℝ (Fin k)) x =
      if a = b then 1 else 0 := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
    (orthonormal_iff_ite.mp (unitConstBasis k hk).1.orthonormal a b)

private lemma charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X +
        Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ h01,
    Matrix.charmatrix_apply_ne _ _ _ h10, map_add, map_sub, map_mul]
  ring

private lemma charpoly_blockDiagonal {o n : Type*} [Fintype o] [DecidableEq o]
    [Fintype n] [DecidableEq n] (M : o → Matrix n n ℝ) :
    (Matrix.blockDiagonal M).charpoly = ∏ k : o, (M k).charpoly := by
  rw [Matrix.charpoly]
  have hcm : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal fun k ↦ (M k).charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k'
    · subst hk; by_cases hij : i = j <;> simp [hij]
    · have hne : (i, k) ≠ (j, k') := fun h ↦ hk (congrArg Prod.snd h)
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal_apply_ne _ _ _ hk,
        Matrix.blockDiagonal_apply_ne _ _ _ hk, map_zero, neg_zero]
  rw [hcm, Matrix.det_blockDiagonal]; rfl

private lemma charpoly_two_block_diag_of_orthonormalBasis {W ι₂ ι₁ : Type*}
    [Fintype W] [DecidableEq W] [Fintype ι₂] [Fintype ι₁]
    (A : Matrix W W ℝ) (b : OrthonormalBasis ((Fin 2 × ι₂) ⊕ ι₁) ℝ (EuclideanSpace ℝ W))
    (M : ι₂ → Matrix (Fin 2) (Fin 2) ℝ) (d : ι₁ → ℝ)
    (hblock : ∀ (k : ι₂) (j : Fin 2),
      A *ᵥ ⇑(b (.inl (j, k))) = ∑ i : Fin 2, M k i j • ⇑(b (.inl (i, k))))
    (hdiag : ∀ t : ι₁, A *ᵥ ⇑(b (.inr t)) = d t • ⇑(b (.inr t))) :
    A.charpoly =
      (∏ k : ι₂, (M k).charpoly) * ∏ t : ι₁, (Polynomial.X - Polynomial.C (d t)) := by
  classical
  let e : EuclideanSpace ℝ W ≃ₗ[ℝ] (W → ℝ) := WithLp.linearEquiv 2 ℝ (W → ℝ)
  let B : Module.Basis ((Fin 2 × ι₂) ⊕ ι₁) ℝ (W → ℝ) := b.toBasis.map e
  have hB : ∀ s, B s = ⇑(b s) := fun _ ↦ rfl
  have hmat : LinearMap.toMatrix B B A.toLin' =
      Matrix.fromBlocks (Matrix.blockDiagonal M) 0 0 (Matrix.diagonal d) := by
    ext r s
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hB s]
    rcases s with ⟨j, k⟩ | t
    · rw [hblock k j, map_sum, Fin.sum_univ_two]
      simp_rw [map_smul, ← hB, B.repr_self]
      rcases r with ⟨i, k'⟩ | t'
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply, Finsupp.coe_add,
          Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
          Sum.inl.injEq, Prod.mk.injEq]
        by_cases hk : k = k'
        · subst hk; fin_cases i <;> simp
        · simp [hk, Ne.symm hk]
      · simp [Matrix.fromBlocks_apply₂₁]
    · rw [hdiag t, ← hB (.inr t), map_smul, B.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      rcases r with ⟨i, k'⟩ | t'
      · simp [Matrix.fromBlocks_apply₁₂]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, Sum.inr.injEq]
        by_cases ht : t = t'
        · subst ht; simp
        · simp [ht, Ne.symm ht]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix A.toLin' B, hmat,
    Matrix.charpoly_fromBlocks_zero₁₂, charpoly_blockDiagonal, Matrix.charpoly_diagonal]

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : ¬ G.IsBipartite := by
  rintro ⟨col⟩
  have h1 : (col a).val ≠ (col b).val := fun h ↦ col.valid hab (Fin.ext h)
  have h2 : (col b).val ≠ (col c).val := fun h ↦ col.valid hbc (Fin.ext h)
  have h3 : (col a).val ≠ (col c).val := fun h ↦ col.valid hac (Fin.ext h)
  have ha := (col a).isLt; have hb := (col b).isLt; have hc := (col c).isLt; omega

private lemma algebraicConnectivity_eq_of_charpoly_roots {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {r0 : ℝ}
    (hr0_pos : 0 < r0) (hr0_root : (G.lapMatrix ℝ).charpoly.eval r0 = 0)
    (hmin : ∀ r : ℝ, 0 < r → (G.lapMatrix ℝ).charpoly.eval r = 0 → r0 ≤ r) :
    G.algebraicConnectivity = r0 := by
  rw [← hconn.laplacianMinPosEigenvalue_eq_algebraicConnectivity]
  refine le_antisymm ?_ ?_
  · have hmem : r0 ∈ (G.lapMatrix ℝ).charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hr0_root
    rw [(G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues] at hmem
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact hi ▸ G.laplacianMinPosEigenvalue_le_of_pos (hi.symm ▸ hr0_pos)
  · have hpos : 0 < G.algebraicConnectivity :=
      (algebraicConnectivity_pos_iff_connected G).mpr hconn
    have hcount : 0 < G.posEigenvalueCount :=
      G.laplacianMinPosEigenvalue_pos_iff.mp
        (hconn.laplacianMinPosEigenvalue_eq_algebraicConnectivity.symm ▸ hpos)
    obtain ⟨i, hi_pos, hi_eq⟩ := G.exists_pos_eigenvalue_eq_laplacianMinPosEigenvalue hcount
    have hmem : (G.isHermitian_lapMatrix ℝ).eigenvalues i ∈ (G.lapMatrix ℝ).charpoly.roots := by
      rw [(G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues]
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
        RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq]
      exact ⟨i, rfl⟩
    rw [← hi_eq]
    exact hmin _ hi_pos ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hmem)

private lemma eval_quad_pos_of_le {B C x r : ℝ} (hBx : 2 * x < B) (hpx : 0 < x ^ 2 - B * x + C)
    (hr : r ≤ x) : 0 < r ^ 2 - B * r + C := by
  have hid : r ^ 2 - B * r + C = (x - r) * (B - x - r) + (x ^ 2 - B * x + C) := by ring
  rw [hid]
  have : 0 ≤ (x - r) * (B - x - r) := mul_nonneg (sub_nonneg.mpr hr) (by linarith)
  linarith

private lemma smaller_root_le_of_quad_eq_zero {B C r : ℝ} (hdisc : 0 ≤ B ^ 2 - 4 * C)
    (hr : r ^ 2 - B * r + C = 0) : (B - Real.sqrt (B ^ 2 - 4 * C)) / 2 ≤ r := by
  have hsq : Real.sqrt (B ^ 2 - 4 * C) ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hdisc
  have hs_nn : 0 ≤ Real.sqrt (B ^ 2 - 4 * C) := Real.sqrt_nonneg _
  let a := (B - Real.sqrt (B ^ 2 - 4 * C)) / 2
  let b := (B + Real.sqrt (B ^ 2 - 4 * C)) / 2
  have hfac : (r - a) * (r - b) = 0 := by
    have heq : (r - a) * (r - b) = r ^ 2 - B * r + C := by
      dsimp [a, b]; linear_combination -(1 / 4 : ℝ) * hsq
    exact heq.trans hr
  rcases mul_eq_zero.mp hfac with ha | hb <;> [dsimp [a] at ha; dsimp [a, b] at hb] <;> linarith

private lemma smaller_root_isRoot {B C : ℝ} (hdisc : 0 ≤ B ^ 2 - 4 * C) :
    ((B - Real.sqrt (B ^ 2 - 4 * C)) / 2) ^ 2 -
      B * ((B - Real.sqrt (B ^ 2 - 4 * C)) / 2) + C = 0 := by
  nlinarith [Real.sq_sqrt hdisc]

end Helpers

/-! ### 2. Windmill Graph Spectrum and `a(W(η, μ) × K_m) = m - 1` (`thm:SpecW(n,u)`) -/

section WindmillSpectrum

private noncomputable def windProd {η μ : ℕ} (a : ℝ) (u : Fin η → ℝ) (v : Fin (μ - 1) → ℝ) :
    EuclideanSpace ℝ (Unit ⊕ Σ _ : Fin η, Fin (μ - 1)) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ a) fun p ↦ u p.1 * v p.2)

private lemma inner_windProd {η μ : ℕ} (a₁ a₂ : ℝ) (u₁ u₂ : Fin η → ℝ) (v₁ v₂ : Fin (μ - 1) → ℝ) :
    ⟪windProd a₁ u₁ v₁, windProd a₂ u₂ v₂⟫_ℝ =
      a₁ * a₂ + (∑ i : Fin η, u₁ i * u₂ i) * (∑ j : Fin (μ - 1), v₁ j * v₂ j) := by
  simp only [windProd, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma,
    Finset.sum_mul_sum]
  rw [mul_comm a₂ a₁]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma windmill_linComb_mulVec_windProd {η μ : ℕ} (hμ : 2 ≤ μ) (α β : ℝ)
    (a : ℝ) (u : Fin η → ℝ) (v : Fin (μ - 1) → ℝ) :
    (α • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).adjMatrix ℝ +
        β • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).degMatrix ℝ) *ᵥ
        ⇑(windProd a u v) =
      Sum.elim
        (fun _ ↦ β * (η : ℝ) * ((μ : ℝ) - 1) * a +
          α * ((∑ i : Fin η, u i) * (∑ j : Fin (μ - 1), v j)))
        (fun p : Σ _ : Fin η, Fin (μ - 1) ↦
          (β * ((μ : ℝ) - 1) - α) * (u p.1 * v p.2) +
            α * (u p.1 * (∑ l : Fin (μ - 1), v l)) + α * a) := by
  let W := generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)
  have hcast_mu : ((μ - 1 : ℕ) : ℝ) = (μ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnb_inl : W.neighborFinset (.inl ()) =
      Finset.univ.image (fun p : Σ _ : Fin η, Fin (μ - 1) ↦
        (.inr p : Unit ⊕ Σ _ : Fin η, Fin (μ - 1))) := by
    ext y; rcases y with _ | p <;> simp [W, mem_neighborFinset]
  have hnb_inr : ∀ i j, W.neighborFinset (.inr ⟨i, j⟩) =
      {(.inl () : Unit ⊕ Σ _ : Fin η, Fin (μ - 1))} ∪
        (Finset.univ.erase j).image (fun l : Fin (μ - 1) ↦
          (.inr ⟨i, l⟩ : Unit ⊕ Σ _ : Fin η, Fin (μ - 1))) := fun i j ↦ by
    ext y; rcases y with _ | ⟨a, b⟩
    · simp [W, mem_neighborFinset]
    · simp only [W, mem_neighborFinset, generalizedCompleteGraph_adj_inr_inr, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        Sum.inr.injEq, reduceCtorEq, false_or]
      constructor
      · rintro ⟨rfl, hne⟩; exact ⟨b, fun h ↦ hne (congrArg Fin.val h.symm), rfl⟩
      · rintro ⟨l, hl, h⟩; obtain ⟨rfl, hheq⟩ := Sigma.ext_iff.mp h
        obtain rfl : l = b := eq_of_heq hheq
        exact ⟨rfl, fun hval ↦ hl (Fin.ext hval.symm)⟩
  ext v₀; rw [adj_add_deg_mulVec_apply]
  rcases v₀ with ⟨⟩ | ⟨i', j'⟩
  · have hdeg : W.degree (.inl ()) = η * (μ - 1) := by
      rw [← card_neighborFinset_eq_degree, hnb_inl,
        Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj h), Finset.card_univ,
        Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]
    rw [hdeg, hnb_inl, Finset.sum_image (by intro _ _ _ _ h; exact Sum.inr.inj h),
      Fintype.sum_sigma, Finset.sum_mul_sum]
    simp only [windProd, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul, hcast_mu]
    ring
  · have hdisj : Disjoint {(.inl () : Unit ⊕ Σ _ : Fin η, Fin (μ - 1))}
        ((Finset.univ.erase j').image (fun l : Fin (μ - 1) ↦
          (.inr ⟨i', l⟩ : Unit ⊕ Σ _ : Fin η, Fin (μ - 1)))) := Finset.disjoint_left.mpr (by simp)
    have hdeg : W.degree (.inr ⟨i', j'⟩) = μ - 1 := by
      rw [← card_neighborFinset_eq_degree, hnb_inr, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton, Finset.card_image_of_injective _
          (fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2),
        Finset.card_erase_of_mem (Finset.mem_univ j'), Finset.card_univ, Fintype.card_fin]; omega
    rw [hdeg, hnb_inr, Finset.sum_union hdisj, Finset.sum_singleton,
      Finset.sum_image (by
        intro _ _ _ _ h; exact eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2)]
    have hsum := Finset.add_sum_erase Finset.univ (fun l : Fin (μ - 1) ↦ u i' * v l)
      (Finset.mem_univ j')
    have her : ∑ x ∈ Finset.univ.erase j', u i' * v x =
        u i' * (∑ l : Fin (μ - 1), v l) - u i' * v j' := by rw [Finset.mul_sum]; linarith
    simp only [windProd, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, hcast_mu, her]; ring

private abbrev WindmillIdx (η μ : ℕ) (hη : 1 ≤ η) (hμ : 2 ≤ μ) : Type :=
  (Fin 2 × Unit) ⊕
    ({i : Fin η // i ≠ ⟨0, hη⟩} ⊕ (Fin η × {j : Fin (μ - 1) // j ≠ ⟨0, by omega⟩}))

private noncomputable def windmillVec {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    WindmillIdx η μ hη hμ → EuclideanSpace ℝ (Unit ⊕ Σ _ : Fin η, Fin (μ - 1))
  | .inl (j, ()) => if j = 0 then windProd 1 0 0 else
      windProd 0 ⇑((unitConstBasis η hη).1 ⟨0, hη⟩)
        ⇑((unitConstBasis (μ - 1) (by omega)).1 ⟨0, by omega⟩)
  | .inr (.inl i) => windProd 0 ⇑((unitConstBasis η hη).1 i.1)
      ⇑((unitConstBasis (μ - 1) (by omega)).1 ⟨0, by omega⟩)
  | .inr (.inr (i, j)) => windProd 0 (fun a ↦ if a = i then 1 else 0)
      ⇑((unitConstBasis (μ - 1) (by omega)).1 j.1)

private lemma windmillVec_orthonormal {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    Orthonormal ℝ (windmillVec hη hμ) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (⟨a, ⟨⟩⟩ | i₁ | ⟨i₁, j₁⟩) (⟨b, ⟨⟩⟩ | i₂ | ⟨i₂, j₂⟩) <;> dsimp only [windmillVec]
  · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, ↓reduceIte] <;>
      rw [inner_windProd]
    · simp
    · simp [Ne.symm hb]
    · simp [ha]
    · simp [show a = b by omega, sum_unitConstBasis_mul]
  · by_cases ha : a = 0 <;> simp only [ha, ↓reduceIte] <;> rw [inner_windProd]
    · simp
    · simp [sum_unitConstBasis_mul, i₂.2.symm]
  · by_cases ha : a = 0 <;> simp only [ha, ↓reduceIte] <;> rw [inner_windProd]
    · simp
    · simp [sum_unitConstBasis_mul, j₂.2.symm]
  · by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte] <;> rw [inner_windProd]
    · simp
    · simp [sum_unitConstBasis_mul, i₁.2]
  · rw [inner_windProd]; simp [sum_unitConstBasis_mul, Subtype.ext_iff]
  · rw [inner_windProd]; simp [sum_unitConstBasis_mul, j₂.2.symm]
  · by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte] <;> rw [inner_windProd]
    · simp
    · simp [sum_unitConstBasis_mul, j₁.2]
  · rw [inner_windProd]; simp [sum_unitConstBasis_mul, j₁.2]
  · rw [inner_windProd]
    simp only [zero_mul, zero_add, ite_mul, one_mul, sum_unitConstBasis_mul, Sum.inr.injEq,
      Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
    · subst hi hj; simp
    · have : j₁.1 ≠ j₂.1 := fun h ↦ hj (Subtype.ext h); simp [hi, hj, this]
    · simp [hi]
    · simp [hi]

private noncomputable def windmillBasis {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    OrthonormalBasis (WindmillIdx η μ hη hμ) ℝ
      (EuclideanSpace ℝ (Unit ⊕ Σ _ : Fin η, Fin (μ - 1))) :=
  OrthonormalBasis.mk (windmillVec_orthonormal hη hμ)
    ((windmillVec_orthonormal hη hμ).linearIndependent.span_eq_top_of_card_eq_finrank' (by
      have h1 : Fintype.card {i : Fin η // i ≠ ⟨0, hη⟩} = η - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have h2 : Fintype.card {j : Fin (μ - 1) // j ≠ ⟨0, by omega⟩} = μ - 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
      simp only [WindmillIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, mul_one, h1, h2, finrank_euclideanSpace, Fintype.card_sigma,
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
      zify [hη, show 1 ≤ μ by omega, show 2 ≤ μ by omega]; ring)).ge

private lemma windmillBasis_apply {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ)
    (s : WindmillIdx η μ hη hμ) :
    (windmillBasis hη hμ s : EuclideanSpace ℝ (Unit ⊕ Σ _ : Fin η, Fin (μ - 1))) =
      windmillVec hη hμ s :=
  congrFun (OrthonormalBasis.coe_mk (windmillVec_orthonormal hη hμ) _) s

private lemma charpoly_linComb_windmillGraph (α β : ℝ) {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    (α • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).adjMatrix ℝ +
        β • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).degMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (β * ((μ : ℝ) - 1) - α)) ^ (η * (μ - 2)) *
        (Polynomial.X - Polynomial.C (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2))) ^ (η - 1) *
        (Polynomial.X ^ 2 -
          Polynomial.C (β * ((μ : ℝ) - 1) * ((η : ℝ) + 1) + α * ((μ : ℝ) - 2)) * Polynomial.X +
          Polynomial.C ((η : ℝ) * ((μ : ℝ) - 1) *
            (β * (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2))) := by
  have hμ1 : 1 ≤ μ - 1 := by omega
  have hcast_mu : ((μ - 1 : ℕ) : ℝ) = (μ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hmu_gt : (0 : ℝ) < (μ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ μ from mod_cast hμ]
  let s := Real.sqrt ((η : ℝ) * ((μ : ℝ) - 1))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hprod_sqrt : Real.sqrt (η : ℝ) * Real.sqrt ((μ : ℝ) - 1) = s := by
    dsimp [s]; rw [← Real.sqrt_mul (Nat.cast_nonneg η)]
  have hsumH : ∑ i : Fin η, ⇑((unitConstBasis η hη).1 ⟨0, hη⟩) i = Real.sqrt (η : ℝ) :=
    sum_unitConstBasis_zero hη
  have hsumK : ∑ l : Fin (μ - 1), ⇑((unitConstBasis (μ - 1) hμ1).1 ⟨0, hμ1⟩) l =
      Real.sqrt ((μ : ℝ) - 1) := by simpa [hcast_mu] using sum_unitConstBasis_zero hμ1
  have hu1 : ∀ p : Σ _ : Fin η, Fin (μ - 1),
      ⇑((unitConstBasis η hη).1 ⟨0, hη⟩) p.1 * ⇑((unitConstBasis (μ - 1) hμ1).1 ⟨0, hμ1⟩) p.2 =
        1 / s := fun p ↦ by
    rw [unitConstBasis_zero_apply hη, unitConstBasis_zero_apply hμ1, hcast_mu,
      one_div_mul_one_div, hprod_sqrt]
  let M : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
    ![![β * (η : ℝ) * ((μ : ℝ) - 1), α * s], ![α * s, β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)]]
  let d : ({i : Fin η // i ≠ ⟨0, hη⟩} ⊕ (Fin η × {j : Fin (μ - 1) // j ≠ ⟨0, hμ1⟩})) → ℝ :=
    Sum.elim (fun _ ↦ β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) (fun _ ↦ β * ((μ : ℝ) - 1) - α)
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hterm : ∀ i', ⇑((unitConstBasis η hη).1 ⟨0, hη⟩) i' * Real.sqrt ((μ : ℝ) - 1) =
      ((μ : ℝ) - 1) * (1 / s) := fun i' ↦ by
    have h1 : (0 : ℝ) < Real.sqrt (η : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hη)
    have h2 : (0 : ℝ) < Real.sqrt ((μ : ℝ) - 1) := Real.sqrt_pos.mpr hmu_gt
    rw [unitConstBasis_zero_apply hη, one_div_mul_eq_div, ← hprod_sqrt]
    field_simp [h1.ne', h2.ne']; rw [Real.sq_sqrt hmu_gt.le]
  have hblock : ∀ (k : Unit) (j : Fin 2),
      (α • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).adjMatrix ℝ +
          β • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).degMatrix ℝ) *ᵥ
          ⇑(windmillBasis hη hμ (.inl (j, k))) =
        ∑ i : Fin 2, M k i j • ⇑(windmillBasis hη hμ (.inl (i, k))) := by
    rintro ⟨⟩ j
    rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj | hj
    · obtain rfl : j = 0 := Fin.ext hj
      rw [windmillBasis_apply, windmillVec, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        windmill_linComb_mulVec_windProd hμ]
      ext (_ | ⟨i', j'⟩) <;>
        simp [M, Fin.sum_univ_two, windmillBasis_apply, windmillVec, h01, windProd, hu1]
      field_simp [hs_pos.ne']
    · obtain rfl : j = 1 := Fin.ext hj
      rw [windmillBasis_apply, windmillVec, ite_eq_right_iff.mpr (fun h ↦ (h01 h).elim),
        windmill_linComb_mulVec_windProd hμ]
      ext (_ | ⟨i', j'⟩) <;>
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          windmillBasis_apply, windmillVec, ↓reduceIte, h01, windProd, Sum.elim_inl, Sum.elim_inr,
          hsumH, hsumK, hprod_sqrt, mul_zero, zero_add, add_zero, hu1]
      · simp
      · simp only [Pi.zero_apply, mul_zero, zero_add, hterm i']; ring
  have hdiag : ∀ t,
      (α • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).adjMatrix ℝ +
          β • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).degMatrix ℝ) *ᵥ
          ⇑(windmillBasis hη hμ (.inr t)) =
        d t • ⇑(windmillBasis hη hμ (.inr t)) := by
    rintro (i | ⟨i, j⟩)
    · rw [windmillBasis_apply, windmillVec, windmill_linComb_mulVec_windProd hμ]
      ext (_ | ⟨i', j'⟩)
      · simp [sum_unitConstBasis_ne_zero hη i.2, windProd]
      · simp only [Sum.elim_inr, hsumK, Pi.smul_apply, smul_eq_mul,
          windProd, WithLp.ofLp_toLp, d, Sum.elim_inl]
        rw [unitConstBasis_zero_apply hμ1, hcast_mu]
        field_simp [Real.sqrt_ne_zero'.mpr hmu_gt]; rw [Real.sq_sqrt hmu_gt.le]; ring
    · rw [windmillBasis_apply, windmillVec, windmill_linComb_mulVec_windProd hμ]
      ext (_ | ⟨i', j'⟩) <;> simp [sum_unitConstBasis_ne_zero hμ1 j.2, windProd, d]
  rw [charpoly_two_block_diag_of_orthonormalBasis _ (windmillBasis hη hμ) M d hblock hdiag,
    Fintype.prod_unique, charpoly_fin_two]
  have hs_sq : s ^ 2 = (η : ℝ) * ((μ : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have htr : M () 0 0 + M () 1 1 =
      β * ((μ : ℝ) - 1) * ((η : ℝ) + 1) + α * ((μ : ℝ) - 2) := by
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hdet : M () 0 0 * M () 1 1 - M () 0 1 * M () 1 0 =
      (η : ℝ) * ((μ : ℝ) - 1) * (β * (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2) := by
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -α ^ 2 * hs_sq
  rw [htr, hdet, Fintype.prod_sum_type, Fintype.prod_prod_type]
  have h1 : Fintype.card {i : Fin η // i ≠ ⟨0, hη⟩} = η - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have h2 : Fintype.card {j : Fin (μ - 1) // j ≠ ⟨0, hμ1⟩} = μ - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
  simp only [d, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, h1, h2,
    Fintype.card_fin, ← pow_mul]
  rw [mul_comm (μ - 2) η]; ring

/-- Characteristic polynomial of
`c • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).lapMatrix ℝ` for `1 ≤ η` and `2 ≤ μ`. -/
theorem charpoly_smul_lapMatrix_windmillGraph (c : ℝ) {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    (c • (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (c * ((η : ℝ) * (μ : ℝ) - (η : ℝ) + 1))) *
        (Polynomial.X - Polynomial.C c) ^ (η - 1) *
        (Polynomial.X - Polynomial.C (c * (μ : ℝ))) ^ (η * (μ - 2)) := by
  rw [smul_lapMatrix_eq, charpoly_linComb_windmillGraph (-c) c hη hμ,
    show c * ((μ : ℝ) - 1) - (-c) = c * (μ : ℝ) by ring,
    show c * ((μ : ℝ) - 1) + (-c) * ((μ : ℝ) - 2) = c by ring,
    show c * ((μ : ℝ) - 1) * ((η : ℝ) + 1) + (-c) * ((μ : ℝ) - 2) =
      c * ((η : ℝ) * (μ : ℝ) - (η : ℝ) + 1) by ring,
    show (η : ℝ) * ((μ : ℝ) - 1) * (c * c - (-c) ^ 2) = 0 by ring, map_zero, add_zero]
  ring

/-- Characteristic polynomial of
`(generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).lapMatrix ℝ` for `1 ≤ η` and `2 ≤ μ`. -/
theorem charpoly_lapMatrix_windmillGraph {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    ((generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C ((η : ℝ) * (μ : ℝ) - (η : ℝ) + 1)) *
        (Polynomial.X - Polynomial.C 1) ^ (η - 1) *
        (Polynomial.X - Polynomial.C (μ : ℝ)) ^ (η * (μ - 2)) := by
  simpa using charpoly_smul_lapMatrix_windmillGraph 1 hη hμ

/-- Characteristic polynomial of
`genSignlessLapMatrix (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)) r ℝ` for `1 ≤ η` and
`2 ≤ μ`. -/
theorem charpoly_genSignlessLapMatrix_windmillGraph {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) (r : ℕ) :
    (genSignlessLapMatrix (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)) r ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r : ℝ) * ((μ : ℝ) - 1) - 1)) ^ (η * (μ - 2)) *
        (Polynomial.X - Polynomial.C ((r : ℝ) * ((μ : ℝ) - 1) + (μ : ℝ) - 2)) ^ (η - 1) *
        (Polynomial.X ^ 2 -
          Polynomial.C ((r : ℝ) * ((μ : ℝ) - 1) * ((η : ℝ) + 1) + (μ : ℝ) - 2) * Polynomial.X +
          Polynomial.C ((η : ℝ) * ((μ : ℝ) - 1) *
            ((r : ℝ) * ((r : ℝ) * ((μ : ℝ) - 1) + (μ : ℝ) - 2) - 1))) := by
  rw [genSignlessLapMatrix_def,
    ← one_smul ℝ ((generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).adjMatrix ℝ),
    charpoly_linComb_windmillGraph 1 (r : ℝ) hη hμ]
  simp only [one_mul, one_pow, add_sub_assoc]

/-- Theorem `thm:SpecW(n,u)` (`main.tex:736-783`): full characteristic polynomial factorization of
`(W.tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ` where
`W = generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)` for `1 ≤ η`, `2 ≤ μ`, and `1 ≤ m`. -/
theorem charpoly_lapMatrix_windmillGraph_tensorProd_top {η μ m : ℕ}
    (hη : 1 ≤ η) (hμ : 2 ≤ μ) (hm : 1 ≤ m) :
    (((generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).tensorProd
        (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ).charpoly =
      Polynomial.X *
        (Polynomial.X - Polynomial.C ((m : ℝ) - 1)) ^ (η - 1) *
        (Polynomial.X - Polynomial.C ((μ : ℝ) * ((m : ℝ) - 1))) ^ (η * (μ - 2)) *
        (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * ((η : ℝ) * (μ : ℝ) - (η : ℝ) + 1))) *
        (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * ((μ : ℝ) - 1) - 1)) ^
          ((m - 1) * (η * (μ - 2))) *
        (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * ((μ : ℝ) - 1) + (μ : ℝ) - 2)) ^
          ((m - 1) * (η - 1)) *
        (Polynomial.X ^ 2 -
          Polynomial.C (((m : ℝ) - 1) * ((μ : ℝ) - 1) * ((η : ℝ) + 1) + (μ : ℝ) - 2) *
            Polynomial.X +
          Polynomial.C ((η : ℝ) * ((μ : ℝ) - 1) *
            (((m : ℝ) - 1) * (((m : ℝ) - 1) * ((μ : ℝ) - 1) + (μ : ℝ) - 2) - 1))) ^ (m - 1) := by
  have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [charpoly_lapMatrix_tensorProd_top (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)) hm,
    charpoly_smul_lapMatrix_windmillGraph ((m : ℝ) - 1) hη hμ,
    charpoly_genSignlessLapMatrix_windmillGraph hη hμ (m - 1), hmcast]
  simp only [mul_pow, ← pow_mul]
  rw [mul_comm (η * (μ - 2)) (m - 1), mul_comm (η - 1) (m - 1),
    mul_comm ((m : ℝ) - 1) (μ : ℝ)]; ring

/-- Direct spectral proof of `a(W(η, μ) × K_m) = m - 1` (`main.tex:785`) from `thm:SpecW(n,u)`
for `2 ≤ η`, `3 ≤ μ`, and `2 ≤ m`. -/
theorem algebraicConnectivity_windmillGraph_tensorProd_top {η μ m : ℕ}
    (hη : 2 ≤ η) (hμ : 3 ≤ μ) (hm : 2 ≤ m) :
    ((generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).tensorProd
        (⊤ : SimpleGraph (Fin m))).algebraicConnectivity =
      (m : ℝ) - 1 := by
  set W := generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)
  set G := W.tensorProd (⊤ : SimpleGraph (Fin m))
  have : Nonempty (Fin η) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (μ - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Unit ⊕ Σ _ : Fin η, Fin (μ - 1)) :=
    ⟨⟨.inl (), .inr ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, by simp⟩⟩
  have hnb : ¬ W.IsBipartite := by
    let i0 : Fin η := ⟨0, by omega⟩; let j0 : Fin (μ - 1) := ⟨0, by omega⟩
    let j1 : Fin (μ - 1) := ⟨1, by omega⟩
    exact not_isBipartite_of_triangle
      (generalizedCompleteGraph_adj_inl_inr (fun _ : Fin η ↦ μ - 1) () ⟨i0, j0⟩)
      ((generalizedCompleteGraph_adj_inr_inr (fun _ : Fin η ↦ μ - 1) ⟨i0, j0⟩ ⟨i0, j1⟩).mpr
        ⟨rfl, fun h ↦ by simp [j0, j1] at h⟩)
      (generalizedCompleteGraph_adj_inl_inr (fun _ : Fin η ↦ μ - 1) () ⟨i0, j1⟩)
  have hconn : G.Connected := (algebraicConnectivity_pos_iff_connected G).mp
    ((algebraicConnectivity_tensorProd_top_pos_iff W hm).mpr
      ⟨.of_isUniversal (isUniversal_generalizedCompleteGraph_inl _ ()), Or.inr hnb⟩)
  have hchar := charpoly_lapMatrix_windmillGraph_tensorProd_top
    (by omega : 1 ≤ η) (by omega : 2 ≤ μ) (by omega : 1 ≤ m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hη2 : (2 : ℝ) ≤ η := by exact_mod_cast hη
  have hμ3 : (3 : ℝ) ≤ μ := by exact_mod_cast hμ
  refine algebraicConnectivity_eq_of_charpoly_roots G hconn (by linarith) ?_
    fun r hr_pos hr_eval ↦ ?_
  · rw [hchar]; simp [zero_pow (by omega : η - 1 ≠ 0)]
  · change (G.lapMatrix ℝ).charpoly.eval r = 0 at hr_eval
    rw [hchar] at hr_eval
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hr_eval
    rcases hr_eval with (((((h0 | hm1) | hμm) | hbig) | hq1) | hq2) | hquad
    · exact False.elim (hr_pos.ne' h0)
    · have := (pow_eq_zero_iff (by omega : η - 1 ≠ 0)).mp hm1; linarith
    · have := (pow_eq_zero_iff (Nat.mul_ne_zero (by omega) (by omega : μ - 2 ≠ 0))).mp hμm
      nlinarith
    · have : (5 : ℝ) ≤ (η : ℝ) * (μ : ℝ) - (η : ℝ) + 1 := by nlinarith
      nlinarith
    · have hnz : (m - 1) * (η * (μ - 2)) ≠ 0 :=
        Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) (by omega))
      have := (pow_eq_zero_iff hnz).mp hq1; nlinarith
    · have := (pow_eq_zero_iff (Nat.mul_ne_zero (by omega : m - 1 ≠ 0) (by omega : η - 1 ≠ 0))).mp
        hq2; nlinarith
    · have hq := (pow_eq_zero_iff (by omega : m - 1 ≠ 0)).mp hquad
      by_contra! hlt
      let x : ℝ := (m : ℝ) - 1
      let B : ℝ := x * ((μ : ℝ) - 1) * ((η : ℝ) + 1) + (μ : ℝ) - 2
      let C : ℝ := (η : ℝ) * ((μ : ℝ) - 1) * (x * (x * ((μ : ℝ) - 1) + (μ : ℝ) - 2) - 1)
      have hBx : 2 * x < B := by
        have h1 : (6 : ℝ) ≤ ((μ : ℝ) - 1) * ((η : ℝ) + 1) := by nlinarith
        dsimp [B, x]; nlinarith
      have hpx : 0 < x ^ 2 - B * x + C := by
        have hid : x ^ 2 - B * x + C =
            ((η : ℝ) * ((μ : ℝ) - 1) - 1) * (x ^ 2 + x) * ((μ : ℝ) - 2) -
              (η : ℝ) * ((μ : ℝ) - 1) := by dsimp [B, C]; ring
        have hnu : 4 ≤ (η : ℝ) * ((μ : ℝ) - 1) := by nlinarith
        have hxx : 2 ≤ x ^ 2 + x := by dsimp [x]; nlinarith
        have hA : 2 * ((η : ℝ) * ((μ : ℝ) - 1) - 1) ≤
            ((η : ℝ) * ((μ : ℝ) - 1) - 1) * (x ^ 2 + x) := by nlinarith
        have hB' : 2 * ((η : ℝ) * ((μ : ℝ) - 1) - 1) ≤
            ((η : ℝ) * ((μ : ℝ) - 1) - 1) * (x ^ 2 + x) * ((μ : ℝ) - 2) := by nlinarith
        linarith
      have hpos_q := eval_quad_pos_of_le hBx hpx hlt.le
      dsimp [B, C, x] at hpos_q; linarith

end WindmillSpectrum

/-! ### 3. Extended Windmill Spectrum and `thm:specW'(n,u)` -/

section ExtendedWindmillSpectrum

private noncomputable def extProd {η μ : ℕ} (w : Fin η → ℝ) (z : Fin μ → ℝ) :
    EuclideanSpace ℝ (Fin η × Fin μ) :=
  WithLp.toLp 2 fun p : Fin η × Fin μ ↦ w p.1 * z p.2

private lemma inner_extProd {η μ : ℕ} (w₁ w₂ : Fin η → ℝ) (z₁ z₂ : Fin μ → ℝ) :
    ⟪extProd w₁ z₁, extProd w₂ z₂⟫_ℝ = (∑ i : Fin η, w₁ i * w₂ i) * (∑ k : Fin μ, z₁ k * z₂ k) := by
  simp only [extProd, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma extendedWindmill_linComb_mulVec_extProd {η μ : ℕ} (hη : 1 ≤ η) (hμ : 1 ≤ μ)
    (α β : ℝ) (w : Fin η → ℝ) (z : Fin μ → ℝ) :
    (α • (extendedWindmillGraph η μ).adjMatrix ℝ +
        β • (extendedWindmillGraph η μ).degMatrix ℝ) *ᵥ ⇑(extProd w z) =
      fun p : Fin η × Fin μ ↦
        if p.2.1 = 0 then
          (β * ((η : ℝ) + (μ : ℝ) - 2) - 2 * α) * (w p.1 * z p.2) +
            α * (w p.1 * (∑ l : Fin μ, z l)) + α * ((∑ a : Fin η, w a) * z p.2)
        else
          (β * ((μ : ℝ) - 1) - α) * (w p.1 * z p.2) + α * (w p.1 * (∑ l : Fin μ, z l)) := by
  have hcast_eta : ((η - 1 : ℕ) : ℝ) = (η : ℝ) - 1 := by rw [Nat.cast_sub hη, Nat.cast_one]
  have hcast_mu : ((μ - 1 : ℕ) : ℝ) = (μ : ℝ) - 1 := by rw [Nat.cast_sub hμ, Nat.cast_one]
  have hnb0 : ∀ i : Fin η, (extendedWindmillGraph η μ).neighborFinset (i, ⟨0, hμ⟩) =
      ((Finset.univ.erase ⟨0, hμ⟩).image (fun l : Fin μ ↦ (i, l))) ∪
        ((Finset.univ.erase i).image (fun i' : Fin η ↦ (i', ⟨0, hμ⟩))) := fun i ↦ by
    ext ⟨i', k'⟩
    simp only [mem_neighborFinset, extendedWindmillGraph_adj, Finset.mem_union, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, -, h3⟩)
      · exact Or.inl ⟨k', h2.symm, h1, rfl⟩
      · exact Or.inr ⟨i', h1.symm, rfl, Fin.ext h3.symm⟩
    · rintro (⟨l, hl, h1, rfl⟩ | ⟨a, ha, rfl, hk⟩)
      · exact Or.inl ⟨h1, hl.symm⟩
      · exact Or.inr ⟨ha.symm, trivial, congrArg Fin.val hk.symm⟩
  have hnb1 : ∀ (i : Fin η) {k : Fin μ}, k.1 ≠ 0 →
      (extendedWindmillGraph η μ).neighborFinset (i, k) =
        (Finset.univ.erase k).image (fun l : Fin μ ↦ (i, l)) := fun i {k} hk ↦ by
    ext ⟨i', k'⟩
    simp only [mem_neighborFinset, extendedWindmillGraph_adj, hk, false_and, and_false, or_false,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k', h2.symm, h1, rfl⟩,
      fun ⟨_, hl, h1, h2⟩ ↦ ⟨h1, h2 ▸ hl.symm⟩⟩
  ext ⟨i, k⟩; rw [adj_add_deg_mulVec_apply]
  by_cases hk : k.1 = 0
  · obtain rfl : k = ⟨0, hμ⟩ := Fin.ext hk
    have hdisj : Disjoint ((Finset.univ.erase ⟨0, hμ⟩).image (fun l : Fin μ ↦ (i, l)))
        ((Finset.univ.erase i).image (fun i' : Fin η ↦ (i', ⟨0, hμ⟩))) := by
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hp₁ hp₂
      rcases hp₁ with ⟨l, hl, rfl⟩; rcases hp₂ with ⟨a, _, ha⟩
      exact hl (congrArg Prod.snd ha.symm)
    have hdeg : (extendedWindmillGraph η μ).degree (i, ⟨0, hμ⟩) = (μ - 1) + (η - 1) := by
      rw [← card_neighborFinset_eq_degree, hnb0, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    rw [hdeg, hnb0, Finset.sum_union hdisj,
      Finset.sum_image (by intro _ _ _ _ h; simpa using h),
      Finset.sum_image (by intro _ _ _ _ h; simpa using h)]
    have hsz := Finset.add_sum_erase Finset.univ (fun l : Fin μ ↦ w i * z l)
      (Finset.mem_univ ⟨0, hμ⟩)
    have hsw := Finset.add_sum_erase Finset.univ (fun a : Fin η ↦ w a * z ⟨0, hμ⟩)
      (Finset.mem_univ i)
    have h1 : ∑ x ∈ Finset.univ.erase ⟨0, hμ⟩, w i * z x =
        w i * (∑ l : Fin μ, z l) - w i * z ⟨0, hμ⟩ := by rw [Finset.mul_sum]; linarith
    have h2 : ∑ x ∈ Finset.univ.erase i, w x * z ⟨0, hμ⟩ =
        (∑ a : Fin η, w a) * z ⟨0, hμ⟩ - w i * z ⟨0, hμ⟩ := by rw [Finset.sum_mul]; linarith
    simp only [extProd, WithLp.ofLp_toLp, Nat.cast_add, hcast_mu, hcast_eta, ↓reduceIte, h1, h2]
    ring
  · have hdeg : (extendedWindmillGraph η μ).degree (i, k) = μ - 1 := by
      rw [← card_neighborFinset_eq_degree, hnb1 i hk,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hdeg, hnb1 i hk, Finset.sum_image (by intro _ _ _ _ h; simpa using h)]
    have hsz := Finset.add_sum_erase Finset.univ (fun l : Fin μ ↦ w i * z l) (Finset.mem_univ k)
    have h1 : ∑ x ∈ Finset.univ.erase k, w i * z x = w i * (∑ l : Fin μ, z l) - w i * z k := by
      rw [Finset.mul_sum]; linarith
    simp only [extProd, WithLp.ofLp_toLp, hcast_mu, hk, ↓reduceIte, h1]; ring

private lemma sum_fin_eq_zero_add_tail {μ : ℕ} (hμ : 1 ≤ μ) (f : Fin μ → ℝ) :
    ∑ x : Fin μ, f x = f ⟨0, hμ⟩ + ∑ j : Fin (μ - 1), f ⟨j.1 + 1, by omega⟩ := by
  let e : Unit ⊕ Fin (μ - 1) ≃ Fin μ :=
    { toFun := Sum.elim (fun _ ↦ ⟨0, hμ⟩) (fun j ↦ ⟨j.1 + 1, by omega⟩)
      invFun := fun x ↦ if hx : x.1 = 0 then .inl () else .inr ⟨x.1 - 1, by omega⟩
      left_inv := by rintro (⟨⟩ | j) <;> simp
      right_inv := fun x ↦ by
        by_cases hx : x.1 = 0
        · simp [hx, Fin.ext_iff]
        · simp [hx, Fin.ext_iff]; omega }
  rw [(Fintype.sum_equiv e (fun s ↦ f (e s)) f (fun _ ↦ rfl)).symm, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton]; rfl

private def extZ0 (μ : ℕ) : Fin μ → ℝ := fun x ↦ if x.1 = 0 then 1 else 0

private noncomputable def extZTail {μ : ℕ} (hμ : 2 ≤ μ) (j : Fin (μ - 1)) : Fin μ → ℝ :=
  fun x ↦ if hx : x.1 = 0 then 0 else
    ((unitConstBasis (μ - 1) (by omega)).1 j : EuclideanSpace ℝ (Fin (μ - 1))) ⟨x.1 - 1, by omega⟩

private lemma extZTail_apply_zero {μ : ℕ} (hμ : 2 ≤ μ) (j : Fin (μ - 1)) {x : Fin μ}
    (hx : x.1 = 0) : extZTail hμ j x = 0 := by simp [extZTail, hx]

private lemma extZTail_zero_apply {μ : ℕ} (hμ : 2 ≤ μ) {x : Fin μ} (hx : x.1 ≠ 0) :
    extZTail hμ ⟨0, by omega⟩ x = 1 / Real.sqrt ((μ : ℝ) - 1) := by
  have hcast : ((μ - 1 : ℕ) : ℝ) = (μ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [extZTail, hx, ↓reduceDIte, unitConstBasis_zero_apply, hcast]

private lemma sum_extZTail_zero {μ : ℕ} (hμ : 2 ≤ μ) :
    ∑ x : Fin μ, extZTail hμ ⟨0, by omega⟩ x = Real.sqrt ((μ : ℝ) - 1) := by
  have hcast : ((μ - 1 : ℕ) : ℝ) = (μ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [sum_fin_eq_zero_add_tail (by omega : 1 ≤ μ)]
  simp only [extZTail, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add,
    Nat.add_sub_cancel, Fin.eta]
  simpa [hcast] using sum_unitConstBasis_zero (by omega : 1 ≤ μ - 1)

private lemma sum_extZTail_ne_zero {μ : ℕ} (hμ : 2 ≤ μ) {j : Fin (μ - 1)}
    (hj : j ≠ ⟨0, by omega⟩) : ∑ x : Fin μ, extZTail hμ j x = 0 := by
  rw [sum_fin_eq_zero_add_tail (by omega : 1 ≤ μ)]
  simp only [extZTail, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add,
    Nat.add_sub_cancel, Fin.eta]
  exact sum_unitConstBasis_ne_zero (by omega : 1 ≤ μ - 1) hj

private abbrev ExtWindmillIdx (η μ : ℕ) (hμ : 2 ≤ μ) : Type :=
  (Fin 2 × Fin η) ⊕ (Fin η × {j : Fin (μ - 1) // j ≠ ⟨0, by omega⟩})

private noncomputable def extWindmillVec {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    ExtWindmillIdx η μ hμ → EuclideanSpace ℝ (Fin η × Fin μ)
  | .inl (j, i) => extProd ⇑((unitConstBasis η hη).1 i)
      (if j = 0 then extZ0 μ else extZTail hμ ⟨0, by omega⟩)
  | .inr (i, j) => extProd ⇑((unitConstBasis η hη).1 i) (extZTail hμ j.1)

private lemma extWindmillVec_orthonormal {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    Orthonormal ℝ (extWindmillVec hη hμ) := by
  classical
  have hμ1 : 1 ≤ μ - 1 := by omega
  have h00 : ∑ x : Fin μ, extZ0 μ x * extZ0 μ x = 1 := by
    rw [sum_fin_eq_zero_add_tail (by omega : 1 ≤ μ)]; simp [extZ0]
  have h0t : ∀ j : Fin (μ - 1), ∑ x : Fin μ, extZ0 μ x * extZTail hμ j x = 0 := fun j ↦ by
    rw [sum_fin_eq_zero_add_tail (by omega : 1 ≤ μ)]; simp [extZ0, extZTail]
  have ht0 : ∀ j : Fin (μ - 1), ∑ x : Fin μ, extZTail hμ j x * extZ0 μ x = 0 := fun j ↦ by
    rw [sum_fin_eq_zero_add_tail (by omega : 1 ≤ μ)]; simp [extZ0, extZTail]
  have htt : ∀ j₁ j₂ : Fin (μ - 1),
      ∑ x : Fin μ, extZTail hμ j₁ x * extZTail hμ j₂ x = if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
    rw [sum_fin_eq_zero_add_tail (by omega : 1 ≤ μ)]
    simp only [extZTail, ↓reduceDIte, mul_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      zero_add, Nat.add_sub_cancel, Fin.eta]
    exact sum_unitConstBasis_mul hμ1 j₁ j₂
  rw [orthonormal_iff_ite]
  rintro (⟨a, i₁⟩ | ⟨i₁, j₁⟩) (⟨b, i₂⟩ | ⟨i₂, j₂⟩) <;> dsimp only [extWindmillVec] <;>
    rw [inner_extProd]
  · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, ↓reduceIte]
    · simp [sum_unitConstBasis_mul, h00]
    · simp [h0t, Ne.symm hb]
    · simp [ht0, ha]
    · simp [show a = b by omega, sum_unitConstBasis_mul, htt]
  · by_cases ha : a = 0 <;> simp only [ha, ↓reduceIte] <;> [simp [h0t]; simp [htt, j₂.2.symm]]
  · by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte] <;> [simp [ht0]; simp [htt, j₁.2]]
  · simp only [sum_unitConstBasis_mul, htt, Sum.inr.injEq, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
    · subst hi hj; simp
    · have : j₁.1 ≠ j₂.1 := fun h ↦ hj (Subtype.ext h); simp [hi, hj, this]
    · simp [hi]
    · simp [hi]

private noncomputable def extWindmillBasis {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    OrthonormalBasis (ExtWindmillIdx η μ hμ) ℝ (EuclideanSpace ℝ (Fin η × Fin μ)) :=
  OrthonormalBasis.mk (extWindmillVec_orthonormal hη hμ)
    ((extWindmillVec_orthonormal hη hμ).linearIndependent.span_eq_top_of_card_eq_finrank' (by
      have h2 : Fintype.card {j : Fin (μ - 1) // j ≠ ⟨0, by omega⟩} = μ - 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
      simp only [ExtWindmillIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h2,
        finrank_euclideanSpace]
      calc 2 * η + η * (μ - 2) = η * 2 + η * (μ - 2) := by ring
        _ = η * (2 + (μ - 2)) := by rw [← mul_add]
        _ = η * μ := by rw [show 2 + (μ - 2) = μ by omega])).ge

private lemma extWindmillBasis_apply {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ)
    (s : ExtWindmillIdx η μ hμ) :
    (extWindmillBasis hη hμ s : EuclideanSpace ℝ (Fin η × Fin μ)) = extWindmillVec hη hμ s :=
  congrFun (OrthonormalBasis.coe_mk (extWindmillVec_orthonormal hη hμ) _) s

private noncomputable def extWindmillBlockMat (η μ : ℕ) (hη : 1 ≤ η) (α β : ℝ) :
    Fin η → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
  let s := Real.sqrt ((μ : ℝ) - 1)
  let d := β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)
  if i = ⟨0, hη⟩ then ![![β * ((η : ℝ) + (μ : ℝ) - 2) + α * ((η : ℝ) - 1), α * s], ![α * s, d]]
  else ![![β * ((η : ℝ) + (μ : ℝ) - 2) - α, α * s], ![α * s, d]]

private lemma extWindmill_linComb_mulVec_inl {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) (α β : ℝ)
    (k : Fin η) (j : Fin 2) :
    (α • (extendedWindmillGraph η μ).adjMatrix ℝ +
        β • (extendedWindmillGraph η μ).degMatrix ℝ) *ᵥ
        ⇑(extWindmillBasis hη hμ (.inl (j, k))) =
      ∑ i : Fin 2,
        extWindmillBlockMat η μ hη α β k i j • ⇑(extWindmillBasis hη hμ (.inl (i, k))) := by
  let s := Real.sqrt ((μ : ℝ) - 1)
  let d := β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)
  have hmu_gt : (0 : ℝ) < (μ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
    linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hmu_gt
  have hs_sq : s ^ 2 = (μ : ℝ) - 1 := Real.sq_sqrt hmu_gt.le
  have hsum_z0 : ∑ l : Fin μ, extZ0 μ l = 1 := by
    rw [sum_fin_eq_zero_add_tail (by omega : 1 ≤ μ)]; simp [extZ0]
  have hsum_z1 : ∑ l : Fin μ, extZTail hμ ⟨0, by omega⟩ l = s := sum_extZTail_zero hμ
  have hsum_w : ∑ a : Fin η, ⇑((unitConstBasis η hη).1 k) a =
      if k = ⟨0, hη⟩ then Real.sqrt (η : ℝ) else 0 := by
    by_cases hk : k = ⟨0, hη⟩
    · subst hk; simp [sum_unitConstBasis_zero hη]
    · simp [hk, sum_unitConstBasis_ne_zero hη hk]
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj | hj
  · obtain rfl : j = 0 := Fin.ext hj
    rw [extWindmillBasis_apply, extWindmillVec, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      extendedWindmill_linComb_mulVec_extProd hη (by omega : 1 ≤ μ)]
    ext ⟨a, l⟩
    simp only [Fin.sum_univ_two, Fin.isValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      extWindmillBasis_apply, extWindmillVec, ↓reduceIte, h01, extProd, WithLp.ofLp_toLp,
      hsum_z0, hsum_w]
    by_cases hl : l.1 = 0 <;> rcases eq_or_ne k ⟨0, hη⟩ with rfl | hk
    · have hsub : Real.sqrt (η : ℝ) = (η : ℝ) * ⇑((unitConstBasis η hη).1 ⟨0, hη⟩) a := by
        rw [unitConstBasis_zero_apply hη a, mul_one_div,
          eq_div_iff (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hη)),
          Real.mul_self_sqrt (Nat.cast_nonneg η)]
      simp only [hl, ↓reduceIte, extZ0, extZTail_apply_zero hμ _ hl, mul_zero, add_zero, mul_one,
        extWindmillBlockMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination α * hsub
    · simp only [hl, hk, ↓reduceIte, extZ0, extZTail_apply_zero hμ _ hl, mul_zero, add_zero,
        mul_one, extWindmillBlockMat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    · simp only [hl, ↓reduceIte, extZ0, extZTail_zero_apply hμ hl, mul_zero,
        extWindmillBlockMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hs_ne : Real.sqrt ((μ : ℝ) - 1) ≠ 0 := hs_pos.ne'
      field_simp [hs_ne]
    · simp only [hl, hk, ↓reduceIte, extZ0, extZTail_zero_apply hμ hl, mul_zero,
        extWindmillBlockMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hs_ne : Real.sqrt ((μ : ℝ) - 1) ≠ 0 := hs_pos.ne'
      field_simp [hs_ne]
  · obtain rfl : j = 1 := Fin.ext hj
    rw [extWindmillBasis_apply, extWindmillVec, ite_eq_right_iff.mpr (fun h ↦ (h01 h).elim),
      extendedWindmill_linComb_mulVec_extProd hη (by omega : 1 ≤ μ)]
    ext ⟨a, l⟩
    simp only [Fin.sum_univ_two, Fin.isValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      extWindmillBasis_apply, extWindmillVec, ↓reduceIte, h01, extProd, WithLp.ofLp_toLp,
      hsum_z1, hsum_w]
    by_cases hl : l.1 = 0
    · rcases eq_or_ne k ⟨0, hη⟩ with rfl | hk
      · simp [hl, extWindmillBlockMat, extZ0, extZTail_apply_zero hμ _ hl]; ring
      · simp [hl, hk, extWindmillBlockMat, extZ0, extZTail_apply_zero hμ _ hl]; ring
    · have ht := extZTail_zero_apply hμ hl
      have hcalc : (β * ((μ : ℝ) - 1) - α) * (1 / s) + α * s = d * (1 / s) := by
        dsimp [d]; field_simp [hs_pos.ne']; linear_combination α * hs_sq
      rcases eq_or_ne k ⟨0, hη⟩ with rfl | hk
      · simp only [hl, ↓reduceIte, extWindmillBlockMat, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, extZ0, ht, mul_zero, zero_add]
        linear_combination ⇑((unitConstBasis η hη).1 ⟨0, hη⟩) a * hcalc
      · simp only [hl, hk, ↓reduceIte, extWindmillBlockMat, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, extZ0, ht, mul_zero, zero_add]
        linear_combination ⇑((unitConstBasis η hη).1 k) a * hcalc

private lemma extWindmill_linComb_mulVec_inr {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) (α β : ℝ)
    (t : Fin η × {j : Fin (μ - 1) // j ≠ ⟨0, by omega⟩}) :
    (α • (extendedWindmillGraph η μ).adjMatrix ℝ +
        β • (extendedWindmillGraph η μ).degMatrix ℝ) *ᵥ
        ⇑(extWindmillBasis hη hμ (.inr t)) =
      (β * ((μ : ℝ) - 1) - α) • ⇑(extWindmillBasis hη hμ (.inr t)) := by
  rcases t with ⟨i, j⟩
  rw [extWindmillBasis_apply, extWindmillVec,
    extendedWindmill_linComb_mulVec_extProd hη (by omega : 1 ≤ μ)]
  ext ⟨a, l⟩
  rw [sum_extZTail_ne_zero hμ j.2]
  by_cases hl : l.1 = 0
  · simp only [hl, ↓reduceIte, Pi.smul_apply, smul_eq_mul, extProd, WithLp.ofLp_toLp,
      extZTail_apply_zero hμ j.1 hl, mul_zero, add_zero]
  · simp [hl, extProd]

private lemma extWindmillBlockMat_charpoly_zero {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) (α β : ℝ) :
    (extWindmillBlockMat η μ hη α β ⟨0, hη⟩).charpoly =
      Polynomial.X ^ 2 -
        Polynomial.C (β * ((η : ℝ) + (μ : ℝ) - 2) + β * ((μ : ℝ) - 1) +
          α * ((η : ℝ) + (μ : ℝ) - 3)) * Polynomial.X +
        Polynomial.C ((β * ((η : ℝ) + (μ : ℝ) - 2) + α * ((η : ℝ) - 1)) *
          (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2 * ((μ : ℝ) - 1)) := by
  have hmu_gt : (0 : ℝ) < (μ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
    linarith
  have hs_sq : Real.sqrt ((μ : ℝ) - 1) ^ 2 = (μ : ℝ) - 1 := Real.sq_sqrt hmu_gt.le
  rw [charpoly_fin_two]
  have htr : extWindmillBlockMat η μ hη α β ⟨0, hη⟩ 0 0 +
      extWindmillBlockMat η μ hη α β ⟨0, hη⟩ 1 1 =
      β * ((η : ℝ) + (μ : ℝ) - 2) + β * ((μ : ℝ) - 1) + α * ((η : ℝ) + (μ : ℝ) - 3) := by
    simp only [extWindmillBlockMat, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hdet : extWindmillBlockMat η μ hη α β ⟨0, hη⟩ 0 0 *
        extWindmillBlockMat η μ hη α β ⟨0, hη⟩ 1 1 -
      extWindmillBlockMat η μ hη α β ⟨0, hη⟩ 0 1 *
        extWindmillBlockMat η μ hη α β ⟨0, hη⟩ 1 0 =
      (β * ((η : ℝ) + (μ : ℝ) - 2) + α * ((η : ℝ) - 1)) *
        (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2 * ((μ : ℝ) - 1) := by
    simp only [extWindmillBlockMat, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination -α ^ 2 * hs_sq
  rw [htr, hdet]

private lemma extWindmillBlockMat_charpoly_ne {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) (α β : ℝ)
    {i : Fin η} (hi : i ≠ ⟨0, hη⟩) :
    (extWindmillBlockMat η μ hη α β i).charpoly =
      Polynomial.X ^ 2 -
        Polynomial.C (β * ((η : ℝ) + (μ : ℝ) - 2) + β * ((μ : ℝ) - 1) +
          α * ((μ : ℝ) - 3)) * Polynomial.X +
        Polynomial.C ((β * ((η : ℝ) + (μ : ℝ) - 2) - α) *
          (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2 * ((μ : ℝ) - 1)) := by
  have hmu_gt : (0 : ℝ) < (μ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
    linarith
  have hs_sq : Real.sqrt ((μ : ℝ) - 1) ^ 2 = (μ : ℝ) - 1 := Real.sq_sqrt hmu_gt.le
  rw [charpoly_fin_two]
  have htr : extWindmillBlockMat η μ hη α β i 0 0 + extWindmillBlockMat η μ hη α β i 1 1 =
      β * ((η : ℝ) + (μ : ℝ) - 2) + β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 3) := by
    simp only [extWindmillBlockMat, hi, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hdet : extWindmillBlockMat η μ hη α β i 0 0 * extWindmillBlockMat η μ hη α β i 1 1 -
      extWindmillBlockMat η μ hη α β i 0 1 * extWindmillBlockMat η μ hη α β i 1 0 =
      (β * ((η : ℝ) + (μ : ℝ) - 2) - α) *
        (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2 * ((μ : ℝ) - 1) := by
    simp only [extWindmillBlockMat, hi, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination -α ^ 2 * hs_sq
  rw [htr, hdet]

private lemma charpoly_linComb_extendedWindmillGraph (α β : ℝ) {η μ : ℕ}
    (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    (α • (extendedWindmillGraph η μ).adjMatrix ℝ +
        β • (extendedWindmillGraph η μ).degMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (β * ((μ : ℝ) - 1) - α)) ^ (η * (μ - 2)) *
        (Polynomial.X ^ 2 -
          Polynomial.C (β * ((η : ℝ) + (μ : ℝ) - 2) + β * ((μ : ℝ) - 1) +
            α * ((μ : ℝ) - 3)) * Polynomial.X +
          Polynomial.C ((β * ((η : ℝ) + (μ : ℝ) - 2) - α) *
            (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2 * ((μ : ℝ) - 1))) ^ (η - 1) *
        (Polynomial.X ^ 2 -
          Polynomial.C (β * ((η : ℝ) + (μ : ℝ) - 2) + β * ((μ : ℝ) - 1) +
            α * ((η : ℝ) + (μ : ℝ) - 3)) * Polynomial.X +
          Polynomial.C ((β * ((η : ℝ) + (μ : ℝ) - 2) + α * ((η : ℝ) - 1)) *
            (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2 * ((μ : ℝ) - 1))) := by
  have hchar := charpoly_two_block_diag_of_orthonormalBasis
    (α • (extendedWindmillGraph η μ).adjMatrix ℝ + β • (extendedWindmillGraph η μ).degMatrix ℝ)
    (extWindmillBasis hη hμ) (extWindmillBlockMat η μ hη α β)
    (fun _ ↦ β * ((μ : ℝ) - 1) - α)
    (extWindmill_linComb_mulVec_inl hη hμ α β) (extWindmill_linComb_mulVec_inr hη hμ α β)
  have hprodM : ∏ i : Fin η, (extWindmillBlockMat η μ hη α β i).charpoly =
      (Polynomial.X ^ 2 -
          Polynomial.C (β * ((η : ℝ) + (μ : ℝ) - 2) + β * ((μ : ℝ) - 1) +
            α * ((η : ℝ) + (μ : ℝ) - 3)) * Polynomial.X +
          Polynomial.C ((β * ((η : ℝ) + (μ : ℝ) - 2) + α * ((η : ℝ) - 1)) *
            (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2 * ((μ : ℝ) - 1))) *
        (Polynomial.X ^ 2 -
          Polynomial.C (β * ((η : ℝ) + (μ : ℝ) - 2) + β * ((μ : ℝ) - 1) +
            α * ((μ : ℝ) - 3)) * Polynomial.X +
          Polynomial.C ((β * ((η : ℝ) + (μ : ℝ) - 2) - α) *
            (β * ((μ : ℝ) - 1) + α * ((μ : ℝ) - 2)) - α ^ 2 * ((μ : ℝ) - 1))) ^ (η - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hη⟩),
      extWindmillBlockMat_charpoly_zero hη hμ α β,
      Finset.prod_congr rfl fun i hi ↦
        extWindmillBlockMat_charpoly_ne hη hμ α β (Finset.ne_of_mem_erase hi),
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (⟨0, hη⟩ : Fin η)),
      Finset.card_univ, Fintype.card_fin]
  have h2 : Fintype.card {j : Fin (μ - 1) // j ≠ ⟨0, by omega⟩} = μ - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
  rw [hchar, hprodM, Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, h2, Fintype.card_fin, ← pow_mul]
  rw [mul_comm (μ - 2) η]
  ring

/-- Smaller root `λ_1` of `eqn:wind1` (`λ^2 - (μ + η) λ + η = 0`). -/
noncomputable def windRoot1 (η μ : ℕ) : ℝ :=
  ((μ : ℝ) + (η : ℝ) - Real.sqrt (((μ : ℝ) + (η : ℝ)) ^ 2 - 4 * (η : ℝ))) / 2

/-- Smaller root `λ_3` of `eqn:wind2` for `Q_{m-1}(W'(η, μ))`. -/
noncomputable def windRoot3 (η μ m : ℕ) : ℝ :=
  let b : ℝ := (m : ℝ) * (μ : ℝ) - (m : ℝ) - 2 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)
  let c : ℝ := (((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) - 1) *
    ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) - (μ : ℝ) + 1
  (b - Real.sqrt (b ^ 2 - 4 * c)) / 2

/-- Smaller root `λ_5` of `eqn:wind3` for `Q_{m-1}(W'(η, μ))`. -/
noncomputable def windRoot5 (η μ m : ℕ) : ℝ :=
  let b : ℝ :=
    (m : ℝ) * (μ : ℝ) - (m : ℝ) - 2 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) + (η : ℝ)
  let c : ℝ := ((η : ℝ) - 1 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)) *
    ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) + 1 - (μ : ℝ)
  (b - Real.sqrt (b ^ 2 - 4 * c)) / 2

theorem windRoot1_isRoot {η μ : ℕ} (hμ : 2 ≤ μ) :
    windRoot1 η μ ^ 2 - ((μ : ℝ) + (η : ℝ)) * windRoot1 η μ + (η : ℝ) = 0 := by
  have hμ2 : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
  exact smaller_root_isRoot (by nlinarith [show (0 : ℝ) ≤ η from Nat.cast_nonneg η])

theorem windRoot1_pos {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) : 0 < windRoot1 η μ := by
  have hη1 : (1 : ℝ) ≤ η := by exact_mod_cast hη
  have hμ2 : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hlt : Real.sqrt (((μ : ℝ) + (η : ℝ)) ^ 2 - 4 * (η : ℝ)) < (μ : ℝ) + (η : ℝ) := by
    rw [Real.sqrt_lt' (by linarith)]; linarith
  dsimp [windRoot1]; linarith

theorem windRoot1_lt_one {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) : windRoot1 η μ < 1 := by
  have hη1 : (1 : ℝ) ≤ η := by exact_mod_cast hη
  have hμ2 : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hlt : (μ : ℝ) + (η : ℝ) - 2 < Real.sqrt (((μ : ℝ) + (η : ℝ)) ^ 2 - 4 * (η : ℝ)) := by
    rw [Real.lt_sqrt]
    · nlinarith
    · linarith
  dsimp [windRoot1]; linarith

theorem windRoot3_isRoot {η μ m : ℕ} (hμ : 2 ≤ μ) :
    let b : ℝ := (m : ℝ) * (μ : ℝ) - (m : ℝ) - 2 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)
    let c : ℝ := (((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) - 1) *
      ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) - (μ : ℝ) + 1
    windRoot3 η μ m ^ 2 - b * windRoot3 η μ m + c = 0 := by
  intro b c
  have hμ2 : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hμ_ge : (0 : ℝ) ≤ (μ : ℝ) - 1 := by linarith
  have hid : b ^ 2 - 4 * c =
      ((((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) - 1) - ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1)) ^ 2 +
        4 * ((μ : ℝ) - 1) := by dsimp [b, c]; ring
  exact smaller_root_isRoot (by rw [hid]; positivity)

theorem windRoot5_isRoot {η μ m : ℕ} (hμ : 2 ≤ μ) :
    let b : ℝ :=
      (m : ℝ) * (μ : ℝ) - (m : ℝ) - 2 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) + (η : ℝ)
    let c : ℝ := ((η : ℝ) - 1 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)) *
      ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) + 1 - (μ : ℝ)
    windRoot5 η μ m ^ 2 - b * windRoot5 η μ m + c = 0 := by
  intro b c
  have hμ2 : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hμ_ge : (0 : ℝ) ≤ (μ : ℝ) - 1 := by linarith
  have hid : b ^ 2 - 4 * c =
      (((η : ℝ) - 1 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)) -
        ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1)) ^ 2 + 4 * ((μ : ℝ) - 1) := by dsimp [b, c]; ring
  exact smaller_root_isRoot (by rw [hid]; positivity)

/-- Characteristic polynomial of `c • (extendedWindmillGraph η μ).lapMatrix ℝ` for `1 ≤ η` and
`2 ≤ μ`. -/
theorem charpoly_smul_lapMatrix_extendedWindmillGraph (c : ℝ) {η μ : ℕ}
    (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    (c • (extendedWindmillGraph η μ).lapMatrix ℝ).charpoly =
      Polynomial.X *
        (Polynomial.X - Polynomial.C (c * (μ : ℝ))) ^ (1 + η * (μ - 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (c * ((μ : ℝ) + (η : ℝ))) * Polynomial.X +
          Polynomial.C (c ^ 2 * (η : ℝ))) ^ (η - 1) := by
  rw [smul_lapMatrix_eq, charpoly_linComb_extendedWindmillGraph (-c) c hη hμ,
    show c * ((μ : ℝ) - 1) - (-c) = c * (μ : ℝ) by ring,
    show c * ((η : ℝ) + (μ : ℝ) - 2) + c * ((μ : ℝ) - 1) + (-c) * ((μ : ℝ) - 3) =
      c * ((μ : ℝ) + (η : ℝ)) by ring,
    show (c * ((η : ℝ) + (μ : ℝ) - 2) - (-c)) * (c * ((μ : ℝ) - 1) + (-c) * ((μ : ℝ) - 2)) -
      (-c) ^ 2 * ((μ : ℝ) - 1) = c ^ 2 * (η : ℝ) by ring,
    show c * ((η : ℝ) + (μ : ℝ) - 2) + c * ((μ : ℝ) - 1) + (-c) * ((η : ℝ) + (μ : ℝ) - 3) =
      c * (μ : ℝ) by ring,
    show (c * ((η : ℝ) + (μ : ℝ) - 2) + (-c) * ((η : ℝ) - 1)) *
      (c * ((μ : ℝ) - 1) + (-c) * ((μ : ℝ) - 2)) - (-c) ^ 2 * ((μ : ℝ) - 1) = 0 by ring,
    map_zero, add_zero, pow_add, pow_one]
  ring

/-- Characteristic polynomial of `(extendedWindmillGraph η μ).lapMatrix ℝ` for `1 ≤ η` and
`2 ≤ μ`. -/
theorem charpoly_lapMatrix_extendedWindmillGraph {η μ : ℕ} (hη : 1 ≤ η) (hμ : 2 ≤ μ) :
    ((extendedWindmillGraph η μ).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (μ : ℝ)) ^ (1 + η * (μ - 2)) *
        (Polynomial.X ^ 2 - Polynomial.C ((μ : ℝ) + (η : ℝ)) * Polynomial.X +
          Polynomial.C (η : ℝ)) ^ (η - 1) := by
  simpa using charpoly_smul_lapMatrix_extendedWindmillGraph 1 hη hμ

/-- Characteristic polynomial of `genSignlessLapMatrix (extendedWindmillGraph η μ) r ℝ` for
`1 ≤ η` and `2 ≤ μ`. -/
theorem charpoly_genSignlessLapMatrix_extendedWindmillGraph {η μ : ℕ}
    (hη : 1 ≤ η) (hμ : 2 ≤ μ) (r : ℕ) :
    (genSignlessLapMatrix (extendedWindmillGraph η μ) r ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r : ℝ) * ((μ : ℝ) - 1) - 1)) ^ (η * (μ - 2)) *
        (Polynomial.X ^ 2 -
          Polynomial.C ((r : ℝ) * ((μ : ℝ) + (η : ℝ) - 2) +
            ((r : ℝ) + 1) * ((μ : ℝ) - 1) - 2) * Polynomial.X +
          Polynomial.C (((r : ℝ) * ((μ : ℝ) + (η : ℝ) - 2) - 1) *
            (((r : ℝ) + 1) * ((μ : ℝ) - 1) - 1) - (μ : ℝ) + 1)) ^ (η - 1) *
        (Polynomial.X ^ 2 -
          Polynomial.C ((r : ℝ) * ((μ : ℝ) + (η : ℝ) - 2) +
            ((r : ℝ) + 1) * ((μ : ℝ) - 1) - 2 + (η : ℝ)) * Polynomial.X +
          Polynomial.C (((η : ℝ) - 1 + (r : ℝ) * ((μ : ℝ) + (η : ℝ) - 2)) *
            (((r : ℝ) + 1) * ((μ : ℝ) - 1) - 1) - (μ : ℝ) + 1)) := by
  rw [genSignlessLapMatrix_def, ← one_smul ℝ ((extendedWindmillGraph η μ).adjMatrix ℝ),
    charpoly_linComb_extendedWindmillGraph 1 (r : ℝ) hη hμ]
  simp only [one_mul, one_pow]
  rw [show (r : ℝ) * ((η : ℝ) + (μ : ℝ) - 2) + (r : ℝ) * ((μ : ℝ) - 1) + ((μ : ℝ) - 3) =
      (r : ℝ) * ((μ : ℝ) + (η : ℝ) - 2) + ((r : ℝ) + 1) * ((μ : ℝ) - 1) - 2 by ring,
    show ((r : ℝ) * ((η : ℝ) + (μ : ℝ) - 2) - 1) * ((r : ℝ) * ((μ : ℝ) - 1) + ((μ : ℝ) - 2)) -
      ((μ : ℝ) - 1) = ((r : ℝ) * ((μ : ℝ) + (η : ℝ) - 2) - 1) *
        (((r : ℝ) + 1) * ((μ : ℝ) - 1) - 1) - (μ : ℝ) + 1 by ring,
    show (r : ℝ) * ((η : ℝ) + (μ : ℝ) - 2) + (r : ℝ) * ((μ : ℝ) - 1) + ((η : ℝ) + (μ : ℝ) - 3) =
      (r : ℝ) * ((μ : ℝ) + (η : ℝ) - 2) + ((r : ℝ) + 1) * ((μ : ℝ) - 1) - 2 + (η : ℝ) by ring,
    show ((r : ℝ) * ((η : ℝ) + (μ : ℝ) - 2) + ((η : ℝ) - 1)) *
      ((r : ℝ) * ((μ : ℝ) - 1) + ((μ : ℝ) - 2)) - ((μ : ℝ) - 1) =
      ((η : ℝ) - 1 + (r : ℝ) * ((μ : ℝ) + (η : ℝ) - 2)) *
        (((r : ℝ) + 1) * ((μ : ℝ) - 1) - 1) - (μ : ℝ) + 1 by ring]

/-- Full characteristic polynomial factorization of
`((extendedWindmillGraph η μ).tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ` for `1 ≤ η`,
`2 ≤ μ`, and `1 ≤ m`. -/
theorem charpoly_lapMatrix_extendedWindmillGraph_tensorProd_top {η μ m : ℕ}
    (hη : 1 ≤ η) (hμ : 2 ≤ μ) (hm : 1 ≤ m) :
    (((extendedWindmillGraph η μ).tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ).charpoly =
      Polynomial.X *
        (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * (μ : ℝ))) ^ (1 + η * (μ - 2)) *
        (Polynomial.X ^ 2 -
          Polynomial.C (((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ))) * Polynomial.X +
          Polynomial.C (((m : ℝ) - 1) ^ 2 * (η : ℝ))) ^ (η - 1) *
        (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * ((μ : ℝ) - 1) - 1)) ^
          ((m - 1) * (η * (μ - 2))) *
        (Polynomial.X ^ 2 -
          Polynomial.C ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 2 +
            ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)) * Polynomial.X +
          Polynomial.C ((((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) - 1) *
            ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) - (μ : ℝ) + 1)) ^ ((m - 1) * (η - 1)) *
        (Polynomial.X ^ 2 -
          Polynomial.C ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 2 +
            ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) + (η : ℝ)) * Polynomial.X +
          Polynomial.C (((η : ℝ) - 1 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)) *
            ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) + 1 - (μ : ℝ))) ^ (m - 1) := by
  have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [charpoly_lapMatrix_tensorProd_top (extendedWindmillGraph η μ) hm,
    charpoly_smul_lapMatrix_extendedWindmillGraph ((m : ℝ) - 1) hη hμ,
    charpoly_genSignlessLapMatrix_extendedWindmillGraph hη hμ (m - 1), hmcast,
    show ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) + (((m : ℝ) - 1) + 1) * ((μ : ℝ) - 1) - 2 =
      (m : ℝ) * (μ : ℝ) - (m : ℝ) - 2 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) by ring,
    show (((m : ℝ) - 1) + 1) * ((μ : ℝ) - 1) - 1 = (m : ℝ) * (μ : ℝ) - (m : ℝ) - 1 by ring,
    show ((η : ℝ) - 1 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)) *
        ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) - (μ : ℝ) + 1 =
      ((η : ℝ) - 1 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)) *
        ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) + 1 - (μ : ℝ) by ring]
  simp only [mul_pow, ← pow_mul]
  rw [mul_comm (η * (μ - 2)) (m - 1), mul_comm (η - 1) (m - 1)]; ring

/-- Algebraic connectivity of `extendedWindmillGraph η μ` for `2 ≤ η` and `2 ≤ μ` equals
`windRoot1 η μ`. -/
theorem algebraicConnectivity_extendedWindmillGraph_eq_windRoot1_of_two_le {η μ : ℕ}
    (hη : 2 ≤ η) (hμ : 2 ≤ μ) :
    (extendedWindmillGraph η μ).algebraicConnectivity = windRoot1 η μ := by
  set W := extendedWindmillGraph η μ
  have : Nontrivial (Fin η) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have : Nonempty (Fin μ) := ⟨⟨0, by omega⟩⟩
  have hconn : W.Connected := connected_extendedWindmillGraph (by omega) (by omega)
  have hchar := charpoly_lapMatrix_extendedWindmillGraph (by omega : 1 ≤ η) hμ
  have hw_lt : windRoot1 η μ < 1 := windRoot1_lt_one (by omega) hμ
  refine algebraicConnectivity_eq_of_charpoly_roots W hconn (windRoot1_pos (by omega) hμ) ?_
    fun r hr_pos hr_eval ↦ ?_
  · change ((extendedWindmillGraph η μ).lapMatrix ℝ).charpoly.eval (windRoot1 η μ) = 0
    rw [hchar]; simp [windRoot1_isRoot hμ, zero_pow (by omega : η - 1 ≠ 0)]
  · change ((extendedWindmillGraph η μ).lapMatrix ℝ).charpoly.eval r = 0 at hr_eval
    rw [hchar] at hr_eval
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hr_eval
    rcases hr_eval with (h0 | hmu) | hp1
    · exact False.elim (hr_pos.ne' h0)
    · have := (pow_eq_zero_iff (by omega : 1 + η * (μ - 2) ≠ 0)).mp hmu
      have hμ2 : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
      linarith
    · have hq := (pow_eq_zero_iff (by omega : η - 1 ≠ 0)).mp hp1
      have hμ2 : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
      exact smaller_root_le_of_quad_eq_zero
        (by nlinarith [show (0 : ℝ) ≤ η from Nat.cast_nonneg η]) hq

/-- Algebraic connectivity of `extendedWindmillGraph η μ` for `2 ≤ η` and `3 ≤ μ` equals
`windRoot1 η μ`. -/
theorem algebraicConnectivity_extendedWindmillGraph_eq_windRoot1 {η μ : ℕ}
    (hη : 2 ≤ η) (hμ : 3 ≤ μ) :
    (extendedWindmillGraph η μ).algebraicConnectivity = windRoot1 η μ :=
  algebraicConnectivity_extendedWindmillGraph_eq_windRoot1_of_two_le hη (by omega)

/-- Theorem `thm:specW'(n,u)` (`main.tex:787-818`): algebraic connectivity of
`W'(η, μ) × K_m` for `3 ≤ η`, `3 ≤ μ`, and `2 ≤ m`. -/
theorem algebraicConnectivity_extendedWindmillGraph_tensorProd_top {η μ m : ℕ}
    (hη : 3 ≤ η) (hμ : 3 ≤ μ) (hm : 2 ≤ m) :
    ((extendedWindmillGraph η μ).tensorProd (⊤ : SimpleGraph (Fin m))).algebraicConnectivity =
      ((m : ℝ) - 1) *
        (((μ : ℝ) + (η : ℝ) - Real.sqrt (((μ : ℝ) + (η : ℝ)) ^ 2 - 4 * (η : ℝ))) / 2) := by
  set W := extendedWindmillGraph η μ
  set G := W.tensorProd (⊤ : SimpleGraph (Fin m))
  have : Nontrivial (Fin η) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have : Nonempty (Fin μ) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hnb : ¬ W.IsBipartite := by
    let i0 : Fin η := ⟨0, by omega⟩
    let k0 : Fin μ := ⟨0, by omega⟩
    let k1 : Fin μ := ⟨1, by omega⟩; let k2 : Fin μ := ⟨2, by omega⟩
    have h01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
    have h12 : k1 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; simp [k1, k2] at this
    have h02 : k0 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k2] at this
    exact not_isBipartite_of_triangle (a := (i0, k0)) (b := (i0, k1)) (c := (i0, k2))
      (extendedWindmillGraph_adj.mpr (Or.inl ⟨rfl, h01⟩))
      (extendedWindmillGraph_adj.mpr (Or.inl ⟨rfl, h12⟩))
      (extendedWindmillGraph_adj.mpr (Or.inl ⟨rfl, h02⟩))
  have hconn : G.Connected := (algebraicConnectivity_pos_iff_connected G).mp
    ((algebraicConnectivity_tensorProd_top_pos_iff W hm).mpr
      ⟨connected_extendedWindmillGraph (by omega) (by omega), Or.inr hnb⟩)
  have hchar := charpoly_lapMatrix_extendedWindmillGraph_tensorProd_top
    (by omega : 1 ≤ η) (by omega : 2 ≤ μ) (by omega : 1 ≤ m)
  have hη3 : (3 : ℝ) ≤ η := by exact_mod_cast hη
  have hμ3 : (3 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_gt : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hw_pos : 0 < windRoot1 η μ := windRoot1_pos (by omega) (by omega)
  have hw_lt : windRoot1 η μ < 1 := windRoot1_lt_one (by omega) (by omega)
  change G.algebraicConnectivity = ((m : ℝ) - 1) * windRoot1 η μ
  refine algebraicConnectivity_eq_of_charpoly_roots G hconn (mul_pos hm_gt hw_pos) ?_
    fun r hr_pos hr_eval ↦ ?_
  · change (((extendedWindmillGraph η μ).tensorProd
      (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ).charpoly.eval (((m : ℝ) - 1) * windRoot1 η μ) = 0
    have hid : (((m : ℝ) - 1) * windRoot1 η μ) ^ 2 -
        ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ)) * (((m : ℝ) - 1) * windRoot1 η μ) +
        ((m : ℝ) - 1) ^ 2 * (η : ℝ) =
        ((m : ℝ) - 1) ^ 2 *
          (windRoot1 η μ ^ 2 - ((μ : ℝ) + (η : ℝ)) * windRoot1 η μ + (η : ℝ)) := by ring
    rw [hchar]; simp [hid, windRoot1_isRoot (by omega : 2 ≤ μ), zero_pow (by omega : η - 1 ≠ 0)]
  · change (((extendedWindmillGraph η μ).tensorProd
      (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ).charpoly.eval r = 0 at hr_eval
    rw [hchar] at hr_eval
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hr_eval
    let x : ℝ := (m : ℝ) - 1
    let B3 : ℝ := (m : ℝ) * (μ : ℝ) - (m : ℝ) - 2 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)
    let C3 : ℝ := (((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2) - 1) *
      ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) - (μ : ℝ) + 1
    have hBx3 : 2 * x < B3 := by
      have h1 : (4 : ℝ) ≤ (μ : ℝ) + (η : ℝ) - 2 := by linarith
      have h2 : 4 * x ≤ x * ((μ : ℝ) + (η : ℝ) - 2) := by nlinarith
      dsimp [B3, x]; nlinarith
    have hpx3 : 0 < x ^ 2 - B3 * x + C3 := by
      have hid : x ^ 2 - B3 * x + C3 =
          ((μ : ℝ) - 2) * ((m : ℝ) * (((μ : ℝ) + (η : ℝ) - 3) * x - 1) - 1) - 1 := by
        dsimp [B3, C3, x]; ring
      rw [hid]
      have h1 : 2 ≤ ((μ : ℝ) + (η : ℝ) - 3) * x - 1 := by dsimp [x]; nlinarith
      have h2 : 3 ≤ (m : ℝ) * (((μ : ℝ) + (η : ℝ) - 3) * x - 1) - 1 := by nlinarith
      nlinarith
    rcases hr_eval with ((((h0 | hmu) | hp1) | hq1) | hp3) | hp5
    · exact False.elim (hr_pos.ne' h0)
    · have := (pow_eq_zero_iff (by omega : 1 + η * (μ - 2) ≠ 0)).mp hmu; nlinarith
    · have hq := (pow_eq_zero_iff (by omega : η - 1 ≠ 0)).mp hp1
      have hdiv : (r / x) ^ 2 - ((μ : ℝ) + (η : ℝ)) * (r / x) + (η : ℝ) = 0 := by
        dsimp [x]; field_simp [hm_gt.ne']; linear_combination hq
      exact (le_div_iff₀' hm_gt).mp (smaller_root_le_of_quad_eq_zero (by nlinarith) hdiv)
    · have hnz : (m - 1) * (η * (μ - 2)) ≠ 0 :=
        Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) (by omega))
      have := (pow_eq_zero_iff hnz).mp hq1; nlinarith
    · have hq := (pow_eq_zero_iff (Nat.mul_ne_zero (by omega : m - 1 ≠ 0)
        (by omega : η - 1 ≠ 0))).mp hp3
      have hmr : x ≤ r := by
        by_contra! hlt
        have hpos_q := eval_quad_pos_of_le hBx3 hpx3 hlt.le
        dsimp [B3, C3] at hpos_q; linarith
      nlinarith
    · have hq := (pow_eq_zero_iff (by omega : m - 1 ≠ 0)).mp hp5
      let B5 : ℝ := B3 + (η : ℝ)
      let C5 : ℝ := ((η : ℝ) - 1 + ((m : ℝ) - 1) * ((μ : ℝ) + (η : ℝ) - 2)) *
        ((m : ℝ) * (μ : ℝ) - (m : ℝ) - 1) + 1 - (μ : ℝ)
      have hpx5 : 0 < x ^ 2 - B5 * x + C5 := by
        have hid : x ^ 2 - B5 * x + C5 =
            (x ^ 2 - B3 * x + C3) + (η : ℝ) * ((m : ℝ) * ((μ : ℝ) - 2)) := by
          dsimp [B5, B3, C5, C3, x]; ring
        have hpos_term : 0 ≤ (η : ℝ) * ((m : ℝ) * ((μ : ℝ) - 2)) :=
          mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
        linarith
      have hmr : x ≤ r := by
        by_contra! hlt
        have hpos_q := eval_quad_pos_of_le (B := B5) (by dsimp [B5]; linarith) hpx5 hlt.le
        dsimp [B5, B3, C5] at hpos_q; linarith
      nlinarith

end ExtendedWindmillSpectrum

/-! ### 4. Remark on `W'(η, 2) × K_2` (`main.tex:819-821`) -/

section ExtendedWindmillTwoRemark

private lemma windRoot3_two_two (η : ℕ) :
    windRoot3 η 2 2 = ((η : ℝ) - Real.sqrt ((η : ℝ) ^ 2 - 4 * (η : ℝ) + 8)) / 2 := by
  dsimp [windRoot3]; ring_nf

private lemma windRoot3_two_two_lt_one {η : ℕ} : windRoot3 η 2 2 < 1 := by
  rw [windRoot3_two_two]
  have hlt : (η : ℝ) - 2 < Real.sqrt ((η : ℝ) ^ 2 - 4 * (η : ℝ) + 8) := by
    by_cases h : (η : ℝ) - 2 ≤ 0
    · exact lt_of_le_of_lt h (Real.sqrt_pos.mpr (by nlinarith))
    · rw [Real.lt_sqrt (by linarith)]; nlinarith
  linarith

private lemma windRoot5_two_two_lt_one {η : ℕ} : windRoot5 η 2 2 < 1 := by
  dsimp [windRoot5]
  have hlt : (η : ℝ) - 1 < Real.sqrt ((η : ℝ) ^ 2 - 2 * (η : ℝ) + 2) := by
    by_cases h : (η : ℝ) - 1 ≤ 0
    · exact lt_of_le_of_lt h (Real.sqrt_pos.mpr (by nlinarith))
    · rw [Real.lt_sqrt (by linarith)]; nlinarith
  have h_eq : ((2 : ℝ) * 2 - 2 - 2 + (2 - 1) * (2 + (η : ℝ) - 2) + (η : ℝ)) ^ 2 -
      4 * (((η : ℝ) - 1 + (2 - 1) * (2 + (η : ℝ) - 2)) * (2 * 2 - 2 - 1) + 1 - 2) =
      2 ^ 2 * ((η : ℝ) ^ 2 - 2 * (η : ℝ) + 2) := by ring
  have h_sq : Real.sqrt (2 ^ 2 * ((η : ℝ) ^ 2 - 2 * (η : ℝ) + 2)) =
      2 * Real.sqrt ((η : ℝ) ^ 2 - 2 * (η : ℝ) + 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hlin : (2 : ℝ) * 2 - 2 - 2 + (2 - 1) * (2 + (η : ℝ) - 2) + (η : ℝ) = 2 * (η : ℝ) := by ring
  rw [h_eq, h_sq, hlin]; linarith

theorem windRoot3_two_two_lt_windRoot1 {η : ℕ} (hη : 2 ≤ η) :
    windRoot3 η 2 2 < windRoot1 η 2 := by
  rw [windRoot3_two_two]; dsimp [windRoot1]
  have hη2 : (2 : ℝ) ≤ η := by exact_mod_cast hη
  rw [show ((2 : ℝ) + (η : ℝ)) ^ 2 - 4 * (η : ℝ) = (η : ℝ) ^ 2 + 4 by ring]
  have hs1 : (η : ℝ) - 2 < Real.sqrt ((η : ℝ) ^ 2 - 4 * (η : ℝ) + 8) := by
    rw [Real.lt_sqrt (by linarith)]; nlinarith
  have hs_nn : 0 ≤ Real.sqrt ((η : ℝ) ^ 2 - 4 * (η : ℝ) + 8) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt ((η : ℝ) ^ 2 + 4) < 2 + Real.sqrt ((η : ℝ) ^ 2 - 4 * (η : ℝ) + 8) := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ (η : ℝ) ^ 2 - 4 * (η : ℝ) + 8)]
  linarith

theorem windRoot3_two_two_lt_windRoot5 {η : ℕ} (hη : 2 ≤ η) :
    windRoot3 η 2 2 < windRoot5 η 2 2 := by
  have hη2 : (2 : ℝ) ≤ η := by exact_mod_cast hη
  let r3 := windRoot3 η 2 2; let r5 := windRoot5 η 2 2
  have hr3_lt : r3 < 1 := windRoot3_two_two_lt_one
  have hp3 : r3 ^ 2 - (η : ℝ) * r3 + ((η : ℝ) - 2) = 0 := by
    dsimp [r3]; convert windRoot3_isRoot (η := η) (μ := 2) (m := 2) (by decide) using 2 <;> ring
  have hp5 : r5 ^ 2 - 2 * (η : ℝ) * r5 + (2 * (η : ℝ) - 2) = 0 := by
    dsimp [r5]; convert windRoot5_isRoot (η := η) (μ := 2) (m := 2) (by decide) using 2 <;> ring
  have hp5_at_r3 : 0 < r3 ^ 2 - 2 * (η : ℝ) * r3 + (2 * (η : ℝ) - 2) := by
    have hid : r3 ^ 2 - 2 * (η : ℝ) * r3 + (2 * (η : ℝ) - 2) =
        (r3 ^ 2 - (η : ℝ) * r3 + ((η : ℝ) - 2)) + (η : ℝ) * (1 - r3) := by ring
    rw [hid, hp3, zero_add]; nlinarith
  by_contra! hle
  have hpos := eval_quad_pos_of_le (x := r3) (r := r5) (B := 2 * (η : ℝ)) (C := 2 * (η : ℝ) - 2)
    (by linarith) hp5_at_r3 hle
  linarith

theorem windRoot5_sub_windRoot3_lt_one {η : ℕ} (hη : 2 ≤ η) :
    windRoot5 η 2 2 - windRoot3 η 2 2 < 1 := by
  have hη2 : (2 : ℝ) ≤ η := by exact_mod_cast hη
  have hr3_nn : 0 ≤ windRoot3 η 2 2 := by
    rw [windRoot3_two_two]
    have : Real.sqrt ((η : ℝ) ^ 2 - 4 * (η : ℝ) + 8) ≤ (η : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  linarith [windRoot5_two_two_lt_one (η := η)]

/-- Remark (`main.tex:819-821`): `a(W'(η, 2) × K_2) = λ_3 = (η - √(η^2 - 4η + 8)) / 2` for
`3 ≤ η`. -/
theorem algebraicConnectivity_extendedWindmillGraph_two_tensorProd_two {η : ℕ} (hη : 3 ≤ η) :
    ((extendedWindmillGraph η 2).tensorProd (⊤ : SimpleGraph (Fin 2))).algebraicConnectivity =
      ((η : ℝ) - Real.sqrt ((η : ℝ) ^ 2 - 4 * (η : ℝ) + 8)) / 2 := by
  set W := extendedWindmillGraph η 2
  set G := W.tensorProd (⊤ : SimpleGraph (Fin 2))
  have : Nontrivial (Fin η) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have : Nonempty (Fin 2) := ⟨0⟩
  have hnb : ¬ W.IsBipartite := by
    let i0 : Fin η := ⟨0, by omega⟩
    let i1 : Fin η := ⟨1, by omega⟩; let i2 : Fin η := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; simp [i1, i2] at this
    have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i2] at this
    exact not_isBipartite_of_triangle
      (a := (i0, (0 : Fin 2))) (b := (i1, (0 : Fin 2))) (c := (i2, (0 : Fin 2)))
      (extendedWindmillGraph_adj.mpr (Or.inr ⟨h01, rfl, rfl⟩))
      (extendedWindmillGraph_adj.mpr (Or.inr ⟨h12, rfl, rfl⟩))
      (extendedWindmillGraph_adj.mpr (Or.inr ⟨h02, rfl, rfl⟩))
  have hconn : G.Connected := (algebraicConnectivity_pos_iff_connected G).mp
    ((algebraicConnectivity_tensorProd_top_pos_iff W (by decide : 2 ≤ 2)).mpr
      ⟨connected_extendedWindmillGraph (by omega) (by decide), Or.inr hnb⟩)
  have hchar := charpoly_lapMatrix_extendedWindmillGraph_tensorProd_top
    (by omega : 1 ≤ η) (by decide : 2 ≤ 2) (by decide : 1 ≤ 2)
  have hη3 : (3 : ℝ) ≤ η := by exact_mod_cast hη
  have hr3_pos : 0 < windRoot3 η 2 2 := by
    rw [windRoot3_two_two]
    have : Real.sqrt ((η : ℝ) ^ 2 - 4 * (η : ℝ) + 8) < (η : ℝ) := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  rw [← windRoot3_two_two]
  refine algebraicConnectivity_eq_of_charpoly_roots G hconn hr3_pos ?_ fun r hr_pos hr_eval ↦ ?_
  · change (((extendedWindmillGraph η 2).tensorProd
      (⊤ : SimpleGraph (Fin 2))).lapMatrix ℝ).charpoly.eval (windRoot3 η 2 2) = 0
    have hr3 := windRoot3_isRoot (η := η) (μ := 2) (m := 2) (by decide)
    simp only [Nat.cast_ofNat] at hr3
    rw [hchar]; simp only [Nat.cast_ofNat, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [show ((2 : ℝ) * 2 - 2 - 2 + (2 - 1) * (2 + (η : ℝ) - 2)) = (η : ℝ) by ring,
      show (((2 : ℝ) - 1) * (2 + (η : ℝ) - 2) - 1) * (2 * 2 - 2 - 1) - 2 + 1 = (η : ℝ) - 2 by ring]
    have hr3' : windRoot3 η 2 2 ^ 2 - (η : ℝ) * windRoot3 η 2 2 + ((η : ℝ) - 2) = 0 := by
      linear_combination hr3
    rw [hr3', zero_pow (Nat.mul_ne_zero (by decide : 2 - 1 ≠ 0) (by omega : η - 1 ≠ 0)),
      mul_zero, zero_mul]
  · change (((extendedWindmillGraph η 2).tensorProd
      (⊤ : SimpleGraph (Fin 2))).lapMatrix ℝ).charpoly.eval r = 0 at hr_eval
    rw [hchar] at hr_eval
    simp only [Nat.cast_ofNat, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hr_eval
    rcases hr_eval with ((((h0 | h2) | hp1) | hq0) | hp3) | hp5
    · exact False.elim (hr_pos.ne' h0)
    · have := (pow_eq_zero_iff (by omega : 1 + η * (2 - 2) ≠ 0)).mp h2
      linarith [windRoot3_two_two_lt_one (η := η)]
    · have hq := (pow_eq_zero_iff (by omega : η - 1 ≠ 0)).mp hp1
      have hq' : r ^ 2 - (2 + (η : ℝ)) * r + (η : ℝ) = 0 := by linear_combination hq
      have h1r : windRoot1 η 2 ≤ r :=
        smaller_root_le_of_quad_eq_zero (by norm_num; nlinarith) hq'
      exact (windRoot3_two_two_lt_windRoot1 (by omega)).le.trans h1r
    · simp at hq0
    · have hq := (pow_eq_zero_iff (Nat.mul_ne_zero (by decide) (by omega : η - 1 ≠ 0))).mp hp3
      have hq' : r ^ 2 - (η : ℝ) * r + ((η : ℝ) - 2) = 0 := by linear_combination hq
      have hr3' := smaller_root_le_of_quad_eq_zero (by nlinarith) hq'
      rw [show (η : ℝ) ^ 2 - 4 * ((η : ℝ) - 2) = (η : ℝ) ^ 2 - 4 * (η : ℝ) + 8 by ring] at hr3'
      rw [windRoot3_two_two]; exact hr3'
    · have hq : r ^ 2 - 2 * (η : ℝ) * r + (2 * (η : ℝ) - 2) = 0 := by
        simpa [pow_one] using (by linear_combination hp5 :
          r ^ 2 - 2 * (η : ℝ) * r + (2 * (η : ℝ) - 2) = 0)
      have hr5_le : windRoot5 η 2 2 ≤ r := by
        have h' := smaller_root_le_of_quad_eq_zero (by nlinarith) hq
        dsimp [windRoot5]
        have heq1 : ((2 : ℝ) * 2 - 2 - 2 + (2 - 1) * (2 + (η : ℝ) - 2) + (η : ℝ)) = 2 * (η : ℝ) :=
          by ring
        have heq2 : (((η : ℝ) - 1 + (2 - 1) * (2 + (η : ℝ) - 2)) * (2 * 2 - 2 - 1) + 1 - 2) =
            2 * (η : ℝ) - 2 := by ring
        rw [heq1, heq2]; exact h'
      exact (windRoot3_two_two_lt_windRoot5 (by omega)).le.trans hr5_le

/-- Base case `η = 2`, `μ = 2`, `m = 2`: since `W'(2, 2) ≃g P_4` is bipartite,
`W'(2, 2) × K_2` is disconnected with algebraic connectivity `0 = windRoot3 2 2 2`. -/
theorem algebraicConnectivity_extendedWindmillGraph_two_two_tensorProd_two :
    ((extendedWindmillGraph 2 2).tensorProd (⊤ : SimpleGraph (Fin 2))).algebraicConnectivity = 0 ∧
      windRoot3 2 2 2 = 0 := by
  have hbip : (extendedWindmillGraph 2 2).IsBipartite := by
    refine ⟨⟨fun p ↦ if p.1 = p.2 then 0 else 1, ?_⟩⟩
    intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  have hnot : ¬ (0 < ((extendedWindmillGraph 2 2).tensorProd
      (⊤ : SimpleGraph (Fin 2))).algebraicConnectivity) := by
    rw [algebraicConnectivity_tensorProd_top_pos_iff _ (by decide : 2 ≤ 2)]
    rintro ⟨-, h3 | hnb⟩ <;> [omega; exact hnb hbip]
  exact ⟨le_antisymm (not_lt.mp hnot) (algebraicConnectivity_nonneg _), by
    rw [windRoot3_two_two, show ((2 : ℕ) : ℝ) = 2 from rfl,
      show (2 : ℝ) ^ 2 - 4 * 2 + 8 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num⟩

end ExtendedWindmillTwoRemark

end Papers.arxiv_2308_06040
