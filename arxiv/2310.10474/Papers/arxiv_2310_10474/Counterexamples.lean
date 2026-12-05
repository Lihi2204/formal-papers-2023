module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Owusu Adu, Daniel Keliher, "Optimal
   transport for some symmetric, multidimensional integer partitions", arXiv:2310.10474,
   https://arxiv.org/abs/2310.10474. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10474.MainResults

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Counterexamples for Theorem 4.1 and Figure 1 Euclidean Optimality

This module provides compiling Lean 4 counterexamples showing why the unamended optimality and
transport-map claims of Theorem 4.1 (`\label{thm:main}`) in Daniel Owusu Adu and Daniel
Keliher, *"Optimal transport for some symmetric, multidimensional integer partitions"*
(`arXiv:2310.10474`), require the involution and unit-band hypotheses proved in `MainResults.lean`,
together with a positive proof of `1`-Wasserstein (Euclidean distance) optimality on Figure 1
(`\label{fig:young1D}`).

## Main declarations

1. **Counterexamples to the unamended claims of Theorem 4.1**:
   - `erratum_thmMain_linearMap_not_optimal`: on the self-symmetric $1$-dimensional partition
     `{(0,0), (1,0), (0,1)}` with $\sigma = \mathrm{swap}\;0\;1$, the global map $T_\sigma$
     incurs positive squared cost `4 / 3` while `W₂² = 0`.
   - `erratum_thmMain_piecewiseMap_not_transportMap_of_nonInvolution`: when $\sigma^2 \neq 1$,
     `piecewiseSymmMap σ π` need not push `δ_π` forward to `δ_{sym_σ(π)}`.
   - `erratum_thmMain_piecewiseMap_not_optimal_transposition`: even for a transposition in
     dimension $1$, `piecewiseSymmMap` can fail squared-Euclidean optimality (`2 > 1`).
   - `erratum_thmMain_piecewiseMap_not_optimal_fig1`: on Figure 1 (`fig1Partition`),
     `piecewiseSymmMap (Equiv.swap 0 1) fig1Partition` incurs squared cost `13 / 3 > 7 / 3`.
   - `erratum_thmMain_piecewiseMap_not_optimal_l2`: in dimension $m = 2$ with transposition
     `swap 0 1`, `piecewiseSymmMap` can fail Euclidean-distance optimality (`√2 / 2 > √2 / 3`).
   - `erratum_thmMain_piecewiseMap_not_optimal_l2_dim1`: even in dimension $m = 1$ on
     `λ = (3, 3, 1, 1)`, `piecewiseSymmMap` can fail Euclidean-distance optimality
     (`√2 / 2 > √2 / 4`).
2. **Positive `1`-Wasserstein optimality on Figure 1**:
   - `fig1_piecewiseSymmMap_optimal_euclid`: contrasting with
     `erratum_thmMain_piecewiseMap_not_optimal_fig1`, on Figure 1 (`fig1Partition`) the
     piecewise map IS optimal for `euclidCost 2` (`W₁ = 5√2 / 6`), certified via the
     `1`-Lipschitz Kantorovich potential `(y - x) / √2`.

## Source correspondence

- Section 1 & Figure 1 (`\label{fig:young1D}`): `fig1_piecewiseSymmMap_optimal_euclid`,
  `erratum_thmMain_piecewiseMap_not_optimal_fig1`.
- Section 4 (`\label{sec:proof}`), Theorem 4.1 (`\label{thm:main}`): `erratum_thmMain_*`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_10474

/-! ### 1. Local cell-bijection helpers on finite coordinate sets -/

private def fin2ProdEquiv : (Fin 2 → ℕ) ≃ ℕ × ℕ where
  toFun c := (c 0, c 1)
  invFun p := ![p.1, p.2]
  left_inv c := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def fin3ProdEquiv : (Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ where
  toFun c := (c 0, c 1, c 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv c := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def swap01Pair (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1)

private def swap01Triple (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.2.1, p.1, p.2.2)

private lemma cells_ofProdFinset2 {n : ℕ} (S : Finset (ℕ × ℕ))
    (hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2 + 1),
      (a, b) ∈ S)
    (hCard : S.card = n) :
    (ofProdFinset2 S hLower hCard).diagram.cells = S.map fin2ProdEquiv.symm.toEmbedding := by
  ext c
  rw [MultiDimPartition.mem_cells, mem_ofProdFinset2, Finset.mem_map_equiv]
  rfl

private lemma cells_ofProdFinset3 {n : ℕ} (S : Finset (ℕ × ℕ × ℕ))
    (hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2.1 + 1),
      ∀ c ∈ Finset.range (p.2.2 + 1), (a, b, c) ∈ S)
    (hCard : S.card = n) :
    (ofProdFinset3 S hLower hCard).diagram.cells = S.map fin3ProdEquiv.symm.toEmbedding := by
  ext c
  rw [MultiDimPartition.mem_cells, mem_ofProdFinset3, Finset.mem_map_equiv]
  rfl

private lemma symmPartition_swap01_ofProdFinset2 {n : ℕ} (S : Finset (ℕ × ℕ))
    (hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2 + 1),
      (a, b) ∈ S)
    (hCard : S.card = n) :
    (symmPartition (Equiv.swap (0 : Fin 2) 1) (ofProdFinset2 S hLower hCard)).diagram.cells =
      (S.image swap01Pair).map fin2ProdEquiv.symm.toEmbedding := by
  ext c
  rw [MultiDimPartition.mem_cells, mem_symmPartition_iff, mem_ofProdFinset2, Finset.mem_map_equiv]
  simp only [Equiv.symm_symm, Finset.mem_image, fin2ProdEquiv]
  have hpt :
      (c (Equiv.swap (0 : Fin 2) 1 0), c (Equiv.swap (0 : Fin 2) 1 1)) =
        swap01Pair (c 0, c 1) := rfl
  rw [hpt]
  exact ⟨fun h ↦ ⟨swap01Pair (c 0, c 1), h, rfl⟩, fun ⟨q, hq, hqc⟩ ↦ by
    have hinv : swap01Pair (swap01Pair q) = q := rfl
    have hq' := congrArg swap01Pair hqc
    rw [hinv] at hq'
    exact hq' ▸ hq⟩

private lemma symmPartition_swap01_ofProdFinset3 {n : ℕ} (S : Finset (ℕ × ℕ × ℕ))
    (hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2.1 + 1),
      ∀ c ∈ Finset.range (p.2.2 + 1), (a, b, c) ∈ S)
    (hCard : S.card = n) :
    (symmPartition (Equiv.swap (0 : Fin 3) 1) (ofProdFinset3 S hLower hCard)).diagram.cells =
      (S.image swap01Triple).map fin3ProdEquiv.symm.toEmbedding := by
  ext c
  rw [MultiDimPartition.mem_cells, mem_symmPartition_iff, mem_ofProdFinset3, Finset.mem_map_equiv]
  simp only [Equiv.symm_symm, Finset.mem_image, fin3ProdEquiv]
  have hpt :
      (c (Equiv.swap (0 : Fin 3) 1 0), c (Equiv.swap (0 : Fin 3) 1 1),
          c (Equiv.swap (0 : Fin 3) 1 2)) =
        swap01Triple (c 0, c 1, c 2) := rfl
  rw [hpt]
  exact ⟨fun h ↦ ⟨swap01Triple (c 0, c 1, c 2), h, rfl⟩, fun ⟨q, hq, hqc⟩ ↦ by
    have hinv : swap01Triple (swap01Triple q) = q := rfl
    have hq' := congrArg swap01Triple hqc
    rw [hinv] at hq'
    exact hq' ▸ hq⟩

private lemma sdiff_swap01_ofProdFinset2 {n : ℕ} (S : Finset (ℕ × ℕ))
    (hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2 + 1),
      (a, b) ∈ S)
    (hCard : S.card = n) :
    (ofProdFinset2 S hLower hCard).diagram.cells \
        (symmPartition (Equiv.swap (0 : Fin 2) 1) (ofProdFinset2 S hLower hCard)).diagram.cells =
      (S \ S.image swap01Pair).map fin2ProdEquiv.symm.toEmbedding := by
  rw [cells_ofProdFinset2, symmPartition_swap01_ofProdFinset2]
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_map_equiv]

private lemma sdiff_swap01_ofProdFinset3 {n : ℕ} (S : Finset (ℕ × ℕ × ℕ))
    (hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2.1 + 1),
      ∀ c ∈ Finset.range (p.2.2 + 1), (a, b, c) ∈ S)
    (hCard : S.card = n) :
    (ofProdFinset3 S hLower hCard).diagram.cells \
        (symmPartition (Equiv.swap (0 : Fin 3) 1) (ofProdFinset3 S hLower hCard)).diagram.cells =
      (S \ S.image swap01Triple).map fin3ProdEquiv.symm.toEmbedding := by
  rw [cells_ofProdFinset3, symmPartition_swap01_ofProdFinset3]
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_map_equiv]

private def cellEquivOfProd2 {n : ℕ} (π₁ π₂ : MultiDimPartition 1 n)
    (S₁ S₂ : Finset (ℕ × ℕ))
    (h1 : π₁.diagram.cells = S₁.map fin2ProdEquiv.symm.toEmbedding)
    (h2 : π₂.diagram.cells = S₂.map fin2ProdEquiv.symm.toEmbedding)
    (f g : ℕ × ℕ → ℕ × ℕ)
    (hf : ∀ p ∈ S₁, f p ∈ S₂) (hg : ∀ q ∈ S₂, g q ∈ S₁)
    (hfg : ∀ p ∈ S₁, g (f p) = p) (hgf : ∀ q ∈ S₂, f (g q) = q) :
    π₁.diagram.cells ≃ π₂.diagram.cells where
  toFun c := ⟨fin2ProdEquiv.symm (f (fin2ProdEquiv c.1)), by
    have hc' : c.1 ∈ S₁.map fin2ProdEquiv.symm.toEmbedding := h1 ▸ c.2
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hc'
    rw [h2, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hf _ hc'⟩
  invFun d := ⟨fin2ProdEquiv.symm (g (fin2ProdEquiv d.1)), by
    have hd' : d.1 ∈ S₂.map fin2ProdEquiv.symm.toEmbedding := h2 ▸ d.2
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hd'
    rw [h1, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hg _ hd'⟩
  left_inv c := Subtype.ext <| by
    have hc' : c.1 ∈ S₁.map fin2ProdEquiv.symm.toEmbedding := h1 ▸ c.2
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hc'
    dsimp only
    rw [Equiv.apply_symm_apply, hfg _ hc', Equiv.symm_apply_apply]
  right_inv d := Subtype.ext <| by
    have hd' : d.1 ∈ S₂.map fin2ProdEquiv.symm.toEmbedding := h2 ▸ d.2
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hd'
    dsimp only
    rw [Equiv.apply_symm_apply, hgf _ hd', Equiv.symm_apply_apply]

private lemma dist_sq_fin2ProdEquiv_symm (p q : ℕ × ℕ) :
    dist (cellPoint (fin2ProdEquiv.symm p)) (cellPoint (fin2ProdEquiv.symm q)) ^ 2 =
      ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, cellPoint_apply]
  rfl

private lemma dist_fin2ProdEquiv_symm (p q : ℕ × ℕ) :
    dist (cellPoint (fin2ProdEquiv.symm p)) (cellPoint (fin2ProdEquiv.symm q)) =
      Real.sqrt (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_fin2ProdEquiv_symm]

private lemma lintegral_sqEuclidCost_cellEquivOfProd2 {n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition 1 n) (S₁ S₂ : Finset (ℕ × ℕ))
    (h1 : π₁.diagram.cells = S₁.map fin2ProdEquiv.symm.toEmbedding)
    (h2 : π₂.diagram.cells = S₂.map fin2ProdEquiv.symm.toEmbedding)
    (f g : ℕ × ℕ → ℕ × ℕ)
    (hf : ∀ p ∈ S₁, f p ∈ S₂) (hg : ∀ q ∈ S₂, g q ∈ S₁)
    (hfg : ∀ p ∈ S₁, g (f p) = p) (hgf : ∀ q ∈ S₂, f (g q) = q) :
    ∫⁻ z, sqEuclidCost 2 z
        ∂(inducedBijectionCoupling π₁ π₂
          (cellEquivOfProd2 π₁ π₂ S₁ S₂ h1 h2 f g hf hg hfg hgf)) =
      ENNReal.ofReal
        ((∑ p ∈ S₁, (((p.1 : ℝ) - ((f p).1 : ℝ)) ^ 2 +
          ((p.2 : ℝ) - ((f p).2 : ℝ)) ^ 2)) / n) := by
  rw [lintegral_sqEuclidCost_inducedBijectionCoupling]
  have hcoe :
      (fun c : π₁.diagram.cells ↦
          edist (cellPoint c.1)
            (cellPoint (cellEquivOfProd2 π₁ π₂ S₁ S₂ h1 h2 f g hf hg hfg hgf c).1) ^ 2) =
        fun c : π₁.diagram.cells ↦
          edist (cellPoint c.1) (cellPoint (fin2ProdEquiv.symm (f (fin2ProdEquiv c.1)))) ^ 2 :=
    rfl
  rw [hcoe, Finset.sum_coe_sort π₁.diagram.cells
      (fun c ↦ edist (cellPoint c) (cellPoint (fin2ProdEquiv.symm (f (fin2ProdEquiv c)))) ^ 2),
    h1, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Equiv.apply_symm_apply,
    edist_dist, ← ENNReal.ofReal_pow dist_nonneg 2, dist_sq_fin2ProdEquiv_symm]
  have hinv : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos n)), ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), hinv,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)), inv_mul_eq_div]

private lemma lintegral_euclidCost_cellEquivOfProd2 {n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition 1 n) (S₁ S₂ : Finset (ℕ × ℕ))
    (h1 : π₁.diagram.cells = S₁.map fin2ProdEquiv.symm.toEmbedding)
    (h2 : π₂.diagram.cells = S₂.map fin2ProdEquiv.symm.toEmbedding)
    (f g : ℕ × ℕ → ℕ × ℕ)
    (hf : ∀ p ∈ S₁, f p ∈ S₂) (hg : ∀ q ∈ S₂, g q ∈ S₁)
    (hfg : ∀ p ∈ S₁, g (f p) = p) (hgf : ∀ q ∈ S₂, f (g q) = q) :
    ∫⁻ z, euclidCost 2 z
        ∂(inducedBijectionCoupling π₁ π₂
          (cellEquivOfProd2 π₁ π₂ S₁ S₂ h1 h2 f g hf hg hfg hgf)) =
      ENNReal.ofReal
        ((∑ p ∈ S₁, Real.sqrt (((p.1 : ℝ) - ((f p).1 : ℝ)) ^ 2 +
          ((p.2 : ℝ) - ((f p).2 : ℝ)) ^ 2)) / n) := by
  rw [lintegral_euclidCost_inducedBijectionCoupling]
  have hcoe :
      (fun c : π₁.diagram.cells ↦
          edist (cellPoint c.1)
            (cellPoint (cellEquivOfProd2 π₁ π₂ S₁ S₂ h1 h2 f g hf hg hfg hgf c).1)) =
        fun c : π₁.diagram.cells ↦
          edist (cellPoint c.1) (cellPoint (fin2ProdEquiv.symm (f (fin2ProdEquiv c.1)))) :=
    rfl
  rw [hcoe, Finset.sum_coe_sort π₁.diagram.cells
      (fun c ↦ edist (cellPoint c) (cellPoint (fin2ProdEquiv.symm (f (fin2ProdEquiv c))))),
    h1, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Equiv.apply_symm_apply,
    edist_dist, dist_fin2ProdEquiv_symm]
  have hinv : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos n)), ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _), hinv,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)), inv_mul_eq_div]

private def cellEquivOfProd3 {n : ℕ} (π₁ π₂ : MultiDimPartition 2 n)
    (S₁ S₂ : Finset (ℕ × ℕ × ℕ))
    (h1 : π₁.diagram.cells = S₁.map fin3ProdEquiv.symm.toEmbedding)
    (h2 : π₂.diagram.cells = S₂.map fin3ProdEquiv.symm.toEmbedding)
    (f g : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (hf : ∀ p ∈ S₁, f p ∈ S₂) (hg : ∀ q ∈ S₂, g q ∈ S₁)
    (hfg : ∀ p ∈ S₁, g (f p) = p) (hgf : ∀ q ∈ S₂, f (g q) = q) :
    π₁.diagram.cells ≃ π₂.diagram.cells where
  toFun c := ⟨fin3ProdEquiv.symm (f (fin3ProdEquiv c.1)), by
    have hc' : c.1 ∈ S₁.map fin3ProdEquiv.symm.toEmbedding := h1 ▸ c.2
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hc'
    rw [h2, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hf _ hc'⟩
  invFun d := ⟨fin3ProdEquiv.symm (g (fin3ProdEquiv d.1)), by
    have hd' : d.1 ∈ S₂.map fin3ProdEquiv.symm.toEmbedding := h2 ▸ d.2
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hd'
    rw [h1, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hg _ hd'⟩
  left_inv c := Subtype.ext <| by
    have hc' : c.1 ∈ S₁.map fin3ProdEquiv.symm.toEmbedding := h1 ▸ c.2
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hc'
    dsimp only
    rw [Equiv.apply_symm_apply, hfg _ hc', Equiv.symm_apply_apply]
  right_inv d := Subtype.ext <| by
    have hd' : d.1 ∈ S₂.map fin3ProdEquiv.symm.toEmbedding := h2 ▸ d.2
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hd'
    dsimp only
    rw [Equiv.apply_symm_apply, hgf _ hd', Equiv.symm_apply_apply]

private lemma dist_fin3ProdEquiv_symm (p q : ℕ × ℕ × ℕ) :
    dist (cellPoint (fin3ProdEquiv.symm p)) (cellPoint (fin3ProdEquiv.symm q)) =
      Real.sqrt (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 +
        ((p.2.1 : ℝ) - (q.2.1 : ℝ)) ^ 2 + ((p.2.2 : ℝ) - (q.2.2 : ℝ)) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, cellPoint_apply]
  have h0 : (fin3ProdEquiv.symm p) 0 = p.1 := rfl
  have h1 : (fin3ProdEquiv.symm p) 1 = p.2.1 := rfl
  have h2 : (fin3ProdEquiv.symm p) 2 = p.2.2 := rfl
  have h0' : (fin3ProdEquiv.symm q) 0 = q.1 := rfl
  have h1' : (fin3ProdEquiv.symm q) 1 = q.2.1 := rfl
  have h2' : (fin3ProdEquiv.symm q) 2 = q.2.2 := rfl
  rw [h0, h1, h2, h0', h1', h2', add_assoc]

private lemma lintegral_euclidCost_cellEquivOfProd3 {n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition 2 n) (S₁ S₂ : Finset (ℕ × ℕ × ℕ))
    (h1 : π₁.diagram.cells = S₁.map fin3ProdEquiv.symm.toEmbedding)
    (h2 : π₂.diagram.cells = S₂.map fin3ProdEquiv.symm.toEmbedding)
    (f g : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (hf : ∀ p ∈ S₁, f p ∈ S₂) (hg : ∀ q ∈ S₂, g q ∈ S₁)
    (hfg : ∀ p ∈ S₁, g (f p) = p) (hgf : ∀ q ∈ S₂, f (g q) = q) :
    ∫⁻ z, euclidCost 3 z
        ∂(inducedBijectionCoupling π₁ π₂
          (cellEquivOfProd3 π₁ π₂ S₁ S₂ h1 h2 f g hf hg hfg hgf)) =
      ENNReal.ofReal
        ((∑ p ∈ S₁, Real.sqrt (((p.1 : ℝ) - ((f p).1 : ℝ)) ^ 2 +
          ((p.2.1 : ℝ) - ((f p).2.1 : ℝ)) ^ 2 +
          ((p.2.2 : ℝ) - ((f p).2.2 : ℝ)) ^ 2)) / n) := by
  rw [lintegral_euclidCost_inducedBijectionCoupling]
  have hcoe :
      (fun c : π₁.diagram.cells ↦
          edist (cellPoint c.1)
            (cellPoint (cellEquivOfProd3 π₁ π₂ S₁ S₂ h1 h2 f g hf hg hfg hgf c).1)) =
        fun c : π₁.diagram.cells ↦
          edist (cellPoint c.1) (cellPoint (fin3ProdEquiv.symm (f (fin3ProdEquiv c.1)))) :=
    rfl
  rw [hcoe, Finset.sum_coe_sort π₁.diagram.cells
      (fun c ↦ edist (cellPoint c) (cellPoint (fin3ProdEquiv.symm (f (fin3ProdEquiv c))))),
    h1, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Equiv.apply_symm_apply,
    edist_dist, dist_fin3ProdEquiv_symm]
  have hinv : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos n)), ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _), hinv,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)), inv_mul_eq_div]

private lemma not_isOptimalCoupling_of_lintegral_lt {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {c : X × Y → ℝ≥0∞}
    {γ γ' : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hγ' : TauCeti.IsCoupling γ' μ ν) (hlt : ∫⁻ z, c z ∂γ' < ∫⁻ z, c z ∂γ) :
    ¬ TauCeti.IsOptimalCoupling c γ μ ν :=
  fun hopt ↦ absurd (hopt.lintegral_le hγ') (not_le_of_gt hlt)

/-! ### 2. Counterexamples to the unamended claims of Theorem 4.1 -/

/-- Counterexample to the global linear-map optimality claim: on the self-symmetric $1$-dimensional
partition $\pi = \{(0,0), (1,0), (0,1)\} \in \mathcal{P}_1(3)$ with $\sigma = \mathrm{swap}\;0\;1$,
we have $\mathrm{sym}_\sigma(\pi) = \pi$ ($W_2^2 = 0$), whereas the global linear map $T_\sigma$
incurs positive squared transport cost $4 / 3$ and is not optimal. -/
theorem erratum_thmMain_linearMap_not_optimal :
    ∃ (π : MultiDimPartition 1 3) (σ : Equiv.Perm (Fin 2)),
      symmPartition σ π = π ∧
        ¬ TauCeti.IsOptimalCoupling (sqEuclidCost 2)
          (TauCeti.graphPlan (symmLinearIso 1 σ) (partitionMeasure π))
          (partitionMeasure π) (partitionMeasure (symmPartition σ π)) := by
  let S : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1)}
  let π : MultiDimPartition 1 3 := ofProdFinset2 S (by decide) (by decide)
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h1 : π.diagram.cells = S.map fin2ProdEquiv.symm.toEmbedding := cells_ofProdFinset2 S _ _
  have h2 : (symmPartition σ π).diagram.cells = S.map fin2ProdEquiv.symm.toEmbedding := by
    dsimp only [π, σ]
    rw [symmPartition_swap01_ofProdFinset2]
    have hS : S.image swap01Pair = S := by decide
    rw [hS]
  have hsymm : symmPartition σ π = π :=
    MultiDimPartition.ext (MultidimYoungDiagram.ext (h2.trans h1.symm))
  refine ⟨π, σ, hsymm, ?_⟩
  let τ := cellEquivOfProd2 π (symmPartition σ π) S S h1 h2
    swap01Pair swap01Pair (by decide) (by decide) (by decide) (by decide)
  have hgraph :
      TauCeti.graphPlan (symmLinearIso 1 σ) (partitionMeasure π) =
        inducedBijectionCoupling π (symmPartition σ π) τ := by
    refine (inducedBijectionCoupling_eq_graphPlan π (symmPartition σ π) τ
      (symmLinearIso 1 σ).continuous.measurable fun c ↦ ?_).symm
    rw [symmLinearIso_cellPoint]
    congr 1
    ext i
    fin_cases i <;> rfl
  let τ' := cellEquivOfProd2 π (symmPartition σ π) S S h1 h2
    id id (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let γ' := inducedBijectionCoupling π (symmPartition σ π) τ'
  have hγ' : TauCeti.IsCoupling γ' (partitionMeasure π) (partitionMeasure (symmPartition σ π)) :=
    isCoupling_inducedBijectionCoupling π (symmPartition σ π) τ'
  have hcost' : ∫⁻ z, sqEuclidCost 2 z ∂γ' = 0 := by
    rw [lintegral_sqEuclidCost_cellEquivOfProd2]
    norm_num
  have hcost :
      ∫⁻ z, sqEuclidCost 2 z
          ∂(TauCeti.graphPlan (symmLinearIso 1 σ) (partitionMeasure π)) =
        ENNReal.ofReal (4 / 3) := by
    rw [hgraph, lintegral_sqEuclidCost_cellEquivOfProd2]
    congr 1
    simp only [S]
    norm_num [swap01Pair]
  refine not_isOptimalCoupling_of_lintegral_lt hγ' ?_
  rw [hcost', hcost]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

private def nonInvWitnessPartition : MultiDimPartition 2 3 :=
  ofProdFinset3 {(0, 0, 0), (1, 0, 0), (0, 1, 0)} (by decide) (by decide)

private lemma cells_nonInvWitnessPartition :
    nonInvWitnessPartition.diagram.cells = {![0, 0, 0], ![1, 0, 0], ![0, 1, 0]} := by
  ext c
  rw [MultiDimPartition.mem_cells, nonInvWitnessPartition, mem_ofProdFinset3]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) <;>
      [left; (right; left); (right; right)] <;> ext i <;> fin_cases i <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl) <;> simp

/-- Counterexample showing that when $\sigma$ is not an involution ($\sigma^2 \neq 1$),
`piecewiseSymmMap σ π` need not push `partitionMeasure π` forward to
`partitionMeasure (symmPartition σ π)` and its graph plan need not be a coupling. -/
theorem erratum_thmMain_piecewiseMap_not_transportMap_of_nonInvolution :
    ∃ (π : MultiDimPartition 2 3) (σ : Equiv.Perm (Fin 3)),
      (partitionMeasure π).map (piecewiseSymmMap σ π) ≠
          partitionMeasure (symmPartition σ π) ∧
        ¬ TauCeti.IsCoupling
          (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π))
          (partitionMeasure π) (partitionMeasure (symmPartition σ π)) := by
  let π : MultiDimPartition 2 3 := nonInvWitnessPartition
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
  let y : EuclideanSpace ℝ (Fin 3) := cellPoint ![0, 0, 1]
  have hy_mem : ![0, 0, 1] ∈ (symmPartition σ π).diagram.cells := by
    rw [MultiDimPartition.mem_cells, mem_symmPartition_iff, ← MultiDimPartition.mem_cells,
      cells_nonInvWitnessPartition]
    have hpre : (fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℕ) (σ i)) = ![0, 1, 0] := by
      ext i
      fin_cases i <;> decide
    rw [hpre]
    simp
  have h_rhs : partitionMeasure (symmPartition σ π) {y} = ENNReal.ofReal (3⁻¹) := by
    rw [partitionMeasure_eq_sum_dirac]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    rw [Finset.sum_eq_single ![0, 0, 1]]
    · simp [y]
    · intro c _ hne
      have hcne : cellPoint c ≠ y := fun h ↦ hne (cellPoint_injective h)
      simp [hcne]
    · intro hnot
      exact absurd hy_mem hnot
  have h010_inter : ![0, 1, 0] ∈ π.diagram.cells ∩ (symmPartition σ π).diagram.cells := by
    refine Finset.mem_inter.mpr ⟨by simp [π, cells_nonInvWitnessPartition], ?_⟩
    rw [MultiDimPartition.mem_cells, mem_symmPartition_iff,
      ← MultiDimPartition.mem_cells, cells_nonInvWitnessPartition]
    have hpre : (fun i : Fin 3 ↦ (![0, 1, 0] : Fin 3 → ℕ) (σ i)) = ![1, 0, 0] := by
      ext i
      fin_cases i <;> decide
    rw [hpre]
    simp
  have h_lhs : (partitionMeasure π).map (piecewiseSymmMap σ π) {y} = 0 := by
    rw [Measure.map_apply (measurable_piecewiseSymmMap σ π) (measurableSet_singleton y),
      partitionMeasure_eq_sum_dirac]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ ((measurable_piecewiseSymmMap σ π) (measurableSet_singleton y))]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hc' : c = ![0, 0, 0] ∨ c = ![1, 0, 0] ∨ c = ![0, 1, 0] := by
      simpa [π, cells_nonInvWitnessPartition] using hc
    have hne : piecewiseSymmCell σ π c ≠ ![0, 0, 1] := by
      rcases hc' with rfl | rfl | rfl
      · rw [piecewiseSymmCell_def]
        split_ifs
        · decide
        · intro heq
          have h2 := congrFun heq 2
          rw [permCellEquiv_apply] at h2
          revert h2; decide
      · rw [piecewiseSymmCell_def]
        split_ifs
        · decide
        · intro heq
          have h2 := congrFun heq 2
          rw [permCellEquiv_apply] at h2
          revert h2; decide
      · rw [piecewiseSymmCell_def]
        split_ifs with hmem
        · decide
        · exact absurd h010_inter hmem
    have hnot : cellPoint c ∉ piecewiseSymmMap σ π ⁻¹' {y} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff, piecewiseSymmMap_cellPoint]
      exact fun h ↦ hne (cellPoint_injective h)
    simp [hnot]
  have hmap_ne :
      (partitionMeasure π).map (piecewiseSymmMap σ π) ≠ partitionMeasure (symmPartition σ π) := by
    intro h
    have hpt := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 3)) ↦ μ {y}) h
    rw [h_lhs, h_rhs] at hpt
    exact absurd hpt.symm (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  refine ⟨π, σ, hmap_ne, fun hcoup ↦ hmap_ne ?_⟩
  have hsnd :
      (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π)).snd =
        (partitionMeasure π).map (piecewiseSymmMap σ π) :=
    TauCeti.snd_graphPlan (measurable_piecewiseSymmMap σ π).aemeasurable
  exact hsnd.symm.trans hcoup.snd_eq

/-- Counterexample showing that even when $\sigma$ is a transposition (so `piecewiseSymmMap σ π`
pushes `partitionMeasure π` forward to `partitionMeasure (symmPartition σ π)`), its graph plan
need not be optimal for squared Euclidean cost (`ENNReal.ofReal 2 > ENNReal.ofReal 1`). -/
theorem erratum_thmMain_piecewiseMap_not_optimal_transposition :
    ∃ (π : MultiDimPartition 1 4) (σ : Equiv.Perm (Fin 2)),
      (partitionMeasure π).map (piecewiseSymmMap σ π) =
          partitionMeasure (symmPartition σ π) ∧
        ¬ TauCeti.IsOptimalCoupling (sqEuclidCost 2)
          (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π))
          (partitionMeasure π) (partitionMeasure (symmPartition σ π)) := by
  let S₁ : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (2, 0), (0, 1)}
  let π : MultiDimPartition 1 4 := ofProdFinset2 S₁ (by decide) (by decide)
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hσ : σ * σ = 1 := Equiv.swap_mul_self 0 1
  let S₂ : Finset (ℕ × ℕ) := S₁.image swap01Pair
  have h1 : π.diagram.cells = S₁.map fin2ProdEquiv.symm.toEmbedding := cells_ofProdFinset2 S₁ _ _
  have h2 : (symmPartition σ π).diagram.cells = S₂.map fin2ProdEquiv.symm.toEmbedding := by
    dsimp only [π, σ]
    exact symmPartition_swap01_ofProdFinset2 S₁ _ _
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦
    if p = (2, 0) then (1, 0)
    else if p = (1, 0) then (0, 1)
    else if p = (0, 1) then (0, 2)
    else p
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦
    if q = (1, 0) then (2, 0)
    else if q = (0, 1) then (1, 0)
    else if q = (0, 2) then (0, 1)
    else q
  let τ' := cellEquivOfProd2 π (symmPartition σ π) S₁ S₂ h1 h2
    f g (by decide) (by decide) (by decide) (by decide)
  let γ' := inducedBijectionCoupling π (symmPartition σ π) τ'
  have hγ' : TauCeti.IsCoupling γ' (partitionMeasure π) (partitionMeasure (symmPartition σ π)) :=
    isCoupling_inducedBijectionCoupling π (symmPartition σ π) τ'
  have hcost' : ∫⁻ z, sqEuclidCost 2 z ∂γ' = ENNReal.ofReal 1 := by
    rw [lintegral_sqEuclidCost_cellEquivOfProd2]
    congr 1
    simp only [S₁]
    norm_num [f]
  have hcost :
      ∫⁻ z, sqEuclidCost 2 z
          ∂(TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π)) =
        ENNReal.ofReal 2 := by
    rw [lintegral_sqEuclidCost_piecewiseSymmMap σ hσ π]
    have hsdiff :
        π.diagram.cells \ (symmPartition σ π).diagram.cells = {![2, 0]} := by
      dsimp only [π, σ]
      rw [sdiff_swap01_ofProdFinset2]
      have hset : S₁ \ S₁.image swap01Pair = {(2, 0)} := by decide
      rw [hset, Finset.map_singleton]
      rfl
    rw [hsdiff, Finset.sum_singleton,
      dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![2, 0]]
    norm_num
  refine ⟨π, σ, map_piecewiseSymmMap_eq_of_involution σ hσ π,
    not_isOptimalCoupling_of_lintegral_lt hγ' ?_⟩
  rw [hcost', hcost]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

/-- Counterexample on the $1$-dimensional partition `fig1Partition` of $6$ (`(4, 2)`):
`piecewiseSymmMap (Equiv.swap 0 1) fig1Partition` pushes `partitionMeasure fig1Partition`
forward to `partitionMeasure (symmPartition (Equiv.swap 0 1) fig1Partition)`, yet incurs squared
cost `13 / 3 > 7 / 3` and is not optimal for `sqEuclidCost 2`. -/
theorem erratum_thmMain_piecewiseMap_not_optimal_fig1 :
    (partitionMeasure fig1Partition).map (piecewiseSymmMap (Equiv.swap 0 1) fig1Partition) =
        partitionMeasure (symmPartition (Equiv.swap 0 1) fig1Partition) ∧
      ¬ TauCeti.IsOptimalCoupling (sqEuclidCost 2)
        (TauCeti.graphPlan (piecewiseSymmMap (Equiv.swap 0 1) fig1Partition)
          (partitionMeasure fig1Partition))
        (partitionMeasure fig1Partition)
        (partitionMeasure (symmPartition (Equiv.swap 0 1) fig1Partition)) := by
  let S₁ : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}
  let S₂ : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)}
  have h1 : fig1Partition.diagram.cells = S₁.map fin2ProdEquiv.symm.toEmbedding := by
    rw [cells_fig1Partition]
    decide
  have h2 :
      (symmPartition (Equiv.swap (0 : Fin 2) 1) fig1Partition).diagram.cells =
        S₂.map fin2ProdEquiv.symm.toEmbedding := by
    rw [symmPartition_fig1, cells_fig1SymmPartition]
    decide
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦
    if p = (1, 0) then (2, 0)
    else if p = (1, 1) then (3, 0)
    else if p = (0, 1) then (1, 0)
    else if p = (0, 2) then (1, 1)
    else if p = (0, 3) then (0, 1)
    else p
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦
    if q = (2, 0) then (1, 0)
    else if q = (3, 0) then (1, 1)
    else if q = (1, 0) then (0, 1)
    else if q = (1, 1) then (0, 2)
    else if q = (0, 1) then (0, 3)
    else q
  let τ' := cellEquivOfProd2 fig1Partition
    (symmPartition (Equiv.swap (0 : Fin 2) 1) fig1Partition) S₁ S₂ h1 h2
    f g (by decide) (by decide) (by decide) (by decide)
  let γ' := inducedBijectionCoupling fig1Partition
    (symmPartition (Equiv.swap (0 : Fin 2) 1) fig1Partition) τ'
  have hγ' : TauCeti.IsCoupling γ' (partitionMeasure fig1Partition)
      (partitionMeasure (symmPartition (Equiv.swap (0 : Fin 2) 1) fig1Partition)) :=
    isCoupling_inducedBijectionCoupling fig1Partition _ τ'
  have hcost' : ∫⁻ z, sqEuclidCost 2 z ∂γ' = ENNReal.ofReal (7 / 3) := by
    rw [lintegral_sqEuclidCost_cellEquivOfProd2]
    congr 1
    simp only [S₁]
    norm_num [f]
  have hcost :
      ∫⁻ z, sqEuclidCost 2 z
          ∂(TauCeti.graphPlan (piecewiseSymmMap (Equiv.swap 0 1) fig1Partition)
            (partitionMeasure fig1Partition)) =
        ENNReal.ofReal (13 / 3) := by
    rw [lintegral_sqEuclidCost_piecewiseSymmMap (Equiv.swap (0 : Fin 2) 1)
      (Equiv.swap_mul_self 0 1) fig1Partition]
    have hsdiff :
        fig1Partition.diagram.cells \
            (symmPartition (Equiv.swap (0 : Fin 2) 1) fig1Partition).diagram.cells =
          {![0, 2], ![0, 3]} := by
      rw [symmPartition_fig1, cells_fig1Partition, cells_fig1SymmPartition]
      decide
    have hne : (![0, 2] : Fin 2 → ℕ) ≠ ![0, 3] := by decide
    rw [hsdiff, Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
      dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![0, 2],
      dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![0, 3]]
    norm_num
  refine ⟨map_piecewiseSymmMap_eq_of_involution (Equiv.swap (0 : Fin 2) 1)
    (Equiv.swap_mul_self 0 1) fig1Partition, not_isOptimalCoupling_of_lintegral_lt hγ' ?_⟩
  rw [hcost', hcost]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

/-- Counterexample showing that in dimension $m \ge 2$, even for a coordinate transposition
$\sigma = \mathrm{swap}\;0\;1$, `piecewiseSymmMap σ π` need not be optimal for the Euclidean
distance cost `euclidCost 3`
(`ENNReal.ofReal (Real.sqrt 2 / 2) > ENNReal.ofReal (Real.sqrt 2 / 3)`). -/
theorem erratum_thmMain_piecewiseMap_not_optimal_l2 :
    ∃ (π : MultiDimPartition 2 6) (σ : Equiv.Perm (Fin 3)),
      (partitionMeasure π).map (piecewiseSymmMap σ π) =
          partitionMeasure (symmPartition σ π) ∧
        ¬ TauCeti.IsOptimalCoupling (euclidCost 3)
          (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π))
          (partitionMeasure π) (partitionMeasure (symmPartition σ π)) := by
  let S₁ : Finset (ℕ × ℕ × ℕ) :=
    {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (1, 0, 1)}
  let π : MultiDimPartition 2 6 := ofProdFinset3 S₁ (by decide) (by decide)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ : σ * σ = 1 := Equiv.swap_mul_self 0 1
  let S₂ : Finset (ℕ × ℕ × ℕ) := S₁.image swap01Triple
  have h1 : π.diagram.cells = S₁.map fin3ProdEquiv.symm.toEmbedding := cells_ofProdFinset3 S₁ _ _
  have h2 : (symmPartition σ π).diagram.cells = S₂.map fin3ProdEquiv.symm.toEmbedding := by
    dsimp only [π, σ]
    exact symmPartition_swap01_ofProdFinset3 S₁ _ _
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun p ↦
    if p = (0, 2, 0) then (0, 1, 1)
    else if p = (1, 0, 1) then (2, 0, 0)
    else p
  let g : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun q ↦
    if q = (0, 1, 1) then (0, 2, 0)
    else if q = (2, 0, 0) then (1, 0, 1)
    else q
  let τ' := cellEquivOfProd3 π (symmPartition σ π) S₁ S₂ h1 h2
    f g (by decide) (by decide) (by decide) (by decide)
  let γ' := inducedBijectionCoupling π (symmPartition σ π) τ'
  have hγ' : TauCeti.IsCoupling γ' (partitionMeasure π) (partitionMeasure (symmPartition σ π)) :=
    isCoupling_inducedBijectionCoupling π (symmPartition σ π) τ'
  have hcost' : ∫⁻ z, euclidCost 3 z ∂γ' = ENNReal.ofReal (Real.sqrt 2 / 3) := by
    rw [lintegral_euclidCost_cellEquivOfProd3]
    congr 1
    simp only [S₁, f]
    norm_num
    ring
  have hcost :
      ∫⁻ z, euclidCost 3 z
          ∂(TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π)) =
        ENNReal.ofReal (Real.sqrt 2 / 2) := by
    rw [lintegral_euclidCost_piecewiseSymmMap σ hσ π]
    have hsdiff :
        π.diagram.cells \ (symmPartition σ π).diagram.cells = {![0, 2, 0], ![1, 0, 1]} := by
      dsimp only [π, σ]
      rw [sdiff_swap01_ofProdFinset3]
      have hset : S₁ \ S₁.image swap01Triple = {(0, 2, 0), (1, 0, 1)} := by decide
      rw [hset, Finset.map_insert, Finset.map_singleton]
      rfl
    have hne : (![0, 2, 0] : Fin 3 → ℕ) ≠ ![1, 0, 1] := by decide
    have hd1 : dist (cellPoint ![0, 2, 0]) (symmLinearIso 2 σ (cellPoint ![0, 2, 0])) =
        2 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq dist_nonneg, dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![0, 2, 0]]
      have h8 : (2 * (((![0, 2, 0] : Fin 3 → ℕ) 0 : ℝ) -
          ((![0, 2, 0] : Fin 3 → ℕ) 1 : ℝ)) ^ 2 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hd2 : dist (cellPoint ![1, 0, 1]) (symmLinearIso 2 σ (cellPoint ![1, 0, 1])) =
        Real.sqrt 2 := by
      rw [← Real.sqrt_sq dist_nonneg, dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![1, 0, 1]]
      norm_num
    rw [hsdiff, Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hd1, hd2]
    congr 1
    ring
  refine ⟨π, σ, map_piecewiseSymmMap_eq_of_involution σ hσ π,
    not_isOptimalCoupling_of_lintegral_lt hγ' ?_⟩
  rw [hcost', hcost]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Counterexample showing that even in dimension $m = 1$ (on the partition `λ = (3, 3, 1, 1)` of
$8$ with $\sigma = \mathrm{swap}\;0\;1$), `piecewiseSymmMap σ π` need not be optimal for Euclidean
distance `euclidCost 2`
(`ENNReal.ofReal (Real.sqrt 2 / 2) > ENNReal.ofReal (Real.sqrt 2 / 4)`). -/
theorem erratum_thmMain_piecewiseMap_not_optimal_l2_dim1 :
    ∃ (π : MultiDimPartition 1 8) (σ : Equiv.Perm (Fin 2)),
      (partitionMeasure π).map (piecewiseSymmMap σ π) =
          partitionMeasure (symmPartition σ π) ∧
        ¬ TauCeti.IsOptimalCoupling (euclidCost 2)
          (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π))
          (partitionMeasure π) (partitionMeasure (symmPartition σ π)) := by
  let S₁ : Finset (ℕ × ℕ) :=
    {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)}
  let π : MultiDimPartition 1 8 := ofProdFinset2 S₁ (by decide) (by decide)
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hσ : σ * σ = 1 := Equiv.swap_mul_self 0 1
  let S₂ : Finset (ℕ × ℕ) := S₁.image swap01Pair
  have h1 : π.diagram.cells = S₁.map fin2ProdEquiv.symm.toEmbedding := cells_ofProdFinset2 S₁ _ _
  have h2 : (symmPartition σ π).diagram.cells = S₂.map fin2ProdEquiv.symm.toEmbedding := by
    dsimp only [π, σ]
    exact symmPartition_swap01_ofProdFinset2 S₁ _ _
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦
    if p = (1, 2) then (0, 3)
    else if p = (3, 0) then (2, 1)
    else p
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦
    if q = (0, 3) then (1, 2)
    else if q = (2, 1) then (3, 0)
    else q
  let τ' := cellEquivOfProd2 π (symmPartition σ π) S₁ S₂ h1 h2
    f g (by decide) (by decide) (by decide) (by decide)
  let γ' := inducedBijectionCoupling π (symmPartition σ π) τ'
  have hγ' : TauCeti.IsCoupling γ' (partitionMeasure π) (partitionMeasure (symmPartition σ π)) :=
    isCoupling_inducedBijectionCoupling π (symmPartition σ π) τ'
  have hcost' : ∫⁻ z, euclidCost 2 z ∂γ' = ENNReal.ofReal (Real.sqrt 2 / 4) := by
    rw [lintegral_euclidCost_cellEquivOfProd2]
    congr 1
    simp only [S₁, f]
    norm_num
    ring
  have hcost :
      ∫⁻ z, euclidCost 2 z
          ∂(TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π)) =
        ENNReal.ofReal (Real.sqrt 2 / 2) := by
    rw [lintegral_euclidCost_piecewiseSymmMap σ hσ π]
    have hsdiff :
        π.diagram.cells \ (symmPartition σ π).diagram.cells = {![1, 2], ![3, 0]} := by
      dsimp only [π, σ]
      rw [sdiff_swap01_ofProdFinset2]
      have hset : S₁ \ S₁.image swap01Pair = {(1, 2), (3, 0)} := by decide
      rw [hset, Finset.map_insert, Finset.map_singleton]
      rfl
    have hne : (![1, 2] : Fin 2 → ℕ) ≠ ![3, 0] := by decide
    have hd1 : dist (cellPoint ![1, 2]) (symmLinearIso 1 σ (cellPoint ![1, 2])) =
        Real.sqrt 2 := by
      rw [← Real.sqrt_sq dist_nonneg, dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![1, 2]]
      norm_num
    have hd2 : dist (cellPoint ![3, 0]) (symmLinearIso 1 σ (cellPoint ![3, 0])) =
        3 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq dist_nonneg, dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![3, 0]]
      have h18 : (2 * (((![3, 0] : Fin 2 → ℕ) 0 : ℝ) -
          ((![3, 0] : Fin 2 → ℕ) 1 : ℝ)) ^ 2 : ℝ) = 3 ^ 2 * 2 := by norm_num
      rw [h18, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsdiff, Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hd1, hd2]
    congr 1
    ring
  refine ⟨π, σ, map_piecewiseSymmMap_eq_of_involution σ hσ π,
    not_isOptimalCoupling_of_lintegral_lt hγ' ?_⟩
  rw [hcost', hcost]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-! ### 3. Positive 1-Wasserstein optimality on Figure 1 -/

/-- Contrasting with `erratum_thmMain_piecewiseMap_not_optimal_fig1` (which disproves squared
`2`-Wasserstein optimality on Figure 1), on `fig1Partition` (`(4, 2) ∈ P₁(6)`) with
`σ = Equiv.swap 0 1`, `piecewiseSymmMap` IS optimal for Euclidean distance `euclidCost 2` (`W₁`),
certified via the `1`-Lipschitz Kantorovich potential `(x₁ - x₀) / √2` giving
`W₁ = 5√2 / 6`. -/
theorem fig1_piecewiseSymmMap_optimal_euclid :
    TauCeti.IsOptimalCoupling (euclidCost 2)
        (TauCeti.graphPlan (piecewiseSymmMap (Equiv.swap 0 1) fig1Partition)
          (partitionMeasure fig1Partition))
        (partitionMeasure fig1Partition)
        (partitionMeasure (symmPartition (Equiv.swap 0 1) fig1Partition)) ∧
      TauCeti.IsKantorovichOptimalTransportMap (euclidCost 2)
        (partitionMeasure fig1Partition)
        (partitionMeasure (symmPartition (Equiv.swap 0 1) fig1Partition))
        (piecewiseSymmMap (Equiv.swap 0 1) fig1Partition) ∧
      TauCeti.wassersteinEDist 1 (partitionMeasure fig1Partition)
          (partitionMeasure (symmPartition (Equiv.swap 0 1) fig1Partition)) =
        ENNReal.ofReal (5 * Real.sqrt 2 / 6) := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hσ : σ * σ = 1 := Equiv.swap_mul_self 0 1
  have hcost :
      ∫⁻ z, euclidCost 2 z
          ∂(TauCeti.graphPlan (piecewiseSymmMap σ fig1Partition)
            (partitionMeasure fig1Partition)) =
        ENNReal.ofReal (5 * Real.sqrt 2 / 6) := by
    rw [lintegral_euclidCost_piecewiseSymmMap σ hσ fig1Partition]
    have hsdiff :
        fig1Partition.diagram.cells \ (symmPartition σ fig1Partition).diagram.cells =
          {![0, 2], ![0, 3]} := by
      dsimp only [σ]
      rw [symmPartition_fig1, cells_fig1Partition, cells_fig1SymmPartition]
      decide
    have hne : (![0, 2] : Fin 2 → ℕ) ≠ ![0, 3] := by decide
    have hd1 : dist (cellPoint ![0, 2]) (symmLinearIso 1 σ (cellPoint ![0, 2])) =
        2 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq dist_nonneg, dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![0, 2]]
      have h8 : (2 * (((![0, 2] : Fin 2 → ℕ) 0 : ℝ) -
          ((![0, 2] : Fin 2 → ℕ) 1 : ℝ)) ^ 2 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hd2 : dist (cellPoint ![0, 3]) (symmLinearIso 1 σ (cellPoint ![0, 3])) =
        3 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq dist_nonneg, dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![0, 3]]
      have h18 : (2 * (((![0, 3] : Fin 2 → ℕ) 0 : ℝ) -
          ((![0, 3] : Fin 2 → ℕ) 1 : ℝ)) ^ 2 : ℝ) = 3 ^ 2 * 2 := by norm_num
      rw [h18, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsdiff, Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hd1, hd2]
    congr 1
    ring
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 1 - x 0) / Real.sqrt 2
  have hLip : LipschitzWith 1 φ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hsq_le : (φ x - φ y) ^ 2 ≤ dist x y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
      have hdiv : φ x - φ y = ((x 1 - y 1) - (x 0 - y 0)) / Real.sqrt 2 := by
        simp only [φ]
        ring
      rw [hdiv, div_pow, Real.sq_sqrt (by norm_num)]
      have hcross : ((x 1 - y 1) - (x 0 - y 0)) ^ 2 ≤
          2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
        nlinarith [sq_nonneg ((x 0 - y 0) + (x 1 - y 1))]
      linarith
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq_le dist_nonneg)
  have hint1 : Integrable φ (partitionMeasure fig1Partition) := by
    rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ φ
  have hint2 : Integrable φ (partitionMeasure (symmPartition σ fig1Partition)) := by
    rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ φ
  have hI1 : ∫ x, φ x ∂partitionMeasure fig1Partition = 5 / (6 * Real.sqrt 2) := by
    rw [partitionMeasure_def, MeasureTheory.integral_uniformProbMeasure,
      Fintype.card_coe, ← MultidimYoungDiagram.volume_def, fig1Partition.volume_eq,
      Finset.sum_coe_sort fig1Partition.diagram.cells (fun c ↦ φ (cellPoint c)),
      cells_fig1Partition, smul_eq_mul]
    have hsum : (∑ c ∈ ({![0, 0], ![0, 1], ![0, 2], ![0, 3], ![1, 0], ![1, 1]} :
        Finset (Fin 2 → ℕ)), φ (cellPoint c)) = 5 / Real.sqrt 2 := by
      simp only [φ, cellPoint_apply]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hsqrt_ne]
      norm_num
    rw [hsum]
    ring
  have hI2 : ∫ x, φ x ∂partitionMeasure (symmPartition σ fig1Partition) =
      -(5 / (6 * Real.sqrt 2)) := by
    rw [partitionMeasure_def, MeasureTheory.integral_uniformProbMeasure,
      Fintype.card_coe, ← MultidimYoungDiagram.volume_def,
      (symmPartition σ fig1Partition).volume_eq,
      Finset.sum_coe_sort (symmPartition σ fig1Partition).diagram.cells (fun c ↦ φ (cellPoint c)),
      show (symmPartition σ fig1Partition).diagram.cells =
          {![0, 0], ![0, 1], ![1, 0], ![1, 1], ![2, 0], ![3, 0]} by
        dsimp only [σ]; rw [symmPartition_fig1, cells_fig1SymmPartition], smul_eq_mul]
    have hsum : (∑ c ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1], ![2, 0], ![3, 0]} :
        Finset (Fin 2 → ℕ)), φ (cellPoint c)) = -(5 / Real.sqrt 2) := by
      simp only [φ, cellPoint_apply]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hsqrt_ne]
      norm_num
    rw [hsum]
    ring
  have hdual := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip hint1 hint2
  have hdiff : ∫ x, φ x ∂partitionMeasure fig1Partition -
      ∫ x, φ x ∂partitionMeasure (symmPartition σ fig1Partition) =
      5 * Real.sqrt 2 / 6 := by
    rw [hI1, hI2]
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp [hsqrt_ne]
    norm_num
  rw [hdiff] at hdual
  have hcoup :
      TauCeti.IsCoupling (TauCeti.graphPlan (piecewiseSymmMap σ fig1Partition)
          (partitionMeasure fig1Partition))
        (partitionMeasure fig1Partition) (partitionMeasure (symmPartition σ fig1Partition)) := by
    rw [← inducedBijectionCoupling_piecewiseSymmEquiv σ hσ fig1Partition]
    exact isCoupling_inducedBijectionCoupling fig1Partition _
      (piecewiseSymmEquiv σ hσ fig1Partition)
  have hupper :
      TauCeti.wassersteinEDist 1 (partitionMeasure fig1Partition)
          (partitionMeasure (symmPartition σ fig1Partition)) ≤
        ENNReal.ofReal (5 * Real.sqrt 2 / 6) := by
    rw [← hcost, ← transportCost_euclidCost_eq]
    exact TauCeti.transportCost_le_lintegral hcoup (euclidCost 2)
  have hw1 : TauCeti.wassersteinEDist 1 (partitionMeasure fig1Partition)
      (partitionMeasure (symmPartition σ fig1Partition)) = ENNReal.ofReal (5 * Real.sqrt 2 / 6) :=
    le_antisymm hupper hdual
  have hopt :
      TauCeti.IsOptimalCoupling (euclidCost 2)
        (TauCeti.graphPlan (piecewiseSymmMap σ fig1Partition) (partitionMeasure fig1Partition))
        (partitionMeasure fig1Partition) (partitionMeasure (symmPartition σ fig1Partition)) := by
    refine ⟨hcoup, le_antisymm ?_ (TauCeti.transportCost_le_lintegral hcoup (euclidCost 2))⟩
    rw [hcost, transportCost_euclidCost_eq, hw1]
  have hmonge :
      TauCeti.IsKantorovichOptimalTransportMap (euclidCost 2)
        (partitionMeasure fig1Partition) (partitionMeasure (symmPartition σ fig1Partition))
        (piecewiseSymmMap σ fig1Partition) :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      (hasLaw_piecewiseSymmMap_of_involution σ hσ fig1Partition)
      (continuous_euclidCost 2).measurable.aemeasurable).mpr hopt
  exact ⟨hopt, hmonge, hw1⟩

end Papers.arxiv_2310_10474
