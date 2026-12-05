module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Babecki, Stefan Steinerberger,
   Rekha R. Thomas, "Spectrahedral Geometry of Graph Sparsifiers", arXiv:2306.06204v1,
   https://arxiv.org/abs/2306.06204v1, DOI: https://doi.org/10.1137/23m1610069. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2306_06204.StructureTheorem

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Bounds on Maximal Sparsification and Exceptions to the Linear Algebra Heuristic

This module formalizes bounds on maximal band-limited graph sparsification and explicit weighted
and unweighted exception families in `Papers.«arxiv-2306.06204»` under standard Lean axioms:

1. **Weighted complete graphs (`exists_isKSparsifier_top_of_add_two_le`,
   `exists_isKSparsifier_top`, `exists_isKSparsifier_top_pred_of_three_le_support`)**:
   Every positively weighted complete graph on `n ≥ 2` vertices admits a `$k$-sparsifier` for all
   `k ≤ n - 2` (`k + 2 ≤ n`), and admits an `(n - 1)`-sparsifier whenever the top eigenvector has
   at least three nonzero coordinates.
2. **Weighted graphs missing one edge with no `(n - 2)`-sparsifiers (`completeMinusLastEdge`,
   `noSparsifierWeight`, `not_isKSparsifier_noSparsifierWeight`,
   `infinite_isospectralLaplacianSet_noSparsifierWeight`)**:
   For every `n ≥ 4`, `(completeMinusLastEdge n, noSparsifierWeight n)` is connected, misses a
   single edge of `⊤`, has an infinite unbounded `(n - 2)`-isospectral Laplacian set independent
   of the choice of eigenbasis, and admits no `(n - 2)`-sparsifiers.
3. **Unweighted complete graphs missing one edge
   (`starGraph_isKIsospectralSubgraph_two_of_missing_one_edge`,
   `exists_isTree_isKSparsifier_two_of_missing_one_edge`,
   `completeMinusLastEdge_three_counterexample`)**:
   For `n ≥ 3`, every star centered outside the missing edge carries weight `n - 2` as a
   `2`-isospectral spanning tree in $\mathrm{Sp}_G(2)$ for every Laplacian eigenbasis; for
   `n ≥ 4` this yields a spanning-tree `2`-sparsifier, whereas at `n = 3` the graph is already a
   tree and admits no `2`-sparsifier.

## Main declarations

- `isKIsospectralSubgraph_iff_of_isospectralLaplacianSet_eq`,
  `isKSparsifier_iff_of_isospectralLaplacianSet_eq`
- `exists_isKSparsifier_top_of_add_two_le`, `exists_isKSparsifier_top`,
  `exists_isKSparsifier_top_pred_of_three_le_support`
- `completeMinusLastEdge`, `noSparsifierWeight`, `isPosEdgeWeight_noSparsifierWeight`,
  `IsLaplacianEigenbasis.noSparsifierWeight_eigenvalues`,
  `isospectralLaplacianSet_noSparsifierWeight_eq`,
  `infinite_isospectralLaplacianSet_noSparsifierWeight`,
  `not_isKSparsifier_noSparsifierWeight`, `exists_weighted_missing_one_edge_no_sparsifier`
- `IsLaplacianEigenbasis.complete_minus_one_edge_eigenvalues`,
  `isospectralLaplacianSet_complete_minus_one_edge_two_eq`,
  `starGraph_isKIsospectralSubgraph_two_of_missing_one_edge`,
  `exists_isTree_isKSparsifier_two_of_missing_one_edge`,
  `completeMinusLastEdge_three_counterexample`

## Source correspondence

`main.tex` (`arXiv:2306.06204`):
- `\label{thm:Kn sparsifies for all k}` / `\label{lem: weighted complete sparsifies}`:
  `exists_isKSparsifier_top_of_add_two_le`, `exists_isKSparsifier_top`.
- `\label{prop:n-1 sparsifier}`: `exists_isKSparsifier_top_pred_of_three_le_support`.
- `\label{thm: graphs with no n-2 sparsifiers}`: `completeMinusLastEdge`, `noSparsifierWeight`,
  `IsLaplacianEigenbasis.noSparsifierWeight_eigenvalues`,
  `infinite_isospectralLaplacianSet_noSparsifierWeight`,
  `not_isKSparsifier_noSparsifierWeight`, `exists_weighted_missing_one_edge_no_sparsifier`.
- `\label{thm: unweighted complete minus one edge, SP2}`:
  `starGraph_isKIsospectralSubgraph_two_of_missing_one_edge`,
  `exists_isTree_isKSparsifier_two_of_missing_one_edge`,
  `completeMinusLastEdge_three_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204
open Matrix SimpleGraph
open scoped BigOperators Matrix

/-! ### Shared Basis-Transfer and Off-Diagonal Matrix Equality Helpers -/
section SharedHelpers

/-- Equality of `isospectralLaplacianSet` transfers `IsKIsospectralSubgraph` across eigenbases. -/
theorem isKIsospectralSubgraph_iff_of_isospectralLaplacianSet_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G H : SimpleGraph V} {w w' : V → V → ℝ} {n : ℕ}
    {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → V → ℝ} {k : ℕ}
    (hEq : isospectralLaplacianSet G w lam₁ phi₁ k = isospectralLaplacianSet G w lam₂ phi₂ k) :
    IsKIsospectralSubgraph G w lam₁ phi₁ k H w' ↔
      IsKIsospectralSubgraph G w lam₂ phi₂ k H w' := by
  by_cases hw' : IsPosEdgeWeight H w'
  · rw [← weightedLapMatrix_mem_isospectralLaplacianSet_iff hw', hEq,
      weightedLapMatrix_mem_isospectralLaplacianSet_iff hw']
  · exact ⟨fun h ↦ False.elim (hw' h.isPosEdgeWeight), fun h ↦ False.elim (hw' h.isPosEdgeWeight)⟩

/-- Equality of `isospectralLaplacianSet` transfers `IsKSparsifier` across eigenbases. -/
theorem isKSparsifier_iff_of_isospectralLaplacianSet_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {w w' : V → V → ℝ} {n : ℕ}
    {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → V → ℝ} {k : ℕ}
    (hEq : isospectralLaplacianSet G w lam₁ phi₁ k = isospectralLaplacianSet G w lam₂ phi₂ k) :
    IsKSparsifier G w lam₁ phi₁ k H w' ↔ IsKSparsifier G w lam₂ phi₂ k H w' := by
  rw [isKSparsifier_iff, isKSparsifier_iff,
    isKIsospectralSubgraph_iff_of_isospectralLaplacianSet_eq hEq]

private lemma matrix_eq_of_mulVec_one_eq_zero_of_offDiag_eq {V : Type*} [Fintype V]
    {A B : Matrix V V ℝ} (hA : A *ᵥ 1 = 0) (hB : B *ᵥ 1 = 0)
    (hoff : ∀ i j, i ≠ j → A i j = B i j) : A = B := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij; have hiA := congrFun hA i; have hiB := congrFun hB i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hiA hiB
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hiA hiB
    have hsum : ∑ x ∈ Finset.univ.erase i, A i x = ∑ x ∈ Finset.univ.erase i, B i x :=
      Finset.sum_congr rfl fun x hx ↦ hoff i x (Finset.ne_of_mem_erase hx).symm
    linarith
  · exact hoff i j hij

private lemma vecMulVec_mulVec {V : Type*} [Fintype V] (u v x : V → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext w; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end SharedHelpers

/-! ### Weighted Complete Graph Sparsification and Rank-One Perturbations -/
section WeightedCompleteSparsification

private lemma nonpos_smul_of_forall_dotProduct_mul_nonpos {m : ℕ} {x y : Fin m → ℝ} (hx : x ≠ 0)
    (h : ∀ u : Fin m → ℝ, (x ⬝ᵥ u) * (y ⬝ᵥ u) ≤ 0) : ∃ β : ℝ, β ≤ 0 ∧ y = β • x := by
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  let β : ℝ := (x ⬝ᵥ y) / (x ⬝ᵥ x)
  let z : Fin m → ℝ := y - β • x
  have hxz : x ⬝ᵥ z = 0 := by
    simp only [z, β, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hxx.ne', sub_self]
  have hz0 : z = 0 := by
    by_contra hzne
    have hzz : 0 < z ⬝ᵥ z := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hzne
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
    let u : Fin m → ℝ := x + ((1 - x ⬝ᵥ y) / (z ⬝ᵥ z)) • z
    have hxu : x ⬝ᵥ u = x ⬝ᵥ x := by
      simp [u, dotProduct_add, dotProduct_smul, hxz]
    have hzu : z ⬝ᵥ u = 1 - x ⬝ᵥ y := by
      rw [dotProduct_comm, add_dotProduct, hxz, zero_add, smul_dotProduct,
        smul_eq_mul, div_mul_cancel₀ _ hzz.ne']
    have hyu : y ⬝ᵥ u = 1 := by
      have hy_eq : y = β • x + z := by simp [z]
      rw [hy_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hxu, hzu]
      simp only [β]; rw [div_mul_cancel₀ _ hxx.ne']; ring
    have hle := h u
    rw [hxu, hyu, mul_one] at hle
    linarith
  have hy_eq : y = β • x := sub_eq_zero.mp hz0
  have hβ : β ≤ 0 := by
    have hle := h x
    rw [hy_eq, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_comm (x ⬝ᵥ x) β, mul_assoc] at hle
    exact nonpos_of_mul_nonpos_left hle (mul_pos hxx hxx)
  exact ⟨β, hβ, hy_eq⟩

private lemma exists_ne_and_dotProduct_mul_pos {V : Type*} [Fintype V] {m : ℕ} (hm : 2 ≤ m)
    (A : Matrix V (Fin m) ℝ) (hATA : Aᵀ * A = 1) :
    ∃ s t : V, s ≠ t ∧ ∃ u : Fin m → ℝ, 0 < ((fun j ↦ A s j) ⬝ᵥ u) * ((fun j ↦ A t j) ⬝ᵥ u) := by
  classical
  by_contra! hall
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  have hcol0 : ∑ s : V, A s i0 * A s i0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hATA i0) i0
  obtain ⟨s₁, _, hs₁⟩ : ∃ s ∈ (Finset.univ : Finset V), A s i0 * A s i0 ≠ 0 := by
    by_contra! h0; rw [Finset.sum_eq_zero h0] at hcol0; norm_num at hcol0
  have hs₁_i0 : A s₁ i0 ≠ 0 := fun h ↦ hs₁ (by simp [h])
  have hs₁_ne : (fun j ↦ A s₁ j) ≠ 0 := fun h ↦ hs₁_i0 (congrFun h i0)
  have hcollin : ∀ t : V, ∃ γ : ℝ, (fun j ↦ A t j) = γ • fun j ↦ A s₁ j := fun t ↦ by
    by_cases hts : t = s₁
    · subst hts; exact ⟨1, by simp⟩
    · obtain ⟨β, -, hβ⟩ := nonpos_smul_of_forall_dotProduct_mul_nonpos hs₁_ne
        (hall s₁ t (Ne.symm hts))
      exact ⟨β, hβ⟩
  let ubot : Fin m → ℝ := fun j ↦ if j = i0 then A s₁ i1 else if j = i1 then -A s₁ i0 else 0
  have hs₁_orth : (fun j ↦ A s₁ j) ⬝ᵥ ubot = 0 := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, A s₁ x * ubot x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hx1, hx0⟩
        simp [ubot, hx1, Finset.ne_of_mem_erase hx0]
    simp only [ubot, ↓reduceIte, hi01.symm, hrest, add_zero]; ring
  have hAu : A *ᵥ ubot = 0 := by
    ext t; obtain ⟨γ, hγ⟩ := hcollin t
    change (fun j ↦ A t j) ⬝ᵥ ubot = 0
    rw [hγ, smul_dotProduct, hs₁_orth, smul_zero]
  have hu0 : ubot = 0 := by
    calc ubot = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ ubot := (one_mulVec ubot).symm
      _ = (Aᵀ * A) *ᵥ ubot := by rw [hATA]
      _ = Aᵀ *ᵥ (A *ᵥ ubot) := (mulVec_mulVec ubot Aᵀ A).symm
      _ = 0 := by rw [hAu, mulVec_zero]
  have hval := congrFun hu0 i1
  simp only [ubot, hi01.symm, ↓reduceIte, Pi.zero_apply] at hval
  exact hs₁_i0 (neg_eq_zero.mp hval)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every positively weighted complete graph on `n` vertices admits a `$k$-sparsifier` whenever
`k + 2 ≤ n`. -/
theorem exists_isKSparsifier_top_of_add_two_le {w : V → V → ℝ} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}
    (hw : IsPosEdgeWeight (⊤ : SimpleGraph V) w)
    (hBasis : IsLaplacianEigenbasis (⊤ : SimpleGraph V) w lam phi) (hk : k + 2 ≤ n) :
    ∃ H w', IsKSparsifier (⊤ : SimpleGraph V) w lam phi k H w' := by
  by_cases hk0 : k = 0
  · subst hk0
    have hcard : 1 < Fintype.card V := by rw [hBasis.card_eq]; omega
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card hcard
    have hlt : (⊥ : SimpleGraph V) < ⊤ := lt_of_le_of_ne bot_le fun hEq ↦ by
      have hadj : (⊤ : SimpleGraph V).Adj u v := by simp [huv]
      rw [← hEq] at hadj; exact hadj
    exact ⟨⊥, 0, hlt, (isKIsospectralSubgraph_zero_iff hBasis.card_eq lam phi).mpr
      ⟨bot_le, isPosEdgeWeight_bot_zero⟩⟩
  · have hk1 : 1 ≤ k := Nat.pos_iff_ne_zero.mpr hk0
    have hkn : k ≤ n := by omega
    obtain ⟨s₀, t₀, hst₀, u, hpos₀⟩ := exists_ne_and_dotProduct_mul_pos (by omega : 2 ≤ n - k)
      (highEigenMatrix phi k) (hBasis.isOrderedEigenbasis.transpose_highEigenMatrix_mul_self k)
    let c : V → Fin (n - k) → ℝ := fun s j ↦ highEigenMatrix phi k s j
    let prod : V × V → ℝ := fun p ↦ (c p.1 ⬝ᵥ u) * (c p.2 ⬝ᵥ u)
    let P : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ 0 < prod p
    have hP_ne : P.Nonempty := ⟨(s₀, t₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst₀, hpos₀⟩⟩
    let ratio : V × V → ℝ := fun p ↦ w p.1 p.2 / prod p
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := P.exists_min_image ratio hP_ne
    rcases Finset.mem_filter.mp hp₀_mem with ⟨_, hp₀_ne, hp₀_prod⟩
    have hp₀_adj : (⊤ : SimpleGraph V).Adj p₀.1 p₀.2 := by simp [hp₀_ne]
    let α : ℝ := ratio p₀
    have hα_pos : 0 < α := div_pos (hw.pos hp₀_adj) hp₀_prod
    let d : Fin (n - k) → ℝ := fun r ↦ lam ⟨k + r.1, by omega⟩ - lam ⟨k - 1, by omega⟩
    let Y₀ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := Matrix.diagonal d
    let Ybar : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := vecMulVec u u
    let Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := Y₀ + α • Ybar
    have hY₀_psd : Y₀.PosSemidef :=
      PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_diagonal d))
        fun x ↦ by
          rw [star_trivial]; simp only [Y₀, dotProduct, mulVec, diagonal_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_nonneg fun r _ ↦ ?_
          have hd_nn : 0 ≤ d r := sub_nonneg.mpr
            (hBasis.isOrderedEigenbasis.monotone_lam (Fin.mk_le_mk.mpr (by omega)))
          nlinarith [mul_self_nonneg (x r)]
    have hYbar_psd : Ybar.PosSemidef := by
      simpa only [Ybar, star_trivial] using posSemidef_vecMulVec_self_star u
    have hY_psd : Y.PosSemidef := hY₀_psd.add (hYbar_psd.smul hα_pos.le)
    let L := isospectralPencilEval lam phi k hk1 hkn Y
    have hL_entry : ∀ s t : V, s ≠ t → L s t = -w s t + α * prod (s, t) := fun s t hst ↦ by
      have hL₀ := congrFun (congrFun
        (hBasis.weightedLapMatrix_eq_isospectralPencilEval_diagonal hk1 hkn) s) t
      have hadj : (⊤ : SimpleGraph V).Adj s t := by simp [hst]
      rw [weightedLapMatrix_apply_of_adj (⊤ : SimpleGraph V) w hadj] at hL₀
      have hYbar_st : (highEigenMatrix phi k * Ybar * (highEigenMatrix phi k)ᵀ) s t =
          prod (s, t) := by
        rw [highEigenMatrix_mul_mul_transpose_apply]
        simp only [Ybar, c, prod, mulVec, dotProduct, vecMulVec_apply]
        calc ∑ i : Fin (n - k), highEigenMatrix phi k s i *
              ∑ j : Fin (n - k), u i * u j * highEigenMatrix phi k t j
            = ∑ i : Fin (n - k), (highEigenMatrix phi k s i * u i) *
                ∑ j : Fin (n - k), highEigenMatrix phi k t j * u j :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i : Fin (n - k), highEigenMatrix phi k s i * u i) *
                ∑ j : Fin (n - k), highEigenMatrix phi k t j * u j :=
              (Finset.sum_mul _ _ _).symm
      calc L s t = isospectralPencilEval lam phi k hk1 hkn Y₀ s t +
            α * (highEigenMatrix phi k * Ybar * (highEigenMatrix phi k)ᵀ) s t := by
            simp only [L, Y, isospectralPencilEval_def, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = -w s t + α * prod (s, t) := by rw [← hL₀, hYbar_st]
    have hL_mem : L ∈ isospectralLaplacianSet (⊤ : SimpleGraph V) w lam phi k := by
      rw [isospectralLaplacianSet_eq_pencilSet hBasis hk1 hkn]
      refine ⟨Y, hY_psd, rfl, fun s t hadj ↦ ?_, fun _ _ hne hna ↦ False.elim (hna (by simp [hne]))⟩
      have hst : s ≠ t := hadj.ne
      rw [hL_entry s t hst]
      by_cases hpr : 0 < prod (s, t)
      · have hmem : (s, t) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, hpr⟩
        have hle : α ≤ w s t / prod (s, t) := hp₀_min (s, t) hmem
        have hmul := (le_div_iff₀ hpr).mp hle
        linarith
      · have hnp : prod (s, t) ≤ 0 := not_lt.mp hpr
        have hw_pos : 0 < w s t := hw.pos hadj
        nlinarith
    obtain ⟨H, w', hIso, hLH⟩ := (mem_isospectralLaplacianSet_iff _ _ _ _ _ _).mp hL_mem
    have hL_zero : H.weightedLapMatrix w' p₀.1 p₀.2 = 0 := by
      rw [← hLH, hL_entry p₀.1 p₀.2 hp₀_ne]
      simp only [α, ratio]
      rw [div_mul_cancel₀ _ hp₀_prod.ne']; ring
    have hnot_adj : ¬H.Adj p₀.1 p₀.2 :=
      (hIso.isPosEdgeWeight.not_adj_iff_weightedLapMatrix_eq_zero hp₀_ne).mpr hL_zero
    have hlt : H < ⊤ := lt_of_le_of_ne hIso.le fun hEq ↦ hnot_adj (hEq ▸ hp₀_adj)
    exact ⟨H, w', hlt, hIso⟩

/-- Every positively weighted complete graph on `n ≥ 2` vertices admits a `$k$-sparsifier` for
all `k ≤ n - 2`. -/
theorem exists_isKSparsifier_top {w : V → V → ℝ} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}
    (hw : IsPosEdgeWeight (⊤ : SimpleGraph V) w)
    (hBasis : IsLaplacianEigenbasis (⊤ : SimpleGraph V) w lam phi)
    (hn : 2 ≤ n) (hk : k ≤ n - 2) :
    ∃ H w', IsKSparsifier (⊤ : SimpleGraph V) w lam phi k H w' :=
  exists_isKSparsifier_top_of_add_two_le hw hBasis (by omega)

/-- If `(⊤, w)` is a positively weighted complete graph on `n ≥ 1` vertices whose last eigenvector
`phi ⟨n - 1, _⟩` has at least three nonzero coordinates, then `(⊤, w)` admits an
`(n - 1)`-sparsifier. -/
theorem exists_isKSparsifier_top_pred_of_three_le_support {w : V → V → ℝ} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hw : IsPosEdgeWeight (⊤ : SimpleGraph V) w)
    (hBasis : IsLaplacianEigenbasis (⊤ : SimpleGraph V) w lam phi) (hn : 1 ≤ n)
    (hsupp : 3 ≤ (Finset.univ.filter fun v : V ↦ phi ⟨n - 1, by omega⟩ v ≠ 0).card) :
    ∃ H w', IsKSparsifier (⊤ : SimpleGraph V) w lam phi (n - 1) H w' := by
  let idxN : Fin n := ⟨n - 1, by omega⟩
  let φ : V → ℝ := phi idxN
  have hn3 : 3 ≤ n := by
    have hle : (Finset.univ.filter fun v : V ↦ φ v ≠ 0).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    have hsupp' : 3 ≤ (Finset.univ.filter fun v : V ↦ φ v ≠ 0).card := hsupp
    rw [hBasis.card_eq] at hle; omega
  let Spos : Finset V := Finset.univ.filter fun v : V ↦ 0 < φ v
  let Sneg : Finset V := Finset.univ.filter fun v : V ↦ φ v < 0
  have hsub : (Finset.univ.filter fun v : V ↦ φ v ≠ 0) ⊆ Spos ∪ Sneg := fun v hv ↦ by
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp hv).2 with hlt | hgt
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hgt⟩)
  have hcards : 3 ≤ Spos.card + Sneg.card :=
    le_trans hsupp (le_trans (Finset.card_le_card hsub) (Finset.card_union_le Spos Sneg))
  obtain ⟨u₀, v₀, huv₀, hprod₀⟩ : ∃ u₀ v₀ : V, u₀ ≠ v₀ ∧ 0 < φ u₀ * φ v₀ := by
    by_cases h2 : 2 ≤ Spos.card
    · obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by omega : 1 < Spos.card)
      exact ⟨u₀, v₀, huv₀, mul_pos (Finset.mem_filter.mp hu₀).2 (Finset.mem_filter.mp hv₀).2⟩
    · obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by omega : 1 < Sneg.card)
      exact ⟨u₀, v₀, huv₀,
        mul_pos_of_neg_of_neg (Finset.mem_filter.mp hu₀).2 (Finset.mem_filter.mp hv₀).2⟩
  let P : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ 0 < φ p.1 * φ p.2
  have hP_ne : P.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀, hprod₀⟩⟩
  let ratio : V × V → ℝ := fun p ↦ w p.1 p.2 / (φ p.1 * φ p.2)
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := P.exists_min_image ratio hP_ne
  rcases Finset.mem_filter.mp hp₀_mem with ⟨_, hp₀_ne, hp₀_prod⟩
  have hp₀_adj : (⊤ : SimpleGraph V).Adj p₀.1 p₀.2 := by simp [hp₀_ne]
  let c : ℝ := ratio p₀
  have hc_pos : 0 < c := div_pos (hw.pos hp₀_adj) hp₀_prod
  let LH : Matrix V V ℝ := (⊤ : SimpleGraph V).weightedLapMatrix w + c • vecMulVec φ φ
  have hLH_symm : LH.IsSymm := hw.isSymm_weightedLapMatrix.add (by
    ext x y; simp [Matrix.smul_apply, vecMulVec_apply, mul_comm])
  have hφ_sum : φ ⬝ᵥ (1 : V → ℝ) = 0 := by
    simpa [dotProduct] using hBasis.sum_phi_eq_zero_of_pos (i := idxN) (by simp [idxN]; omega)
  have hLH_one : LH *ᵥ 1 = 0 := by
    rw [add_mulVec, hw.weightedLapMatrix_mulVec_one, zero_add, smul_mulVec, vecMulVec_mulVec,
      hφ_sum, zero_smul, smul_zero]
  have hLH_neg : ∀ s t : V, (⊤ : SimpleGraph V).Adj s t → LH s t ≤ 0 := fun s t hadj ↦ by
    have hst : s ≠ t := hadj.ne
    change (⊤ : SimpleGraph V).weightedLapMatrix w s t + c * (φ s * φ t) ≤ 0
    rw [weightedLapMatrix_apply_of_adj (⊤ : SimpleGraph V) w hadj]
    by_cases hpr : 0 < φ s * φ t
    · have hle := hp₀_min (s, t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, hpr⟩)
      have hmul := (le_div_iff₀ hpr).mp hle
      linarith
    · have hw_pos := hw.pos hadj
      nlinarith [not_lt.mp hpr]
  obtain ⟨H, w', hHG, hw', hHL⟩ :=
    (exists_le_isPosEdgeWeight_weightedLapMatrix_eq_iff (⊤ : SimpleGraph V) LH).mpr
      ⟨hLH_symm, hLH_one, hLH_neg, fun _ _ hne hna ↦ False.elim (hna (by simp [hne]))⟩
  let lam' : Fin n → ℝ := fun i ↦ if i = idxN then lam i + c else lam i
  have hBasis' : IsOrderedEigenbasis (H.weightedLapMatrix w') lam' phi := by
    rw [hHL]
    refine ⟨hBasis.card_eq, hBasis.isOrderedEigenbasis.dotProduct_phi, fun i ↦ ?_,
      fun i j hij ↦ ?_⟩
    · simp only [LH, add_mulVec, smul_mulVec, vecMulVec_mulVec,
        hBasis.isOrderedEigenbasis.mulVec_phi i]
      by_cases hi : i = idxN
      · subst hi
        simp [φ, lam', hBasis.isOrderedEigenbasis.dotProduct_phi_self idxN, add_smul]
      · simp [φ, lam', hi, hBasis.isOrderedEigenbasis.dotProduct_phi_of_ne (Ne.symm hi)]
    · by_cases hj : j = idxN
      · subst hj
        by_cases hi : i = idxN
        · subst hi; exact le_rfl
        · simp only [lam', hi, ↓reduceIte]
          linarith [hBasis.isOrderedEigenbasis.monotone_lam hij]
      · have hi : i ≠ idxN := fun h ↦ hj (le_antisymm (Fin.le_iff_val_le_val.mpr (by
          simp [idxN]; omega)) (h ▸ hij))
        simp [lam', hi, hj, hBasis.isOrderedEigenbasis.monotone_lam hij]
  have hIso : IsKIsospectralSubgraph (⊤ : SimpleGraph V) w lam phi (n - 1) H w' :=
    ⟨hHG, hw', lam', phi, hBasis', fun i hi ↦ by
      simp [lam', show i ≠ idxN from fun h ↦ by simp [idxN, Fin.ext_iff] at h; omega]⟩
  have hLH_p₀ : H.weightedLapMatrix w' p₀.1 p₀.2 = 0 := by
    rw [hHL]
    change (⊤ : SimpleGraph V).weightedLapMatrix w p₀.1 p₀.2 + c * (φ p₀.1 * φ p₀.2) = 0
    rw [weightedLapMatrix_apply_of_adj (⊤ : SimpleGraph V) w hp₀_adj]
    simp only [c, ratio]; rw [div_mul_cancel₀ _ hp₀_prod.ne']; ring
  have hnot_adj : ¬H.Adj p₀.1 p₀.2 :=
    (hw'.not_adj_iff_weightedLapMatrix_eq_zero hp₀_ne).mpr hLH_p₀
  exact ⟨H, w', lt_of_le_of_ne hHG (fun hEq ↦ hnot_adj (hEq ▸ hp₀_adj)), hIso⟩

end WeightedCompleteSparsification

/-! ### Weighted Graphs Missing One Edge With No `(n - 2)`-Sparsifiers -/

section WeightedMissingOneEdge

/-- The graph on `Fin n` obtained from `⊤` by deleting the edge between the last two vertices
`n - 2` and `n - 1` (for `2 ≤ n`). -/
def completeMinusLastEdge (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ¬(i.1 = n - 2 ∧ j.1 = n - 1) ∧ ¬(i.1 = n - 1 ∧ j.1 = n - 2)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, fun h ↦ h2 ⟨h.2, h.1⟩, fun h ↦ h1 ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `completeMinusLastEdge`. -/
theorem completeMinusLastEdge_def (n : ℕ) (i j : Fin n) :
    (completeMinusLastEdge n).Adj i j =
      (i ≠ j ∧ ¬(i.1 = n - 2 ∧ j.1 = n - 1) ∧ ¬(i.1 = n - 1 ∧ j.1 = n - 2)) := rfl

@[simp, grind =] theorem completeMinusLastEdge_adj {n : ℕ} {i j : Fin n} :
    (completeMinusLastEdge n).Adj i j ↔
      i ≠ j ∧ ¬(i.1 = n - 2 ∧ j.1 = n - 1) ∧ ¬(i.1 = n - 1 ∧ j.1 = n - 2) := Iff.rfl

/-- Decidable adjacency instance for `completeMinusLastEdge`. -/
instance instDecidableRelCompleteMinusLastEdgeAdj (n : ℕ) :
    DecidableRel (completeMinusLastEdge n).Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (i ≠ j ∧ ¬(i.1 = n - 2 ∧ j.1 = n - 1) ∧ ¬(i.1 = n - 1 ∧ j.1 = n - 2)))

/-- For `3 ≤ n`, `completeMinusLastEdge n` is connected (vertex `0` is universal). -/
theorem connected_completeMinusLastEdge {n : ℕ} (hn : 3 ≤ n) :
    (completeMinusLastEdge n).Connected :=
  Connected.of_isUniversal (v := ⟨0, by omega⟩) fun j hj ↦ by
    rw [completeMinusLastEdge_adj]
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h.symm)
    exact ⟨hj, fun h ↦ by dsimp only at h; omega, fun h ↦ by dsimp only at h; omega⟩

/-- For `2 ≤ n`, `completeMinusLastEdge n` misses a single edge of `⊤`, so its edge count
satisfies `#(completeMinusLastEdge n).edgeFinset + 1 = n.choose 2`. -/
theorem card_edgeFinset_completeMinusLastEdge_add_one {n : ℕ} (hn : 2 ≤ n) :
    (completeMinusLastEdge n).edgeFinset.card + 1 = n.choose 2 := by
  let u₀ : Fin n := ⟨n - 2, by omega⟩
  let v₀ : Fin n := ⟨n - 1, by omega⟩
  have hnot_mem : s(u₀, v₀) ∉ (completeMinusLastEdge n).edgeFinset := by simp [u₀, v₀]
  have hins : insert s(u₀, v₀) (completeMinusLastEdge n).edgeFinset =
      (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e; refine Sym2.ind (fun a b ↦ ?_) e
    simp only [Finset.mem_insert, mem_edgeFinset, mem_edgeSet, Sym2.eq, Sym2.rel_iff',
      Prod.mk.injEq, Prod.swap_prod_mk, top_adj, completeMinusLastEdge_adj]
    by_cases hab : a = b
    · subst hab
      have hu : a ≠ u₀ ∨ a ≠ v₀ := by
        by_contra! h; have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
        dsimp [u₀, v₀] at h1 h2; omega
      rcases hu with h | h <;> simp [h]
    · simp only [hab, ne_eq, not_false_eq_true, true_and, iff_true]
      by_cases h1 : a.1 = n - 2 ∧ b.1 = n - 1
      · exact Or.inl (Or.inl ⟨Fin.ext h1.1, Fin.ext h1.2⟩)
      · by_cases h2 : a.1 = n - 1 ∧ b.1 = n - 2
        · exact Or.inl (Or.inr ⟨Fin.ext h2.1, Fin.ext h2.2⟩)
        · exact Or.inr ⟨h1, h2⟩
  rw [← Finset.card_insert_of_notMem hnot_mem, hins, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- Edge-weight function on `Fin n` assigning weight `1` to edges incident to `{0, ..., n - 4}`,
weight `2 * n + 3` between `n - 3` and `{n - 2, n - 1}`, and `0` elsewhere. -/
def noSparsifierWeight (n : ℕ) (i j : Fin n) : ℝ :=
  if (completeMinusLastEdge n).Adj i j then
    if i.1 < n - 3 ∨ j.1 < n - 3 then 1 else 2 * (n : ℝ) + 3
  else 0

/-- Definitional expansion of `noSparsifierWeight`. -/
theorem noSparsifierWeight_def (n : ℕ) (i j : Fin n) :
    noSparsifierWeight n i j =
      if (completeMinusLastEdge n).Adj i j then
        if i.1 < n - 3 ∨ j.1 < n - 3 then 1 else 2 * (n : ℝ) + 3
      else 0 := rfl

@[simp, grind =] theorem noSparsifierWeight_apply (n : ℕ) (i j : Fin n) :
    noSparsifierWeight n i j =
      if (completeMinusLastEdge n).Adj i j then
        if i.1 < n - 3 ∨ j.1 < n - 3 then 1 else 2 * (n : ℝ) + 3
      else 0 := rfl

/-- `noSparsifierWeight n` is a positive edge-weight function on `completeMinusLastEdge n`. -/
theorem isPosEdgeWeight_noSparsifierWeight (n : ℕ) :
    IsPosEdgeWeight (completeMinusLastEdge n) (noSparsifierWeight n) := by
  refine ⟨fun i j ↦ ?_, fun i j hadj ↦ ?_, fun i j hna ↦ ?_⟩
  · rw [noSparsifierWeight_apply, noSparsifierWeight_apply]
    by_cases hadj : (completeMinusLastEdge n).Adj i j
    · simp only [hadj, hadj.symm, ↓reduceIte, or_comm]
    · have hna : ¬(completeMinusLastEdge n).Adj j i := fun h ↦ hadj h.symm
      simp only [hadj, hna, ↓reduceIte]
  · simp only [noSparsifierWeight_apply, hadj, ↓reduceIte]
    split_ifs <;> positivity
  · rw [noSparsifierWeight_apply, ite_eq_right_iff]; exact fun h ↦ False.elim (hna h)

private noncomputable def penultVec (n : ℕ) (i : Fin n) : ℝ :=
  if i.1 = n - 2 then 1 / Real.sqrt 2 else if i.1 = n - 1 then -1 / Real.sqrt 2 else 0

private noncomputable def lastVec (n : ℕ) (i : Fin n) : ℝ :=
  if i.1 = n - 3 then 2 / Real.sqrt 6
  else if i.1 = n - 2 ∨ i.1 = n - 1 then -1 / Real.sqrt 6 else 0

private lemma sum_fin2_eq {m : ℕ} (hm : m = 2) (f : Fin m → ℝ) :
    ∑ r : Fin m, f r = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hm; exact Fin.sum_univ_two f

private lemma sum_fin_last3_eq {n : ℕ} (hn : 4 ≤ n) (f : Fin n → ℝ)
    (hf : ∀ x : Fin n, x.1 < n - 3 → f x = 0) :
    ∑ x : Fin n, f x = f ⟨n - 3, by omega⟩ + f ⟨n - 2, by omega⟩ + f ⟨n - 1, by omega⟩ := by
  let a : Fin n := ⟨n - 3, by omega⟩
  let b : Fin n := ⟨n - 2, by omega⟩
  let c : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]; omega
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩)]
  have h0 : ∑ x ∈ ((Finset.univ.erase a).erase b).erase c, f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hxc, hx'⟩
      rcases Finset.mem_erase.mp hx' with ⟨hxb, hxa⟩
      have h1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hxa)
      have h2 := Fin.val_ne_of_ne hxb; have h3 := Fin.val_ne_of_ne hxc
      dsimp [a, b, c] at h1 h2 h3
      exact hf x (by have := x.2; omega)
  rw [h0, add_zero]; ring

private lemma penultVec_lastVec_props {n : ℕ} (hn : 4 ≤ n) :
    let u₀ : Fin n → ℝ := fun _ ↦ 1 / Real.sqrt (n : ℝ)
    penultVec n ⬝ᵥ penultVec n = 1 ∧ lastVec n ⬝ᵥ lastVec n = 1 ∧
      u₀ ⬝ᵥ penultVec n = 0 ∧ u₀ ⬝ᵥ lastVec n = 0 ∧ penultVec n ⬝ᵥ lastVec n = 0 := by
  intro u₀
  have hp0 : ∀ x : Fin n, x.1 < n - 3 → penultVec n x = 0 := fun x hx ↦ by
    simp [penultVec, show x.1 ≠ n - 2 by omega, show x.1 ≠ n - 1 by omega]
  have hl0 : ∀ x : Fin n, x.1 < n - 3 → lastVec n x = 0 := fun x hx ↦ by
    simp [lastVec, show x.1 ≠ n - 3 by omega, show x.1 ≠ n - 2 by omega,
      show x.1 ≠ n - 1 by omega]
  have h1 : penultVec n ⬝ᵥ penultVec n = 1 := by
    rw [dotProduct, sum_fin_last3_eq hn _ (fun x hx ↦ by simp [hp0 x hx])]
    simp only [penultVec, show n - 3 ≠ n - 2 by omega, show n - 3 ≠ n - 1 by omega,
      show n - 1 ≠ n - 2 by omega, ↓reduceIte]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h2 : lastVec n ⬝ᵥ lastVec n = 1 := by
    rw [dotProduct, sum_fin_last3_eq hn _ (fun x hx ↦ by simp [hl0 x hx])]
    simp only [lastVec, show n - 2 ≠ n - 3 by omega, show n - 1 ≠ n - 3 by omega,
      true_or, or_true, ↓reduceIte]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  refine ⟨h1, h2, ?_, ?_, ?_⟩ <;>
  · rw [dotProduct, sum_fin_last3_eq hn _ (fun x hx ↦ by simp [hp0 x hx, hl0 x hx])]
    simp only [u₀, penultVec, lastVec, show n - 3 ≠ n - 2 by omega, show n - 3 ≠ n - 1 by omega,
      show n - 2 ≠ n - 3 by omega, show n - 1 ≠ n - 3 by omega, show n - 1 ≠ n - 2 by omega,
      ↓reduceIte, true_or, or_true]
    ring

private lemma weightedLapMatrix_noSparsifierWeight_eq {n : ℕ} (hn : 4 ≤ n) :
    let u₀ : Fin n → ℝ := fun _ ↦ 1 / Real.sqrt (n : ℝ)
    (completeMinusLastEdge n).weightedLapMatrix (noSparsifierWeight n) =
      (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (n : ℝ) • vecMulVec u₀ u₀ +
        (2 * (n : ℝ)) • vecMulVec (penultVec n) (penultVec n) +
        (6 * (n : ℝ) + 6) • vecMulVec (lastVec n) (lastVec n) := by
  intro u₀
  obtain ⟨_, _, hp0, hl0, _⟩ := penultVec_lastVec_props hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hu0_one : u₀ ⬝ᵥ (1 : Fin n → ℝ) = Real.sqrt (n : ℝ) := by
    simp only [u₀, dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← div_eq_mul_one_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hn_pos),
      Real.mul_self_sqrt hn_pos.le]
  have hp_one : penultVec n ⬝ᵥ (1 : Fin n → ℝ) = 0 := by
    have h := hp0; simp only [dotProduct, ← Finset.mul_sum] at h
    simpa [dotProduct] using (mul_eq_zero.mp h).resolve_left
      (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hn_pos))
  have hl_one : lastVec n ⬝ᵥ (1 : Fin n → ℝ) = 0 := by
    have h := hl0; simp only [dotProduct, ← Finset.mul_sum] at h
    simpa [dotProduct] using (mul_eq_zero.mp h).resolve_left
      (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hn_pos))
  refine matrix_eq_of_mulVec_one_eq_zero_of_offDiag_eq
    (isPosEdgeWeight_noSparsifierWeight n).weightedLapMatrix_mulVec_one ?_ fun i j hij ↦ ?_
  · simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
      hu0_one, hp_one, hl_one, zero_smul, smul_zero, add_zero]
    ext x; simp only [u₀, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul]
    rw [mul_one_div_cancel (Real.sqrt_ne_zero'.mpr hn_pos)]; ring
  · rw [weightedLapMatrix_apply_of_ne _ _ hij]
    have hu0_ij : (n : ℝ) * (u₀ i * u₀ j) = 1 := by
      simp only [u₀]; rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le,
        mul_one_div_cancel hn_pos.ne']
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
      vecMulVec_apply, smul_eq_mul, mul_zero, zero_sub, hu0_ij]
    have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    by_cases hadj : (completeMinusLastEdge n).Adj i j
    · simp only [hadj, ↓reduceIte, noSparsifierWeight_apply]
      by_cases hlt : i.1 < n - 3 ∨ j.1 < n - 3
      · simp only [hlt, ↓reduceIte]
        have hzero : ∀ x : Fin n, x.1 < n - 3 → penultVec n x = 0 ∧ lastVec n x = 0 :=
          fun x hx ↦ ⟨by simp [penultVec, show x.1 ≠ n - 2 by omega, show x.1 ≠ n - 1 by omega],
            by simp [lastVec, show x.1 ≠ n - 3 by omega, show x.1 ≠ n - 2 by omega,
              show x.1 ≠ n - 1 by omega]⟩
        rcases hlt with hi | hj
        · obtain ⟨hpi, hli⟩ := hzero i hi; simp [hpi, hli]
        · obtain ⟨hpj, hlj⟩ := hzero j hj; simp [hpj, hlj]
      · simp only [hlt, ↓reduceIte]; push Not at hlt; rw [completeMinusLastEdge_adj] at hadj
        have hcases : (i.1 = n - 3 ∧ (j.1 = n - 2 ∨ j.1 = n - 1)) ∨
            (j.1 = n - 3 ∧ (i.1 = n - 2 ∨ i.1 = n - 1)) := by
          have := i.2; have := j.2; omega
        rcases hcases with ⟨hi, hj⟩ | ⟨hj, hi⟩
        · have hpi : penultVec n i = 0 := by
            simp [penultVec, hi, show n - 3 ≠ n - 2 by omega, show n - 3 ≠ n - 1 by omega]
          have hli : lastVec n i = 2 / Real.sqrt 6 := by simp [lastVec, hi]
          have hlj : lastVec n j = -1 / Real.sqrt 6 := by
            rcases hj with hj | hj <;> simp [lastVec, hj, show n - 2 ≠ n - 3 by omega,
              show n - 1 ≠ n - 3 by omega]
          rw [hpi, hli, hlj]
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]; rw [hs6]; ring
        · have hpj : penultVec n j = 0 := by
            simp [penultVec, hj, show n - 3 ≠ n - 2 by omega, show n - 3 ≠ n - 1 by omega]
          have hlj : lastVec n j = 2 / Real.sqrt 6 := by simp [lastVec, hj]
          have hli : lastVec n i = -1 / Real.sqrt 6 := by
            rcases hi with hi | hi <;> simp [lastVec, hi, show n - 2 ≠ n - 3 by omega,
              show n - 1 ≠ n - 3 by omega]
          rw [hpj, hli, hlj]
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]; rw [hs6]; ring
    · simp only [hadj, ↓reduceIte]; rw [completeMinusLastEdge_adj] at hadj
      have hmiss : (i.1 = n - 2 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = n - 2) := by
        by_contra h; exact hadj ⟨hij, fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
      rcases hmiss with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
        · simp [penultVec, lastVec, hi, hj, show n - 1 ≠ n - 2 by omega,
            show n - 2 ≠ n - 3 by omega, show n - 1 ≠ n - 3 by omega]
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
            Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
          rw [hs2, hs6]; ring

private lemma noSparsifierWeight_basis_structure {n : ℕ} (hn : 4 ≤ n)
    {m : ℕ} {lam : Fin m → ℝ} {phi : Fin m → Fin n → ℝ}
    (hBasis : IsLaplacianEigenbasis (completeMinusLastEdge n) (noSparsifierWeight n) lam phi) :
    m = n ∧ lam ⟨0, by have := hBasis.card_eq; simp at this; omega⟩ = 0 ∧
      (∀ i : Fin m, 1 ≤ i.1 → i.1 < n - 2 → lam i = (n : ℝ)) ∧
      lam ⟨n - 2, by have := hBasis.card_eq; simp at this; omega⟩ = 3 * (n : ℝ) ∧
      lam ⟨n - 1, by have := hBasis.card_eq; simp at this; omega⟩ = 7 * (n : ℝ) + 6 ∧
      (phi ⟨n - 2, by have := hBasis.card_eq; simp at this; omega⟩ = penultVec n ∨
        phi ⟨n - 2, by have := hBasis.card_eq; simp at this; omega⟩ = -penultVec n) ∧
      (phi ⟨n - 1, by have := hBasis.card_eq; simp at this; omega⟩ = lastVec n ∨
        phi ⟨n - 1, by have := hBasis.card_eq; simp at this; omega⟩ = -lastVec n) := by
  have hm : m = n := by have := hBasis.card_eq; simpa using this.symm
  subst m
  obtain ⟨hp_norm, hl_norm, hp0, hl0, hpl⟩ := penultVec_lastVec_props hn
  have hL := weightedLapMatrix_noSparsifierWeight_eq hn
  let i0 : Fin n := ⟨0, by omega⟩
  let iP : Fin n := ⟨n - 2, by omega⟩
  let iL : Fin n := ⟨n - 1, by omega⟩
  have hphi0 : phi i0 = fun _ ↦ 1 / Real.sqrt (n : ℝ) := hBasis.phi_zero (by omega)
  have hrel : ∀ i : Fin n, i ≠ i0 →
      (lam i - (n : ℝ)) • phi i =
        (2 * (n : ℝ) * (penultVec n ⬝ᵥ phi i)) • penultVec n +
          ((6 * (n : ℝ) + 6) * (lastVec n ⬝ᵥ phi i)) • lastVec n := fun i hi ↦ by
    have hmul := hBasis.isOrderedEigenbasis.mulVec_phi i
    rw [hL, add_mulVec, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
      vecMulVec_mulVec, smul_mulVec, vecMulVec_mulVec, smul_mulVec, vecMulVec_mulVec,
      ← hphi0, hBasis.isOrderedEigenbasis.dotProduct_phi_of_ne hi.symm, zero_smul, smul_zero,
      sub_zero, smul_smul, smul_smul] at hmul
    ext x; have hx := congrFun hmul x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢; linarith
  have hdotP : ∀ i : Fin n, i ≠ i0 → (lam i - 3 * (n : ℝ)) * (penultVec n ⬝ᵥ phi i) = 0 :=
    fun i hi ↦ by
      have hd := congrArg (penultVec n ⬝ᵥ ·) (hrel i hi)
      rw [dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, hp_norm, hpl] at hd
      simp only [smul_eq_mul] at hd; linarith
  have hdotL : ∀ i : Fin n, i ≠ i0 → (lam i - (7 * (n : ℝ) + 6)) * (lastVec n ⬝ᵥ phi i) = 0 :=
    fun i hi ↦ by
      have hd := congrArg (lastVec n ⬝ᵥ ·) (hrel i hi)
      rw [dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, hl_norm,
        dotProduct_comm (lastVec n) (penultVec n), hpl] at hd
      simp only [smul_eq_mul] at hd; linarith
  have hvals : ∀ i : Fin n, i ≠ i0 →
      lam i = (n : ℝ) ∨ lam i = 3 * (n : ℝ) ∨ lam i = 7 * (n : ℝ) + 6 := fun i hi ↦ by
    by_contra! hne
    have hp_z : penultVec n ⬝ᵥ phi i = 0 :=
      (mul_eq_zero.mp (hdotP i hi)).resolve_left (sub_ne_zero.mpr hne.2.1)
    have hl_z : lastVec n ⬝ᵥ phi i = 0 :=
      (mul_eq_zero.mp (hdotL i hi)).resolve_left (sub_ne_zero.mpr hne.2.2)
    have hr := hrel i hi; rw [hp_z, hl_z] at hr; simp only [mul_zero, zero_smul, add_zero] at hr
    exact hBasis.isOrderedEigenbasis.phi_ne_zero i
      ((smul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hne.1))
  have hexL : ∃ j : Fin n, j ≠ i0 ∧ lastVec n ⬝ᵥ phi j ≠ 0 := by
    have hparseval := hBasis.isOrderedEigenbasis.dotProduct_eq_sum_dotProduct_phi
      (lastVec n) (lastVec n)
    rw [hl_norm] at hparseval
    by_contra! hall
    have hz : ∑ j : Fin n, (phi j ⬝ᵥ lastVec n) * (phi j ⬝ᵥ lastVec n) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j = i0
        · subst hj; rw [hphi0, hl0, mul_zero]
        · rw [dotProduct_comm, hall j hj, mul_zero]
    linarith
  have hcolL : ∀ j : Fin n, j ≠ i0 → lam j = 7 * (n : ℝ) + 6 →
      phi j = lastVec n ∨ phi j = -lastVec n := fun j hj hlj ↦ by
    have hp_z : penultVec n ⬝ᵥ phi j = 0 :=
      (mul_eq_zero.mp (hdotP j hj)).resolve_left (by linarith)
    have hr := hrel j hj; rw [hlj, hp_z] at hr; simp only [mul_zero, zero_smul, zero_add] at hr
    have hsc : phi j = (lastVec n ⬝ᵥ phi j) • lastVec n := by
      ext x; have hx := congrFun hr x; simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      have h6 : (6 * (n : ℝ) + 6) ≠ 0 := by positivity
      exact mul_left_cancel₀ h6 (by linarith)
    have hsq : (lastVec n ⬝ᵥ phi j) ^ 2 = 1 := by
      have h1 := hBasis.isOrderedEigenbasis.dotProduct_phi_self j
      rw [hsc, smul_dotProduct, dotProduct_smul, hl_norm, smul_eq_mul, smul_eq_mul] at h1
      nlinarith
    rcases sq_eq_one_iff.mp hsq with hc1 | hc1
    · exact Or.inl (by rw [hsc, hc1, one_smul])
    · exact Or.inr (by rw [hsc, hc1, neg_one_smul])
  obtain ⟨jL, hjL_ne0, hjL_nz⟩ := hexL
  have hlam_jL : lam jL = 7 * (n : ℝ) + 6 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hdotL jL hjL_ne0)).resolve_right hjL_nz)
  have hlam_iL : lam iL = 7 * (n : ℝ) + 6 := by
    have hle1 : 7 * (n : ℝ) + 6 ≤ lam iL := hlam_jL ▸ hBasis.isOrderedEigenbasis.monotone_lam
      (Fin.mk_le_mk.mpr (by omega))
    rcases hvals iL (by simp [iL, i0, Fin.ext_iff]; omega) with h | h | h <;> linarith
  have huniqL : ∀ j : Fin n, j ≠ iL → lam j ≠ 7 * (n : ℝ) + 6 := fun j hj hlj ↦ by
    have hj0 : j ≠ i0 := fun h0 ↦ by subst h0; rw [hBasis.lam_zero (by omega)] at hlj; linarith
    have horth := hBasis.isOrderedEigenbasis.dotProduct_phi_of_ne hj
    rcases hcolL j hj0 hlj with h1 | h1 <;>
      rcases hcolL iL (by simp [iL, i0, Fin.ext_iff]; omega) hlam_iL with h2 | h2 <;>
      simp [h1, h2, hl_norm] at horth
  have hexP : ∃ j : Fin n, j ≠ i0 ∧ penultVec n ⬝ᵥ phi j ≠ 0 := by
    have hparseval := hBasis.isOrderedEigenbasis.dotProduct_eq_sum_dotProduct_phi
      (penultVec n) (penultVec n)
    rw [hp_norm] at hparseval
    by_contra! hall
    have hz : ∑ j : Fin n, (phi j ⬝ᵥ penultVec n) * (phi j ⬝ᵥ penultVec n) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j = i0
        · subst hj; rw [hphi0, hp0, mul_zero]
        · rw [dotProduct_comm, hall j hj, mul_zero]
    linarith
  have hcolP : ∀ j : Fin n, j ≠ i0 → lam j = 3 * (n : ℝ) →
      phi j = penultVec n ∨ phi j = -penultVec n := fun j hj hlj ↦ by
    have hl_z : lastVec n ⬝ᵥ phi j = 0 :=
      (mul_eq_zero.mp (hdotL j hj)).resolve_left (by linarith)
    have hr := hrel j hj; rw [hlj, hl_z] at hr; simp only [mul_zero, zero_smul, add_zero] at hr
    have hsc : phi j = (penultVec n ⬝ᵥ phi j) • penultVec n := by
      ext x; have hx := congrFun hr x; simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
      exact mul_left_cancel₀ h2n (by linarith)
    have hsq : (penultVec n ⬝ᵥ phi j) ^ 2 = 1 := by
      have h1 := hBasis.isOrderedEigenbasis.dotProduct_phi_self j
      rw [hsc, smul_dotProduct, dotProduct_smul, hp_norm, smul_eq_mul, smul_eq_mul] at h1
      nlinarith
    rcases sq_eq_one_iff.mp hsq with hc1 | hc1
    · exact Or.inl (by rw [hsc, hc1, one_smul])
    · exact Or.inr (by rw [hsc, hc1, neg_one_smul])
  obtain ⟨jP, hjP_ne0, hjP_nz⟩ := hexP
  have hlam_jP : lam jP = 3 * (n : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hdotP jP hjP_ne0)).resolve_right hjP_nz)
  have hjP_lt : jP.1 ≤ n - 2 := by
    have hneL : jP ≠ iL := fun h ↦ by subst h; linarith
    have hval := Fin.val_ne_of_ne hneL; change jP.1 ≠ n - 1 at hval; omega
  have hlam_iP : lam iP = 3 * (n : ℝ) := by
    have hge : 3 * (n : ℝ) ≤ lam iP :=
      hlam_jP ▸ hBasis.isOrderedEigenbasis.monotone_lam (Fin.mk_le_mk.mpr hjP_lt)
    have hneL : lam iP ≠ 7 * (n : ℝ) + 6 := huniqL iP (by simp [iP, iL, Fin.ext_iff]; omega)
    rcases hvals iP (by simp [iP, i0, Fin.ext_iff]; omega) with h | h | h
    · linarith
    · exact h
    · exact absurd h hneL
  have huniqP : ∀ j : Fin n, j ≠ iP → lam j ≠ 3 * (n : ℝ) := fun j hj hlj ↦ by
    have hj0 : j ≠ i0 := fun h0 ↦ by
      subst h0; rw [hBasis.lam_zero (by omega)] at hlj
      have hn4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
    have horth := hBasis.isOrderedEigenbasis.dotProduct_phi_of_ne hj
    rcases hcolP j hj0 hlj with h1 | h1 <;>
      rcases hcolP iP (by simp [iP, i0, Fin.ext_iff]; omega) hlam_iP with h2 | h2 <;>
      simp [h1, h2, hp_norm] at horth
  refine ⟨rfl, hBasis.lam_zero (by omega), fun i hi1 hi2 ↦ ?_, hlam_iP, hlam_iL,
    hcolP iP (by simp [iP, i0, Fin.ext_iff]; omega) hlam_iP,
    hcolL iL (by simp [iL, i0, Fin.ext_iff]; omega) hlam_iL⟩
  have hi0 : i ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0] at this; omega
  have hiP : i ≠ iP := fun h ↦ by have := congrArg Fin.val h; dsimp [iP] at this; omega
  have hiL : i ≠ iL := fun h ↦ by have := congrArg Fin.val h; dsimp [iL] at this; omega
  rcases hvals i hi0 with h | h | h
  · exact h
  · exact absurd h (huniqP i hiP)
  · exact absurd h (huniqL i hiL)

/-- Exact ordered Laplacian spectrum of `(completeMinusLastEdge n, noSparsifierWeight n)` for
`4 ≤ n`: `0` (multiplicity `1`), `n` (multiplicity `n - 3`), `3 * n` (multiplicity `1`), and
`7 * n + 6` (multiplicity `1`). -/
theorem IsLaplacianEigenbasis.noSparsifierWeight_eigenvalues {n : ℕ} (hn : 4 ≤ n)
    {m : ℕ} {lam : Fin m → ℝ} {phi : Fin m → Fin n → ℝ}
    (hBasis : IsLaplacianEigenbasis (completeMinusLastEdge n) (noSparsifierWeight n) lam phi) :
    m = n ∧ lam ⟨0, by have := hBasis.card_eq; simp at this; omega⟩ = 0 ∧
      (∀ i : Fin m, 1 ≤ i.1 → i.1 < n - 2 → lam i = (n : ℝ)) ∧
      lam ⟨n - 2, by have := hBasis.card_eq; simp at this; omega⟩ = 3 * (n : ℝ) ∧
      lam ⟨n - 1, by have := hBasis.card_eq; simp at this; omega⟩ = 7 * (n : ℝ) + 6 := by
  obtain ⟨hm, h0, hmid, hP, hL, -, -⟩ := noSparsifierWeight_basis_structure hn hBasis
  exact ⟨hm, h0, hmid, hP, hL⟩

/-- For `4 ≤ n`, $\mathrm{Sp}_G(n - 2)$ for `(completeMinusLastEdge n, noSparsifierWeight n)` is
independent of the choice of Laplacian eigenbasis. -/
theorem isospectralLaplacianSet_noSparsifierWeight_eq {n : ℕ} (hn : 4 ≤ n)
    {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → Fin n → ℝ}
    (hBasis₁ : IsLaplacianEigenbasis (completeMinusLastEdge n) (noSparsifierWeight n) lam₁ phi₁)
    (hBasis₂ : IsLaplacianEigenbasis (completeMinusLastEdge n) (noSparsifierWeight n) lam₂ phi₂) :
    isospectralLaplacianSet (completeMinusLastEdge n) (noSparsifierWeight n) lam₁ phi₁ (n - 2) =
      isospectralLaplacianSet (completeMinusLastEdge n) (noSparsifierWeight n) lam₂ phi₂ (n - 2) :=
  by
    obtain ⟨_, _, hmid, hP, _⟩ := hBasis₁.noSparsifierWeight_eigenvalues hn
    refine isospectralLaplacianSet_eq_of_lam_lt hBasis₁ hBasis₂ (by omega) (by omega) ?_
    have h1 : lam₁ ⟨n - 2 - 1, by omega⟩ = (n : ℝ) := hmid _ (by simp; omega) (by simp; omega)
    have hn4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    rw [h1, hP]; linarith

private lemma exists_aligned_basis_noSparsifierWeight {n : ℕ} (hn : 4 ≤ n) :
    ∃ (lam₀ : Fin n → ℝ) (phi₀ : Fin n → Fin n → ℝ),
      IsLaplacianEigenbasis (completeMinusLastEdge n) (noSparsifierWeight n) lam₀ phi₀ ∧
      phi₀ ⟨n - 2, by omega⟩ = penultVec n ∧ phi₀ ⟨n - 1, by omega⟩ = lastVec n := by
  obtain ⟨lam, phi, hBasis⟩ := (isPosEdgeWeight_noSparsifierWeight n).exists_isLaplacianEigenbasis
    (Fintype.card_fin n)
  obtain ⟨_, _, _, _, _, hP, hL⟩ := noSparsifierWeight_basis_structure hn hBasis
  let iP : Fin n := ⟨n - 2, by omega⟩
  let iL : Fin n := ⟨n - 1, by omega⟩
  let sP : ℝ := if phi iP = penultVec n then 1 else -1
  let sL : ℝ := if phi iL = lastVec n then 1 else -1
  have hsP : sP • phi iP = penultVec n ∧ sP * sP = 1 := by
    rcases hP with h | h
    · dsimp only [sP]; rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne, h, one_smul]; norm_num
    · have hne : penultVec n ≠ 0 := fun hz ↦ by
        have := (penultVec_lastVec_props hn).1; simp [hz] at this
      have hnot : phi iP ≠ penultVec n := by rw [h]; exact neg_ne_self.mpr hne
      dsimp only [sP]; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hnot, h, neg_one_smul,
        neg_neg]; norm_num
  have hsL : sL • phi iL = lastVec n ∧ sL * sL = 1 := by
    rcases hL with h | h
    · dsimp only [sL]; rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne, h, one_smul]; norm_num
    · have hne : lastVec n ≠ 0 := fun hz ↦ by
        have := (penultVec_lastVec_props hn).2.1; simp [hz] at this
      have hnot : phi iL ≠ lastVec n := by rw [h]; exact neg_ne_self.mpr hne
      dsimp only [sL]; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hnot, h, neg_one_smul,
        neg_neg]; norm_num
  let phi₀ : Fin n → Fin n → ℝ := fun i ↦
    if i = iP then sP • phi iP else if i = iL then sL • phi iL else phi i
  have hsc : ∀ i : Fin n, ∃ c : ℝ, c * c = 1 ∧ phi₀ i = c • phi i := fun i ↦ by
    by_cases hiP : i = iP
    · subst hiP; exact ⟨sP, hsP.2, by simp [phi₀]⟩
    · by_cases hiL : i = iL
      · subst hiL; exact ⟨sL, hsL.2, by simp [phi₀, hiP]⟩
      · exact ⟨1, mul_one 1, by simp [phi₀, hiP, hiL]⟩
  refine ⟨lam, phi₀, ⟨⟨hBasis.card_eq, fun i j ↦ ?_, fun i ↦ ?_,
    hBasis.isOrderedEigenbasis.monotone_lam⟩, fun h0 ↦ ⟨hBasis.lam_zero h0, ?_⟩⟩,
    by simp [phi₀, iP, hsP.1], by simp [phi₀, iL, show iL ≠ iP by simp [iP, iL]; omega, hsL.1]⟩
  · by_cases hij : i = j
    · subst hij; obtain ⟨ci, hci, hpi⟩ := hsc i
      simp only [hpi, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hBasis.isOrderedEigenbasis.dotProduct_phi_self i, ↓reduceIte]
      nlinarith
    · obtain ⟨ci, _, hpi⟩ := hsc i; obtain ⟨cj, _, hpj⟩ := hsc j
      simp only [hpi, hpj, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hBasis.isOrderedEigenbasis.dotProduct_phi_of_ne hij, hij, ↓reduceIte]; ring
  · obtain ⟨ci, _, hpi⟩ := hsc i
    rw [hpi, mulVec_smul, hBasis.isOrderedEigenbasis.mulVec_phi, smul_comm]
  · have h0P : (⟨0, h0⟩ : Fin n) ≠ iP := fun h ↦ by
      have := congrArg Fin.val h; dsimp [iP] at this; omega
    have h0L : (⟨0, h0⟩ : Fin n) ≠ iL := fun h ↦ by
      have := congrArg Fin.val h; dsimp [iL] at this; omega
    simp [phi₀, h0P, h0L, hBasis.phi_zero h0]

private lemma pencilEval_aligned_offDiag {n : ℕ} (hn : 4 ≤ n)
    {lam₀ : Fin n → ℝ} {phi₀ : Fin n → Fin n → ℝ}
    (hBasis₀ : IsLaplacianEigenbasis (completeMinusLastEdge n) (noSparsifierWeight n) lam₀ phi₀)
    (hpP : phi₀ ⟨n - 2, by omega⟩ = penultVec n) (hpL : phi₀ ⟨n - 1, by omega⟩ = lastVec n)
    {Y : Matrix (Fin (n - (n - 2))) (Fin (n - (n - 2))) ℝ} (hYSymm : Y.IsSymm)
    {i j : Fin n} (hij : i ≠ j) :
    let e0 : Fin (n - (n - 2)) := ⟨0, by omega⟩
    let e1 : Fin (n - (n - 2)) := ⟨1, by omega⟩
    let a := Y e0 e0; let b := Y e0 e1; let c := Y e1 e1
    isospectralPencilEval lam₀ phi₀ (n - 2) (by omega) (by omega) Y i j =
      if i.1 < n - 3 ∨ j.1 < n - 3 then -1
      else if (i.1 = n - 3 ∧ j.1 = n - 2) ∨ (j.1 = n - 3 ∧ i.1 = n - 2) then
        -1 + b / Real.sqrt 3 - c / 3
      else if (i.1 = n - 3 ∧ j.1 = n - 1) ∨ (j.1 = n - 3 ∧ i.1 = n - 1) then
        -1 - b / Real.sqrt 3 - c / 3
      else -1 + c / 6 - a / 2 := by
  intro e0 e1 a b c
  obtain ⟨_, _, hmid, _, _⟩ := hBasis₀.noSparsifierWeight_eigenvalues hn
  have hF := isospectralFixedMatrix_eq_of_lam_const hBasis₀ (k := n - 2) (by omega) (by omega)
    fun r hr1 hr2 ↦ (hmid r hr1 hr2).trans (hmid ⟨1, by omega⟩ le_rfl (by simp; omega)).symm
  have hlam1 : lam₀ ⟨1, by omega⟩ = (n : ℝ) := hmid ⟨1, by omega⟩ le_rfl (by simp; omega)
  have hF_ij : isospectralFixedMatrix lam₀ phi₀ (n - 2) (by omega) (by omega) i j = -1 := by
    rw [hF, hlam1]; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
      Matrix.of_apply, smul_eq_mul, mul_one, zero_sub, mul_neg]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hhigh_0 : ∀ x : Fin n, highEigenMatrix phi₀ (n - 2) x e0 = penultVec n x := fun x ↦ by
    rw [highEigenMatrix_apply]
    exact congrFun ((congrArg phi₀ (Fin.ext (by simp [e0]))).trans hpP) x
  have hhigh_1 : ∀ x : Fin n, highEigenMatrix phi₀ (n - 2) x e1 = lastVec n x := fun x ↦ by
    rw [highEigenMatrix_apply]
    exact congrFun ((congrArg phi₀ (Fin.ext (by simp [e1]; omega))).trans hpL) x
  have hY10 : Y e1 e0 = b := (hYSymm.apply e1 e0).symm
  have hM : (highEigenMatrix phi₀ (n - 2) * Y * (highEigenMatrix phi₀ (n - 2))ᵀ) i j =
      penultVec n i * (a * penultVec n j + b * lastVec n j) +
        lastVec n i * (b * penultVec n j + c * lastVec n j) := by
    have hm2 : n - (n - 2) = 2 := by omega
    rw [highEigenMatrix_mul_mul_transpose_apply, dotProduct, sum_fin2_eq hm2]
    simp only [mulVec, dotProduct, sum_fin2_eq hm2]
    change highEigenMatrix phi₀ (n - 2) i e0 *
          (Y e0 e0 * highEigenMatrix phi₀ (n - 2) j e0 +
            Y e0 e1 * highEigenMatrix phi₀ (n - 2) j e1) +
        highEigenMatrix phi₀ (n - 2) i e1 *
          (Y e1 e0 * highEigenMatrix phi₀ (n - 2) j e0 +
            Y e1 e1 * highEigenMatrix phi₀ (n - 2) j e1) = _
    rw [hhigh_0, hhigh_0, hhigh_1, hhigh_1, hY10]
  rw [isospectralPencilEval_apply, hF_ij, hM]
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h13 : (2 / Real.sqrt 6) * (1 / Real.sqrt 2) = 1 / Real.sqrt 3 := by
    rw [hs6_eq, div_mul_div_comm, mul_one, mul_comm (Real.sqrt 2), mul_assoc,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hs3_ne]
  have h16 : (2 / Real.sqrt 6) * (-1 / Real.sqrt 6) = -1 / 3 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring
  have h26 : (-1 / Real.sqrt 6) * (-1 / Real.sqrt 6) = 1 / 6 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring
  have h22 : (1 / Real.sqrt 2) * (-1 / Real.sqrt 2) = -1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  by_cases hlt : i.1 < n - 3 ∨ j.1 < n - 3
  · simp only [hlt, ↓reduceIte]
    rcases hlt with hi | hj
    · simp [penultVec, lastVec, show i.1 ≠ n - 2 by omega, show i.1 ≠ n - 1 by omega,
        show i.1 ≠ n - 3 by omega]
    · simp [penultVec, lastVec, show j.1 ≠ n - 2 by omega, show j.1 ≠ n - 1 by omega,
        show j.1 ≠ n - 3 by omega]
  · simp only [hlt, ↓reduceIte]; push Not at hlt
    have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    by_cases hc1 : (i.1 = n - 3 ∧ j.1 = n - 2) ∨ (j.1 = n - 3 ∧ i.1 = n - 2)
    · simp only [hc1, ↓reduceIte]
      rcases hc1 with ⟨hi, hj⟩ | ⟨hj, hi⟩ <;>
      · simp only [penultVec, lastVec, hi, hj, show n - 3 ≠ n - 2 by omega,
          show n - 3 ≠ n - 1 by omega, show n - 2 ≠ n - 3 by omega, true_or, ↓reduceIte]
        linear_combination b * h13 + c * h16
    · simp only [hc1, ↓reduceIte]
      by_cases hc2 : (i.1 = n - 3 ∧ j.1 = n - 1) ∨ (j.1 = n - 3 ∧ i.1 = n - 1)
      · simp only [hc2, ↓reduceIte]
        rcases hc2 with ⟨hi, hj⟩ | ⟨hj, hi⟩ <;>
        · simp only [penultVec, lastVec, hi, hj, show n - 3 ≠ n - 2 by omega,
            show n - 3 ≠ n - 1 by omega, show n - 1 ≠ n - 2 by omega,
            show n - 1 ≠ n - 3 by omega, or_true, ↓reduceIte]
          linear_combination -b * h13 + c * h16
      · simp only [hc2, ↓reduceIte]
        have hc3 : (i.1 = n - 2 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = n - 2) := by
          have := i.2; have := j.2; omega
        rcases hc3 with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
        · simp only [penultVec, lastVec, hi, hj, show n - 2 ≠ n - 3 by omega,
            show n - 1 ≠ n - 2 by omega, show n - 1 ≠ n - 3 by omega, true_or, or_true,
            ↓reduceIte]
          linear_combination a * h22 + c * h26

/-- For every `n ≥ 4` and any Laplacian eigenbasis `(lam, phi)` of
`(completeMinusLastEdge n, noSparsifierWeight n)`, the set of `(n - 2)`-isospectral Laplacians is
infinite (every `c ≥ 6` and `b` with `b ^ 2 ≤ c ^ 2 / 3 - 2 * c` yields a distinct member). -/
theorem infinite_isospectralLaplacianSet_noSparsifierWeight {n : ℕ} (hn : 4 ≤ n)
    {lam : Fin n → ℝ} {phi : Fin n → Fin n → ℝ}
    (hBasis : IsLaplacianEigenbasis (completeMinusLastEdge n) (noSparsifierWeight n) lam phi) :
    (isospectralLaplacianSet (completeMinusLastEdge n) (noSparsifierWeight n)
      lam phi (n - 2)).Infinite := by
  obtain ⟨lam₀, phi₀, hBasis₀, hpP, hpL⟩ := exists_aligned_basis_noSparsifierWeight hn
  rw [isospectralLaplacianSet_noSparsifierWeight_eq hn hBasis hBasis₀]
  let e0 : Fin (n - (n - 2)) := ⟨0, by omega⟩
  let e1 : Fin (n - (n - 2)) := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by simp [e0, e1]
  let Yof : ℝ → Matrix (Fin (n - (n - 2))) (Fin (n - (n - 2))) ℝ := fun c ↦
    Matrix.diagonal fun r ↦ if r = e0 then c / 3 - 2 else c
  let Lof : ℝ → Matrix (Fin n) (Fin n) ℝ := fun c ↦
    isospectralPencilEval lam₀ phi₀ (n - 2) (by omega) (by omega) (Yof c)
  have hYof_00 : ∀ c : ℝ, Yof c e0 e0 = c / 3 - 2 := fun c ↦ by simp [Yof]
  have hYof_01 : ∀ c : ℝ, Yof c e0 e1 = 0 := fun c ↦ by simp [Yof, he01]
  have hYof_11 : ∀ c : ℝ, Yof c e1 e1 = c := fun c ↦ by simp [Yof, he01.symm]
  have hmem : ∀ c : ℝ, 6 ≤ c → Lof c ∈ isospectralLaplacianSet (completeMinusLastEdge n)
      (noSparsifierWeight n) lam₀ phi₀ (n - 2) := fun c hc ↦ by
    rw [isospectralLaplacianSet_eq_pencilSet hBasis₀ (by omega) (by omega)]
    have hY_psd : (Yof c).PosSemidef :=
      PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_diagonal _))
        fun x ↦ by
          rw [star_trivial]; simp only [Yof, dotProduct, mulVec, diagonal_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_nonneg fun r _ ↦ ?_
          split_ifs <;> nlinarith [mul_self_nonneg (x r)]
    refine ⟨Yof c, hY_psd, rfl, fun i j hadj ↦ ?_, fun i j hij hna ↦ ?_⟩
    · have hf := pencilEval_aligned_offDiag hn hBasis₀ hpP hpL
        (Y := Yof c) (isSymm_diagonal _) hadj.ne
      change _ = _ at hf
      rw [hYof_00, hYof_01, hYof_11] at hf
      dsimp only [Lof]; rw [hf]; rw [completeMinusLastEdge_adj] at hadj
      simp only [zero_div, add_zero, sub_zero]
      split_ifs with h1 h2 h3
      · norm_num
      · linarith
      · linarith
      · exfalso; have := i.2; have := j.2; push Not at h1 h2 h3; omega
    · have hf := pencilEval_aligned_offDiag hn hBasis₀ hpP hpL
        (Y := Yof c) (isSymm_diagonal _) hij
      change _ = _ at hf; rw [hYof_00, hYof_01, hYof_11] at hf
      dsimp only [Lof]; rw [hf]; rw [completeMinusLastEdge_adj] at hna
      have hmiss : (i.1 = n - 2 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = n - 2) := by
        by_contra h; exact hna ⟨hij, fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
      rcases hmiss with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
        simp [hi, hj, show ¬(n - 2 < n - 3) by omega, show ¬(n - 1 < n - 3) by omega,
          show n - 2 ≠ n - 3 by omega, show n - 1 ≠ n - 3 by omega] <;> ring
  have hinj : Function.Injective (fun k : ℕ ↦ Lof (6 + (k : ℝ))) := fun k₁ k₂ hEq ↦ by
    have hY := hBasis₀.isOrderedEigenbasis.isospectralPencilEval_injective (by omega) (by omega) hEq
    have h11 := congrFun (congrFun hY e1) e1
    rw [hYof_11, hYof_11] at h11
    exact Nat.cast_injective (R := ℝ) (by linarith)
  exact Set.infinite_of_injective_forall_mem hinj fun k ↦
    hmem (6 + (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- For every `n ≥ 4` and **every** Laplacian eigenbasis `(lam, phi)`, the weighted graph
`(completeMinusLastEdge n, noSparsifierWeight n)` admits no `(n - 2)`-sparsifiers. -/
theorem not_isKSparsifier_noSparsifierWeight {n : ℕ} (hn : 4 ≤ n)
    {lam : Fin n → ℝ} {phi : Fin n → Fin n → ℝ}
    (hBasis : IsLaplacianEigenbasis (completeMinusLastEdge n) (noSparsifierWeight n) lam phi)
    (H : SimpleGraph (Fin n)) (w' : Fin n → Fin n → ℝ) :
    ¬IsKSparsifier (completeMinusLastEdge n) (noSparsifierWeight n) lam phi (n - 2) H w' := by
  obtain ⟨lam₀, phi₀, hBasis₀, hpP, hpL⟩ := exists_aligned_basis_noSparsifierWeight hn
  rw [isKSparsifier_iff_of_isospectralLaplacianSet_eq
    (isospectralLaplacianSet_noSparsifierWeight_eq hn hBasis hBasis₀)]
  rintro ⟨hlt, hIso⟩
  have hmem : H.weightedLapMatrix w' ∈ isospectralLaplacianSet (completeMinusLastEdge n)
      (noSparsifierWeight n) lam₀ phi₀ (n - 2) := ⟨H, w', hIso, rfl⟩
  rw [isospectralLaplacianSet_eq_pencilSet hBasis₀ (by omega) (by omega)] at hmem
  rcases hmem with ⟨Y, hY_psd, hLY, -, hzero⟩
  have hYSymm : Y.IsSymm := isHermitian_iff_isSymm.mp hY_psd.isHermitian
  let e0 : Fin (n - (n - 2)) := ⟨0, by omega⟩
  let e1 : Fin (n - (n - 2)) := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by simp [e0, e1]
  let a := Y e0 e0; let b := Y e0 e1; let c := Y e1 e1
  have hmiss : isospectralPencilEval lam₀ phi₀ (n - 2) (by omega) (by omega) Y
      ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = 0 := by
    rw [← hLY]; exact hzero ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (by simp [Fin.ext_iff]; omega)
      (by simp)
  have hf_miss := pencilEval_aligned_offDiag hn hBasis₀ hpP hpL hYSymm
    (i := ⟨n - 2, by omega⟩) (j := ⟨n - 1, by omega⟩) (by simp [Fin.ext_iff]; omega)
  simp only [show ¬(n - 2 < n - 3) by omega, show ¬(n - 1 < n - 3) by omega,
    show n - 2 ≠ n - 3 by omega, show n - 1 ≠ n - 3 by omega, or_self, false_and, ↓reduceIte]
    at hf_miss
  have ha_eq : a = c / 3 - 2 := by
    change _ = -1 + c / 6 - a / 2 at hf_miss; linarith [hmiss, hf_miss]
  have ha_nn : 0 ≤ a := by
    have hq := hY_psd.dotProduct_mulVec_nonneg (Pi.single e0 1)
    rw [star_trivial] at hq
    simpa [a, dotProduct, mulVec, Pi.single_apply] using hq
  have hc_ge : 6 ≤ c := by linarith
  have hdet : b ^ 2 ≤ a * c := by
    let x : Fin (n - (n - 2)) → ℝ := fun r ↦ if r = e0 then c else -b
    have hq := hY_psd.dotProduct_mulVec_nonneg x
    rw [star_trivial] at hq
    have hY10 : Y e1 e0 = b := (hYSymm.apply e1 e0).symm
    have hm2 : n - (n - 2) = 2 := by omega
    have hx0 : x e0 = c := by simp [x]
    have hx1 : x e1 = -b := by simp [x, he01.symm]
    change 0 ≤ x ⬝ᵥ (Y *ᵥ x) at hq
    simp only [dotProduct, mulVec, sum_fin2_eq hm2] at hq
    change 0 ≤ x e0 * (Y e0 e0 * x e0 + Y e0 e1 * x e1) +
        x e1 * (Y e1 e0 * x e0 + Y e1 e1 * x e1) at hq
    rw [hx0, hx1, hY10] at hq
    change 0 ≤ c * (a * c + b * -b) + -b * (b * c + c * -b) at hq
    nlinarith
  have hu_sq : (b / Real.sqrt 3) ^ 2 ≤ c ^ 2 / 9 - 2 * c / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; nlinarith [ha_eq]
  have hpos_prod : 0 < (c / 3 + 1 - b / Real.sqrt 3) * (c / 3 + 1 + b / Real.sqrt 3) := by
    nlinarith [hu_sq, hc_ge]
  have hpos_sum : 0 < (c / 3 + 1 - b / Real.sqrt 3) + (c / 3 + 1 + b / Real.sqrt 3) := by linarith
  have hstrict1 : -1 + b / Real.sqrt 3 - c / 3 < 0 := by nlinarith
  have hstrict2 : -1 - b / Real.sqrt 3 - c / 3 < 0 := by nlinarith
  have hall_adj : ∀ i j : Fin n, (completeMinusLastEdge n).Adj i j → H.Adj i j := fun i j hadj ↦ by
    refine (hIso.isPosEdgeWeight.adj_iff_weightedLapMatrix_lt_zero hadj.ne).mpr ?_
    rw [hLY, pencilEval_aligned_offDiag hn hBasis₀ hpP hpL hYSymm hadj.ne]
    split_ifs with h1 h2 h3
    · norm_num
    · exact hstrict1
    · exact hstrict2
    · exfalso; rw [completeMinusLastEdge_adj] at hadj
      have := i.2; have := j.2; have := Fin.val_ne_of_ne hadj.1
      push Not at h1 h2 h3; omega
  exact hlt.ne (le_antisymm hIso.le hall_adj)

/-- **Weighted exception to the Linear Algebra Heuristic**: for every `n ≥ 4`, there exists a
connected positively weighted graph `(G, w)` on `Fin n` missing a single edge of `⊤` that admits
no `(n - 2)`-sparsifiers for any Laplacian eigenbasis. -/
theorem exists_weighted_missing_one_edge_no_sparsifier {n : ℕ} (hn : 4 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ),
      G.Connected ∧ Nat.card G.edgeSet + 1 = n.choose 2 ∧ IsPosEdgeWeight G w ∧
      (∃ (lam : Fin n → ℝ) (phi : Fin n → Fin n → ℝ), IsLaplacianEigenbasis G w lam phi) ∧
      ∀ (lam : Fin n → ℝ) (phi : Fin n → Fin n → ℝ),
        IsLaplacianEigenbasis G w lam phi → ∀ H w', ¬IsKSparsifier G w lam phi (n - 2) H w' :=
  ⟨completeMinusLastEdge n, noSparsifierWeight n, connected_completeMinusLastEdge (by omega),
    by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      exact card_edgeFinset_completeMinusLastEdge_add_one (by omega),
    isPosEdgeWeight_noSparsifierWeight n,
    (isPosEdgeWeight_noSparsifierWeight n).exists_isLaplacianEigenbasis (Fintype.card_fin n),
    fun _ _ hBasis ↦ not_isKSparsifier_noSparsifierWeight hn hBasis⟩

end WeightedMissingOneEdge

/-! ### Unweighted Complete Graph Missing One Edge and the `n = 3` Boundary Case -/

section UnweightedMissingOneEdge
variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def pairDiffVec (u₀ v₀ : V) (x : V) : ℝ :=
  if x = u₀ then 1 / Real.sqrt 2 else if x = v₀ then -1 / Real.sqrt 2 else 0

private lemma sum_pair_eq_bounds {α : Type*} [Fintype α] {x y : α} (hxy : x ≠ y)
    (f : α → ℝ) (hzero : ∀ v, v ≠ x → v ≠ y → f v = 0) : ∑ v : α, f v = f x + f y := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  have h0 : ∑ v ∈ (Finset.univ.erase x).erase y, f v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rcases Finset.mem_erase.mp hv with ⟨hvy, hvx⟩
      exact hzero v (Finset.ne_of_mem_erase hvx) hvy
  rw [h0, add_zero]

private lemma weightedLapMatrix_missing_one_edge_eq {G : SimpleGraph V} {u₀ v₀ : V}
    (hu₀v₀ : u₀ ≠ v₀)
    (hAdj : ∀ x y, x ≠ y → (G.Adj x y ↔ ¬(x = u₀ ∧ y = v₀) ∧ ¬(x = v₀ ∧ y = u₀))) :
    let n := Fintype.card V
    let φ₀ : V → ℝ := fun _ ↦ 1 / Real.sqrt (n : ℝ)
    G.weightedLapMatrix (unitEdgeWeight G) =
      (n : ℝ) • (1 : Matrix V V ℝ) - (n : ℝ) • vecMulVec φ₀ φ₀ -
        (2 : ℝ) • vecMulVec (pairDiffVec u₀ v₀) (pairDiffVec u₀ v₀) := by
  intro n φ₀
  have : Nonempty V := ⟨u₀⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hφ₀_one : φ₀ ⬝ᵥ (1 : V → ℝ) = Real.sqrt (n : ℝ) := by
    simp only [φ₀, dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, n,
      nsmul_eq_mul]
    rw [← div_eq_mul_one_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hn_pos),
      Real.mul_self_sqrt hn_pos.le]
  have hφ₁_one : pairDiffVec u₀ v₀ ⬝ᵥ (1 : V → ℝ) = 0 := by
    rw [dotProduct, sum_pair_eq_bounds hu₀v₀ _ (fun x hx hy ↦ by simp [pairDiffVec, hx, hy])]
    simp only [pairDiffVec, ↓reduceIte, hu₀v₀.symm, Pi.one_apply, mul_one]; ring
  refine matrix_eq_of_mulVec_one_eq_zero_of_offDiag_eq
    (isPosEdgeWeight_unitEdgeWeight G).weightedLapMatrix_mulVec_one ?_ fun x y hxy ↦ ?_
  · simp only [sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, hφ₀_one, hφ₁_one,
      zero_smul, smul_zero, sub_zero]
    ext z; simp only [φ₀, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul]
    rw [mul_one_div_cancel (Real.sqrt_ne_zero'.mpr hn_pos)]; ring
  · let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    rw [weightedLapMatrix_apply_of_ne G _ hxy]
    have hφ₀_xy : (n : ℝ) * (φ₀ x * φ₀ y) = 1 := by
      simp only [φ₀]; rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le,
        mul_one_div_cancel hn_pos.ne']
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy, vecMulVec_apply,
      smul_eq_mul, mul_zero, zero_sub, hφ₀_xy]
    by_cases hadj : G.Adj x y
    · simp only [hadj, ↓reduceIte, unitEdgeWeight_of_adj G hadj]
      obtain ⟨h1, h2⟩ := (hAdj x y hxy).mp hadj
      have hzero : pairDiffVec u₀ v₀ x * pairDiffVec u₀ v₀ y = 0 := by
        by_cases hxu : x = u₀
        · subst hxu; have hyv : y ≠ v₀ := fun h ↦ h1 ⟨rfl, h⟩
          simp [pairDiffVec, hxy.symm, hyv]
        · by_cases hxv : x = v₀
          · subst hxv; have hyu : y ≠ u₀ := fun h ↦ h2 ⟨rfl, h⟩
            simp [pairDiffVec, hyu, hxy.symm]
          · simp [pairDiffVec, hxu, hxv]
      rw [hzero]; ring
    · simp only [hadj, ↓reduceIte]
      have hmiss : (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀) := by
        by_contra h
        exact hadj ((hAdj x y hxy).mpr ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩)
      rcases hmiss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [pairDiffVec, ↓reduceIte, hu₀v₀.symm]
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
        rw [hs2]; ring
      · simp only [pairDiffVec, ↓reduceIte, hxy]
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
        rw [hs2]; ring

private lemma complete_minus_one_edge_basis_structure {G : SimpleGraph V} {u₀ v₀ : V}
    (hu₀v₀ : u₀ ≠ v₀)
    (hAdj : ∀ x y, x ≠ y → (G.Adj x y ↔ ¬(x = u₀ ∧ y = v₀) ∧ ¬(x = v₀ ∧ y = u₀)))
    {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G (unitEdgeWeight G) lam phi) (hn : 3 ≤ n) :
    lam ⟨0, by omega⟩ = 0 ∧ lam ⟨1, by omega⟩ = (n : ℝ) - 2 ∧
      (∀ i : Fin n, 2 ≤ i.1 → lam i = (n : ℝ)) ∧
      (phi ⟨1, by omega⟩ = pairDiffVec u₀ v₀ ∨ phi ⟨1, by omega⟩ = -pairDiffVec u₀ v₀) := by
  have hcard := hBasis.card_eq
  have hL := weightedLapMatrix_missing_one_edge_eq hu₀v₀ hAdj
  rw [hcard] at hL
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hphi0 : phi i0 = fun _ ↦ 1 / Real.sqrt (n : ℝ) := hBasis.phi_zero (by omega)
  have hp_norm : pairDiffVec u₀ v₀ ⬝ᵥ pairDiffVec u₀ v₀ = 1 := by
    rw [dotProduct, sum_pair_eq_bounds hu₀v₀ _ (fun x hx hy ↦ by simp [pairDiffVec, hx, hy])]
    simp only [pairDiffVec, ↓reduceIte, hu₀v₀.symm]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hs2]; ring
  have hp0 : phi i0 ⬝ᵥ pairDiffVec u₀ v₀ = 0 := by
    rw [hphi0, dotProduct, sum_pair_eq_bounds hu₀v₀ _ (fun x hx hy ↦ by simp [pairDiffVec, hx, hy])]
    simp only [pairDiffVec, ↓reduceIte, hu₀v₀.symm]; ring
  have hrel : ∀ i : Fin n, i ≠ i0 →
      ((n : ℝ) - lam i) • phi i = (2 * (pairDiffVec u₀ v₀ ⬝ᵥ phi i)) • pairDiffVec u₀ v₀ :=
    fun i hi ↦ by
      have hmul := hBasis.isOrderedEigenbasis.mulVec_phi i
      rw [hL, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
        smul_mulVec, vecMulVec_mulVec, ← hphi0,
        hBasis.isOrderedEigenbasis.dotProduct_phi_of_ne hi.symm, zero_smul, smul_zero, sub_zero,
        smul_smul] at hmul
      ext x; have hx := congrFun hmul x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢; linarith
  have hdot : ∀ i : Fin n, i ≠ i0 →
      (lam i - ((n : ℝ) - 2)) * (pairDiffVec u₀ v₀ ⬝ᵥ phi i) = 0 := fun i hi ↦ by
    have hd := congrArg (pairDiffVec u₀ v₀ ⬝ᵥ ·) (hrel i hi)
    rw [dotProduct_smul, dotProduct_smul, hp_norm, smul_eq_mul, smul_eq_mul] at hd; linarith
  have hvals : ∀ i : Fin n, i ≠ i0 → lam i = (n : ℝ) - 2 ∨ lam i = (n : ℝ) := fun i hi ↦ by
    by_contra! hne
    have hz : pairDiffVec u₀ v₀ ⬝ᵥ phi i = 0 :=
      (mul_eq_zero.mp (hdot i hi)).resolve_left (sub_ne_zero.mpr hne.1)
    have hr := hrel i hi; rw [hz] at hr; simp only [mul_zero, zero_smul] at hr
    exact hBasis.isOrderedEigenbasis.phi_ne_zero i
      ((smul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hne.2.symm))
  have hcol : ∀ j : Fin n, j ≠ i0 → lam j = (n : ℝ) - 2 →
      phi j = pairDiffVec u₀ v₀ ∨ phi j = -pairDiffVec u₀ v₀ := fun j hj hlj ↦ by
    have hr := hrel j hj; rw [hlj] at hr
    have hsc : phi j = (pairDiffVec u₀ v₀ ⬝ᵥ phi j) • pairDiffVec u₀ v₀ := by
      ext x; have hx := congrFun hr x; simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢; linarith
    have hsq : (pairDiffVec u₀ v₀ ⬝ᵥ phi j) ^ 2 = 1 := by
      have h1 := hBasis.isOrderedEigenbasis.dotProduct_phi_self j
      rw [hsc, smul_dotProduct, dotProduct_smul, hp_norm, smul_eq_mul, smul_eq_mul] at h1
      nlinarith
    rcases sq_eq_one_iff.mp hsq with hc1 | hc1
    · exact Or.inl (by rw [hsc, hc1, one_smul])
    · exact Or.inr (by rw [hsc, hc1, neg_one_smul])
  have hex : ∃ j : Fin n, j ≠ i0 ∧ pairDiffVec u₀ v₀ ⬝ᵥ phi j ≠ 0 := by
    have hparseval := hBasis.isOrderedEigenbasis.dotProduct_eq_sum_dotProduct_phi
      (pairDiffVec u₀ v₀) (pairDiffVec u₀ v₀)
    rw [hp_norm] at hparseval
    by_contra! hall
    have hz : ∑ j : Fin n, (phi j ⬝ᵥ pairDiffVec u₀ v₀) * (phi j ⬝ᵥ pairDiffVec u₀ v₀) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j = i0
        · subst hj; rw [hp0, mul_zero]
        · rw [dotProduct_comm, hall j hj, mul_zero]
    linarith
  obtain ⟨j₁, hj₁_ne0, hj₁_nz⟩ := hex
  have hlam_j₁ : lam j₁ = (n : ℝ) - 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hdot j₁ hj₁_ne0)).resolve_right hj₁_nz)
  have hlam_i1 : lam i1 = (n : ℝ) - 2 := by
    have hi1_le : i1 ≤ j₁ := Fin.mk_le_mk.mpr
      (Nat.pos_of_ne_zero fun h ↦ hj₁_ne0 (Fin.ext h))
    have hle := hBasis.isOrderedEigenbasis.monotone_lam hi1_le
    rw [hlam_j₁] at hle
    rcases hvals i1 (by simp [i1, i0]) with h | h
    · exact h
    · linarith
  have huniq : ∀ j : Fin n, j ≠ i1 → lam j ≠ (n : ℝ) - 2 := fun j hj hlj ↦ by
    have hj0 : j ≠ i0 := fun h0 ↦ by
      subst h0; rw [hBasis.lam_zero (by omega)] at hlj
      have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
    have horth := hBasis.isOrderedEigenbasis.dotProduct_phi_of_ne hj
    rcases hcol j hj0 hlj with h1 | h1 <;>
      rcases hcol i1 (by simp [i1, i0]) hlam_i1 with h2 | h2 <;>
      simp [h1, h2, hp_norm] at horth
  refine ⟨hBasis.lam_zero (by omega), hlam_i1, fun i hi2 ↦ ?_,
    hcol i1 (by simp [i1, i0]) hlam_i1⟩
  have hi0 : i ≠ i0 := by simp [i0, Fin.ext_iff]; omega
  have hi1 : i ≠ i1 := by simp [i1, Fin.ext_iff]; omega
  exact (hvals i hi0).resolve_left (huniq i hi1)

/-- Ordered Laplacian spectrum of any unweighted graph `G` missing a single edge `{u₀, v₀}` on
`n ≥ 3` vertices: `0` (multiplicity `1`), `n - 2` (multiplicity `1`), and `n` (multiplicity
`n - 2`). -/
theorem IsLaplacianEigenbasis.complete_minus_one_edge_eigenvalues {G : SimpleGraph V} {u₀ v₀ : V}
    (hu₀v₀ : u₀ ≠ v₀)
    (hAdj : ∀ x y, x ≠ y → (G.Adj x y ↔ ¬(x = u₀ ∧ y = v₀) ∧ ¬(x = v₀ ∧ y = u₀)))
    {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G (unitEdgeWeight G) lam phi) (hn : 3 ≤ n) :
    lam ⟨0, by omega⟩ = 0 ∧ lam ⟨1, by omega⟩ = (n : ℝ) - 2 ∧
      ∀ i : Fin n, 2 ≤ i.1 → lam i = (n : ℝ) := by
  obtain ⟨h0, h1, hrest, -⟩ := complete_minus_one_edge_basis_structure hu₀v₀ hAdj hBasis hn
  exact ⟨h0, h1, hrest⟩

/-- For `n ≥ 3`, $\mathrm{Sp}_G(2)$ of an unweighted complete graph missing a single edge is
independent of the choice of Laplacian eigenbasis. -/
theorem isospectralLaplacianSet_complete_minus_one_edge_two_eq {G : SimpleGraph V} {u₀ v₀ : V}
    (hu₀v₀ : u₀ ≠ v₀)
    (hAdj : ∀ x y, x ≠ y → (G.Adj x y ↔ ¬(x = u₀ ∧ y = v₀) ∧ ¬(x = v₀ ∧ y = u₀)))
    {n : ℕ} {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → V → ℝ}
    (hBasis₁ : IsLaplacianEigenbasis G (unitEdgeWeight G) lam₁ phi₁)
    (hBasis₂ : IsLaplacianEigenbasis G (unitEdgeWeight G) lam₂ phi₂) (hn : 3 ≤ n) :
    isospectralLaplacianSet G (unitEdgeWeight G) lam₁ phi₁ 2 =
      isospectralLaplacianSet G (unitEdgeWeight G) lam₂ phi₂ 2 := by
  obtain ⟨_, h1, hrest⟩ := hBasis₁.complete_minus_one_edge_eigenvalues hu₀v₀ hAdj hn
  refine isospectralLaplacianSet_eq_of_lam_lt hBasis₁ hBasis₂ (by omega) (by omega) ?_
  have h2 : lam₁ ⟨2, by omega⟩ = (n : ℝ) := hrest ⟨2, by omega⟩ le_rfl
  change lam₁ ⟨1, by omega⟩ < lam₁ ⟨2, by omega⟩
  rw [h1, h2]; linarith

/-- For `n ≥ 3`, any unweighted graph `G` missing a single edge `{u₀, v₀}`, any center `r : V`
with `r ≠ u₀` and `r ≠ v₀`, and **every** Laplacian eigenbasis `(lam, phi)` of `G`, the spanning
tree `starGraph r` with constant edge weight `n - 2` is `2`-isospectral to `G`. -/
theorem starGraph_isKIsospectralSubgraph_two_of_missing_one_edge {G : SimpleGraph V}
    {u₀ v₀ r : V} (hu₀v₀ : u₀ ≠ v₀)
    (hAdj : ∀ x y, x ≠ y → (G.Adj x y ↔ ¬(x = u₀ ∧ y = v₀) ∧ ¬(x = v₀ ∧ y = u₀)))
    (hru : r ≠ u₀) (hrv : r ≠ v₀)
    {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G (unitEdgeWeight G) lam phi) (hn : 3 ≤ n) :
    (starGraph r).IsTree ∧ IsKIsospectralSubgraph G (unitEdgeWeight G) lam phi 2 (starGraph r)
      (fun x y ↦ ((n : ℝ) - 2) * unitEdgeWeight (starGraph r) x y) := by
  refine ⟨isTree_starGraph r, ?_⟩
  have hn_cast : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let wT : V → V → ℝ := fun x y ↦ ((n : ℝ) - 2) * unitEdgeWeight (starGraph r) x y
  have hwT : IsPosEdgeWeight (starGraph r) wT :=
    (isPosEdgeWeight_unitEdgeWeight (starGraph r)).smul (by linarith)
  rw [← weightedLapMatrix_mem_isospectralLaplacianSet_iff hwT,
    isospectralLaplacianSet_eq_pencilSet hBasis (by omega) (by omega)]
  obtain ⟨_, hlam1, _, hphi1⟩ := complete_minus_one_edge_basis_structure hu₀v₀ hAdj hBasis hn
  let ψ : V → ℝ := fun x ↦
    (1 - if x = r then (n : ℝ) else 0) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))
  have hψ_sum : ∑ x : V, ψ x = 0 := by
    simp only [ψ]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      hBasis.card_eq, nsmul_eq_mul, mul_one, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, sub_self, zero_div]
  have hψ_orth0 : phi ⟨0, by omega⟩ ⬝ᵥ ψ = 0 := by
    rw [hBasis.phi_zero (by omega), dotProduct, ← Finset.mul_sum, hψ_sum, mul_zero]
  have hψ_orth1 : phi ⟨1, by omega⟩ ⬝ᵥ ψ = 0 := by
    have hp_orth : pairDiffVec u₀ v₀ ⬝ᵥ ψ = 0 := by
      rw [dotProduct, sum_pair_eq_bounds hu₀v₀ _ (fun x hx hy ↦ by simp [pairDiffVec, hx, hy])]
      simp only [pairDiffVec, ψ, ↓reduceIte, hu₀v₀.symm, hru.symm, hrv.symm]; ring
    rcases hphi1 with h | h <;> simp [h, hp_orth]
  let u : Fin (n - 2) → ℝ := (highEigenMatrix phi 2)ᵀ *ᵥ ψ
  have hψ_high : highEigenMatrix phi 2 *ᵥ u = ψ := by
    have hlow : lowEigenMatrix phi 2 (by omega) *ᵥ ((lowEigenMatrix phi 2 (by omega))ᵀ *ᵥ ψ) = 0 :=
      by
        have h0 : (lowEigenMatrix phi 2 (by omega))ᵀ *ᵥ ψ = 0 := by
          ext j; fin_cases j
          · simpa [mulVec, dotProduct] using hψ_orth0
          · simpa [mulVec, dotProduct] using hψ_orth1
        rw [h0, mulVec_zero]
    have hres := congrArg (· *ᵥ ψ)
      (hBasis.isOrderedEigenbasis.lowEigenMatrix_mul_transpose_add_highEigenMatrix_mul_transpose
        2 (by omega))
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hlow, zero_add] at hres
    exact hres
  let Y : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ :=
    (((n : ℝ) - 2) * ((n : ℝ) - 1)) • vecMulVec u u
  have hY_psd : Y.PosSemidef := by
    have hpsd : (vecMulVec u u).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star u
    exact hpsd.smul (by nlinarith)
  have hL_eq : (starGraph r).weightedLapMatrix wT =
      isospectralPencilEval lam phi 2 (by omega) (by omega) Y := by
    refine matrix_eq_of_mulVec_one_eq_zero_of_offDiag_eq hwT.weightedLapMatrix_mulVec_one
      (hBasis.isospectralPencilEval_mulVec_one (by omega) (by omega) Y) fun x y hxy ↦ ?_
    rw [isospectralPencilEval_apply, isospectralFixedMatrix_two_eq hBasis (by omega), hlam1,
      weightedLapMatrix_apply_of_ne (starGraph r) wT hxy]
    have hM : (highEigenMatrix phi 2 * Y * (highEigenMatrix phi 2)ᵀ) x y =
        (((n : ℝ) - 2) * ((n : ℝ) - 1)) * (ψ x * ψ y) := by
      have h1 : highEigenMatrix phi 2 * vecMulVec u u * (highEigenMatrix phi 2)ᵀ =
          vecMulVec ψ ψ := by
        ext a b
        have ha := congrFun hψ_high a
        have hb := congrFun hψ_high b
        rw [highEigenMatrix_mul_mul_transpose_apply, vecMulVec_apply, ← ha, ← hb]
        simp only [mulVec, dotProduct, vecMulVec_apply]
        calc ∑ r, highEigenMatrix phi 2 a r * ∑ s, u r * u s * highEigenMatrix phi 2 b s
            = ∑ r, (highEigenMatrix phi 2 a r * u r) *
                ∑ s, highEigenMatrix phi 2 b s * u s :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ ↦ by ring
          _ = (∑ r, highEigenMatrix phi 2 a r * u r) * ∑ s, highEigenMatrix phi 2 b s * u s :=
              (Finset.sum_mul _ _ _).symm
      simp only [Y, Matrix.mul_smul, Matrix.smul_mul, h1, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul]
    rw [hM]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hxy, Matrix.of_apply,
      smul_eq_mul, mul_one, zero_sub, mul_neg]
    have hnn1 : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hsq : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) :=
      Real.sq_sqrt hnn1.le
    have hs_ne : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hnn1
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    by_cases hadj : (starGraph r).Adj x y
    · simp only [hadj, ↓reduceIte, wT, unitEdgeWeight_of_adj (starGraph r) hadj, mul_one, ψ]
      rcases (starGraph_adj.mp hadj).2 with rfl | rfl
      · simp only [↓reduceIte, hxy.symm]
        field_simp [hs_ne, hn_ne]; rw [hsq]; ring
      · simp only [↓reduceIte, hxy]
        field_simp [hs_ne, hn_ne]; rw [hsq]; ring
    · simp only [hadj, ↓reduceIte, ψ]
      have hxr : x ≠ r := fun h ↦ hadj (starGraph_adj.mpr ⟨hxy, Or.inl h⟩)
      have hyr : y ≠ r := fun h ↦ hadj (starGraph_adj.mpr ⟨hxy, Or.inr h⟩)
      simp only [hxr, hyr, ↓reduceIte, sub_zero]
      field_simp [hs_ne, hn_ne]; rw [hsq]; ring
  have hstar_le : starGraph r ≤ G := fun x y hadj ↦ by
    rcases starGraph_adj.mp hadj with ⟨hxy, rfl | rfl⟩
    · exact (hAdj x y hxy).mpr ⟨fun h ↦ hru h.1, fun h ↦ hrv h.1⟩
    · exact (hAdj x y hxy).mpr ⟨fun h ↦ hrv h.2, fun h ↦ hru h.2⟩
  have hprops := (exists_le_isPosEdgeWeight_weightedLapMatrix_eq_iff G
    ((starGraph r).weightedLapMatrix wT)).mp ⟨starGraph r, wT, hstar_le, hwT, rfl⟩
  exact ⟨Y, hY_psd, hL_eq, hprops.2.2.1, hprops.2.2.2⟩

/-- **Spanning-tree `2`-sparsifier of the unweighted complete graph missing one edge (`4 ≤ n`)**:
for any graph `G` missing a single edge `{u₀, v₀}` on `n ≥ 4` vertices and **every** Laplacian
eigenbasis `(lam, phi)` of `G`, there exists a spanning tree `(T, wT)` that is a `2`-sparsifier of
`G`. -/
theorem exists_isTree_isKSparsifier_two_of_missing_one_edge {G : SimpleGraph V} {u₀ v₀ : V}
    (hu₀v₀ : u₀ ≠ v₀)
    (hAdj : ∀ x y, x ≠ y → (G.Adj x y ↔ ¬(x = u₀ ∧ y = v₀) ∧ ¬(x = v₀ ∧ y = u₀)))
    {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G (unitEdgeWeight G) lam phi) (hn : 4 ≤ n) :
    ∃ (T : SimpleGraph V) (wT : V → V → ℝ),
      T.IsTree ∧ IsKSparsifier G (unitEdgeWeight G) lam phi 2 T wT := by
  let S : Finset V := (Finset.univ.erase u₀).erase v₀
  have hScard : 2 ≤ S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₀v₀.symm, Finset.mem_univ v₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, hBasis.card_eq]
    omega
  obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rcases Finset.mem_erase.mp hr with ⟨hrv, hru'⟩
  rcases Finset.mem_erase.mp hs with ⟨hsv, hsu'⟩
  obtain ⟨hTree, hIso⟩ := starGraph_isKIsospectralSubgraph_two_of_missing_one_edge
    hu₀v₀ hAdj (Finset.ne_of_mem_erase hru') hrv hBasis (by omega)
  have hadjG : G.Adj s u₀ :=
    (hAdj s u₀ (Finset.ne_of_mem_erase hsu')).mpr ⟨fun h ↦ hu₀v₀ h.2, fun h ↦ hsv h.1⟩
  have hnot_star : ¬(starGraph r).Adj s u₀ := by
    rw [starGraph_adj]; push Not; intro _
    exact ⟨hrs.symm, (Finset.ne_of_mem_erase hru').symm⟩
  exact ⟨starGraph r, fun x y ↦ ((n : ℝ) - 2) * unitEdgeWeight (starGraph r) x y, hTree,
    ⟨lt_of_le_of_ne hIso.le fun hEq ↦ hnot_star (hEq ▸ hadjG), hIso⟩⟩

/-- **Boundary counterexample at `n = 3`**: `completeMinusLastEdge 3` on `Fin 3` is connected,
misses a single edge of `⊤`, carries positive unit weights, is isomorphic/equal to `starGraph 0`
(hence a tree), admits a Laplacian eigenbasis, and admits **no** `2`-sparsifier for any Laplacian
eigenbasis. -/
theorem completeMinusLastEdge_three_counterexample :
    (completeMinusLastEdge 3).Connected ∧
      (completeMinusLastEdge 3).edgeFinset.card + 1 = Nat.choose 3 2 ∧
      IsPosEdgeWeight (completeMinusLastEdge 3) (unitEdgeWeight (completeMinusLastEdge 3)) ∧
      (completeMinusLastEdge 3).IsTree ∧
      (∃ (lam : Fin 3 → ℝ) (phi : Fin 3 → Fin 3 → ℝ),
        IsLaplacianEigenbasis (completeMinusLastEdge 3)
          (unitEdgeWeight (completeMinusLastEdge 3)) lam phi) ∧
      ∀ (lam : Fin 3 → ℝ) (phi : Fin 3 → Fin 3 → ℝ),
        IsLaplacianEigenbasis (completeMinusLastEdge 3)
          (unitEdgeWeight (completeMinusLastEdge 3)) lam phi →
        ∀ H w', ¬IsKSparsifier (completeMinusLastEdge 3)
          (unitEdgeWeight (completeMinusLastEdge 3)) lam phi 2 H w' := by
  have hstar : completeMinusLastEdge 3 = starGraph (0 : Fin 3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [completeMinusLastEdge_adj, starGraph_adj]
  have hTree : (completeMinusLastEdge 3).IsTree := hstar ▸ isTree_starGraph (0 : Fin 3)
  have hw := isPosEdgeWeight_unitEdgeWeight (completeMinusLastEdge 3)
  exact ⟨connected_completeMinusLastEdge le_rfl,
    card_edgeFinset_completeMinusLastEdge_add_one (by omega), hw, hTree,
    hw.exists_isLaplacianEigenbasis (Fintype.card_fin 3),
    fun _ _ hBasis _ _ ↦ not_isKSparsifier_of_isTree hTree hw hBasis le_rfl⟩

end UnweightedMissingOneEdge
end Papers.arxiv_2306_06204
