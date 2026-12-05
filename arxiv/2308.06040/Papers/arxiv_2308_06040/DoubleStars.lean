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

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2308_06040.CutpointAndDas
public import Papers.arxiv_2308_06040.Defs
public import Papers.arxiv_2308_06040.Isomorphisms
public import Papers.arxiv_2308_06040.KroneckerSpectrum

import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Double-Star Trees `T(1, s, t)` and Laplacian Integrality of `β_m(G)`

This module formalizes the characterization of trees `G ∈ 𝔖_m` satisfying
`a(β_m(G)) = m - 1` (`thm:T(1,s,t)`, `main.tex:444-490`), the sharp gap
`m - 2 < q_min^{m-1}(L(T(1, 1, t))) < m - 1` (`t ≥ 2`), and the characterization of
Laplacian-integral Kronecker products `β_m(G)` (`cor:integral2`, `main.tex:495-541`) from
`main.tex` under standard Lean axioms.

## Main results

- **Explicit line-graph spectra (`main.tex:450-540`)**: `doubleStarCubic`,
  `charpoly_lapMatrix_lineGraph_doubleStar_one`, and
  `charpoly_genSignlessLapMatrix_lineGraph_doubleStar_one`.
- **Generalized signless Laplacian bounds for `T(1, s, t)` (`main.tex:450-490`)**:
  `minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_one`,
  `minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_left`,
  `minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_right`, and
  `sub_one_le_minGenSignlessLapEigenvalue_lineGraph_doubleStar_one`.
- **Repaired `thm:T(1,s,t)` (`main.tex:444-446`)**:
  `algebraicConnectivity_betaProd_eq_sub_one_iff` (accounting for the star exception
  `m = 2, G ≃g starGraph (0 : Fin 4)` where `a(β_2(K_{1,3})) = 1 = m - 1`) and its non-star
  specialization `algebraicConnectivity_betaProd_eq_sub_one_iff_of_not_isStarGraph`.
- **Repaired `cor:integral2` (`main.tex:493-541`)**:
  `isLaplacianIntegral_betaProd_iff`,
  `isLaplacianIntegral_betaProd_iff_of_not_isStarGraph`, and
  `isLaplacianIntegral_betaProd_two_iff_of_not_isStarGraph`.

## Formalization Notes

1. In `main.tex:514`, the proof of `cor:integral2` lists `s + t - 1` as an eigenvalue of
   `L(L(T(1, s, t)))`; the true eigenvalue is `s + t + 1` (verified in
   `charpoly_lapMatrix_lineGraph_doubleStar_one`).
2. In `main.tex:444-446` (`thm:T(1,s,t)`) and `main.tex:495-501` (`cor:integral2`), the star
   graphs `K_{1,3}` (`m = 2`, `a(β_2(K_{1,3})) = 1 = m - 1`, eigenvalues `{0, 1, 3, 4}`) and
   `K_{1,2}` (`m ≥ 3`, `a(β_m(K_{1,2})) = m - 2`, eigenvalues `{0, m - 2, m, 2m - 2}`) lie in
   `𝔖_m` (`classS m`), so the general characterizations include those star cases alongside
   `T(1, s, t)` (`2 ≤ s, 2 ≤ t`).
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open Matrix SimpleGraph PaperLib.SimpleGraph Polynomial
open scoped Matrix InnerProductSpace

/-! ### 1. Isomorphism Invariance, Integral-Root Helpers, and Orthonormal Basis Setup -/

section Helpers

private lemma adj_add_deg_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) (x : V → ℝ) (v : V) :
    ((α • G.adjMatrix ℝ + β • G.degMatrix ℝ) *ᵥ x) v =
      α * (∑ u ∈ G.neighborFinset v, x u) + β * (G.degree v : ℝ) * x v := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, adjMatrix_mulVec_apply, degMatrix_mulVec_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc]

private lemma reindex_genSignlessLapMatrix {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (r : ℕ) :
    (genSignlessLapMatrix G r ℝ).reindex e.toEquiv e.toEquiv = genSignlessLapMatrix H r ℝ := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, genSignlessLapMatrix_def,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, degMatrix, Matrix.diagonal_apply,
    adjMatrix_apply]
  have hdeg : G.degree (e.toEquiv.symm u) = H.degree u := e.symm.degree_eq u
  have heq : (e.toEquiv.symm u = e.toEquiv.symm v) ↔ (u = v) := e.toEquiv.symm.injective.eq_iff
  have hadj : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ H.Adj u v := e.symm.map_rel_iff
  congr 1
  · by_cases h : H.Adj u v
    · simp only [hadj.mpr h, h, ↓reduceIte]
    · simp only [mt hadj.mp h, h, ↓reduceIte]
  · by_cases h : u = v
    · simp only [h, ↓reduceIte, hdeg]
    · simp only [mt heq.mp h, h, ↓reduceIte]

private lemma iso_charpoly_genSignlessLapMatrix_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (r : ℕ) :
    (genSignlessLapMatrix G r ℝ).charpoly = (genSignlessLapMatrix H r ℝ).charpoly := by
  rw [← reindex_genSignlessLapMatrix e r, Matrix.charpoly_reindex]

private lemma iso_minGenSignlessLapEigenvalue_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    minGenSignlessLapEigenvalue G r = minGenSignlessLapEigenvalue H r := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [minGenSignlessLapEigenvalue_isEmpty, minGenSignlessLapEigenvalue_isEmpty]
  · have : Nonempty W := hV.map e.toEquiv
    have hQ_G := isHermitian_genSignlessLapMatrix G r ℝ
    have hQ_H := isHermitian_genSignlessLapMatrix H r ℝ
    have hlist : List.ofFn hQ_G.eigenvalues₀ = List.ofFn hQ_H.eigenvalues₀ := by
      rw [← hQ_G.sort_roots_charpoly_eq_eigenvalues₀, ← hQ_H.sort_roots_charpoly_eq_eigenvalues₀,
        iso_charpoly_genSignlessLapMatrix_eq e r]
    have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
    have hget := congrArg (fun l : List ℝ ↦ l[Fintype.card V - 1]?) hlist
    have hltV : Fintype.card V - 1 < Fintype.card V := Nat.sub_lt Fintype.card_pos Nat.one_pos
    have hltW : Fintype.card V - 1 < Fintype.card W := hcard ▸ hltV
    simp only [List.getElem?_ofFn, hltV, hltW, ↓reduceDIte, Option.some.injEq] at hget
    have hrevV : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev = ⟨Fintype.card V - 1, hltV⟩ :=
      Fin.ext (by simp [Fin.rev])
    have hrevW : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card W)).rev = ⟨Fintype.card V - 1, hltW⟩ :=
      Fin.ext (by simp [Fin.rev, hcard])
    rw [minGenSignlessLapEigenvalue_def, minGenSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte, Matrix.IsHermitian.eigenvaluesInc_def, hrevV, hrevW]
    exact hget

private lemma eval_charpoly_minGenSignlessLapEigenvalue {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    (genSignlessLapMatrix G r ℝ).charpoly.eval (minGenSignlessLapEigenvalue G r) = 0 := by
  have hQ := isHermitian_genSignlessLapMatrix G r ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let v₀ : V := e i0.rev
  have hv₀ : hQ.eigenvalues v₀ = minGenSignlessLapEigenvalue G r := by
    rw [minGenSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte, Matrix.IsHermitian.eigenvaluesInc_def]
    exact congrArg hQ.eigenvalues₀ (e.symm_apply_apply i0.rev)
  have hmem : hQ.eigenvalues v₀ ∈ (genSignlessLapMatrix G r ℝ).charpoly.roots := by
    rw [hQ.roots_charpoly_eq_eigenvalues]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq]
    exact ⟨v₀, rfl⟩
  rw [← hv₀]
  exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hmem

private lemma minGenSignlessLapEigenvalue_le_of_charpoly_eval_eq_zero {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) {μ : ℝ}
    (hμ : (genSignlessLapMatrix G r ℝ).charpoly.eval μ = 0) :
    minGenSignlessLapEigenvalue G r ≤ μ := by
  have hQ := isHermitian_genSignlessLapMatrix G r ℝ
  have hmem : μ ∈ (genSignlessLapMatrix G r ℝ).charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hμ
  rw [hQ.roots_charpoly_eq_eigenvalues] at hmem
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
    RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at hmem
  obtain ⟨v, rfl⟩ := hmem
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  rw [minGenSignlessLapEigenvalue_def]
  simp only [Fintype.card_pos, ↓reduceDIte, Matrix.IsHermitian.eigenvaluesInc_def]
  change hQ.eigenvalues₀ i0.rev ≤ hQ.eigenvalues₀ (e.symm v)
  refine hQ.eigenvalues₀_antitone ?_
  change (e.symm v).val ≤ i0.rev.val
  have hlt := (e.symm v).isLt
  have hrev : i0.rev.val = Fintype.card V - 1 := by simp [Fin.rev, i0]
  omega

private lemma minGenSignlessLapEigenvalue_lt_of_dotProduct_lt {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) {c : ℝ} {x : V → ℝ}
    (hx : x ≠ 0) (hlt : x ⬝ᵥ (genSignlessLapMatrix G r ℝ *ᵥ x) < c * (x ⬝ᵥ x)) :
    minGenSignlessLapEigenvalue G r < c := by
  have hx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  have hle := minGenSignlessLapEigenvalue_mul_dotProduct_le G r x
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hle hlt) hx_pos.le

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : ¬ G.IsBipartite := by
  rintro ⟨col⟩
  have h1 : (col a).val ≠ (col b).val := fun h ↦ col.valid hab (Fin.ext h)
  have h2 : (col b).val ≠ (col c).val := fun h ↦ col.valid hbc (Fin.ext h)
  have h3 : (col a).val ≠ (col c).val := fun h ↦ col.valid hac (Fin.ext h)
  have ha := (col a).isLt; have hb := (col b).isLt; have hc := (col c).isLt; omega

private lemma isLaplacianIntegral_iff_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLaplacianIntegral G ↔ ∀ μ : ℝ, (G.lapMatrix ℝ).charpoly.eval μ = 0 → ∃ k : ℤ, μ = k := by
  rw [isLaplacianIntegral_def, Matrix.hasIntegralSpectrum_iff]
  simp [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]

private lemma iso_isLaplacianIntegral_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsLaplacianIntegral G ↔ IsLaplacianIntegral H := by
  classical
  rw [isLaplacianIntegral_def, isLaplacianIntegral_def]
  exact Matrix.hasIntegralSpectrum_iff_of_charpoly_eq e.charpoly_lapMatrix_eq

private def isoBetaProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (m : ℕ)
    (e : G ≃g H) : betaProd m G ≃g betaProd m H where
  toEquiv := Equiv.prodCongr e.lineGraph.toEquiv (Equiv.refl (Fin m))
  map_rel_iff' {x y} := by
    change (betaProd m H).Adj (e.lineGraph x.1, x.2) (e.lineGraph y.1, y.2) ↔ _
    simp [betaProd_adj, e.lineGraph.map_rel_iff]

private lemma charpoly_smul_eq_prod_of_orthonormalBasis {W ι : Type*} [Fintype W] [DecidableEq W]
    [Fintype ι] (A : Matrix W W ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ W))
    (lam : ι → ℝ) (heig : ∀ i : ι, A *ᵥ ⇑(b i) = lam i • ⇑(b i)) :
    A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (lam i)) := by
  classical
  let B : Module.Basis ι ℝ (W → ℝ) := b.toBasis.map (WithLp.linearEquiv 2 ℝ (W → ℝ))
  have hmat : LinearMap.toMatrix B B A.toLin' = Matrix.diagonal lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, show B j = ⇑(b j) from rfl, heig j,
      show ⇑(b j) = B j from rfl, map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix A.toLin' B, hmat,
    Matrix.charpoly_diagonal]

private lemma isLaplacianIntegral_betaProd_iff_factors {V : Type*}
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.lineGraph.Adj] {m : ℕ} (hm : 2 ≤ m) :
    IsLaplacianIntegral (betaProd m G) ↔
      (∀ μ : ℝ, (G.lineGraph.lapMatrix ℝ).charpoly.eval μ = 0 →
        ∃ k : ℤ, ((m : ℝ) - 1) * μ = k) ∧
      (∀ μ : ℝ, (genSignlessLapMatrix G.lineGraph (m - 1) ℝ).charpoly.eval μ = 0 →
        ∃ k : ℤ, μ = k) := by
  classical
  have hcp : ((betaProd m G).lapMatrix ℝ).charpoly =
      (((m : ℝ) - 1) • G.lineGraph.lapMatrix ℝ).charpoly *
        (genSignlessLapMatrix G.lineGraph (m - 1) ℝ).charpoly ^ (m - 1) := by
    rw [betaProd_def]
    convert charpoly_lapMatrix_tensorProd_top G.lineGraph (by omega : 1 ≤ m)
  rw [isLaplacianIntegral_iff_charpoly, hcp]
  have hL := G.lineGraph.isHermitian_lapMatrix ℝ
  have hcharL : (G.lineGraph.lapMatrix ℝ).charpoly =
      ∏ v : G.edgeSet, (Polynomial.X - Polynomial.C (hL.eigenvalues v)) :=
    charpoly_smul_eq_prod_of_orthonormalBasis _ hL.eigenvectorBasis hL.eigenvalues
      hL.mulVec_eigenvectorBasis
  have hcharSmul : (((m : ℝ) - 1) • G.lineGraph.lapMatrix ℝ).charpoly =
      ∏ v : G.edgeSet, (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * hL.eigenvalues v)) := by
    refine charpoly_smul_eq_prod_of_orthonormalBasis _ hL.eigenvectorBasis
      (fun v ↦ ((m : ℝ) - 1) * hL.eigenvalues v) fun v ↦ ?_
    rw [Matrix.smul_mulVec, hL.mulVec_eigenvectorBasis v, smul_smul]
  have hm1_ne : m - 1 ≠ 0 := by omega
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, mul_eq_zero, pow_eq_zero_iff hm1_ne,
    hcharSmul, hcharL, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun μ ⟨v, hv⟩ ↦ h (((m : ℝ) - 1) * μ) (Or.inl ⟨v, by rw [hv]⟩),
      fun μ hμ ↦ h μ (Or.inr hμ)⟩
  · rintro ⟨h1, h2⟩ μ (⟨v, rfl⟩ | hμ)
    · exact h1 (hL.eigenvalues v) ⟨v, rfl⟩
    · exact h2 μ hμ

private lemma integer_of_rational_eigenvalue_lapMatrix {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {μ : ℝ} (hroot : (H.lapMatrix ℝ).charpoly.eval μ = 0)
    (q : ℚ) (hq : μ = (q : ℝ)) : ∃ n : ℤ, μ = n := by
  have hmap : (H.lapMatrix ℤ).map (Int.castRingHom ℝ) = H.lapMatrix ℝ := by
    ext u v
    by_cases huv : u = v <;> simp [lapMatrix, degMatrix, adjMatrix_apply, huv]
  have hchar : ((H.lapMatrix ℤ).charpoly).map (Int.castRingHom ℝ) = (H.lapMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map, hmap]
  have haevalR :
      Polynomial.eval₂ (Int.castRingHom ℝ) (q : ℝ) (H.lapMatrix ℤ).charpoly = 0 := by
    rw [← Polynomial.eval_map, hchar, ← hq]
    exact hroot
  have hhom : Int.castRingHom ℝ = (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) := by
    ext; simp
  have haevalQ : Polynomial.aeval q (H.lapMatrix ℤ).charpoly = 0 := by
    apply Rat.cast_injective (α := ℝ)
    change (algebraMap ℚ ℝ) (Polynomial.eval₂ (algebraMap ℤ ℚ) q (H.lapMatrix ℤ).charpoly) =
      (algebraMap ℚ ℝ) 0
    rw [Polynomial.hom_eval₂, ← hhom]
    simpa using haevalR
  obtain ⟨n, hn⟩ := isInteger_of_is_root_of_monic (Matrix.charpoly_monic (H.lapMatrix ℤ)) haevalQ
  exact ⟨n, by rw [hq, ← hn]; simp⟩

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

private lemma unitConstBasis_zero_apply {k : ℕ} (hk : 1 ≤ k) (b : OrthonormalBasis (Fin k) ℝ
    (EuclideanSpace ℝ (Fin k)))
    (hb : b ⟨0, hk⟩ = (1 / Real.sqrt (k : ℝ)) • WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ)))
    (x : Fin k) :
    (b ⟨0, hk⟩ : EuclideanSpace ℝ (Fin k)) x = 1 / Real.sqrt (k : ℝ) := by
  rw [hb]; simp

private lemma sum_unitConstBasis_zero {k : ℕ} (hk : 1 ≤ k)
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
    (hb : b ⟨0, hk⟩ = (1 / Real.sqrt (k : ℝ)) • WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ))) :
    ∑ x : Fin k, (b ⟨0, hk⟩ : EuclideanSpace ℝ (Fin k)) x = Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp_rw [unitConstBasis_zero_apply hk b hb]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  calc (k : ℝ) / Real.sqrt (k : ℝ)
      = Real.sqrt (k : ℝ) ^ 2 / Real.sqrt (k : ℝ) := by rw [Real.sq_sqrt hk_pos.le]
    _ = Real.sqrt (k : ℝ) := by rw [sq, mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hk_pos)]

private lemma sum_unitConstBasis_ne_zero {k : ℕ} (hk : 1 ≤ k)
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
    (hb : b ⟨0, hk⟩ = (1 / Real.sqrt (k : ℝ)) • WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ)))
    {j : Fin k} (hj : j ≠ ⟨0, hk⟩) :
    ∑ y : Fin k, (b j : EuclideanSpace ℝ (Fin k)) y = 0 := by
  have horth : ⟪b ⟨0, hk⟩, b j⟫_ℝ = 0 := b.orthonormal.2 hj.symm
  rw [hb, inner_smul_left, PiLp.inner_apply] at horth
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at horth
  exact (mul_eq_zero.mp horth).resolve_left (by positivity)

private lemma sum_unitConstBasis_mul {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) (x y : Fin k) :
    ∑ i : Fin k, (b x : EuclideanSpace ℝ (Fin k)) i * (b y : EuclideanSpace ℝ (Fin k)) i =
      if x = y then 1 else 0 := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
    (orthonormal_iff_ite.mp b.orthonormal x y)

end Helpers

/-! ### 2. Explicit Line-Graph Spectra for `T(1, s, t)` -/

section DoubleStarLineSpectrum

/-- The cubic polynomial factor in the characteristic polynomial of
`Q_{m-1}(L(T(1, s, t)))` (`cor:integral2`, `main.tex:497-500`). -/
noncomputable def doubleStarCubic (m s t : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ 3 -
    Polynomial.C (((s : ℝ) + t) * (2 * m - 1) - 2) * Polynomial.X ^ 2 +
    Polynomial.C ((m : ℝ) * (m - 1) * s ^ 2 + (m : ℝ) * (m - 1) * t ^ 2 -
      (3 * m - 1) * s - (3 * m - 1) * t + (m : ℝ) * (3 * m - 2) * s * t + 1) *
      Polynomial.X -
    Polynomial.C ((m : ℝ) * (-m + 1) * s ^ 2 + (m : ℝ) * (-m + 1) * t ^ 2 +
      (m : ℝ) * s + (m : ℝ) * t - 2 * m ^ 2 * s * t +
      (m : ℝ) ^ 2 * (m - 1) * s ^ 2 * t + (m : ℝ) ^ 2 * (m - 1) * s * t ^ 2)

private def doubleStarLineGraph (s t : ℕ) : SimpleGraph (Unit ⊕ Fin s ⊕ Fin t) where
  Adj u v := match u, v with
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr (.inl a₁), .inr (.inl a₂) => a₁ ≠ a₂
    | .inr (.inr b₁), .inr (.inr b₂) => b₁ ≠ b₂
    | _, _ => False
  symm := ⟨by rintro (_ | a | b) (_ | c | d) h <;> simp_all [ne_comm]⟩
  loopless := ⟨by rintro (_ | a | b) h <;> simp_all⟩

private instance instDecidableRelDoubleStarLineGraphAdj (s t : ℕ) :
    DecidableRel (doubleStarLineGraph s t).Adj := fun u v ↦ by
  rcases u with _ | a | b <;> rcases v with _ | c | d <;>
    dsimp [doubleStarLineGraph] <;> infer_instance

private lemma doubleStarLineGraph_adj_inl_inr {s t : ℕ} {u : Unit} {x : Fin s ⊕ Fin t} :
    (doubleStarLineGraph s t).Adj (.inl u) (.inr x) :=
  trivial

private lemma doubleStarLineGraph_adj_inr_inl {s t : ℕ} {x : Fin s ⊕ Fin t} {u : Unit} :
    (doubleStarLineGraph s t).Adj (.inr x) (.inl u) :=
  trivial

private lemma doubleStarLineGraph_adj_inr_inl_inr_inl {s t : ℕ} {a₁ a₂ : Fin s} :
    (doubleStarLineGraph s t).Adj (.inr (.inl a₁)) (.inr (.inl a₂)) ↔ a₁ ≠ a₂ :=
  Iff.rfl

private lemma doubleStarLineGraph_adj_inr_inr_inr_inr {s t : ℕ} {b₁ b₂ : Fin t} :
    (doubleStarLineGraph s t).Adj (.inr (.inr b₁)) (.inr (.inr b₂)) ↔ b₁ ≠ b₂ :=
  Iff.rfl

private lemma doubleStarLineGraph_adj_inr_inl_inr_inr {s t : ℕ} {a : Fin s} {b : Fin t} :
    ¬ (doubleStarLineGraph s t).Adj (.inr (.inl a)) (.inr (.inr b)) :=
  id

private lemma doubleStarLineGraph_adj_inr_inr_inr_inl {s t : ℕ} {b : Fin t} {a : Fin s} :
    ¬ (doubleStarLineGraph s t).Adj (.inr (.inr b)) (.inr (.inl a)) :=
  id

private def doubleStarEdgeToIdx (s t : ℕ) :
    (Fin 2 ⊕ Fin s ⊕ Fin t) → (Fin 2 ⊕ Fin s ⊕ Fin t) → (Unit ⊕ Fin s ⊕ Fin t)
  | .inl _, .inl _ => .inl ()
  | .inl _, .inr (.inl a) => .inr (.inl a)
  | .inr (.inl a), .inl _ => .inr (.inl a)
  | .inl _, .inr (.inr b) => .inr (.inr b)
  | .inr (.inr b), .inl _ => .inr (.inr b)
  | _, _ => .inl ()

private lemma doubleStarEdgeToIdx_symm (s t : ℕ) (x y : Fin 2 ⊕ Fin s ⊕ Fin t) :
    doubleStarEdgeToIdx s t x y = doubleStarEdgeToIdx s t y x := by
  rcases x with i | a | b <;> rcases y with j | c | d <;> rfl

private def doubleStarLineGraphIso (s t : ℕ) :
    (doubleStarPathGraph 1 s t).lineGraph ≃g doubleStarLineGraph s t :=
  let toFun : (doubleStarPathGraph 1 s t).edgeSet → Unit ⊕ Fin s ⊕ Fin t := fun e ↦
    Sym2.lift ⟨doubleStarEdgeToIdx s t, doubleStarEdgeToIdx_symm s t⟩ e.1
  let invFun : Unit ⊕ Fin s ⊕ Fin t → (doubleStarPathGraph 1 s t).edgeSet
    | .inl _ => ⟨s(.inl 0, .inl 1), by simp [pathGraph_adj]⟩
    | .inr (.inl a) => ⟨s(.inl 0, .inr (.inl a)), by simp⟩
    | .inr (.inr b) => ⟨s(.inl 1, .inr (.inr b)), by simp⟩
  have left_inv : Function.LeftInverse invFun toFun := fun e ↦ by
    rcases e with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet] at huv
    apply Subtype.ext; dsimp only [toFun, invFun]; simp only [Sym2.lift_mk]
    rcases u with i | a | b <;> rcases v with j | c | d <;> try exact huv.elim
    · rw [doubleStarPathGraph_adj_inl_inl, pathGraph_adj] at huv
      fin_cases i <;> fin_cases j <;> simp_all [doubleStarEdgeToIdx, Sym2.eq_swap]
    · obtain rfl : i = 0 := huv; rfl
    · obtain rfl : i = Fin.last 1 := huv; rfl
    · obtain rfl : j = 0 := huv; exact Sym2.eq_swap
    · obtain rfl : j = Fin.last 1 := huv; exact Sym2.eq_swap
  have right_inv : Function.RightInverse invFun toFun := by
    rintro (_ | a | b) <;> rfl
  have hinv_adj : ∀ x y : Unit ⊕ Fin s ⊕ Fin t,
      (doubleStarLineGraph s t).Adj x y ↔
        (doubleStarPathGraph 1 s t).lineGraph.Adj (invFun x) (invFun y) := by
    rintro (_ | a₁ | b₁) (_ | a₂ | b₂)
    · simp [invFun]
    · simp [doubleStarLineGraph_adj_inl_inr, lineGraph_adj_iff_exists, invFun]
    · simp [doubleStarLineGraph_adj_inl_inr, lineGraph_adj_iff_exists, invFun]
    · simp [doubleStarLineGraph_adj_inr_inl, lineGraph_adj_iff_exists, invFun]
    · simp only [doubleStarLineGraph_adj_inr_inl_inr_inl, lineGraph_adj_iff_exists, invFun,
        ne_eq, Subtype.ext_iff, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        and_false, or_false, true_and, and_true, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left,
        true_or]
    · simp [doubleStarLineGraph_adj_inr_inl_inr_inr, lineGraph_adj_iff_exists, invFun]
    · simp [doubleStarLineGraph_adj_inr_inl, lineGraph_adj_iff_exists, invFun]
    · simp [doubleStarLineGraph_adj_inr_inr_inr_inl, lineGraph_adj_iff_exists, invFun]
    · simp only [doubleStarLineGraph_adj_inr_inr_inr_inr, lineGraph_adj_iff_exists, invFun,
        ne_eq, Subtype.ext_iff, Sym2.eq_iff, Sum.inr.injEq, reduceCtorEq,
        and_false, or_false, true_and, and_true, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left,
        true_or]
  { toFun := toFun
    invFun := invFun
    left_inv := left_inv
    right_inv := right_inv
    map_rel_iff' {e₁ e₂} := by
      change (doubleStarLineGraph s t).Adj (toFun e₁) (toFun e₂) ↔ _
      rw [hinv_adj (toFun e₁) (toFun e₂), left_inv e₁, left_inv e₂] }

private lemma doubleStarLineGraph_neighborFinset_inl (s t : ℕ) (u : Unit) :
    (doubleStarLineGraph s t).neighborFinset (.inl u) =
      Finset.univ.image (fun x : Fin s ⊕ Fin t ↦ (.inr x : Unit ⊕ Fin s ⊕ Fin t)) := by
  ext y; rw [mem_neighborFinset]; rcases y with ⟨⟩ | x
  · simp
  · simp [doubleStarLineGraph_adj_inl_inr]

private lemma doubleStarLineGraph_neighborFinset_inr_inl (s t : ℕ) (a : Fin s) :
    (doubleStarLineGraph s t).neighborFinset (.inr (.inl a)) =
      {(.inl () : Unit ⊕ Fin s ⊕ Fin t)} ∪
        (Finset.univ.erase a).image (fun a' : Fin s ↦ (.inr (.inl a') : Unit ⊕ Fin s ⊕ Fin t)) := by
  ext y; rw [mem_neighborFinset]; rcases y with ⟨⟩ | a' | b'
  · simp [doubleStarLineGraph_adj_inr_inl]
  · simp only [doubleStarLineGraph_adj_inr_inl_inr_inl, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Sum.inr.injEq,
      Sum.inl.injEq, reduceCtorEq, false_or]
    exact ⟨fun h ↦ ⟨a', h.symm, rfl⟩, fun ⟨_, hn, h⟩ ↦ h ▸ hn.symm⟩
  · simp [doubleStarLineGraph_adj_inr_inl_inr_inr]

private lemma doubleStarLineGraph_neighborFinset_inr_inr (s t : ℕ) (b : Fin t) :
    (doubleStarLineGraph s t).neighborFinset (.inr (.inr b)) =
      {(.inl () : Unit ⊕ Fin s ⊕ Fin t)} ∪
        (Finset.univ.erase b).image (fun b' : Fin t ↦ (.inr (.inr b') : Unit ⊕ Fin s ⊕ Fin t)) := by
  ext y; rw [mem_neighborFinset]; rcases y with ⟨⟩ | a' | b'
  · simp [doubleStarLineGraph_adj_inr_inl]
  · simp [doubleStarLineGraph_adj_inr_inr_inr_inl]
  · simp only [doubleStarLineGraph_adj_inr_inr_inr_inr, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Sum.inr.injEq,
      reduceCtorEq, false_or]
    exact ⟨fun h ↦ ⟨b', h.symm, rfl⟩, fun ⟨_, hn, h⟩ ↦ h ▸ hn.symm⟩

private lemma doubleStarLineGraph_degree_inl (s t : ℕ) (u : Unit) :
    (doubleStarLineGraph s t).degree (.inl u) = s + t := by
  rw [← card_neighborFinset_eq_degree, doubleStarLineGraph_neighborFinset_inl,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h), Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private lemma doubleStarLineGraph_degree_inr_inl {s t : ℕ} (hs : 1 ≤ s) (a : Fin s) :
    (doubleStarLineGraph s t).degree (.inr (.inl a)) = s := by
  have hdisj : Disjoint {(.inl () : Unit ⊕ Fin s ⊕ Fin t)}
      ((Finset.univ.erase a).image (fun a' : Fin s ↦ (.inr (.inl a') : Unit ⊕ Fin s ⊕ Fin t))) :=
    Finset.disjoint_left.mpr (by simp)
  rw [← card_neighborFinset_eq_degree, doubleStarLineGraph_neighborFinset_inr_inl,
    Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  omega

private lemma doubleStarLineGraph_degree_inr_inr {s t : ℕ} (ht : 1 ≤ t) (b : Fin t) :
    (doubleStarLineGraph s t).degree (.inr (.inr b)) = t := by
  have hdisj : Disjoint {(.inl () : Unit ⊕ Fin s ⊕ Fin t)}
      ((Finset.univ.erase b).image (fun b' : Fin t ↦ (.inr (.inr b') : Unit ⊕ Fin s ⊕ Fin t))) :=
    Finset.disjoint_left.mpr (by simp)
  rw [← card_neighborFinset_eq_degree, doubleStarLineGraph_neighborFinset_inr_inr,
    Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  omega

private lemma doubleStarLine_linComb_mulVec_apply {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (α β : ℝ) (x : Unit ⊕ Fin s ⊕ Fin t → ℝ) (v : Unit ⊕ Fin s ⊕ Fin t) :
    ((α • (doubleStarLineGraph s t).adjMatrix ℝ + β • (doubleStarLineGraph s t).degMatrix ℝ) *ᵥ
        x) v =
      match v with
      | .inl () => β * ((s : ℝ) + t) * x (.inl ()) +
          α * (∑ a : Fin s, x (.inr (.inl a)) + ∑ b : Fin t, x (.inr (.inr b)))
      | .inr (.inl a) => (β * (s : ℝ) - α) * x (.inr (.inl a)) +
          α * (x (.inl ()) + ∑ a' : Fin s, x (.inr (.inl a')))
      | .inr (.inr b) => (β * (t : ℝ) - α) * x (.inr (.inr b)) +
          α * (x (.inl ()) + ∑ b' : Fin t, x (.inr (.inr b'))) := by
  rw [adj_add_deg_mulVec_apply]
  rcases v with ⟨⟩ | a | b
  · rw [doubleStarLineGraph_degree_inl, doubleStarLineGraph_neighborFinset_inl,
      Finset.sum_image (by intro _ _ _ _ h; simpa using h), Fintype.sum_sum_type]
    simp only [Nat.cast_add]; ring
  · have hdisj : Disjoint {(.inl () : Unit ⊕ Fin s ⊕ Fin t)}
        ((Finset.univ.erase a).image (fun a' : Fin s ↦
          (.inr (.inl a') : Unit ⊕ Fin s ⊕ Fin t))) :=
      Finset.disjoint_left.mpr (by simp)
    rw [doubleStarLineGraph_degree_inr_inl hs, doubleStarLineGraph_neighborFinset_inr_inl,
      Finset.sum_union hdisj, Finset.sum_singleton,
      Finset.sum_image (by intro _ _ _ _ h; simpa using h)]
    have hsum := Finset.add_sum_erase Finset.univ (fun a' : Fin s ↦ x (.inr (.inl a')))
      (Finset.mem_univ a)
    dsimp only; linear_combination α * hsum
  · have hdisj : Disjoint {(.inl () : Unit ⊕ Fin s ⊕ Fin t)}
        ((Finset.univ.erase b).image (fun b' : Fin t ↦
          (.inr (.inr b') : Unit ⊕ Fin s ⊕ Fin t))) :=
      Finset.disjoint_left.mpr (by simp)
    rw [doubleStarLineGraph_degree_inr_inr ht, doubleStarLineGraph_neighborFinset_inr_inr,
      Finset.sum_union hdisj, Finset.sum_singleton,
      Finset.sum_image (by intro _ _ _ _ h; simpa using h)]
    have hsum := Finset.add_sum_erase Finset.univ (fun b' : Fin t ↦ x (.inr (.inr b')))
      (Finset.mem_univ b)
    dsimp only; linear_combination α * hsum

private abbrev DoubleStarLineIdx (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) : Type :=
  Fin 3 ⊕ {a : Fin s // a ≠ ⟨0, hs⟩} ⊕ {b : Fin t // b ≠ ⟨0, ht⟩}

private noncomputable def doubleStarVec {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (bs : OrthonormalBasis (Fin s) ℝ (EuclideanSpace ℝ (Fin s)))
    (bt : OrthonormalBasis (Fin t) ℝ (EuclideanSpace ℝ (Fin t))) :
    DoubleStarLineIdx s t hs ht → EuclideanSpace ℝ (Unit ⊕ Fin s ⊕ Fin t)
  | .inl 0 => WithLp.toLp 2 (Sum.elim (fun _ ↦ 1) (Sum.elim 0 0))
  | .inl 1 => WithLp.toLp 2 (Sum.elim 0 (Sum.elim ⇑(bs ⟨0, hs⟩) 0))
  | .inl 2 => WithLp.toLp 2 (Sum.elim 0 (Sum.elim 0 ⇑(bt ⟨0, ht⟩)))
  | .inr (.inl a) => WithLp.toLp 2 (Sum.elim 0 (Sum.elim ⇑(bs a.1) 0))
  | .inr (.inr b) => WithLp.toLp 2 (Sum.elim 0 (Sum.elim 0 ⇑(bt b.1)))

private lemma inner_doubleStar_toLp {s t : ℕ} (f₁ f₂ : Unit → ℝ) (u₁ u₂ : Fin s → ℝ)
    (v₁ v₂ : Fin t → ℝ) :
    ⟪WithLp.toLp 2 (Sum.elim f₁ (Sum.elim u₁ v₁)),
      WithLp.toLp 2 (Sum.elim f₂ (Sum.elim u₂ v₂))⟫_ℝ =
      f₁ () * f₂ () + (∑ a : Fin s, u₁ a * u₂ a) + (∑ b : Fin t, v₁ b * v₂ b) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr]
  rw [mul_comm (f₂ ()) (f₁ ()), add_assoc]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma doubleStarVec_orthonormal {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (bs : OrthonormalBasis (Fin s) ℝ (EuclideanSpace ℝ (Fin s)))
    (bt : OrthonormalBasis (Fin t) ℝ (EuclideanSpace ℝ (Fin t))) :
    Orthonormal ℝ (doubleStarVec hs ht bs bt) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i₁ | a₁ | b₁) (i₂ | a₂ | b₂)
  · fin_cases i₁ <;> fin_cases i₂ <;> dsimp [doubleStarVec] <;>
      rw [inner_doubleStar_toLp] <;>
      simp [sum_unitConstBasis_mul]
  · fin_cases i₁ <;> dsimp [doubleStarVec] <;> rw [inner_doubleStar_toLp] <;>
      simp [sum_unitConstBasis_mul, a₂.2.symm]
  · fin_cases i₁ <;> dsimp [doubleStarVec] <;> rw [inner_doubleStar_toLp] <;>
      simp [sum_unitConstBasis_mul, b₂.2.symm]
  · fin_cases i₂ <;> dsimp [doubleStarVec] <;> rw [inner_doubleStar_toLp] <;>
      simp [sum_unitConstBasis_mul, a₁.2]
  · dsimp [doubleStarVec]; rw [inner_doubleStar_toLp]
    simp [sum_unitConstBasis_mul, Subtype.ext_iff]
  · dsimp [doubleStarVec]; rw [inner_doubleStar_toLp]; simp
  · fin_cases i₂ <;> dsimp [doubleStarVec] <;> rw [inner_doubleStar_toLp] <;>
      simp [sum_unitConstBasis_mul, b₁.2]
  · dsimp [doubleStarVec]; rw [inner_doubleStar_toLp]; simp
  · dsimp [doubleStarVec]; rw [inner_doubleStar_toLp]
    simp [sum_unitConstBasis_mul, Subtype.ext_iff]

private noncomputable def doubleStarBasis {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (bs : OrthonormalBasis (Fin s) ℝ (EuclideanSpace ℝ (Fin s)))
    (bt : OrthonormalBasis (Fin t) ℝ (EuclideanSpace ℝ (Fin t))) :
    OrthonormalBasis (DoubleStarLineIdx s t hs ht) ℝ
      (EuclideanSpace ℝ (Unit ⊕ Fin s ⊕ Fin t)) :=
  OrthonormalBasis.mk (doubleStarVec_orthonormal hs ht bs bt)
    ((doubleStarVec_orthonormal hs ht bs bt).linearIndependent.span_eq_top_of_card_eq_finrank' (by
      have h1 : Fintype.card {a : Fin s // a ≠ ⟨0, hs⟩} = s - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have h2 : Fintype.card {b : Fin t // b ≠ ⟨0, ht⟩} = t - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      simp only [DoubleStarLineIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
        h1, h2, finrank_euclideanSpace]
      omega)).ge

private noncomputable def doubleStarBlockMat (α β : ℝ) (s t : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => β * ((s : ℝ) + t)
    | 0, 1 => α * Real.sqrt s
    | 0, 2 => α * Real.sqrt t
    | 1, 0 => α * Real.sqrt s
    | 1, 1 => β * s + α * (s - 1)
    | 2, 0 => α * Real.sqrt t
    | 2, 2 => β * t + α * (t - 1)
    | _, _ => 0

private lemma charpoly_doubleStarBlockMat (α β : ℝ) (s t : ℕ) :
    (doubleStarBlockMat α β s t).charpoly =
      (Polynomial.X - Polynomial.C (β * ((s : ℝ) + t))) *
        (Polynomial.X - Polynomial.C (β * s + α * (s - 1))) *
        (Polynomial.X - Polynomial.C (β * t + α * (t - 1))) -
      Polynomial.C (α ^ 2 * s) * (Polynomial.X - Polynomial.C (β * t + α * (t - 1))) -
      Polynomial.C (α ^ 2 * t) * (Polynomial.X - Polynomial.C (β * s + α * (s - 1))) := by
  have hs_sq : Real.sqrt (s : ℝ) ^ 2 = s := Real.sq_sqrt (Nat.cast_nonneg s)
  have ht_sq : Real.sqrt (t : ℝ) ^ 2 = t := Real.sq_sqrt (Nat.cast_nonneg t)
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, doubleStarBlockMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  linear_combination
    -(x - (β * t + α * (t - 1))) * α ^ 2 * hs_sq -
      (x - (β * s + α * (s - 1))) * α ^ 2 * ht_sq

private lemma charpoly_linComb_doubleStarLineGraph (α β : ℝ) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (α • (doubleStarLineGraph s t).adjMatrix ℝ +
        β • (doubleStarLineGraph s t).degMatrix ℝ).charpoly =
      (doubleStarBlockMat α β s t).charpoly *
        (Polynomial.X - Polynomial.C (β * s - α)) ^ (s - 1) *
        (Polynomial.X - Polynomial.C (β * t - α)) ^ (t - 1) := by
  classical
  obtain ⟨bs, hbs⟩ := unitConstBasis s hs
  obtain ⟨bt, hbt⟩ := unitConstBasis t ht
  let b := doubleStarBasis hs ht bs bt
  have hb_coe :
      ∀ i, (b i : EuclideanSpace ℝ (Unit ⊕ Fin s ⊕ Fin t)) = doubleStarVec hs ht bs bt i :=
    fun i ↦ congrFun (OrthonormalBasis.coe_mk (doubleStarVec_orthonormal hs ht bs bt) _) i
  let A := α • (doubleStarLineGraph s t).adjMatrix ℝ + β • (doubleStarLineGraph s t).degMatrix ℝ
  let M := doubleStarBlockMat α β s t
  have hs_pos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have ht_pos : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have hs_sq : Real.sqrt (s : ℝ) ^ 2 = s := Real.sq_sqrt (Nat.cast_nonneg s)
  have ht_sq : Real.sqrt (t : ℝ) ^ 2 = t := Real.sq_sqrt (Nat.cast_nonneg t)
  have hsum_s : ∑ a : Fin s, (bs ⟨0, hs⟩ : EuclideanSpace ℝ (Fin s)) a = Real.sqrt s :=
    sum_unitConstBasis_zero hs bs hbs
  have hsum_t : ∑ c : Fin t, (bt ⟨0, ht⟩ : EuclideanSpace ℝ (Fin t)) c = Real.sqrt t :=
    sum_unitConstBasis_zero ht bt hbt
  have hblock : ∀ j : Fin 3, A *ᵥ ⇑(b (.inl j)) = ∑ i : Fin 3, M i j • ⇑(b (.inl i)) := by
    intro j
    rw [hb_coe]
    fin_cases j <;> ext v <;> rw [doubleStarLine_linComb_mulVec_apply hs ht] <;>
      rcases v with ⟨⟩ | a | c
    · simp [M, doubleStarBlockMat, Fin.sum_univ_three, hb_coe, doubleStarVec]
    · simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_coe,
        doubleStarVec, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, zero_add,
        Finset.sum_const_zero, M, doubleStarBlockMat, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, unitConstBasis_zero_apply hs bs hbs]
      field_simp [hs_pos.ne']
    · simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_coe,
        doubleStarVec, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, zero_add,
        Finset.sum_const_zero, M, doubleStarBlockMat, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, unitConstBasis_zero_apply ht bt hbt]
      field_simp [ht_pos.ne']
    · simp [M, doubleStarBlockMat, Fin.sum_univ_three, hb_coe, doubleStarVec, hsum_s]
    · dsimp only [doubleStarVec, Sum.elim_inr, Sum.elim_inl]
      rw [hsum_s]
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_coe,
        doubleStarVec, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, zero_add,
        M, doubleStarBlockMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        unitConstBasis_zero_apply hs bs hbs]
      field_simp [hs_pos.ne']; linear_combination α * hs_sq
    · simp [M, doubleStarBlockMat, Fin.sum_univ_three, hb_coe, doubleStarVec]
    · simp [M, doubleStarBlockMat, Fin.sum_univ_three, hb_coe, doubleStarVec, hsum_t]
    · simp [M, doubleStarBlockMat, Fin.sum_univ_three, hb_coe, doubleStarVec]
    · dsimp only [doubleStarVec, Sum.elim_inr]
      rw [hsum_t]
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_coe,
        doubleStarVec, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, zero_add,
        M, doubleStarBlockMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        unitConstBasis_zero_apply ht bt hbt]
      field_simp [ht_pos.ne']; linear_combination α * ht_sq
  have ha_eig : ∀ a : {a : Fin s // a ≠ ⟨0, hs⟩},
      A *ᵥ ⇑(b (.inr (.inl a))) = (β * s - α) • ⇑(b (.inr (.inl a))) := fun a ↦ by
    rw [hb_coe]; ext v; rw [doubleStarLine_linComb_mulVec_apply hs ht]
    rcases v with ⟨⟩ | a' | c' <;>
      simp [doubleStarVec, sum_unitConstBasis_ne_zero hs bs hbs a.2]
  have hb_eig : ∀ c : {b : Fin t // b ≠ ⟨0, ht⟩},
      A *ᵥ ⇑(b (.inr (.inr c))) = (β * t - α) • ⇑(b (.inr (.inr c))) := fun c ↦ by
    rw [hb_coe]; ext v; rw [doubleStarLine_linComb_mulVec_apply hs ht]
    rcases v with ⟨⟩ | a' | c' <;>
      simp [doubleStarVec, sum_unitConstBasis_ne_zero ht bt hbt c.2]
  let B : Module.Basis (DoubleStarLineIdx s t hs ht) ℝ (Unit ⊕ Fin s ⊕ Fin t → ℝ) :=
    b.toBasis.map (WithLp.linearEquiv 2 ℝ (Unit ⊕ Fin s ⊕ Fin t → ℝ))
  let d : ({a : Fin s // a ≠ ⟨0, hs⟩} ⊕ {b : Fin t // b ≠ ⟨0, ht⟩}) → ℝ :=
    Sum.elim (fun _ ↦ β * s - α) (fun _ ↦ β * t - α)
  have hmat : LinearMap.toMatrix B B A.toLin' = Matrix.fromBlocks M 0 0 (Matrix.diagonal d) := by
    ext r q
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, show B q = ⇑(b q) from rfl]
    rcases q with j | a | c
    · rw [hblock j, map_sum]
      simp_rw [map_smul, show ∀ x, ⇑(b x) = B x from fun _ ↦ rfl, B.repr_self]
      rcases r with i | a' | c'
      · fin_cases i <;> simp [Fin.sum_univ_three]
      · simp
      · simp
    · rw [ha_eig a, show ⇑(b (.inr (.inl a))) = B (.inr (.inl a)) from rfl, map_smul,
        B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rcases r with i | a' | c'
      · simp
      · by_cases h : a = a' <;> simp [d, h, eq_comm]
      · simp
    · rw [hb_eig c, show ⇑(b (.inr (.inr c))) = B (.inr (.inr c)) from rfl, map_smul,
        B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rcases r with i | a' | c'
      · simp
      · simp
      · by_cases h : c = c' <;> simp [d, h, eq_comm]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix A.toLin' B, hmat,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  have hcs : Fintype.card {a : Fin s // a ≠ ⟨0, hs⟩} = s - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hct : Fintype.card {b : Fin t // b ≠ ⟨0, ht⟩} = t - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp only [d, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, hcs, hct]
  ring

/-- Characteristic polynomial of `(doubleStarPathGraph 1 s t).lineGraph.lapMatrix ℝ` for
`1 ≤ s` and `1 ≤ t` (`main.tex:505-514`, repairing `s + t - 1` to `s + t + 1`). -/
theorem charpoly_lapMatrix_lineGraph_doubleStar_one {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    [DecidableRel (doubleStarPathGraph 1 s t).lineGraph.Adj] :
    ((doubleStarPathGraph 1 s t).lineGraph.lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C ((s : ℝ) + t + 1)) *
        (Polynomial.X - Polynomial.C ((s : ℝ) + 1)) ^ (s - 1) *
        (Polynomial.X - Polynomial.C ((t : ℝ) + 1)) ^ (t - 1) := by
  rw [(doubleStarLineGraphIso s t).charpoly_lapMatrix_eq, SimpleGraph.lapMatrix]
  have hlin : (doubleStarLineGraph s t).degMatrix ℝ - (doubleStarLineGraph s t).adjMatrix ℝ =
      (-1 : ℝ) • (doubleStarLineGraph s t).adjMatrix ℝ +
        (1 : ℝ) • (doubleStarLineGraph s t).degMatrix ℝ := by
    rw [one_smul, neg_one_smul, sub_eq_add_neg, add_comm]
  rw [hlin, charpoly_linComb_doubleStarLineGraph (-1) 1 hs ht, charpoly_doubleStarBlockMat]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Characteristic polynomial of
`genSignlessLapMatrix (doubleStarPathGraph 1 s t).lineGraph (m - 1) ℝ` for `1 ≤ m`, `1 ≤ s`,
and `1 ≤ t` (`main.tex:515-540`). -/
theorem charpoly_genSignlessLapMatrix_lineGraph_doubleStar_one {m s t : ℕ} (hm : 1 ≤ m)
    (hs : 1 ≤ s) (ht : 1 ≤ t) [DecidableRel (doubleStarPathGraph 1 s t).lineGraph.Adj] :
    (genSignlessLapMatrix (doubleStarPathGraph 1 s t).lineGraph (m - 1) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * (s : ℝ) - 1)) ^ (s - 1) *
        (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * (t : ℝ) - 1)) ^ (t - 1) *
        doubleStarCubic m s t := by
  rw [iso_charpoly_genSignlessLapMatrix_eq (doubleStarLineGraphIso s t) (m - 1),
    genSignlessLapMatrix_def, ← one_smul ℝ ((doubleStarLineGraph s t).adjMatrix ℝ),
    charpoly_linComb_doubleStarLineGraph 1 ((m - 1 : ℕ) : ℝ) hs ht, charpoly_doubleStarBlockMat,
    Nat.cast_sub hm, Nat.cast_one]
  apply Polynomial.funext
  intro x
  simp only [doubleStarCubic, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  ring

end DoubleStarLineSpectrum

/-! ### 3. Minimum Eigenvalue Bounds for `Q_{m-1}(L(T(1, s, t)))` -/

section MinGenSignlessBounds

private def doubleStarOneSwapIso (s t : ℕ) :
    doubleStarPathGraph 1 s t ≃g doubleStarPathGraph 1 t s where
  toFun
    | .inl i => .inl (Fin.rev i)
    | .inr (.inl a) => .inr (.inr a)
    | .inr (.inr b) => .inr (.inl b)
  invFun
    | .inl i => .inl (Fin.rev i)
    | .inr (.inl b) => .inr (.inr b)
    | .inr (.inr a) => .inr (.inl a)
  left_inv := by rintro (i | a | b) <;> simp
  right_inv := by rintro (i | b | a) <;> simp
  map_rel_iff' {u v} := by
    rcases u with i | a | b <;> rcases v with j | c | d <;>
      first | (fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]) |
        (fin_cases i <;> simp) | (fin_cases j <;> simp) | simp

private lemma doubleStarCubic_one_one (m : ℕ) :
    doubleStarCubic m 1 1 =
      (Polynomial.X - Polynomial.C ((m : ℝ) - 1)) *
        (Polynomial.X ^ 2 - Polynomial.C (3 * ((m : ℝ) - 1)) * Polynomial.X +
          Polynomial.C (2 * ((m : ℝ) - 1) ^ 2 - 2)) := by
  apply Polynomial.funext; intro x
  simp only [doubleStarCubic, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_one]
  ring

private lemma doubleStarCubic_two (s t : ℕ) :
    doubleStarCubic 2 s t =
      (Polynomial.X - Polynomial.C ((s : ℝ) + t - 1)) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * ((s : ℝ) + t) - 1) * Polynomial.X +
          Polynomial.C (4 * (s : ℝ) * t - 2 * ((s : ℝ) + t))) := by
  apply Polynomial.funext; intro x
  simp only [doubleStarCubic, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_ofNat]
  ring

/-- Exact smallest eigenvalue of `Q_{m-1}(L(T(1, 1, 1)))` for `2 ≤ m` (`main.tex:450`). -/
theorem minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_one {m : ℕ} (hm : 2 ≤ m) :
    minGenSignlessLapEigenvalue (doubleStarPathGraph 1 1 1).lineGraph (m - 1) =
      (3 * ((m : ℝ) - 1) - Real.sqrt (((m : ℝ) - 1) ^ 2 + 8)) / 2 := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hchar := charpoly_genSignlessLapMatrix_lineGraph_doubleStar_one hm1 le_rfl le_rfl
  simp only [tsub_self, pow_zero, one_mul, doubleStarCubic_one_one] at hchar
  let r₀ : ℝ := (3 * ((m : ℝ) - 1) - Real.sqrt (((m : ℝ) - 1) ^ 2 + 8)) / 2
  have hsq : Real.sqrt (((m : ℝ) - 1) ^ 2 + 8) ^ 2 = ((m : ℝ) - 1) ^ 2 + 8 :=
    Real.sq_sqrt (by positivity)
  have hr₀_root :
      (genSignlessLapMatrix (doubleStarPathGraph 1 1 1).lineGraph (m - 1) ℝ).charpoly.eval r₀ =
        0 := by
    rw [hchar]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    have hq : r₀ ^ 2 - 3 * ((m : ℝ) - 1) * r₀ + (2 * ((m : ℝ) - 1) ^ 2 - 2) = 0 := by
      dsimp [r₀]; linear_combination (1 / 4 : ℝ) * hsq
    rw [hq, mul_zero]
  have hne : Nonempty (doubleStarPathGraph 1 1 1).edgeSet := ⟨doubleStarSpineEdge 1 1⟩
  have hle : minGenSignlessLapEigenvalue (doubleStarPathGraph 1 1 1).lineGraph (m - 1) ≤ r₀ :=
    minGenSignlessLapEigenvalue_le_of_charpoly_eval_eq_zero _ (m - 1) hr₀_root
  have hev :=
    eval_charpoly_minGenSignlessLapEigenvalue (doubleStarPathGraph 1 1 1).lineGraph (m - 1)
  set μ := minGenSignlessLapEigenvalue (doubleStarPathGraph 1 1 1).lineGraph (m - 1)
  rw [hchar] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hev
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs_gt : (m : ℝ) - 1 < Real.sqrt (((m : ℝ) - 1) ^ 2 + 8) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hge : r₀ ≤ μ := by
    rcases hev with h | hq
    · dsimp [r₀]; linarith
    · let r₁ : ℝ := (3 * ((m : ℝ) - 1) + Real.sqrt (((m : ℝ) - 1) ^ 2 + 8)) / 2
      have hfac : (μ - r₀) * (μ - r₁) = 0 := by
        have heq : (μ - r₀) * (μ - r₁) =
            μ ^ 2 - 3 * ((m : ℝ) - 1) * μ + (2 * ((m : ℝ) - 1) ^ 2 - 2) := by
          dsimp [r₀, r₁]; linear_combination -(1 / 4 : ℝ) * hsq
        exact heq.trans hq
      rcases mul_eq_zero.mp hfac with h0 | h1
      · linarith
      · have hnn : 0 ≤ Real.sqrt (((m : ℝ) - 1) ^ 2 + 8) := Real.sqrt_nonneg _
        dsimp [r₀, r₁] at h1 ⊢; linarith
  exact le_antisymm hle hge

/-- Strict upper bound `q_min^{m-1}(L(T(1, 1, t))) < m - 1` for all `1 ≤ t` and `2 ≤ m`
(`main.tex:450-465`). -/
theorem minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_left_lt {t m : ℕ}
    (ht : 1 ≤ t) (hm : 2 ≤ m) :
    minGenSignlessLapEigenvalue (doubleStarPathGraph 1 1 t).lineGraph (m - 1) < (m : ℝ) - 1 := by
  classical
  rw [iso_minGenSignlessLapEigenvalue_eq (doubleStarLineGraphIso 1 t)]
  let A : ℝ := ((m : ℝ) - 1) * ((t : ℝ) + 1)
  let y : Unit ⊕ Fin 1 ⊕ Fin t → ℝ
    | .inl _ => 1
    | .inr (.inl _) => -A
    | .inr (.inr _) => 0
  have hy_ne : y ≠ 0 := fun h0 ↦ by have := congrFun h0 (.inl ()); simp [y] at this
  have hy_dot : y ⬝ᵥ y = 1 + A ^ 2 := by
    simp [dotProduct, y, Fintype.sum_sum_type]; ring
  have hQy : genSignlessLapMatrix (doubleStarLineGraph 1 t) (m - 1) ℝ *ᵥ y =
      fun v ↦ match v with
        | .inl () => 0
        | .inr (.inl _) => -((m : ℝ) - 1) * A + 1
        | .inr (.inr _) => 1 := by
    ext v
    rw [genSignlessLapMatrix_def, ← one_smul ℝ ((doubleStarLineGraph 1 t).adjMatrix ℝ),
      doubleStarLine_linComb_mulVec_apply le_rfl ht]
    simp only [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rcases v with ⟨⟩ | a | b
    · simp [y, A]; ring
    · simp [y]; ring
    · simp [y]
  have hyQy : y ⬝ᵥ (genSignlessLapMatrix (doubleStarLineGraph 1 t) (m - 1) ℝ *ᵥ y) =
      ((m : ℝ) - 1) * A ^ 2 - A := by
    rw [hQy]
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, y]
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, zero_add, add_zero]
    ring
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ht_ge : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hA_pos : 0 < A := by dsimp [A]; nlinarith
  have hlt : y ⬝ᵥ (genSignlessLapMatrix (doubleStarLineGraph 1 t) (m - 1) ℝ *ᵥ y) <
      ((m : ℝ) - 1) * (y ⬝ᵥ y) := by
    rw [hyQy, hy_dot]; linarith
  exact minGenSignlessLapEigenvalue_lt_of_dotProduct_lt (doubleStarLineGraph 1 t) (m - 1) hy_ne hlt

/-- Sharp spectral gap `m - 2 < q_min^{m-1}(L(T(1, 1, t))) < m - 1` for `2 ≤ t` and `2 ≤ m`. -/
theorem minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_left {t m : ℕ}
    (ht : 2 ≤ t) (hm : 2 ≤ m) :
    ((m : ℝ) - 2) < minGenSignlessLapEigenvalue (doubleStarPathGraph 1 1 t).lineGraph (m - 1) ∧
      minGenSignlessLapEigenvalue (doubleStarPathGraph 1 1 t).lineGraph (m - 1) < (m : ℝ) - 1 := by
  classical
  refine ⟨?_, minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_left_lt (by omega) hm⟩
  rw [iso_minGenSignlessLapEigenvalue_eq (doubleStarLineGraphIso 1 t)]
  have huniv : (doubleStarLineGraph 1 t).IsUniversal (.inl ()) := fun y hy ↦ by
    rcases y with ⟨⟩ | x
    · exact absurd rfl hy
    · exact doubleStarLineGraph_adj_inl_inr
  have hconn : (doubleStarLineGraph 1 t).Connected := .of_isUniversal huniv
  have hnb : ¬ (doubleStarLineGraph 1 t).IsBipartite :=
    not_isBipartite_of_triangle
      (doubleStarLineGraph_adj_inl_inr (s := 1) (t := t) (u := ()) (x := .inr ⟨0, by omega⟩))
      ((doubleStarLineGraph_adj_inr_inr_inr_inr (s := 1) (t := t)).mpr
        (by simp [Fin.ext_iff]))
      (doubleStarLineGraph_adj_inl_inr (s := 1) (t := t) (u := ()) (x := .inr ⟨1, by omega⟩))
  have hq1_pos : 0 < (doubleStarLineGraph 1 t).minSignlessLapEigenvalue :=
    hconn.minSignlessLapEigenvalue_pos_iff_not_isBipartite.mpr hnb
  have hdeg : 1 ≤ (doubleStarLineGraph 1 t).minDegree := by
    refine SimpleGraph.le_minDegree_of_forall_le_degree _ 1 fun v ↦ ?_
    rcases v with ⟨⟩ | a | b
    · rw [doubleStarLineGraph_degree_inl]; omega
    · rw [doubleStarLineGraph_degree_inr_inl le_rfl]
    · rw [doubleStarLineGraph_degree_inr_inr (by omega : 1 ≤ t)]; omega
  have hweyl := minSignlessLapEigenvalue_add_minDegree_le_minGenSignlessLapEigenvalue
    (doubleStarLineGraph 1 t) hm
  have hdeg_r : (1 : ℝ) ≤ ((doubleStarLineGraph 1 t).minDegree : ℝ) := by exact_mod_cast hdeg
  have hmcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm, Nat.cast_ofNat]
  rw [hmcast] at hweyl
  nlinarith

/-- Symmetric sharp spectral gap `m - 2 < q_min^{m-1}(L(T(1, s, 1))) < m - 1` for `2 ≤ s` and
`2 ≤ m`. -/
theorem minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_right {s m : ℕ}
    (hs : 2 ≤ s) (hm : 2 ≤ m) :
    ((m : ℝ) - 2) < minGenSignlessLapEigenvalue (doubleStarPathGraph 1 s 1).lineGraph (m - 1) ∧
      minGenSignlessLapEigenvalue (doubleStarPathGraph 1 s 1).lineGraph (m - 1) < (m : ℝ) - 1 := by
  rw [iso_minGenSignlessLapEigenvalue_eq (doubleStarOneSwapIso s 1).lineGraph (m - 1)]
  exact minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_left hs hm

/-- For `2 ≤ s`, `2 ≤ t`, and `2 ≤ m`, `q_min^{m-1}(L(T(1, s, t))) ≥ m - 1` (`main.tex:467-490`).
-/
theorem sub_one_le_minGenSignlessLapEigenvalue_lineGraph_doubleStar_one {s t m : ℕ}
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m) :
    (m : ℝ) - 1 ≤ minGenSignlessLapEigenvalue (doubleStarPathGraph 1 s t).lineGraph (m - 1) := by
  classical
  rw [iso_minGenSignlessLapEigenvalue_eq (doubleStarLineGraphIso s t)]
  have h1 : 1 ≤ (doubleStarLineGraph s t).minSignlessLapEigenvalue := by
    rw [← minGenSignlessLapEigenvalue_one]
    have hne : Nonempty (Unit ⊕ Fin s ⊕ Fin t) := ⟨.inl ()⟩
    have hev := eval_charpoly_minGenSignlessLapEigenvalue (doubleStarLineGraph s t) 1
    rw [← iso_charpoly_genSignlessLapMatrix_eq (doubleStarLineGraphIso s t) 1] at hev
    have hchar := charpoly_genSignlessLapMatrix_lineGraph_doubleStar_one
      (m := 2) (by omega) (by omega : 1 ≤ s) (by omega : 1 ≤ t)
    simp only [Nat.reduceSub, Nat.cast_ofNat] at hchar
    rw [hchar, doubleStarCubic_two] at hev
    set μ := minGenSignlessLapEigenvalue (doubleStarLineGraph s t) 1
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      pow_eq_zero_iff (by omega : s - 1 ≠ 0), pow_eq_zero_iff (by omega : t - 1 ≠ 0),
      sub_eq_zero] at hev
    have hs_r : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have ht_r : (2 : ℝ) ≤ t := by exact_mod_cast ht
    rcases hev with (h | h) | h | hq
    · linarith
    · linarith
    · linarith
    · by_contra! hlt
      have hpos : 0 < (1 - μ) * (2 * ((s : ℝ) + t) - 2 - μ) +
          (4 * ((s : ℝ) - 1) * ((t : ℝ) - 1) - 2) := by
        have hmul : 0 < (1 - μ) * (2 * ((s : ℝ) + t) - 2 - μ) := by nlinarith
        have hst : 2 ≤ 4 * ((s : ℝ) - 1) * ((t : ℝ) - 1) - 2 := by nlinarith
        linarith
      have hid : μ ^ 2 - (2 * ((s : ℝ) + t) - 1) * μ + (4 * (s : ℝ) * t - 2 * ((s : ℝ) + t)) =
          (1 - μ) * (2 * ((s : ℝ) + t) - 2 - μ) + (4 * ((s : ℝ) - 1) * ((t : ℝ) - 1) - 2) := by
        ring
      linarith
  have hdeg : 2 ≤ (doubleStarLineGraph s t).minDegree := by
    refine SimpleGraph.le_minDegree_of_forall_le_degree _ 2 fun v ↦ ?_
    rcases v with ⟨⟩ | a | b
    · rw [doubleStarLineGraph_degree_inl]; omega
    · rw [doubleStarLineGraph_degree_inr_inl (by omega : 1 ≤ s)]; omega
    · rw [doubleStarLineGraph_degree_inr_inr (by omega : 1 ≤ t)]; omega
  have hweyl := minSignlessLapEigenvalue_add_minDegree_le_minGenSignlessLapEigenvalue
    (doubleStarLineGraph s t) hm
  have hdeg_r : (2 : ℝ) ≤ ((doubleStarLineGraph s t).minDegree : ℝ) := by exact_mod_cast hdeg
  have hmcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm, Nat.cast_ofNat]
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [hmcast] at hweyl
  nlinarith

end MinGenSignlessBounds

/-! ### 4. Theorem `thm:T(1,s,t)` (Repaired) -/

section TheoremDoubleStar

private lemma two_le_of_classS {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (hS : classS m G) : 2 ≤ m := by
  classical
  rw [classS_def (instE := inferInstance)] at hS
  by_contra! hm
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> norm_num at hS <;> linarith

private lemma three_le_card_of_isCutVertex' {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) : 3 ≤ Fintype.card V := by
  classical
  obtain ⟨u, w, hu, hw, -, hall⟩ :=
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  have huw : u ≠ w := by rintro rfl; simpa [hu.symm] using hall Walk.nil
  have hc : ({u, w, v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huw, hu]),
      Finset.card_insert_of_notMem (by simp [hw]), Finset.card_singleton]
  exact hc ▸ Finset.card_le_univ _

private lemma iso_starGraph_zero_of_isStarGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} [NeZero n] (hcard : Fintype.card V = n) (hstar : IsStarGraph G) :
    Nonempty (G ≃g starGraph (0 : Fin n)) := by
  obtain ⟨r, rfl⟩ := hstar
  let e₀ := Fintype.equivFinOfCardEq hcard
  let e := e₀.trans (Equiv.swap (e₀ r) 0)
  have her : e r = 0 := by simp [e]
  refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
  rw [starGraph_adj, starGraph_adj, e.injective.ne_iff, ← her, e.injective.eq_iff,
    e.injective.eq_iff]

/-- Explicit `K_{1, 3}` witness (`m = 2`) showing why `m = 2 ∧ G ≃g starGraph (0 : Fin 4)` is
required in the repaired `thm:T(1,s,t)`. -/
theorem starGraph_fin_four_classS_two_witness :
    classS 2 (starGraph (0 : Fin 4)) ∧
      (betaProd 2 (starGraph (0 : Fin 4))).algebraicConnectivity = (2 : ℝ) - 1 ∧
      IsStarGraph (starGraph (0 : Fin 4)) ∧
      ¬ ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧
        Nonempty (starGraph (0 : Fin 4) ≃g doubleStarPathGraph 1 s t) := by
  have hS : classS 2 (starGraph (0 : Fin 4)) :=
    (classS_iff_of_isStarGraph (isStarGraph_starGraph (0 : Fin 4)) 2).mpr
      (Or.inr ⟨Fintype.card_fin 4, rfl⟩)
  have ha : (betaProd 2 (starGraph (0 : Fin 4))).algebraicConnectivity = (2 : ℝ) - 1 := by
    have h := (algebraicConnectivity_betaProd_eq_star_iff (starGraph (0 : Fin 4))
      (isTree_starGraph 0) (by decide) (by decide : 2 ≤ 2)).mpr (isStarGraph_starGraph 0)
    norm_num at h ⊢; exact h
  refine ⟨hS, ha, isStarGraph_starGraph 0, ?_⟩
  rintro ⟨s, t, hs, ht, ⟨e⟩⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- Repaired Theorem `thm:T(1,s,t)` (`main.tex:444-446`): for `G ∈ 𝔖_m`,
`a(β_m(G)) = m - 1` iff either `m = 2` and `G ≃g K_{1,3}`, or `G ≃g T(1, s, t)` with `s, t ≥ 2`.
-/
theorem algebraicConnectivity_betaProd_eq_sub_one_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {m : ℕ} (hS : classS m G) :
    (betaProd m G).algebraicConnectivity = (m : ℝ) - 1 ↔
      (m = 2 ∧ Nonempty (G ≃g starGraph (0 : Fin 4))) ∨
        ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ Nonempty (G ≃g doubleStarPathGraph 1 s t) := by
  classical
  have hm : 2 ≤ m := two_le_of_classS hS
  have hT : G.IsTree := (classS_def m G).mp hS |>.1
  constructor
  · intro ha
    by_cases hstar : IsStarGraph G
    · rcases classS_not_isStarGraph_cases hS hstar with ⟨h3, hm3⟩ | ⟨h4, rfl⟩
      · have hst := (algebraicConnectivity_betaProd_eq_star_iff G hT (by omega) hm).mpr hstar
        rw [h3] at hst; norm_num at hst; linarith
      · exact Or.inl ⟨rfl, iso_starGraph_zero_of_isStarGraph h4 hstar⟩
    · obtain ⟨e₀, he₀⟩ := exists_isCutVertex_lineGraph_of_not_isStarGraph hT hstar
      have hL_le : G.lineGraph.algebraicConnectivity ≤ 1 :=
        algebraicConnectivity_le_one_of_isCutVertex G.lineGraph he₀
          (three_le_card_of_isCutVertex' he₀)
      rw [algebraicConnectivity_betaProd G hm] at ha
      have hm_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hminL : (m : ℝ) - 1 ≤ ((m : ℝ) - 1) * G.lineGraph.algebraicConnectivity :=
        ha.symm.trans_le (min_le_left _ _)
      have hminQ : (m : ℝ) - 1 ≤ minGenSignlessLapEigenvalue G.lineGraph (m - 1) :=
        ha.symm.trans_le (min_le_right _ _)
      have hL_ge : 1 ≤ G.lineGraph.algebraicConnectivity := by nlinarith
      have hL_eq : G.lineGraph.algebraicConnectivity = 1 := le_antisymm hL_le hL_ge
      obtain ⟨s, t, hs1, ht1, ⟨e⟩⟩ := (algebraicConnectivity_lineGraph_eq_one_iff G hT).mp hL_eq
      rw [iso_minGenSignlessLapEigenvalue_eq e.lineGraph (m - 1)] at hminQ
      have hs2 : 2 ≤ s := by
        by_contra! hs_lt
        obtain rfl : s = 1 := by omega
        rcases eq_or_lt_of_le ht1 with rfl | ht2
        · have h11 := minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_one hm
          have hlt := minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_left_lt le_rfl hm
          linarith
        · have hlt := (minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_left ht2 hm).2
          linarith
      have ht2 : 2 ≤ t := by
        by_contra! ht_lt
        obtain rfl : t = 1 := by omega
        have hlt := (minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_right hs2 hm).2
        linarith
      exact Or.inr ⟨s, t, hs2, ht2, ⟨e⟩⟩
  · rintro (⟨rfl, ⟨e⟩⟩ | ⟨s, t, hs, ht, ⟨e⟩⟩)
    · rw [(isoBetaProd 2 e).algebraicConnectivity_eq]
      exact starGraph_fin_four_classS_two_witness.2.1
    · rw [(isoBetaProd m e).algebraicConnectivity_eq, betaProd_def,
        algebraicConnectivity_tensorProd_top _ hm]
      have hL : (doubleStarPathGraph 1 s t).lineGraph.algebraicConnectivity = 1 :=
        (algebraicConnectivity_lineGraph_eq_one_iff _ (isTree_doubleStarPathGraph 1 s t)).mpr
          ⟨s, t, by omega, by omega, ⟨Iso.refl⟩⟩
      have hQ := sub_one_le_minGenSignlessLapEigenvalue_lineGraph_doubleStar_one hs ht hm
      rw [hL, mul_one, min_eq_left hQ]

/-- Non-star specialization of `thm:T(1,s,t)` (`main.tex:444-446`): for `G ∈ 𝔖_m` with
`¬ G.IsStarGraph`, `a(β_m(G)) = m - 1` iff `G ≃g T(1, s, t)` with `s, t ≥ 2`. -/
theorem algebraicConnectivity_betaProd_eq_sub_one_iff_of_not_isStarGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {m : ℕ} (hS : classS m G) (hns : ¬ IsStarGraph G) :
    (betaProd m G).algebraicConnectivity = (m : ℝ) - 1 ↔
      ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ Nonempty (G ≃g doubleStarPathGraph 1 s t) := by
  rw [algebraicConnectivity_betaProd_eq_sub_one_iff hS]
  refine ⟨fun h ↦ h.resolve_left ?_, Or.inr⟩
  rintro ⟨_, ⟨e⟩⟩
  exact hns ((PaperLib.SimpleGraph.Iso.isStarGraph_iff e).mpr (isStarGraph_starGraph 0))

end TheoremDoubleStar

/-! ### 5. Corollary `cor:integral2`: Laplacian Integrality of `β_m(G)` (Repaired) -/

section LaplacianIntegrality

private noncomputable def isoBetaProdStarTop (n m : ℕ) [NeZero n] :
    betaProd m (starGraph (0 : Fin n)) ≃g
      (⊤ : SimpleGraph (Fin (n - 1))).tensorProd (⊤ : SimpleGraph (Fin m)) :=
  let eqV : {x : Fin n // x ≠ 0} ≃ Fin (n - 1) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
  let eL : (starGraph (0 : Fin n)).lineGraph ≃g (⊤ : SimpleGraph (Fin (n - 1))) :=
    (lineGraph_starGraph_iso_top 0).trans
      { toEquiv := eqV, map_rel_iff' := fun {a b} ↦ by simp [top_adj, eqV.injective.ne_iff] }
  { toEquiv := Equiv.prodCongr eL.toEquiv (Equiv.refl (Fin m))
    map_rel_iff' := fun {x y} ↦ by
      change ((⊤ : SimpleGraph (Fin (n - 1))).Adj (eL x.1) (eL y.1) ∧ x.2 ≠ y.2) ↔ _
      simp [eL.map_rel_iff] }

private lemma isLaplacianIntegral_betaProd_starGraph_three {m : ℕ} (hm : 3 ≤ m) :
    IsLaplacianIntegral (betaProd m (starGraph (0 : Fin 3))) := by
  classical
  rw [iso_isLaplacianIntegral_iff (isoBetaProdStarTop 3 m), isLaplacianIntegral_iff_charpoly,
    charpoly_lapMatrix_top_tensorProd_top 2 m le_rfl (by omega)]
  intro μ hμ
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Nat.cast_ofNat, mul_eq_zero,
    pow_eq_zero_iff (by omega : (m - 1) * (2 - 1) ≠ 0),
    pow_eq_zero_iff (by omega : m - 1 ≠ 0), pow_eq_zero_iff (by omega : (2 : ℕ) - 1 ≠ 0),
    sub_eq_zero] at hμ
  rcases hμ with ((rfl | rfl) | rfl) | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨(m : ℤ) - 2, by push_cast; ring⟩
  · exact ⟨(m : ℤ), by push_cast; ring⟩
  · exact ⟨2 * (m : ℤ) - 2, by push_cast; ring⟩

private lemma isLaplacianIntegral_betaProd_starGraph_four :
    IsLaplacianIntegral (betaProd 2 (starGraph (0 : Fin 4))) := by
  classical
  rw [iso_isLaplacianIntegral_iff (isoBetaProdStarTop 4 2), isLaplacianIntegral_iff_charpoly,
    charpoly_lapMatrix_top_tensorProd_top 3 2 (by omega) le_rfl]
  intro μ hμ
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Nat.cast_ofNat, mul_eq_zero,
    pow_eq_zero_iff (by decide : (2 - 1) * (3 - 1) ≠ 0),
    pow_eq_zero_iff (by decide : 2 - 1 ≠ 0), sub_eq_zero] at hμ
  rcases hμ with ((rfl | rfl) | rfl) | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩

private lemma not_sq_add_eight_eq_sq {a k : ℤ} (ha : 2 ≤ a) : a ^ 2 + 8 ≠ k ^ 2 := by
  intro heq
  wlog hk : 0 ≤ k
  · exact this ha (k := -k) (by rw [neg_sq]; exact heq) (by omega)
  have h1 : a ^ 2 < k ^ 2 := by linarith
  have h2 : k ^ 2 < (a + 2) ^ 2 := by nlinarith
  have hlt1 : a < k := by nlinarith
  have hlt2 : k < a + 2 := by nlinarith
  have hka : k = a + 1 := by omega
  subst hka
  have : 2 * a + 1 = 8 := by linarith
  omega

private lemma isLaplacianIntegral_betaProd_doubleStar_one_iff {m s t : ℕ} (hm : 2 ≤ m)
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    IsLaplacianIntegral (betaProd m (doubleStarPathGraph 1 s t)) ↔
      (∀ μ : ℝ, ((Polynomial.X - Polynomial.C (((m : ℝ) - 1) * (s : ℝ) - 1)) ^ (s - 1) *
          (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * (t : ℝ) - 1)) ^ (t - 1) *
          doubleStarCubic m s t).eval μ = 0 → ∃ k : ℤ, μ = k) := by
  classical
  rw [isLaplacianIntegral_betaProd_iff_factors (doubleStarPathGraph 1 s t) hm,
    charpoly_genSignlessLapMatrix_lineGraph_doubleStar_one (by omega) hs ht]
  refine and_iff_right ?_
  rw [charpoly_lapMatrix_lineGraph_doubleStar_one hs ht]
  intro μ hμ
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero] at hμ
  rcases hμ with (((h0 | h1) | hst) | hs1) | ht1
  · exact ⟨0, by rw [h0, mul_zero]; norm_num⟩
  · exact ⟨(m : ℤ) - 1, by rw [sub_eq_zero.mp h1, mul_one]; push_cast; ring⟩
  · exact ⟨((m : ℤ) - 1) * ((s : ℤ) + t + 1), by rw [sub_eq_zero.mp hst]; push_cast; ring⟩
  · exact ⟨((m : ℤ) - 1) * ((s : ℤ) + 1), by
      rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hs1)]; push_cast; ring⟩
  · exact ⟨((m : ℤ) - 1) * ((t : ℤ) + 1), by
      rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero ht1)]; push_cast; ring⟩

/-- Repaired Corollary `cor:integral2` (`main.tex:495-541`): exact characterization of when
`β_m(G)` is Laplacian integral for `G ∈ 𝔖_m`. -/
theorem isLaplacianIntegral_betaProd_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {m : ℕ} (hS : classS m G) :
    IsLaplacianIntegral (betaProd m G) ↔
      (m = 2 ∧ Nonempty (G ≃g starGraph (0 : Fin 4))) ∨
      (3 ≤ m ∧ Nonempty (G ≃g starGraph (0 : Fin 3))) ∨
      (∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ Nonempty (G ≃g doubleStarPathGraph 1 s t) ∧
        ∀ μ : ℝ, (doubleStarCubic m s t).eval μ = 0 → ∃ k : ℤ, μ = k) := by
  classical
  have hm : 2 ≤ m := two_le_of_classS hS
  have hT : G.IsTree := (classS_def m G).mp hS |>.1
  constructor
  · intro hInt
    by_cases hstar : IsStarGraph G
    · rcases classS_not_isStarGraph_cases hS hstar with ⟨h3, hm3⟩ | ⟨h4, rfl⟩
      · exact Or.inr (Or.inl ⟨hm3, iso_starGraph_zero_of_isStarGraph h3 hstar⟩)
      · exact Or.inl ⟨rfl, iso_starGraph_zero_of_isStarGraph h4 hstar⟩
    · obtain ⟨e₀, he₀⟩ := exists_isCutVertex_lineGraph_of_not_isStarGraph hT hstar
      have hcard3 : 3 ≤ Fintype.card G.edgeSet := three_le_card_of_isCutVertex' he₀
      have hnt : Nontrivial G.edgeSet := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have : Nonempty G.edgeSet := ⟨e₀⟩
      have hLconn : G.lineGraph.Connected := hT.connected.lineGraph_connected
      have hL_pos : 0 < G.lineGraph.algebraicConnectivity :=
        (algebraicConnectivity_pos_iff_connected G.lineGraph).mpr hLconn
      have hL_le : G.lineGraph.algebraicConnectivity ≤ 1 :=
        algebraicConnectivity_le_one_of_isCutVertex G.lineGraph he₀ hcard3
      have hL_root : (G.lineGraph.lapMatrix ℝ).charpoly.eval G.lineGraph.algebraicConnectivity =
          0 := by
        obtain ⟨u, hu1, _, heig⟩ := G.lineGraph.exists_unit_eigenvector_algebraicConnectivity
        have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
        have hspec : G.lineGraph.algebraicConnectivity ∈ spectrum ℝ (G.lineGraph.lapMatrix ℝ) := by
          rw [← Matrix.spectrum_toLin']
          exact (Module.End.hasEigenvalue_of_hasEigenvector (x := u)
            ⟨Module.End.mem_genEigenspace_one.mpr (by simpa [Matrix.toLin'_apply] using heig),
              hu_ne⟩).mem_spectrum
        rw [(G.lineGraph.isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues] at hspec
        obtain ⟨i, hi⟩ := hspec
        have hmem : (G.lineGraph.isHermitian_lapMatrix ℝ).eigenvalues i ∈
            (G.lineGraph.lapMatrix ℝ).charpoly.roots := by
          rw [(G.lineGraph.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues]; simp
        rw [← hi]; exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hmem
      have hfactors := (isLaplacianIntegral_betaProd_iff_factors G hm).mp hInt
      obtain ⟨k, hk⟩ := hfactors.1 G.lineGraph.algebraicConnectivity hL_root
      have ha_q : G.lineGraph.algebraicConnectivity = (((k : ℚ) / ((m : ℚ) - 1) : ℚ) : ℝ) := by
        have hm1_r : (m : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ m := mod_cast hm; linarith
        push_cast; rw [eq_div_iff hm1_r]; linarith
      obtain ⟨n, hn⟩ := integer_of_rational_eigenvalue_lapMatrix G.lineGraph hL_root _ ha_q
      have hn1 : n = 1 := by
        have : (0 : ℤ) < n := by exact_mod_cast (hn ▸ hL_pos : (0 : ℝ) < (n : ℝ))
        have : n ≤ 1 := by exact_mod_cast (hn ▸ hL_le : (n : ℝ) ≤ 1)
        omega
      have hL_eq : G.lineGraph.algebraicConnectivity = 1 := by rw [hn, hn1]; norm_num
      obtain ⟨s, t, hs1, ht1, ⟨e⟩⟩ := (algebraicConnectivity_lineGraph_eq_one_iff G hT).mp hL_eq
      have hInt' : IsLaplacianIntegral (betaProd m (doubleStarPathGraph 1 s t)) :=
        (iso_isLaplacianIntegral_iff (isoBetaProd m e)).mp hInt
      have hQ_int : ∀ μ : ℝ, (genSignlessLapMatrix (doubleStarPathGraph 1 s t).lineGraph
          (m - 1) ℝ).charpoly.eval μ = 0 → ∃ k : ℤ, μ = k :=
        ((isLaplacianIntegral_betaProd_iff_factors (doubleStarPathGraph 1 s t) hm).mp hInt').2
      have hne : Nonempty (doubleStarPathGraph 1 s t).edgeSet := ⟨doubleStarSpineEdge s t⟩
      have hqmin_int : ∃ k : ℤ,
          minGenSignlessLapEigenvalue (doubleStarPathGraph 1 s t).lineGraph (m - 1) = k :=
        hQ_int _ (eval_charpoly_minGenSignlessLapEigenvalue _ (m - 1))
      have hcubic_int : ∀ μ : ℝ, (doubleStarCubic m s t).eval μ = 0 → ∃ k : ℤ, μ = k := by
        intro μ hμ; refine hQ_int μ ?_
        rw [charpoly_genSignlessLapMatrix_lineGraph_doubleStar_one (by omega) hs1 ht1]; simp [hμ]
      have hs2 : 2 ≤ s := by
        by_contra! hs_lt
        obtain rfl : s = 1 := by omega
        rcases eq_or_lt_of_le ht1 with rfl | ht2
        · by_cases hm2 : m = 2
          · subst hm2
            have ha0 : (betaProd 2 (doubleStarPathGraph 1 1 1)).algebraicConnectivity = 0 := by
              rw [betaProd_def, algebraicConnectivity_tensorProd_top _ le_rfl,
                show (2 - 1 : ℕ) = 1 from rfl,
                minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_one le_rfl, Nat.cast_ofNat]
              have h9 : Real.sqrt (((2 : ℝ) - 1) ^ 2 + 8) = 3 := by
                rw [show ((2 : ℝ) - 1) ^ 2 + 8 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              have hL1 : (doubleStarPathGraph 1 1 1).lineGraph.algebraicConnectivity = 1 :=
                (algebraicConnectivity_lineGraph_eq_one_iff _
                  (isTree_doubleStarPathGraph 1 1 1)).mpr ⟨1, 1, le_rfl, le_rfl, ⟨Iso.refl⟩⟩
              rw [h9, hL1]; norm_num
            have hS_pos := ((classS_def 2 G).mp hS).2.1
            rw [(isoBetaProd 2 e).algebraicConnectivity_eq, ha0] at hS_pos
            exact lt_irrefl 0 hS_pos
          · have hr_root : (doubleStarCubic m 1 1).eval
                ((3 * ((m : ℝ) - 1) - Real.sqrt (((m : ℝ) - 1) ^ 2 + 8)) / 2) = 0 := by
              rw [doubleStarCubic_one_one]
              simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
                Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
              right
              have hsq : Real.sqrt (((m : ℝ) - 1) ^ 2 + 8) ^ 2 = ((m : ℝ) - 1) ^ 2 + 8 :=
                Real.sq_sqrt (by positivity)
              linear_combination (1 / 4 : ℝ) * hsq
            obtain ⟨z, hz⟩ := hcubic_int _ hr_root
            have hsqrt : Real.sqrt (((m : ℝ) - 1) ^ 2 + 8) = 3 * ((m : ℝ) - 1) - 2 * (z : ℝ) := by
              linarith
            have hsq_z : (((m : ℝ) - 1) ^ 2 + 8) = (3 * ((m : ℝ) - 1) - 2 * (z : ℝ)) ^ 2 := by
              rw [← hsqrt, Real.sq_sqrt (by positivity)]
            have hsq_int : ((m : ℤ) - 1) ^ 2 + 8 = (3 * ((m : ℤ) - 1) - 2 * z) ^ 2 := by
              exact_mod_cast hsq_z
            exact not_sq_add_eight_eq_sq (by omega : 2 ≤ (m : ℤ) - 1) hsq_int
        · obtain ⟨z, hz⟩ := hqmin_int
          obtain ⟨hgt, hlt⟩ := minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_left ht2 hm
          rw [hz] at hgt hlt
          have h1 : (m : ℤ) - 2 < z := by exact_mod_cast hgt
          have h2 : z < (m : ℤ) - 1 := by exact_mod_cast hlt
          omega
      have ht2 : 2 ≤ t := by
        by_contra! ht_lt
        obtain rfl : t = 1 := by omega
        obtain ⟨z, hz⟩ := hqmin_int
        obtain ⟨hgt, hlt⟩ := minGenSignlessLapEigenvalue_lineGraph_doubleStar_one_right hs2 hm
        rw [hz] at hgt hlt
        have h1 : (m : ℤ) - 2 < z := by exact_mod_cast hgt
        have h2 : z < (m : ℤ) - 1 := by exact_mod_cast hlt
        omega
      exact Or.inr (Or.inr ⟨s, t, hs2, ht2, ⟨e⟩, hcubic_int⟩)
  · rintro (⟨rfl, ⟨e⟩⟩ | ⟨hm3, ⟨e⟩⟩ | ⟨s, t, hs, ht, ⟨e⟩, hcubic⟩)
    · rw [iso_isLaplacianIntegral_iff (isoBetaProd 2 e)]
      exact isLaplacianIntegral_betaProd_starGraph_four
    · rw [iso_isLaplacianIntegral_iff (isoBetaProd m e)]
      exact isLaplacianIntegral_betaProd_starGraph_three hm3
    · rw [iso_isLaplacianIntegral_iff (isoBetaProd m e),
        isLaplacianIntegral_betaProd_doubleStar_one_iff hm (by omega) (by omega)]
      intro μ hμ
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero] at hμ
      rcases hμ with (hs1 | ht1) | hc
      · exact ⟨((m : ℤ) - 1) * (s : ℤ) - 1, by
          rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hs1)]; push_cast; ring⟩
      · exact ⟨((m : ℤ) - 1) * (t : ℤ) - 1, by
          rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero ht1)]; push_cast; ring⟩
      · exact hcubic μ hc

/-- Non-star specialization of `cor:integral2` (`main.tex:495-541`). -/
theorem isLaplacianIntegral_betaProd_iff_of_not_isStarGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {m : ℕ} (hS : classS m G) (hns : ¬ IsStarGraph G) :
    IsLaplacianIntegral (betaProd m G) ↔
      ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ Nonempty (G ≃g doubleStarPathGraph 1 s t) ∧
        ∀ μ : ℝ, (doubleStarCubic m s t).eval μ = 0 → ∃ k : ℤ, μ = k := by
  rw [isLaplacianIntegral_betaProd_iff hS]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr h)⟩
  rcases h with ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | h
  · exact absurd ((PaperLib.SimpleGraph.Iso.isStarGraph_iff e).mpr (isStarGraph_starGraph 0)) hns
  · exact absurd ((PaperLib.SimpleGraph.Iso.isStarGraph_iff e).mpr (isStarGraph_starGraph 0)) hns
  · exact h

/-- Case `m = 2` of `cor:integral2` (`main.tex:493`): for `G ∈ 𝔖_2` with `¬ G.IsStarGraph`,
`β_2(G)` is Laplacian integral iff `G ≃g T(1, s, t)` (`s, t ≥ 2`) and
`4(s - t)^2 + 4(s + t) + 1` is a square. -/
theorem isLaplacianIntegral_betaProd_two_iff_of_not_isStarGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hS : classS 2 G) (hns : ¬ IsStarGraph G) :
    IsLaplacianIntegral (betaProd 2 G) ↔
      ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ Nonempty (G ≃g doubleStarPathGraph 1 s t) ∧
        ∃ k : ℤ, 4 * ((s : ℤ) - t) ^ 2 + 4 * ((s : ℤ) + t) + 1 = k ^ 2 := by
  rw [isLaplacianIntegral_betaProd_iff_of_not_isStarGraph hS hns]
  refine exists₂_congr fun s t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  let B : ℤ := 2 * ((s : ℤ) + t) - 1
  let Δr : ℝ := 4 * ((s : ℝ) - t) ^ 2 + 4 * ((s : ℝ) + t) + 1
  have hΔr_nn : 0 ≤ Δr := by dsimp [Δr]; nlinarith
  have hsq : Real.sqrt Δr ^ 2 = Δr := Real.sq_sqrt hΔr_nn
  have hΔ_eq : (B : ℝ) ^ 2 - 4 * (4 * (s : ℝ) * t - 2 * ((s : ℝ) + t)) = Δr := by
    dsimp [B, Δr]; push_cast; ring
  rw [doubleStarCubic_two]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  constructor
  · intro hall
    let μ₁ : ℝ := ((B : ℝ) - Real.sqrt Δr) / 2
    have hμ₁ : μ₁ ^ 2 - (2 * ((s : ℝ) + t) - 1) * μ₁ + (4 * (s : ℝ) * t - 2 * ((s : ℝ) + t)) = 0 :=
      by
      dsimp [μ₁, B]; push_cast
      linear_combination (1 / 4 : ℝ) * hsq
    obtain ⟨z, hz⟩ := hall μ₁ (Or.inr hμ₁)
    refine ⟨B - 2 * z, ?_⟩
    have hsqrt : Real.sqrt Δr = ((B - 2 * z : ℤ) : ℝ) := by
      dsimp [μ₁] at hz; push_cast; linarith
    have hsq_r : Δr = ((B - 2 * z : ℤ) : ℝ) ^ 2 := by rw [← hsqrt, hsq]
    have hsq_r' : ((4 * ((s : ℤ) - t) ^ 2 + 4 * ((s : ℤ) + t) + 1 : ℤ) : ℝ) =
        ((B - 2 * z : ℤ) : ℝ) ^ 2 := by
      simpa [Δr] using hsq_r
    exact_mod_cast hsq_r'
  · rintro ⟨k, hk⟩ μ (rfl | hq)
    · exact ⟨(s : ℤ) + t - 1, by push_cast; ring⟩
    · rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hev : (j + j) ^ 2 = 4 * j ^ 2 := by ring
        rw [hev] at hk; omega
      · have hkr : Δr = (2 * (j : ℝ) + 1) ^ 2 := by
          have hki : (4 * ((s : ℤ) - t) ^ 2 + 4 * ((s : ℤ) + t) + 1 : ℤ) = (2 * j + 1) ^ 2 := hk
          have hkr' : ((4 * ((s : ℤ) - t) ^ 2 + 4 * ((s : ℤ) + t) + 1 : ℤ) : ℝ) =
              ((2 * j + 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast hki
          simpa [Δr] using hkr'
        let r₁ : ℝ := (s : ℝ) + t - 1 - j
        let r₂ : ℝ := (s : ℝ) + t + j
        have hfac : (μ - r₁) * (μ - r₂) = 0 := by
          have heq : (μ - r₁) * (μ - r₂) =
              μ ^ 2 - (2 * ((s : ℝ) + t) - 1) * μ + (4 * (s : ℝ) * t - 2 * ((s : ℝ) + t)) := by
            dsimp [r₁, r₂, B] at hΔ_eq ⊢
            push_cast at hΔ_eq ⊢
            linear_combination (1 / 4 : ℝ) * (hΔ_eq.trans hkr)
          exact heq.trans hq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact ⟨(s : ℤ) + t - 1 - j, by push_cast; dsimp [r₁] at h1; linarith⟩
        · exact ⟨(s : ℤ) + t + j, by push_cast; dsimp [r₂] at h2; linarith⟩

end LaplacianIntegrality

end Papers.arxiv_2308_06040
