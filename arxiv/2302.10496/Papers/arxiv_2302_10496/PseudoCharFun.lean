module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SkewSpectrum.MatchingSachs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2302_10496.CharpolyDefs
public import Papers.arxiv_2302_10496.Defs
public import Papers.arxiv_2302_10496.WalkDefs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Papers.arxiv_2302_10496.SignedWalks

/-!
# Pseudo-Characteristic Function, Signed Geometric Mean, and Matching Polynomial Bound

This module formalizes Section 6 of `arXiv:2302.10496` (Proposition 6.1, Theorem 6.2, and
Corollary 6.4, together with the $d = 0$ boundary counterexample on $P_3$) under standard Lean
axioms:

1. **Definitions**: `pseudoCharFun` ($\beta(\lambda)$), `signedGeomMean`,
   `totalSignedEigMultiplicity`, `totalSignedZeroMultiplicity`, `avgSignedEigMultiplicity`,
   `avgSignedZeroMultiplicity`, and `pseudoCharPolyPow` ($\beta(\lambda)^{2^{|E|}}$).
2. **Theorem 6.2**: Multiplicity identification (`pseudoMult_eq_avgSignedEigMultiplicity`,
   `pseudoZeroMult_eq_avgSignedZeroMultiplicity`), the exact polynomial identity
   `pseudoCharPolyPow_eq_prod_signedCharpoly`, the pointwise real geometric-mean identity
   `pseudoCharFun_eq_signedGeomMean_of_ge_spectralRadius` on $[\rho(G), \infty)$, and the
   forest characterization (`pseudoCharPolyPow_eq_charpoly_pow_iff_isAcyclic`,
   `pseudoCharFun_eq_charpoly_iff_isAcyclic`).
3. **Proposition 6.1**: Parity-closed walk moment identity
   `parityClosedWalkCount_eq_sum_pseudoMult_of_pos_even` for all positive even lengths, together
   with `prop_6_1_counterexample_zero` showing failure at $d = 0$ on $P_3$.
4. **Corollary 6.4**: Weighted AM–GM comparison `signedGeomMean_le_matchingPoly` and
   `pseudoCharFun_le_matchingPoly_of_ge_spectralRadius` with the exact equality criterion.
-/

public section

namespace Papers.arxiv_2302_10496

open scoped Finset Matrix Polynomial

/-! ### 1. Definitions -/

/-- The pseudo-characteristic function
$\beta(\lambda) = \lambda^{\mu_0(2)} \prod_{i=1}^{\varsigma} (\lambda^2 - \sigma_i^2)^{\mu_i(2)}$.
-/
noncomputable def pseudoCharFun {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) : ℝ :=
  x ^ (pseudoZeroMult G) * ∏ i : EigSqIdx G, (x ^ 2 - eigSqVal G i) ^ (pseudoMult G i)

/-- Unapplied definition of `pseudoCharFun`. -/
theorem pseudoCharFun_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    pseudoCharFun G = fun x ↦
      x ^ (pseudoZeroMult G) * ∏ i : EigSqIdx G, (x ^ 2 - eigSqVal G i) ^ (pseudoMult G i) := by
  rfl

/-- Evaluation of `pseudoCharFun`. -/
@[simp]
theorem pseudoCharFun_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) :
    pseudoCharFun G x =
      x ^ (pseudoZeroMult G) * ∏ i : EigSqIdx G, (x ^ 2 - eigSqVal G i) ^ (pseudoMult G i) := by
  rfl

/-- The geometric mean $\prod_{\pi \in \Pi} \phi_\pi(x)^{2^{-|E|}}$ of characteristic polynomials
of all edge signings of `G`. -/
noncomputable def signedGeomMean {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) : ℝ :=
  ∏ π : EdgeSign G, ((signedCharpoly ℝ G π).eval x) ^ ((2 : ℝ)⁻¹ ^ #G.edgeFinset)

/-- Unapplied definition of `signedGeomMean`. -/
theorem signedGeomMean_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    signedGeomMean G = fun x ↦
      ∏ π : EdgeSign G, ((signedCharpoly ℝ G π).eval x) ^ ((2 : ℝ)⁻¹ ^ #G.edgeFinset) := by
  rfl

/-- Evaluation of `signedGeomMean`. -/
@[simp]
theorem signedGeomMean_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) :
    signedGeomMean G x =
      ∏ π : EdgeSign G, ((signedCharpoly ℝ G π).eval x) ^ ((2 : ℝ)⁻¹ ^ #G.edgeFinset) := by
  rfl

/-- Total multiplicity of `√(eigSqVal G i)` across all signed characteristic polynomials of `G`. -/
noncomputable def totalSignedEigMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : EigSqIdx G) : ℕ :=
  ∑ π : EdgeSign G, (signedCharpoly ℝ G π).rootMultiplicity (Real.sqrt (eigSqVal G i))

/-- Definition of `totalSignedEigMultiplicity`. -/
theorem totalSignedEigMultiplicity_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i : EigSqIdx G) :
    totalSignedEigMultiplicity G i =
      ∑ π : EdgeSign G, (signedCharpoly ℝ G π).rootMultiplicity (Real.sqrt (eigSqVal G i)) := by
  rfl

/-- Total multiplicity of `0` across all signed characteristic polynomials of `G`. -/
noncomputable def totalSignedZeroMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  ∑ π : EdgeSign G, (signedCharpoly ℝ G π).rootMultiplicity 0

/-- Definition of `totalSignedZeroMultiplicity`. -/
theorem totalSignedZeroMultiplicity_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    totalSignedZeroMultiplicity G =
      ∑ π : EdgeSign G, (signedCharpoly ℝ G π).rootMultiplicity 0 := by
  rfl

/-- Average multiplicity $\overline{\mu}_i$ of `√(eigSqVal G i)` over all signings of `G`. -/
noncomputable def avgSignedEigMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : EigSqIdx G) : ℝ :=
  (totalSignedEigMultiplicity G i : ℝ) / (2 : ℝ) ^ #G.edgeFinset

/-- Definition of `avgSignedEigMultiplicity`. -/
theorem avgSignedEigMultiplicity_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : EigSqIdx G) :
    avgSignedEigMultiplicity G i =
      (totalSignedEigMultiplicity G i : ℝ) / (2 : ℝ) ^ #G.edgeFinset := by
  rfl

/-- Average multiplicity of `0` over all signings of `G`. -/
noncomputable def avgSignedZeroMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (totalSignedZeroMultiplicity G : ℝ) / (2 : ℝ) ^ #G.edgeFinset

/-- Definition of `avgSignedZeroMultiplicity`. -/
theorem avgSignedZeroMultiplicity_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    avgSignedZeroMultiplicity G =
      (totalSignedZeroMultiplicity G : ℝ) / (2 : ℝ) ^ #G.edgeFinset := by
  rfl

/-- The monic polynomial representing $\beta(\lambda)^{2^{|E|}}$ in $\mathbb{R}[X]$. -/
noncomputable def pseudoCharPolyPow {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ℝ[X] :=
  Polynomial.X ^ (totalSignedZeroMultiplicity G) *
    ∏ i : EigSqIdx G, (Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i)) ^
      (totalSignedEigMultiplicity G i)

/-- Definition of `pseudoCharPolyPow`. -/
theorem pseudoCharPolyPow_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    pseudoCharPolyPow G =
      Polynomial.X ^ (totalSignedZeroMultiplicity G) *
        ∏ i : EigSqIdx G, (Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i)) ^
          (totalSignedEigMultiplicity G i) := by
  rfl

/-! ### 2. Multiplicity Identification and Polynomial Identity (Theorem 6.2) -/

/-- Negating the signing swaps the root multiplicities of `r` and `-r`. -/
theorem rootMultiplicity_signedCharpoly_oppSign {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : EdgeSign G) (r : ℝ) :
    (signedCharpoly ℝ G (oppSign π)).rootMultiplicity r =
      (signedCharpoly ℝ G π).rootMultiplicity (-r) := by
  classical
  rw [← Polynomial.count_roots, ← Polynomial.count_roots,
    roots_signedCharpoly_real, roots_signedCharpoly_real,
    Multiset.count_map, Multiset.count_map]
  change #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      r = signedAdjEigenvalues G (oppSign π) i) =
    #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      -r = signedAdjEigenvalues G π i)
  refine Finset.card_bij (fun i _ ↦ Fin.rev i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [signedAdjEigenvalues_oppSign] at hi
    linarith
  · intro i _ j _ h
    exact Fin.rev_injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [signedAdjEigenvalues_oppSign, Fin.rev_rev]
    linarith

/-- `+√(eigSqVal G i)` and `-√(eigSqVal G i)` have the same total multiplicity over all signings. -/
theorem totalSignedEigMultiplicity_neg_eq_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : EigSqIdx G) :
    ∑ π : EdgeSign G, (signedCharpoly ℝ G π).rootMultiplicity (-Real.sqrt (eigSqVal G i)) =
      totalSignedEigMultiplicity G i := by
  rw [totalSignedEigMultiplicity_def]
  let e : EdgeSign G ≃ EdgeSign G := (oppSign_involutive G).toPerm
  refine (Fintype.sum_equiv e _ _ fun π ↦ ?_).symm
  change (signedCharpoly ℝ G π).rootMultiplicity (Real.sqrt (eigSqVal G i)) =
    (signedCharpoly ℝ G (oppSign π)).rootMultiplicity (-Real.sqrt (eigSqVal G i))
  rw [rootMultiplicity_signedCharpoly_oppSign, neg_neg]

/-- `+√(eigSqVal G i)` and `-√(eigSqVal G i)` have the same average multiplicity over all signings.
-/
theorem avgSignedEigMultiplicity_pos_eq_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : EigSqIdx G) :
    ((∑ π : EdgeSign G,
        (signedCharpoly ℝ G π).rootMultiplicity (-Real.sqrt (eigSqVal G i)) : ℕ) : ℝ) /
        (2 : ℝ) ^ #G.edgeFinset =
      avgSignedEigMultiplicity G i := by
  rw [avgSignedEigMultiplicity_def, totalSignedEigMultiplicity_neg_eq_pos]

/-- Transporting an edge signing of `G` to `(⊤ : G.Subgraph).coe` preserves `signedCharpoly`. -/
private theorem exists_topSubgraph_signedCharpoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype (⊤ : G.Subgraph).verts] (π : EdgeSign G) :
    ∃ πH : EdgeSign (⊤ : G.Subgraph).coe,
      signedCharpoly ℝ (⊤ : G.Subgraph).coe πH = signedCharpoly ℝ G π := by
  let H : G.Subgraph := ⊤
  let e : H.coe ≃g G := SimpleGraph.Subgraph.topIso
  let πH : EdgeSign H.coe := fun x ↦
    π ⟨Sym2.map e x.1, by
      rcases x with ⟨u, hu⟩
      induction u using Sym2.ind with
      | _ a b => exact G.mem_edgeSet.mpr (e.map_rel_iff.mpr (H.coe.mem_edgeSet.mp hu))⟩
  refine ⟨πH, ?_⟩
  have hmat : signedAdjMatrix ℝ H.coe πH =
      Matrix.reindex e.toEquiv.symm e.toEquiv.symm (signedAdjMatrix ℝ G π) := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RelIso.coe_fn_toEquiv,
      Equiv.symm_symm]
    by_cases hadj : H.coe.Adj u v
    · have hadjG : G.Adj (e u) (e v) := e.map_rel_iff.mpr hadj
      rw [signedAdjMatrix_apply_of_adj ℝ H.coe πH hadj,
        signedAdjMatrix_apply_of_adj ℝ G π hadjG]
      rfl
    · have hnotG : ¬ G.Adj (e u) (e v) := fun h ↦ hadj (e.map_rel_iff.mp h)
      rw [signedAdjMatrix_apply_of_not_adj ℝ H.coe πH hadj,
        signedAdjMatrix_apply_of_not_adj ℝ G π hnotG]
  rw [signedCharpoly_def, signedCharpoly_def, hmat, Matrix.charpoly_reindex]

/-- Every nonzero eigenvalue of any signed graph on `G` has its square in
`signedSubgraphSqEigenvalues G`. -/
theorem signedAdjEigenvalues_sq_mem_signedSubgraphSqEigenvalues {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (π : EdgeSign G) (k : Fin (Fintype.card V))
    (hne : signedAdjEigenvalues G π k ≠ 0) :
    (signedAdjEigenvalues G π k) ^ 2 ∈ signedSubgraphSqEigenvalues G := by
  classical
  obtain ⟨πH, hcp⟩ := exists_topSubgraph_signedCharpoly_eq G π
  have hmem : signedAdjEigenvalues G π k ∈ (signedCharpoly ℝ (⊤ : G.Subgraph).coe πH).roots := by
    rw [hcp, roots_signedCharpoly_real]
    exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
  rw [roots_signedCharpoly_real, Multiset.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [mem_signedSubgraphSqEigenvalues_iff]
  refine ⟨⊤, inferInstance, πH, j, ?_, ?_⟩
  · rwa [hj]
  · rw [hj]

/-- Every nonzero eigenvalue of `G_π` equals either `+√(eigSqVal G i)` or `-√(eigSqVal G i)` for
some `i : EigSqIdx G`. -/
private theorem exists_eigSqVal_of_signedAdjEigenvalues_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (π : EdgeSign G) (k : Fin (Fintype.card V))
    (hne : signedAdjEigenvalues G π k ≠ 0) :
    ∃ i : EigSqIdx G,
      signedAdjEigenvalues G π k = Real.sqrt (eigSqVal G i) ∨
      signedAdjEigenvalues G π k = -Real.sqrt (eigSqVal G i) := by
  have hmem := signedAdjEigenvalues_sq_mem_signedSubgraphSqEigenvalues G π k hne
  have hrange : Set.range (eigSqVal G) = (signedSubgraphSqEigenvalues G : Set ℝ) := by
    rw [eigSqVal_def]
    exact Finset.range_orderEmbOfFin _ rfl
  have hmem' : (signedAdjEigenvalues G π k) ^ 2 ∈ Set.range (eigSqVal G) := by
    rw [hrange]; exact hmem
  rcases hmem' with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hsq : Real.sqrt (eigSqVal G i) = |signedAdjEigenvalues G π k| := by
    rw [hi, Real.sqrt_sq_eq_abs]
  rw [hsq]
  rcases le_or_gt 0 (signedAdjEigenvalues G π k) with h | h
  · exact Or.inl (abs_of_nonneg h).symm
  · exact Or.inr (by rw [abs_of_neg h, neg_neg])

/-- Helper: a product of linear factors whose roots all belong to a finite set `S` factors as
`∏ a ∈ S, (X - C a) ^ p.rootMultiplicity a`. -/
private theorem prod_linear_eq_prod_rootMultiplicity {p : ℝ[X]} (S : Finset ℝ)
    (hp : p = (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod)
    (hS : ∀ a ∈ p.roots, a ∈ S) :
    p = ∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ (p.rootMultiplicity a) := by
  classical
  have hm : p.roots = S.val.bind fun a ↦ Multiset.replicate (p.roots.count a) a := by
    ext a
    rw [Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
    by_cases ha : a ∈ S
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
      · intro h; exact absurd ha h
    · rw [Finset.sum_eq_zero]
      · exact Multiset.count_eq_zero.mpr fun hmem ↦ ha (hS a hmem)
      · intro b hb
        have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
  conv_lhs => rw [hp, hm]
  rw [Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate, Polynomial.count_roots]

/-- Unconditional polynomial identity (Theorem 6.2):
$\beta(\lambda)^{2^{|E|}} = \prod_{\pi \in \Pi} \phi_\pi(\lambda)$ in $\mathbb{R}[X]$. -/
theorem pseudoCharPolyPow_eq_prod_signedCharpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    pseudoCharPolyPow G = ∏ π : EdgeSign G, signedCharpoly ℝ G π := by
  classical
  set P : ℝ[X] := ∏ π : EdgeSign G, signedCharpoly ℝ G π
  have hP_ne : ∀ π : EdgeSign G, signedCharpoly ℝ G π ≠ 0 :=
    fun π ↦ (monic_signedCharpoly ℝ G π).ne_zero
  have hP_roots :
      P.roots = Finset.univ.val.bind fun π : EdgeSign G ↦ (signedCharpoly ℝ G π).roots :=
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun π _ ↦ hP_ne π)
  have hP_split : P = (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [hP_roots, Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_congr rfl fun π _ ↦ ?_
    rw [roots_signedCharpoly_real, Multiset.map_map, signedCharpoly_real_eq_prod]
    rfl
  set Spos : Finset ℝ := Finset.univ.image fun i : EigSqIdx G ↦ Real.sqrt (eigSqVal G i)
  set Sneg : Finset ℝ := Finset.univ.image fun i : EigSqIdx G ↦ -Real.sqrt (eigSqVal G i)
  set S : Finset ℝ := insert 0 (Spos ∪ Sneg)
  have hS_sub : ∀ a ∈ P.roots, a ∈ S := by
    intro a ha
    rw [hP_roots, Multiset.mem_bind] at ha
    rcases ha with ⟨π, _, hπ⟩
    rw [roots_signedCharpoly_real, Multiset.mem_map] at hπ
    rcases hπ with ⟨k, _, rfl⟩
    by_cases h0 : signedAdjEigenvalues G π k = 0
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · rcases exists_eigSqVal_of_signedAdjEigenvalues_ne_zero G π k h0 with ⟨i, hi | hi⟩
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
  have h0_not_mem : (0 : ℝ) ∉ Spos ∪ Sneg := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Spos, Sneg]
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact (Real.sqrt_pos.mpr (eigSqVal_pos G i)).ne' hi
    · exact (neg_lt_zero.mpr (Real.sqrt_pos.mpr (eigSqVal_pos G i))).ne hi
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨j, _, hj⟩
    have hpos : 0 < Real.sqrt (eigSqVal G i) := Real.sqrt_pos.mpr (eigSqVal_pos G i)
    have hneg : -Real.sqrt (eigSqVal G j) < 0 :=
      neg_lt_zero.mpr (Real.sqrt_pos.mpr (eigSqVal_pos G j))
    linarith
  have hinj_pos : Function.Injective fun i : EigSqIdx G ↦ Real.sqrt (eigSqVal G i) := by
    intro i j hij
    have hsq := congrArg (· ^ 2) hij
    rw [Real.sq_sqrt (eigSqVal_pos G i).le, Real.sq_sqrt (eigSqVal_pos G j).le] at hsq
    exact eigSqVal_injective G hsq
  have hinj_neg : Function.Injective fun i : EigSqIdx G ↦ -Real.sqrt (eigSqVal G i) := by
    intro i j hij
    exact hinj_pos (neg_injective hij)
  have hrm : ∀ a : ℝ, P.rootMultiplicity a =
      ∑ π : EdgeSign G, (signedCharpoly ℝ G π).rootMultiplicity a := fun a ↦ by
    rw [← Polynomial.count_roots, hP_roots, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun π _ ↦ Polynomial.count_roots _
  symm
  calc
    P = ∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ (P.rootMultiplicity a) :=
          prod_linear_eq_prod_rootMultiplicity S hP_split hS_sub
    _ = (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (P.rootMultiplicity 0) *
          ((∏ a ∈ Spos, (Polynomial.X - Polynomial.C a) ^ (P.rootMultiplicity a)) *
           (∏ a ∈ Sneg, (Polynomial.X - Polynomial.C a) ^ (P.rootMultiplicity a))) := by
          rw [Finset.prod_insert h0_not_mem, Finset.prod_union hdisj]
    _ = Polynomial.X ^ (totalSignedZeroMultiplicity G) *
          ((∏ i : EigSqIdx G,
              (Polynomial.X - Polynomial.C (Real.sqrt (eigSqVal G i))) ^
                (totalSignedEigMultiplicity G i)) *
           (∏ i : EigSqIdx G,
              (Polynomial.X - Polynomial.C (-Real.sqrt (eigSqVal G i))) ^
                (totalSignedEigMultiplicity G i))) := by
          rw [map_zero, sub_zero, hrm 0, ← totalSignedZeroMultiplicity_def]
          congr 1
          congr 1
          · rw [Finset.prod_image (fun i _ j _ h ↦ hinj_pos h)]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hrm, ← totalSignedEigMultiplicity_def]
          · rw [Finset.prod_image (fun i _ j _ h ↦ hinj_neg h)]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hrm, totalSignedEigMultiplicity_neg_eq_pos]
    _ = pseudoCharPolyPow G := by
          rw [pseudoCharPolyPow_def, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← mul_pow]
          congr 1
          rw [map_neg, sub_neg_eq_add]
          have hsq : Polynomial.C (Real.sqrt (eigSqVal G i)) *
              Polynomial.C (Real.sqrt (eigSqVal G i)) = Polynomial.C (eigSqVal G i) := by
            rw [← map_mul, Real.mul_self_sqrt (eigSqVal_pos G i).le]
          calc
            (Polynomial.X - Polynomial.C (Real.sqrt (eigSqVal G i))) *
                (Polynomial.X + Polynomial.C (Real.sqrt (eigSqVal G i)))
                = Polynomial.X ^ 2 -
                    Polynomial.C (Real.sqrt (eigSqVal G i)) *
                      Polynomial.C (Real.sqrt (eigSqVal G i)) := by ring
            _ = Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i) := by rw [hsq]

/-- Helper: sum of `2 * ℓ`-th powers of roots of `pseudoCharPolyPow G` for `1 ≤ ℓ`. -/
private theorem sum_roots_pow_pseudoCharPolyPow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((pseudoCharPolyPow G).roots.map fun a : ℝ ↦ (a : ℂ) ^ (2 * ℓ)).sum =
      ∑ i : EigSqIdx G,
        2 * (totalSignedEigMultiplicity G i : ℂ) * ((eigSqVal G i : ℂ)) ^ ℓ := by
  have hfactor : ∀ i : EigSqIdx G,
      Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i) =
        (Polynomial.X - Polynomial.C (Real.sqrt (eigSqVal G i))) *
          (Polynomial.X - Polynomial.C (-Real.sqrt (eigSqVal G i))) := fun i ↦ by
    rw [map_neg, sub_neg_eq_add]
    have hsq : Polynomial.C (Real.sqrt (eigSqVal G i)) *
        Polynomial.C (Real.sqrt (eigSqVal G i)) = Polynomial.C (eigSqVal G i) := by
      rw [← map_mul, Real.mul_self_sqrt (eigSqVal_pos G i).le]
    calc
      Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i)
          = Polynomial.X ^ 2 -
              Polynomial.C (Real.sqrt (eigSqVal G i)) *
                Polynomial.C (Real.sqrt (eigSqVal G i)) := by rw [hsq]
      _ = (Polynomial.X - Polynomial.C (Real.sqrt (eigSqVal G i))) *
            (Polynomial.X + Polynomial.C (Real.sqrt (eigSqVal G i))) := by ring
  have hmonic_fac : ∀ i : EigSqIdx G,
      ((Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i)) ^
        (totalSignedEigMultiplicity G i)).Monic := fun i ↦ by
    rw [hfactor i]
    exact ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).pow _
  have hprod_ne : (∏ i : EigSqIdx G, (Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i)) ^
      (totalSignedEigMultiplicity G i)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hmonic_fac i).ne_zero
  have hX_ne : (Polynomial.X : ℝ[X]) ^ (totalSignedZeroMultiplicity G) ≠ 0 :=
    (Polynomial.monic_X.pow _).ne_zero
  rw [pseudoCharPolyPow_def, Polynomial.roots_mul (mul_ne_zero hX_ne hprod_ne),
    Polynomial.roots_prod _ _ hprod_ne, Multiset.map_add, Multiset.sum_add,
    Multiset.map_bind, Multiset.sum_bind, ← Finset.sum_eq_multiset_sum]
  have hzero : (((Polynomial.X : ℝ[X]) ^ (totalSignedZeroMultiplicity G)).roots.map
      fun a : ℝ ↦ (a : ℂ) ^ (2 * ℓ)).sum = 0 := by
    rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.sum_nsmul, Multiset.sum_singleton, Complex.ofReal_zero,
      zero_pow (by omega : 2 * ℓ ≠ 0), smul_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.roots_pow, hfactor i,
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.map_nsmul, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton,
    Multiset.sum_nsmul, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton,
    nsmul_eq_mul]
  have hsqC : ((Real.sqrt (eigSqVal G i) : ℂ)) ^ (2 * ℓ) = ((eigSqVal G i : ℂ)) ^ ℓ := by
    rw [pow_mul]
    congr 1
    rw [← Complex.ofReal_pow, Real.sq_sqrt (eigSqVal_pos G i).le]
  have hnegC : ((-Real.sqrt (eigSqVal G i) : ℝ) : ℂ) ^ (2 * ℓ) = ((eigSqVal G i : ℂ)) ^ ℓ := by
    rw [Complex.ofReal_neg, pow_mul, neg_sq, ← pow_mul, hsqC]
  rw [hsqC, hnegC]
  ring

/-- For every `1 ≤ ℓ`, `P_{2ℓ}(G)` equals
`∑ i, 2 * avgSignedEigMultiplicity G i * (eigSqVal G i)^ℓ`. -/
private theorem parityClosedWalkCount_eq_sum_avgSignedEigMultiplicity {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (parityClosedWalkCount G (2 * ℓ) : ℝ) =
      ∑ i : EigSqIdx G, 2 * avgSignedEigMultiplicity G i * (eigSqVal G i) ^ ℓ := by
  have hprod_ne : (∏ π : EdgeSign G, signedCharpoly ℝ G π) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun π _ ↦ (monic_signedCharpoly ℝ G π).ne_zero
  have hC : ((2 : ℂ) ^ #G.edgeFinset) * (parityClosedWalkCount G (2 * ℓ) : ℂ) =
      ∑ i : EigSqIdx G,
        2 * (totalSignedEigMultiplicity G i : ℂ) * ((eigSqVal G i : ℂ)) ^ ℓ := by
    calc
      ((2 : ℂ) ^ #G.edgeFinset) * (parityClosedWalkCount G (2 * ℓ) : ℂ)
          = ∑ π : EdgeSign G, signedSpectralMoment G π (2 * ℓ) := by
              rw [parityClosedWalkCount_eq_avg_signedSpectralMoment G (2 * ℓ), ← mul_assoc,
                ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow, one_mul]
      _ = ∑ π : EdgeSign G,
            ((signedCharpoly ℝ G π).roots.map fun a : ℝ ↦ (a : ℂ) ^ (2 * ℓ)).sum := by
              refine Finset.sum_congr rfl fun π _ ↦ ?_
              rw [signedSpectralMoment_eq_sum_eigenvalues_pow, roots_signedCharpoly_real,
                Multiset.map_map]
              rfl
      _ = ((∏ π : EdgeSign G, signedCharpoly ℝ G π).roots.map
            fun a : ℝ ↦ (a : ℂ) ^ (2 * ℓ)).sum := by
              rw [Polynomial.roots_prod _ _ hprod_ne, Multiset.map_bind, Multiset.sum_bind,
                ← Finset.sum_eq_multiset_sum]
      _ = ((pseudoCharPolyPow G).roots.map fun a : ℝ ↦ (a : ℂ) ^ (2 * ℓ)).sum := by
              rw [pseudoCharPolyPow_eq_prod_signedCharpoly]
      _ = ∑ i : EigSqIdx G,
            2 * (totalSignedEigMultiplicity G i : ℂ) * ((eigSqVal G i : ℂ)) ^ ℓ :=
              sum_roots_pow_pseudoCharPolyPow G hℓ
  have hR : (2 : ℝ) ^ #G.edgeFinset * (parityClosedWalkCount G (2 * ℓ) : ℝ) =
      ∑ i : EigSqIdx G, 2 * (totalSignedEigMultiplicity G i : ℝ) * (eigSqVal G i) ^ ℓ := by
    exact_mod_cast hC
  have h2ne : (2 : ℝ) ^ #G.edgeFinset ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (parityClosedWalkCount G (2 * ℓ) : ℝ)
        = ((2 : ℝ) ^ #G.edgeFinset * (parityClosedWalkCount G (2 * ℓ) : ℝ)) /
            (2 : ℝ) ^ #G.edgeFinset := by field_simp [h2ne]
    _ = (∑ i : EigSqIdx G, 2 * (totalSignedEigMultiplicity G i : ℝ) * (eigSqVal G i) ^ ℓ) /
          (2 : ℝ) ^ #G.edgeFinset := by rw [hR]
    _ = ∑ i : EigSqIdx G, 2 * avgSignedEigMultiplicity G i * (eigSqVal G i) ^ ℓ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [avgSignedEigMultiplicity_def]
          ring

/-- The Section 5 multiplicity vector `μ(2)` coincides with the average signed eigenvalue
multiplicity vector $\overline{\mu}$ (Theorem 6.2). -/
theorem pseudoMult_eq_avgSignedEigMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    pseudoMult G = avgSignedEigMultiplicity G := by
  have hM : eigSqMatrix G *ᵥ pseudoMult G = eigSqMatrix G *ᵥ avgSignedEigMultiplicity G := by
    ext r
    have h1 := two_smul_eigSqMatrix_mulVec_pseudoMult G r
    have h2 := parityClosedWalkCount_eq_sum_avgSignedEigMultiplicity G (ℓ := (r : ℕ) + 1)
      (Nat.succ_pos _)
    have h3 : 2 * (eigSqMatrix G *ᵥ avgSignedEigMultiplicity G) r =
        (parityClosedWalkCount G (2 * ((r : ℕ) + 1)) : ℝ) := by
      rw [h2, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eigSqMatrix_apply]
      ring
    linarith
  have hinv := congrArg ((eigSqMatrix G)⁻¹ *ᵥ ·) hM
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_eigSqMatrix G),
    Matrix.one_mulVec, Matrix.one_mulVec] at hinv

/-- Degree identity: `totalSignedZeroMultiplicity G + 2 * ∑ i, totalSignedEigMultiplicity G i =
|V| * 2^|E|`. -/
private theorem totalSignedZeroMultiplicity_add_two_mul_sum {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalSignedZeroMultiplicity G + 2 * ∑ i : EigSqIdx G, totalSignedEigMultiplicity G i =
      Fintype.card V * 2 ^ #G.edgeFinset := by
  have hdeg := congrArg Polynomial.natDegree (pseudoCharPolyPow_eq_prod_signedCharpoly G)
  have hmonic_fac : ∀ i : EigSqIdx G,
      ((Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i)) ^
        (totalSignedEigMultiplicity G i)).Monic := fun i ↦ by
    have h2 : (Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i) : ℝ[X]).Monic := by
      refine (Polynomial.monic_X_pow (R := ℝ) 2).sub_of_left ?_
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by decide)
    exact h2.pow _
  have hmonic_prod : (∏ i : EigSqIdx G, (Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i)) ^
      (totalSignedEigMultiplicity G i)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hmonic_fac i
  have hdeg_lhs : (pseudoCharPolyPow G).natDegree =
      totalSignedZeroMultiplicity G + 2 * ∑ i : EigSqIdx G, totalSignedEigMultiplicity G i := by
    rw [pseudoCharPolyPow_def,
      Polynomial.natDegree_mul (Polynomial.monic_X.pow _).ne_zero hmonic_prod.ne_zero,
      Polynomial.natDegree_X_pow,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ hmonic_fac i, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2deg : (Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i) : ℝ[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_pow, h2deg, mul_comm]
  have hdeg_rhs : (∏ π : EdgeSign G, signedCharpoly ℝ G π).natDegree =
      Fintype.card V * 2 ^ #G.edgeFinset := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun π _ ↦ monic_signedCharpoly ℝ G π]
    simp_rw [natDegree_signedCharpoly ℝ G]
    rw [Finset.sum_const, Finset.card_univ, fintypeCard_edgeSign G, smul_eq_mul, mul_comm]
  omega

/-- The Section 5 zero multiplicity `μ_0(2)` coincides with the average multiplicity of `0` over
all signed graphs on `G` (Theorem 6.2). -/
theorem pseudoZeroMult_eq_avgSignedZeroMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    pseudoZeroMult G = avgSignedZeroMultiplicity G := by
  rw [pseudoZeroMult_eq, avgSignedZeroMultiplicity_def, pseudoMult_eq_avgSignedEigMultiplicity]
  simp_rw [avgSignedEigMultiplicity_def]
  rw [← Finset.sum_div]
  have hdeg : (totalSignedZeroMultiplicity G : ℝ) +
      2 * (∑ i : EigSqIdx G, (totalSignedEigMultiplicity G i : ℝ)) =
      (Fintype.card V : ℝ) * (2 : ℝ) ^ #G.edgeFinset := by
    have h := totalSignedZeroMultiplicity_add_two_mul_sum G
    exact_mod_cast h
  have h2ne : (2 : ℝ) ^ #G.edgeFinset ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h2ne]
  linarith

/-! ### 3. Spectral Radius Bounds and Pointwise Geometric Mean (Theorem 6.2) -/

/-- For any subgraph `H` of `G` and any edge signing `π` on `H.coe`, the signed spectral radius
of `(H.coe, π)` is at most `G.adjSpectralRadius`. -/
theorem signedSpectralRadius_le_adjSpectralRadius_of_subgraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph) [Fintype H.verts]
    (π : EdgeSign H.coe) :
    signedSpectralRadius H.coe π ≤ G.adjSpectralRadius := by
  classical
  have houter : ∀ f : V → ℝ, (∀ v ∉ H.verts, f v = 0) →
      (∑ v : V, f v) = ∑ u : H.verts, f u.1 := by
    intro f hf
    have hsub : ∑ v : V, f v =
        ∑ v ∈ Finset.univ.filter fun v : V ↦ v ∈ H.verts, f v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦
        hf v (by simpa using hv)
    rw [hsub, ← Finset.sum_coe_sort]
    refine Finset.sum_equiv
      { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
        invFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } (fun _ ↦ by simp) fun _ _ ↦ rfl
  by_cases hne : Nonempty H.verts
  · have hmax : ∀ π' : EdgeSign H.coe,
        (isSymm_signedAdjMatrix ℝ H.coe π').maxEigenvalue ≤ G.adjSpectralRadius := by
      intro π'
      have hsym := isSymm_signedAdjMatrix ℝ H.coe π'
      obtain ⟨x, hxx, hx_eig⟩ := hsym.exists_unit_eigenvector_maxEigenvalue
      set y : V → ℝ := fun v ↦ if hv : v ∈ H.verts then |x ⟨v, hv⟩| else 0
      have hyy : y ⬝ᵥ y = 1 := by
        rw [← hxx]
        change ∑ v : V, y v * y v = ∑ u : H.verts, x u * x u
        rw [houter (fun v ↦ y v * y v) (fun v hv ↦ by simp [y, hv])]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [y, u.2, ↓reduceDIte]
        rw [← sq, sq_abs, sq]
      have hy_ne : y ≠ 0 := by
        intro h0
        rw [h0, dotProduct_zero] at hyy
        norm_num at hyy
      have hquad : hsym.maxEigenvalue * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
        have h1 : hsym.maxEigenvalue * (y ⬝ᵥ y) = x ⬝ᵥ (signedAdjMatrix ℝ H.coe π' *ᵥ x) := by
          rw [hyy, mul_one, hx_eig, dotProduct_smul, smul_eq_mul, hxx, mul_one]
        rw [h1]
        have h2 : x ⬝ᵥ (signedAdjMatrix ℝ H.coe π' *ᵥ x) ≤
            ∑ u : H.verts, ∑ v : H.verts,
              |x u| * (G.adjMatrix ℝ u.1 v.1 * |x v|) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          have hentry : |signedAdjMatrix ℝ H.coe π' u v| ≤ G.adjMatrix ℝ u.1 v.1 := by
            by_cases hadj : H.coe.Adj u v
            · rw [signedAdjMatrix_apply_of_adj ℝ H.coe π' hadj]
              have hGadj : G.Adj u.1 v.1 := H.adj_sub hadj
              simp only [SimpleGraph.adjMatrix_apply, hGadj, ↓reduceIte]
              rcases Int.units_eq_one_or (π' ⟨s(u, v), H.coe.mem_edgeSet.mpr hadj⟩) with h | h <;>
                simp [h]
            · rw [signedAdjMatrix_apply_of_not_adj ℝ H.coe π' hadj, abs_zero]
              by_cases hGadj : G.Adj u.1 v.1 <;> simp [hGadj]
          calc
            x u * (signedAdjMatrix ℝ H.coe π' u v * x v)
                ≤ |x u * (signedAdjMatrix ℝ H.coe π' u v * x v)| := le_abs_self _
            _ = (|x u| * |x v|) * |signedAdjMatrix ℝ H.coe π' u v| := by
                  rw [abs_mul, abs_mul]; ring
            _ ≤ (|x u| * |x v|) * G.adjMatrix ℝ u.1 v.1 :=
                  mul_le_mul_of_nonneg_left hentry (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = |x u| * (G.adjMatrix ℝ u.1 v.1 * |x v|) := by ring
        have h3 : (∑ u : H.verts, ∑ v : H.verts, |x u| * (G.adjMatrix ℝ u.1 v.1 * |x v|)) =
            y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [houter (fun u ↦ ∑ v : V, y u * (G.adjMatrix ℝ u v * y v)) (fun u hu ↦ by
            simp [y, hu])]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [houter (fun v ↦ y u.1 * (G.adjMatrix ℝ u.1 v * y v)) (fun v hv ↦ by
            simp [y, hv])]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp [y, u.2, v.2]
        exact h2.trans_eq h3
      exact SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hy_ne hquad
    rw [signedSpectralRadius_eq_max_maxEigenvalue_opp]
    exact max_le (hmax π) (hmax (oppSign π))
  · have : IsEmpty H.verts := not_nonempty_iff.mp hne
    rw [signedSpectralRadius_def, Matrix.realSpectralRadius_isEmpty]
    exact G.adjSpectralRadius_nonneg

/-- For any finite simple graph `G` (not necessarily connected) and any edge signing `π`,
`signedSpectralRadius G π ≤ G.adjSpectralRadius`. -/
theorem signedSpectralRadius_le_adjSpectralRadius' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : EdgeSign G) :
    signedSpectralRadius G π ≤ G.adjSpectralRadius := by
  classical
  obtain ⟨πH, hcp⟩ := exists_topSubgraph_signedCharpoly_eq G π
  by_cases hV : Nonempty V
  · have hsym := isSymm_signedAdjMatrix ℝ G π
    rw [signedSpectralRadius_def, hsym.realSpectralRadius_eq_max_abs_eigenvalues]
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    set k : Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm v
    have hev : (Matrix.isHermitian_iff_isSymm.mpr hsym).eigenvalues v =
        signedAdjEigenvalues G π k := by
      simp [signedAdjEigenvalues_def, Matrix.IsHermitian.eigenvalues, k]
    rw [hev]
    have hmem : signedAdjEigenvalues G π k ∈ (signedCharpoly ℝ (⊤ : G.Subgraph).coe πH).roots := by
      rw [hcp, roots_signedCharpoly_real]
      exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
    rw [roots_signedCharpoly_real, Multiset.mem_map] at hmem
    rcases hmem with ⟨j, _, hj⟩
    rw [← hj]
    exact (abs_signedAdjEigenvalues_le_signedSpectralRadius (⊤ : G.Subgraph).coe πH j).trans
      (signedSpectralRadius_le_adjSpectralRadius_of_subgraph G ⊤ πH)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [signedSpectralRadius_def, Matrix.realSpectralRadius_isEmpty]
    exact G.adjSpectralRadius_nonneg

/-- Every squared signed-subgraph eigenvalue `eigSqVal G i` is at most `G.adjSpectralRadius ^ 2`.
-/
theorem eigSqVal_le_adjSpectralRadius_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : EigSqIdx G) :
    eigSqVal G i ≤ G.adjSpectralRadius ^ 2 := by
  rcases (mem_signedSubgraphSqEigenvalues_iff G (eigSqVal G i)).mp (eigSqVal_mem G i) with
    ⟨H, instH, π, j, _, hj⟩
  rw [← hj, ← sq_abs]
  have hle : |signedAdjEigenvalues H.coe π j| ≤ G.adjSpectralRadius :=
    (abs_signedAdjEigenvalues_le_signedSpectralRadius H.coe π j).trans
      (signedSpectralRadius_le_adjSpectralRadius_of_subgraph G H π)
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- For every `x ≥ G.adjSpectralRadius` and every edge signing `π`, `(signedCharpoly ℝ G π).eval x`
is nonnegative. -/
theorem signedCharpoly_eval_nonneg_of_ge_adjSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : EdgeSign G) {x : ℝ}
    (hx : G.adjSpectralRadius ≤ x) :
    0 ≤ (signedCharpoly ℝ G π).eval x := by
  rw [signedCharpoly_real_eq_prod, Polynomial.eval_prod]
  refine Finset.prod_nonneg fun k _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_nonneg]
  exact (le_abs_self _).trans
    ((abs_signedAdjEigenvalues_le_signedSpectralRadius G π k).trans
      ((signedSpectralRadius_le_adjSpectralRadius' G π).trans hx))

/-- Helper: real power distributes over a finite product of nonnegative reals. -/
private theorem finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For `x ≥ G.adjSpectralRadius`, `pseudoCharFun G x` equals
`((pseudoCharPolyPow G).eval x) ^ ((2 : ℝ)⁻¹ ^ #G.edgeFinset)`. -/
theorem pseudoCharFun_eq_rpow_pseudoCharPolyPow_of_ge_spectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : ℝ}
    (hx : G.adjSpectralRadius ≤ x) :
    pseudoCharFun G x = ((pseudoCharPolyPow G).eval x) ^ ((2 : ℝ)⁻¹ ^ #G.edgeFinset) := by
  have hx0 : 0 ≤ x := G.adjSpectralRadius_nonneg.trans hx
  have hsq : ∀ i : EigSqIdx G, 0 ≤ x ^ 2 - eigSqVal G i := fun i ↦ by
    have h1 := eigSqVal_le_adjSpectralRadius_sq G i
    have h2 : G.adjSpectralRadius ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ G.adjSpectralRadius_nonneg hx 2
    linarith
  rw [pseudoCharFun_apply, pseudoZeroMult_eq_avgSignedZeroMultiplicity,
    avgSignedZeroMultiplicity_def, pseudoMult_eq_avgSignedEigMultiplicity]
  simp_rw [avgSignedEigMultiplicity_def]
  have hdiv : ∀ n : ℕ, (n : ℝ) / (2 : ℝ) ^ #G.edgeFinset =
      (n : ℝ) * ((2 : ℝ)⁻¹ ^ #G.edgeFinset) := fun n ↦ by
    rw [div_eq_mul_inv, inv_pow]
  rw [hdiv, Real.rpow_natCast_mul hx0]
  have hprod : ∏ i : EigSqIdx G,
        (x ^ 2 - eigSqVal G i) ^ ((totalSignedEigMultiplicity G i : ℝ) / (2 : ℝ) ^ #G.edgeFinset) =
      (∏ i : EigSqIdx G, (x ^ 2 - eigSqVal G i) ^ (totalSignedEigMultiplicity G i)) ^
        ((2 : ℝ)⁻¹ ^ #G.edgeFinset) := by
    rw [finset_prod_rpow_nonneg _ _ fun i _ ↦ pow_nonneg (hsq i) _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hdiv, Real.rpow_natCast_mul (hsq i)]
  rw [hprod, ← Real.mul_rpow (pow_nonneg hx0 _)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hsq i) _)]
  congr 1
  rw [pseudoCharPolyPow_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Pointwise geometric mean identity (Theorem 6.2): for every `x ≥ G.adjSpectralRadius`,
`pseudoCharFun G x = signedGeomMean G x`. -/
theorem pseudoCharFun_eq_signedGeomMean_of_ge_spectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : ℝ}
    (hx : G.adjSpectralRadius ≤ x) :
    pseudoCharFun G x = signedGeomMean G x := by
  rw [pseudoCharFun_eq_rpow_pseudoCharPolyPow_of_ge_spectralRadius G hx,
    pseudoCharPolyPow_eq_prod_signedCharpoly, Polynomial.eval_prod,
    finset_prod_rpow_nonneg _ _ fun π _ ↦ signedCharpoly_eval_nonneg_of_ge_adjSpectralRadius G π hx,
    signedGeomMean_apply]

private lemma spectralRadius_sq_mem_signedSubgraphSqEigenvalues {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hρ_pos : 0 < G.adjSpectralRadius) :
    G.adjSpectralRadius ^ 2 ∈ signedSubgraphSqEigenvalues G := by
  have hroot : (signedCharpoly ℝ G (posSign G)).IsRoot G.adjSpectralRadius :=
    (isRoot_signedCharpoly_adjSpectralRadius_iff hconn (posSign G)).mpr
      (IsSwitchingEquiv.refl (posSign G))
  have hmem_roots : G.adjSpectralRadius ∈ (signedCharpoly ℝ G (posSign G)).roots :=
    (Polynomial.mem_roots (monic_signedCharpoly ℝ G (posSign G)).ne_zero).mpr hroot
  rw [roots_signedCharpoly_real, Multiset.mem_map] at hmem_roots
  rcases hmem_roots with ⟨k₀, -, hk₀⟩
  rw [← hk₀]
  exact signedAdjEigenvalues_sq_mem_signedSubgraphSqEigenvalues G (posSign G) k₀
    (by rw [hk₀]; exact hρ_pos.ne')

/-- Sharpness of the domain `x ≥ G.adjSpectralRadius` for the real fractional-power identity in
Theorem 6.2: on `K_3 = ⊤ : SimpleGraph (Fin 3)` at `x = 0 < ρ(K_3) = 2`,
`pseudoCharFun K_3 0 = 0 ≠ signedGeomMean K_3 0`. -/
theorem pseudoCharFun_triangle_zero_ne_signedGeomMean :
    let G : SimpleGraph (Fin 3) := ⊤
    0 < G.adjSpectralRadius ∧
      pseudoCharFun G 0 = 0 ∧
      signedGeomMean G 0 ≠ 0 ∧
      pseudoCharFun G 0 ≠ signedGeomMean G 0 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hconn : G.Connected := SimpleGraph.connected_top
  have hρ : G.adjSpectralRadius = 2 := by
    rw [SimpleGraph.adjSpectralRadius_top]
    norm_num
  have hρ_pos : 0 < G.adjSpectralRadius := by rw [hρ]; norm_num
  have hsq_mem : (4 : ℝ) ∈ signedSubgraphSqEigenvalues G := by
    have hmem := spectralRadius_sq_mem_signedSubgraphSqEigenvalues hconn hρ_pos
    rw [hρ] at hmem
    norm_num at hmem
    exact hmem
  have hrange : Set.range (eigSqVal G) = (signedSubgraphSqEigenvalues G : Set ℝ) := by
    rw [eigSqVal_def]
    exact Finset.range_orderEmbOfFin _ rfl
  have h4_range : (4 : ℝ) ∈ Set.range (eigSqVal G) := by
    rw [hrange]
    exact hsq_mem
  rcases h4_range with ⟨i₀, hi₀_val⟩
  have hcardE : #G.edgeFinset = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have hsqrt : Real.sqrt (eigSqVal G i₀) = G.adjSpectralRadius := by
    rw [hi₀_val, hρ, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have htot : totalSignedEigMultiplicity G i₀ = 4 := by
    classical
    rw [totalSignedEigMultiplicity_def]
    simp_rw [hsqrt, rootMultiplicity_signedCharpoly_adjSpectralRadius hconn]
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    rw [← Fintype.card_subtype (fun π : EdgeSign G ↦ IsSwitchingEquiv G (posSign G) π),
      card_balancedSign_of_connected hconn]
    norm_num
  have hmult : pseudoMult G i₀ = (1 : ℝ) / 2 := by
    rw [pseudoMult_eq_avgSignedEigMultiplicity, avgSignedEigMultiplicity_def, htot, hcardE]
    norm_num
  have hzero : pseudoCharFun G 0 = 0 := by
    rw [pseudoCharFun_apply]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
    rw [hi₀_val, hmult, zero_pow (by norm_num), zero_sub,
      Real.rpow_def_of_neg (by norm_num : (-4 : ℝ) < 0),
      show ((1 : ℝ) / 2) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
  have hne : signedGeomMean G 0 ≠ 0 := by
    rw [signedGeomMean_apply, Finset.prod_ne_zero_iff]
    intro π _
    have heval : (signedCharpoly ℝ G π).eval 0 =
        -2 * ((signedAdjMatrix ℝ G π 0 1) * (signedAdjMatrix ℝ G π 1 2) *
          (signedAdjMatrix ℝ G π 0 2)) := by
      rw [signedCharpoly_def, Matrix.charpoly, Matrix.det_fin_three]
      have hsym10 : signedAdjMatrix ℝ G π 1 0 = signedAdjMatrix ℝ G π 0 1 := by
        simpa using ((isSymm_signedAdjMatrix ℝ G π).apply 1 0).symm
      have hsym20 : signedAdjMatrix ℝ G π 2 0 = signedAdjMatrix ℝ G π 0 2 := by
        simpa using ((isSymm_signedAdjMatrix ℝ G π).apply 2 0).symm
      have hsym21 : signedAdjMatrix ℝ G π 2 1 = signedAdjMatrix ℝ G π 1 2 := by
        simpa using ((isSymm_signedAdjMatrix ℝ G π).apply 2 1).symm
      have hdiag0 : signedAdjMatrix ℝ G π 0 0 = 0 := signedAdjMatrix_diag ℝ G π 0
      have hdiag1 : signedAdjMatrix ℝ G π 1 1 = 0 := signedAdjMatrix_diag ℝ G π 1
      have hdiag2 : signedAdjMatrix ℝ G π 2 2 = 0 := signedAdjMatrix_diag ℝ G π 2
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_neg, Matrix.charmatrix_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
        Polynomial.eval_X, Polynomial.eval_C, hdiag0, hdiag1, hdiag2, hsym10, hsym20, hsym21,
        sub_zero]
      ring
    have hunit : ∀ u v : Fin 3, u ≠ v →
        signedAdjMatrix ℝ G π u v = 1 ∨ signedAdjMatrix ℝ G π u v = -1 := by
      intro u v huv
      have hadj : G.Adj u v := huv
      rw [signedAdjMatrix_apply_of_adj ℝ G π hadj]
      rcases Int.units_eq_one_or (π ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩) with h | h <;>
        simp [h]
    have hexp : ((2 : ℝ)⁻¹ ^ (3 : ℕ)) = 1 / 8 := by norm_num
    have hpos2 : (2 : ℝ) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hneg2 : (-2 : ℝ) ^ (1 / 8 : ℝ) ≠ 0 := by
      rw [Real.rpow_def_of_neg (by norm_num : (-2 : ℝ) < 0)]
      refine mul_ne_zero (Real.exp_pos _).ne' (Real.cos_pos_of_mem_Ioo ?_).ne'
      rw [Set.mem_Ioo]
      constructor <;> linarith [Real.pi_pos]
    rcases hunit 0 1 (by decide) with h01 | h01 <;>
      rcases hunit 1 2 (by decide) with h12 | h12 <;>
      rcases hunit 0 2 (by decide) with h02 | h02 <;>
      simp only [heval, h01, h12, h02, hcardE, hexp] <;>
      norm_num [hpos2, hneg2]
  exact ⟨hρ_pos, hzero, hne, by rw [hzero]; exact hne.symm⟩

/-! ### 4. Forest Characterization (Theorem 6.2) -/

/-- Build a graph walk `G.Walk (f 0) (f (Fin.last d))` of length `d` from an adjacent vertex
sequence. -/
private def toWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {d : ℕ} (f : Fin (d + 1) → V),
      (∀ t : Fin d, G.Adj (f t.castSucc) (f t.succ)) → G.Walk (f 0) (f (Fin.last d))
  | 0, _, _ => SimpleGraph.Walk.nil
  | _ + 1, f, hadj =>
      SimpleGraph.Walk.cons (show G.Adj (f 0) (f (0 : Fin _).succ) from hadj 0)
        (toWalk (fun i ↦ f i.succ) (fun t ↦ hadj t.succ))

private theorem length_toWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {d : ℕ} (f : Fin (d + 1) → V) (hadj : ∀ t : Fin d, G.Adj (f t.castSucc) (f t.succ)),
      (toWalk f hadj).length = d
  | 0, _, _ => rfl
  | _ + 1, f, hadj => by
      rw [toWalk, SimpleGraph.Walk.length_cons,
        length_toWalk (fun i ↦ f i.succ) (fun t ↦ hadj t.succ)]

private theorem getVert_toWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {d : ℕ} (f : Fin (d + 1) → V) (hadj : ∀ t : Fin d, G.Adj (f t.castSucc) (f t.succ))
      (i : Fin (d + 1)),
      (toWalk f hadj).getVert i.1 = f i
  | 0, f, _, i => by
      rw [Fin.eq_zero i]
      rfl
  | _ + 1, f, hadj, i => by
      refine Fin.cases rfl (fun j ↦ ?_) i
      rw [toWalk, Fin.val_succ, SimpleGraph.Walk.getVert_cons_succ,
        getVert_toWalk (fun k ↦ f k.succ) (fun t ↦ hadj t.succ) j]

private theorem toWalk_getVert {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h0 : p.getVert (0 : Fin (p.length + 1)).1 = u)
    (hl : p.getVert (Fin.last p.length).1 = v) :
    (toWalk (fun i : Fin (p.length + 1) ↦ p.getVert i.1)
        (fun t : Fin p.length ↦ p.adj_getVert_succ t.isLt)).copy h0 hl = p := by
  apply SimpleGraph.Walk.ext_support
  refine List.ext_getElem ?_ ?_
  · rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support,
      SimpleGraph.Walk.length_copy, length_toWalk]
  · intro i _ hi2
    have hi : i < p.length + 1 := by
      simpa [SimpleGraph.Walk.length_support] using hi2
    have hle : i ≤ p.length := Nat.lt_succ_iff.mp hi
    have hle' : i ≤ ((toWalk (fun i : Fin (p.length + 1) ↦ p.getVert i.1)
        (fun t : Fin p.length ↦ p.adj_getVert_succ t.isLt)).copy h0 hl).length := by
      rw [SimpleGraph.Walk.length_copy, length_toWalk]
      exact hle
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ hle',
      ← SimpleGraph.Walk.getVert_eq_support_getElem _ hle, SimpleGraph.Walk.getVert_copy]
    exact getVert_toWalk (fun k : Fin (p.length + 1) ↦ p.getVert k.1)
      (fun t : Fin p.length ↦ p.adj_getVert_succ t.isLt) ⟨i, hi⟩

/-- Bijection between `ClosedWalkOfLength G d` and closed `SimpleGraph.Walk`s of length `d`. -/
private def closedWalkOfLengthEquiv {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    ClosedWalkOfLength G d ≃ Σ u : V, { p : G.Walk u u // p.length = d } where
  toFun w :=
    ⟨w.1 0, ⟨(toWalk w.1 w.2.2).copy rfl w.2.1.symm, by
      rw [SimpleGraph.Walk.length_copy, length_toWalk]⟩⟩
  invFun := fun ⟨u, ⟨p, hp⟩⟩ ↦
    ⟨fun i ↦ p.getVert i.1,
      by
        change p.getVert 0 = p.getVert d
        have h0 : p.getVert 0 = u := SimpleGraph.Walk.getVert_zero p
        have hd : p.getVert d = u := by
          rw [← hp]
          exact SimpleGraph.Walk.getVert_length p
        exact h0.trans hd.symm,
      fun t ↦ p.adj_getVert_succ (by rw [hp]; exact t.isLt)⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    simp only [SimpleGraph.Walk.getVert_copy]
    exact getVert_toWalk w.1 w.2.2 i
  right_inv := fun ⟨u, ⟨p, hp⟩⟩ ↦ by
    subst hp
    cases p with
    | nil => rfl
    | cons huv q =>
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        exact toWalk_getVert (SimpleGraph.Walk.cons huv q) rfl
          (SimpleGraph.Walk.getVert_length (SimpleGraph.Walk.cons huv q))

/-- Edge list of a walk equals the list of pairs of consecutive `getVert` values. -/
private theorem walk_edges_eq_ofFn {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v),
      p.edges = List.ofFn fun t : Fin p.length ↦ s(p.getVert t.1, p.getVert (t.1 + 1))
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
      simp [SimpleGraph.Walk.edges_cons, walk_edges_eq_ofFn q, List.ofFn_succ]

/-- For a cycle `c : G.Walk v v`, the corresponding `ClosedWalkOfLength G c.length` is not
parity-closed. -/
private theorem not_isParityClosedWalk_of_isCycle {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    ¬ IsParityClosedWalk ((closedWalkOfLengthEquiv G c.length).symm ⟨v, ⟨c, rfl⟩⟩) := by
  classical
  intro hp
  have hpos : 0 < c.length := lt_of_lt_of_le (by decide : 0 < 3) hc.three_le_length
  let t0 : Fin c.length := ⟨0, hpos⟩
  let e0 : Sym2 V := s(c.getVert 0, c.getVert 1)
  have hcount : walkEdgeCount ((closedWalkOfLengthEquiv G c.length).symm ⟨v, ⟨c, rfl⟩⟩) e0 = 1 := by
    rw [walkEdgeCount_def]
    have hfilt : (Finset.univ.filter fun t : Fin c.length ↦
        s(c.getVert t.1, c.getVert (t.1 + 1)) = e0) = {t0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ht
        have hnodup := hc.edges_nodup
        rw [walk_edges_eq_ofFn c, List.nodup_ofFn] at hnodup
        exact hnodup ht
      · rintro rfl; rfl
    change #(Finset.univ.filter fun t : Fin c.length ↦
      s(c.getVert t.1, c.getVert (t.1 + 1)) = e0) = 1
    rw [hfilt, Finset.card_singleton]
  have hev := isParityClosedWalk_iff.mp hp e0
  rw [hcount] at hev
  exact (by decide : ¬ Even 1) hev

/-- Forest characterization (polynomial form, Theorem 6.2):
`pseudoCharPolyPow G = (signedCharpoly ℝ G (posSign G)) ^ (2 ^ #G.edgeFinset) ↔ G.IsAcyclic`. -/
theorem pseudoCharPolyPow_eq_charpoly_pow_iff_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    pseudoCharPolyPow G = (signedCharpoly ℝ G (posSign G)) ^ (2 ^ #G.edgeFinset) ↔
      G.IsAcyclic := by
  constructor
  · intro heq
    rw [pseudoCharPolyPow_eq_prod_signedCharpoly] at heq
    have hwalk : ∀ d : ℕ, parityClosedWalkCount G d = Fintype.card (ClosedWalkOfLength G d) := by
      intro d
      have hprod_ne : (∏ π : EdgeSign G, signedCharpoly ℝ G π) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun π _ ↦ (monic_signedCharpoly ℝ G π).ne_zero
      have hC : ((2 : ℂ) ^ #G.edgeFinset) * (parityClosedWalkCount G d : ℂ) =
          ((2 : ℂ) ^ #G.edgeFinset) * signedSpectralMoment G (posSign G) d := by
        calc
          ((2 : ℂ) ^ #G.edgeFinset) * (parityClosedWalkCount G d : ℂ)
              = ∑ π : EdgeSign G, signedSpectralMoment G π d := by
                  rw [parityClosedWalkCount_eq_avg_signedSpectralMoment G d, ← mul_assoc,
                    ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow, one_mul]
          _ = ((∏ π : EdgeSign G, signedCharpoly ℝ G π).roots.map
                fun a : ℝ ↦ (a : ℂ) ^ d).sum := by
                  rw [Polynomial.roots_prod _ _ hprod_ne, Multiset.map_bind, Multiset.sum_bind,
                    ← Finset.sum_eq_multiset_sum]
                  refine Finset.sum_congr rfl fun π _ ↦ ?_
                  rw [signedSpectralMoment_eq_sum_eigenvalues_pow, roots_signedCharpoly_real,
                    Multiset.map_map]
                  rfl
          _ = (((signedCharpoly ℝ G (posSign G)) ^ (2 ^ #G.edgeFinset)).roots.map
                fun a : ℝ ↦ (a : ℂ) ^ d).sum := by rw [heq]
          _ = ((2 : ℂ) ^ #G.edgeFinset) * signedSpectralMoment G (posSign G) d := by
                  rw [Polynomial.roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul,
                    nsmul_eq_mul, signedSpectralMoment_eq_sum_eigenvalues_pow,
                    roots_signedCharpoly_real, Multiset.map_map, Nat.cast_pow, Nat.cast_ofNat]
                  rfl
      have hmom : (parityClosedWalkCount G d : ℂ) = signedSpectralMoment G (posSign G) d :=
        mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)) hC
      have htr : signedSpectralMoment G (posSign G) d =
          (Fintype.card (ClosedWalkOfLength G d) : ℂ) := by
        classical
        rw [signedSpectralMoment_posSign, Matrix.trace]
        simp only [Matrix.diag, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
        rw [← Nat.cast_sum]
        congr 1
        rw [Fintype.card_congr (closedWalkOfLengthEquiv G d), Fintype.card_sigma]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact (Fintype.card_congr (Equiv.refl _)).symm
      exact_mod_cast hmom.trans htr
    intro v c hc
    classical
    have hlt : parityClosedWalkCount G c.length < Fintype.card (ClosedWalkOfLength G c.length) := by
      rw [parityClosedWalkCount_def, ← Finset.card_univ]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro hfull
      have hmem : (closedWalkOfLengthEquiv G c.length).symm ⟨v, ⟨c, rfl⟩⟩ ∈
          Finset.univ.filter fun w : ClosedWalkOfLength G c.length ↦ IsParityClosedWalk w := by
        rw [hfull]; exact Finset.mem_univ _
      exact not_isParityClosedWalk_of_isCycle hc (Finset.mem_filter.mp hmem).2
    exact absurd (hwalk c.length) (ne_of_lt hlt)
  · intro hG
    rw [pseudoCharPolyPow_eq_prod_signedCharpoly]
    have hconst : ∀ π : EdgeSign G, signedCharpoly ℝ G π = signedCharpoly ℝ G (posSign G) :=
      fun π ↦ (signedCharpoly_isSwitchingEquiv ℝ
        ((isBalancedSign_def G π).mp (isBalancedSign_of_isAcyclic hG π))).symm
    simp_rw [hconst]
    rw [Finset.prod_const, Finset.card_univ, fintypeCard_edgeSign G]

/-- When `G` is a forest, `pseudoCharFun G x = (signedCharpoly ℝ G (posSign G)).eval x` for all
`x : ℝ`. -/
theorem pseudoCharFun_eq_charpoly_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) (x : ℝ) :
    pseudoCharFun G x = (signedCharpoly ℝ G (posSign G)).eval x := by
  have hconst : ∀ π : EdgeSign G, signedCharpoly ℝ G π = signedCharpoly ℝ G (posSign G) :=
    fun π ↦ (signedCharpoly_isSwitchingEquiv ℝ
      ((isBalancedSign_def G π).mp (isBalancedSign_of_isAcyclic hG π))).symm
  have h2ne : (2 : ℝ) ^ #G.edgeFinset ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm0_tot : totalSignedZeroMultiplicity G =
      2 ^ #G.edgeFinset * (signedCharpoly ℝ G (posSign G)).rootMultiplicity 0 := by
    rw [totalSignedZeroMultiplicity_def]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, fintypeCard_edgeSign G, smul_eq_mul]
  have hmi_tot : ∀ i : EigSqIdx G, totalSignedEigMultiplicity G i =
      2 ^ #G.edgeFinset *
        (signedCharpoly ℝ G (posSign G)).rootMultiplicity (Real.sqrt (eigSqVal G i)) := fun i ↦ by
    rw [totalSignedEigMultiplicity_def]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, fintypeCard_edgeSign G, smul_eq_mul]
  have hm0 : pseudoZeroMult G =
      ((signedCharpoly ℝ G (posSign G)).rootMultiplicity 0 : ℝ) := by
    rw [pseudoZeroMult_eq_avgSignedZeroMultiplicity, avgSignedZeroMultiplicity_def, hm0_tot]
    push_cast
    field_simp [h2ne]
  have hmi : ∀ i : EigSqIdx G, pseudoMult G i =
      ((signedCharpoly ℝ G (posSign G)).rootMultiplicity (Real.sqrt (eigSqVal G i)) : ℝ) :=
    fun i ↦ by
      rw [pseudoMult_eq_avgSignedEigMultiplicity, avgSignedEigMultiplicity_def, hmi_tot i]
      push_cast
      field_simp [h2ne]
  let q : ℝ[X] :=
    Polynomial.X ^ ((signedCharpoly ℝ G (posSign G)).rootMultiplicity 0) *
      ∏ i : EigSqIdx G, (Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i)) ^
        ((signedCharpoly ℝ G (posSign G)).rootMultiplicity (Real.sqrt (eigSqVal G i)))
  have hq_pow : q ^ (2 ^ #G.edgeFinset) = pseudoCharPolyPow G := by
    rw [pseudoCharPolyPow_def, hm0_tot]
    simp_rw [hmi_tot]
    rw [mul_pow, ← Finset.prod_pow, ← pow_mul, mul_comm _ (2 ^ #G.edgeFinset)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hq_eq : q = signedCharpoly ℝ G (posSign G) := by
    have hpow : q ^ (2 ^ #G.edgeFinset) =
        (signedCharpoly ℝ G (posSign G)) ^ (2 ^ #G.edgeFinset) :=
      hq_pow.trans ((pseudoCharPolyPow_eq_charpoly_pow_iff_isAcyclic G).mpr hG)
    have hpow_ne : 2 ^ #G.edgeFinset ≠ 0 := pow_ne_zero _ (by norm_num)
    have h_eval_pos : ∀ y : ℝ, G.adjSpectralRadius ≤ y →
        q.eval y = (signedCharpoly ℝ G (posSign G)).eval y := by
      intro y hy
      have hy0 : 0 ≤ y := G.adjSpectralRadius_nonneg.trans hy
      have hq_nn : 0 ≤ q.eval y := by
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
        refine mul_nonneg (pow_nonneg hy0 _) (Finset.prod_nonneg fun i _ ↦ ?_)
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        refine pow_nonneg ?_ _
        have h1 := eigSqVal_le_adjSpectralRadius_sq G i
        have h2 : G.adjSpectralRadius ^ 2 ≤ y ^ 2 :=
          pow_le_pow_left₀ G.adjSpectralRadius_nonneg hy 2
        linarith
      have hp_nn : 0 ≤ (signedCharpoly ℝ G (posSign G)).eval y :=
        signedCharpoly_eval_nonneg_of_ge_adjSpectralRadius G (posSign G) hy
      have hev : (q.eval y) ^ (2 ^ #G.edgeFinset) =
          ((signedCharpoly ℝ G (posSign G)).eval y) ^ (2 ^ #G.edgeFinset) := by
        simpa only [Polynomial.eval_pow] using congrArg (Polynomial.eval y) hpow
      exact (pow_left_inj₀ hq_nn hp_nn hpow_ne).mp hev
    by_contra hne
    have hsub_ne : q - signedCharpoly ℝ G (posSign G) ≠ 0 := sub_ne_zero.mpr hne
    have hinf : (Set.Ici G.adjSpectralRadius).Infinite := Set.Ici_infinite _
    obtain ⟨y, hyIci, hyNot⟩ :=
      hinf.exists_notMem_finset (q - signedCharpoly ℝ G (posSign G)).roots.toFinset
    have hroot : y ∈ (q - signedCharpoly ℝ G (posSign G)).roots := by
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub,
        h_eval_pos y hyIci, sub_self]
    exact hyNot (Multiset.mem_toFinset.mpr hroot)
  have hq_eval : q.eval x = (signedCharpoly ℝ G (posSign G)).eval x :=
    congrArg (Polynomial.eval x) hq_eq
  rw [pseudoCharFun_apply, hm0, Real.rpow_natCast]
  simp_rw [hmi, Real.rpow_natCast]
  rw [← hq_eval, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Forest characterization (pointwise form, Theorem 6.2):
`pseudoCharFun G` agrees with the characteristic polynomial of `G` on `[ρ(G), ∞)` if and only if
`G` is a forest. -/
theorem pseudoCharFun_eq_charpoly_iff_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ x : ℝ, G.adjSpectralRadius ≤ x →
      pseudoCharFun G x = (signedCharpoly ℝ G (posSign G)).eval x) ↔ G.IsAcyclic := by
  constructor
  · intro h
    rw [← pseudoCharPolyPow_eq_charpoly_pow_iff_isAcyclic]
    have hev : ∀ x : ℝ, G.adjSpectralRadius ≤ x →
        (pseudoCharPolyPow G).eval x =
          ((signedCharpoly ℝ G (posSign G)) ^ (2 ^ #G.edgeFinset)).eval x := by
      intro x hx
      have hnn : 0 ≤ (pseudoCharPolyPow G).eval x := by
        rw [pseudoCharPolyPow_eq_prod_signedCharpoly, Polynomial.eval_prod]
        exact Finset.prod_nonneg fun π _ ↦
          signedCharpoly_eval_nonneg_of_ge_adjSpectralRadius G π hx
      have hfx := h x hx
      rw [pseudoCharFun_eq_rpow_pseudoCharPolyPow_of_ge_spectralRadius G hx] at hfx
      have hpow := congrArg (· ^ (2 ^ #G.edgeFinset)) hfx
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn] at hpow
      have hexp : (2 : ℝ)⁻¹ ^ #G.edgeFinset * ((2 ^ #G.edgeFinset : ℕ) : ℝ) = 1 := by
        push_cast
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
      rw [hexp, Real.rpow_one] at hpow
      simpa [Polynomial.eval_pow] using hpow
    by_contra hne
    set diff : ℝ[X] :=
      pseudoCharPolyPow G - (signedCharpoly ℝ G (posSign G)) ^ (2 ^ #G.edgeFinset)
    have hsub_ne : diff ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨x, hxIci, hxNot⟩ :=
      (Set.Ici_infinite G.adjSpectralRadius).exists_notMem_finset diff.roots.toFinset
    have hroot : x ∈ diff.roots := by
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub, hev x hxIci,
        sub_self]
    exact hxNot (Multiset.mem_toFinset.mpr hroot)
  · intro hG x _
    exact pseudoCharFun_eq_charpoly_of_isAcyclic G hG x

/-! ### 5. Proposition 6.1 and `d = 0` Boundary Counterexample -/

/-- Proposition 6.1 (sharp form for all positive even lengths `2 * ℓ`, `1 ≤ ℓ`):
the number of parity-closed walks of length `2 * ℓ` equals
`∑ i : EigSqIdx G, 2 * pseudoMult G i * (eigSqVal G i) ^ ℓ`. -/
theorem parityClosedWalkCount_eq_sum_pseudoMult_of_pos_even {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (parityClosedWalkCount G (2 * ℓ) : ℝ) =
      ∑ i : EigSqIdx G, 2 * pseudoMult G i * (eigSqVal G i) ^ ℓ := by
  rw [pseudoMult_eq_avgSignedEigMultiplicity]
  exact parityClosedWalkCount_eq_sum_avgSignedEigMultiplicity G hℓ

/-- The path graph `P_3 = SimpleGraph.pathGraph 3` is acyclic. -/
private theorem isAcyclic_pathGraph_three : (SimpleGraph.pathGraph 3).IsAcyclic := by
  intro v c hc
  have hlen := hc.three_le_length
  have hsup : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  have hle_card : c.length ≤ 3 := by
    have h := hsup.length_le_card
    simpa [hlen_tail] using h
  have hlen3 : c.length = 3 := le_antisymm hle_card hlen
  have h012 : ∀ a b : Fin 3,
      (SimpleGraph.pathGraph 3).Adj a b → (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) :=
    fun _ _ hab ↦ SimpleGraph.pathGraph_adj.mp hab
  cases c with
  | nil => simp at hlen3
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => simp at hlen3
    | @cons _ d _ hbd p2 =>
      cases p2 with
      | nil => simp at hlen3
      | @cons _ e _ hde p3 =>
        cases p3 with
        | nil =>
          have h1 := h012 v b hab
          have h2 := h012 b d hbd
          have h3 := h012 d v hde
          omega
        | cons _ _ => simp at hlen3

/-- Boundary counterexample to the literal `d = 0` case of Proposition 6.1:
on the path graph $P_3 = \mathrm{pathGraph}\ 3$, `d = 0` is even and `0 ≤ 2 * ς`, yet
`P_0(P_3) = 3 ≠ 2 = ∑ i, 2 * μ_i(2) * (σ_i^2)^0`. -/
theorem prop_6_1_counterexample_zero :
    Even 0 ∧ 0 ≤ 2 * Fintype.card (EigSqIdx (SimpleGraph.pathGraph 3)) ∧
      (parityClosedWalkCount (SimpleGraph.pathGraph 3) 0 : ℝ) = 3 ∧
      (∑ i : EigSqIdx (SimpleGraph.pathGraph 3),
        2 * pseudoMult (SimpleGraph.pathGraph 3) i *
          (eigSqVal (SimpleGraph.pathGraph 3) i) ^ 0) = 2 ∧
      (parityClosedWalkCount (SimpleGraph.pathGraph 3) 0 : ℝ) ≠
        ∑ i : EigSqIdx (SimpleGraph.pathGraph 3),
          2 * pseudoMult (SimpleGraph.pathGraph 3) i *
            (eigSqVal (SimpleGraph.pathGraph 3) i) ^ 0 := by
  let G := SimpleGraph.pathGraph 3
  have hP0 : (parityClosedWalkCount G 0 : ℝ) = 3 := by
    rw [parityClosedWalkCount_zero]
    simp
  have hchar : signedCharpoly ℝ G (posSign G) =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) := by
    rw [signedCharpoly_posSign, Matrix.charpoly, Matrix.det_fin_three]
    have hadj00 : ¬ G.Adj 0 0 := G.loopless.irrefl 0
    have hadj11 : ¬ G.Adj 1 1 := G.loopless.irrefl 1
    have hadj22 : ¬ G.Adj 2 2 := G.loopless.irrefl 2
    have hadj01 : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (by decide)
    have hadj10 : G.Adj 1 0 := hadj01.symm
    have hadj12 : G.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (by decide)
    have hadj21 : G.Adj 2 1 := hadj12.symm
    have hadj02 : ¬ G.Adj 0 2 := by rw [SimpleGraph.pathGraph_adj]; decide
    have hadj20 : ¬ G.Adj 2 0 := by rw [SimpleGraph.pathGraph_adj]; decide
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
      SimpleGraph.adjMatrix_apply, hadj00, hadj11, hadj22, hadj01, hadj10, hadj12, hadj21,
      hadj02, hadj20, ↓reduceIte, map_zero, map_one, map_ofNat, sub_zero]
    ring
  have hrm0 : (signedCharpoly ℝ G (posSign G)).rootMultiplicity 0 = 1 := by
    rw [hchar]
    have hq_ne : (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ) : ℝ[X]) ≠ 0 := by
      intro h
      have h0 := congrArg (Polynomial.eval 0) h
      norm_num at h0
    have hq_not_root : ¬ (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ) : ℝ[X]).IsRoot 0 := by
      rw [Polynomial.IsRoot]; norm_num
    have hrmX : (Polynomial.X : ℝ[X]).rootMultiplicity 0 = 1 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C (x := (0 : ℝ)) (y := (0 : ℝ))
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hq_ne),
      hrmX, Polynomial.rootMultiplicity_eq_zero hq_not_root, add_zero]
  have hconst : ∀ π : EdgeSign G, signedCharpoly ℝ G π = signedCharpoly ℝ G (posSign G) :=
    fun π ↦ (signedCharpoly_isSwitchingEquiv ℝ
      ((isBalancedSign_def G π).mp (isBalancedSign_of_isAcyclic isAcyclic_pathGraph_three π))).symm
  have hm0 : pseudoZeroMult G = 1 := by
    rw [pseudoZeroMult_eq_avgSignedZeroMultiplicity, avgSignedZeroMultiplicity_def,
      totalSignedZeroMultiplicity_def]
    simp_rw [hconst, hrm0]
    rw [Finset.sum_const, Finset.card_univ, fintypeCard_edgeSign G, smul_eq_mul, mul_one]
    have h2ne : (2 : ℝ) ^ #G.edgeFinset ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    exact div_self h2ne
  have hsum : (∑ i : EigSqIdx G, 2 * pseudoMult G i * (eigSqVal G i) ^ 0) = 2 := by
    simp only [pow_zero, mul_one]
    rw [← Finset.mul_sum]
    have heq := pseudoZeroMult_eq G
    rw [hm0] at heq
    have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
    change (1 : ℝ) = (Fintype.card (Fin 3) : ℝ) - 2 * ∑ i : EigSqIdx G, pseudoMult G i at heq
    linarith
  refine ⟨Even.zero, Nat.zero_le _, hP0, hsum, ?_⟩
  rw [hP0, hsum]
  norm_num

/-- Exact `d = 0` identity explaining the Proposition 6.1 boundary exception:
`P_0(G) = μ_0(2) + ∑ i, 2 * μ_i(2) * (σ_i^2)^0`. -/
theorem parityClosedWalkCount_zero_eq_pseudoZeroMult_add {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (parityClosedWalkCount G 0 : ℝ) =
      pseudoZeroMult G + ∑ i : EigSqIdx G, 2 * pseudoMult G i * (eigSqVal G i) ^ 0 := by
  rw [parityClosedWalkCount_zero, pseudoZeroMult_eq]
  simp only [pow_zero, mul_one]
  rw [← Finset.mul_sum]
  ring

/-! ### 6. Corollary 6.4 (AM–GM Bound with Matching Polynomial) -/

/-- Corollary 6.4 (general geometric-mean form): whenever `(signedCharpoly ℝ G π).eval x ≥ 0`
for all `π`, `signedGeomMean G x ≤ G.matchingPoly.eval x`, with equality if and only if
`(signedCharpoly ℝ G π).eval x` is constant in `π`. -/
theorem signedGeomMean_le_matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : ℝ}
    (hx : ∀ π : EdgeSign G, 0 ≤ (signedCharpoly ℝ G π).eval x) :
    signedGeomMean G x ≤ G.matchingPoly.eval x ∧
      (signedGeomMean G x = G.matchingPoly.eval x ↔
        ∀ π₁ π₂ : EdgeSign G,
          (signedCharpoly ℝ G π₁).eval x = (signedCharpoly ℝ G π₂).eval x) := by
  let w : EdgeSign G → ℝ := fun _ ↦ (2 : ℝ)⁻¹ ^ #G.edgeFinset
  let z : EdgeSign G → ℝ := fun π ↦ (signedCharpoly ℝ G π).eval x
  have hw_pos : ∀ π ∈ (Finset.univ : Finset (EdgeSign G)), 0 < w π := fun _ _ ↦
    pow_pos (by norm_num) _
  have hw_nn : ∀ π ∈ (Finset.univ : Finset (EdgeSign G)), 0 ≤ w π := fun π h ↦
    (hw_pos π h).le
  have hw_sum : ∑ π ∈ (Finset.univ : Finset (EdgeSign G)), w π = 1 := by
    rw [Finset.sum_const, Finset.card_univ, fintypeCard_edgeSign G, nsmul_eq_mul]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have hz_nn : ∀ π ∈ (Finset.univ : Finset (EdgeSign G)), 0 ≤ z π := fun π _ ↦ hx π
  have hmatch : G.matchingPoly.eval x = ∑ π : EdgeSign G, w π * z π := by
    rw [matchingPoly_eq_avg_signedCharpoly G, Polynomial.eval_smul, smul_eq_mul]
    change ((2 : ℝ)⁻¹ ^ #G.edgeFinset) *
      Polynomial.evalRingHom x (∑ π : EdgeSign G, signedCharpoly ℝ G π) = _
    rw [map_sum, Finset.mul_sum]
    rfl
  rw [signedGeomMean_apply, hmatch]
  refine ⟨Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn, ?_⟩
  simpa only [Finset.mem_univ, forall_true_left] using
    Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w z hw_pos hw_sum hz_nn

/-- Corollary 6.4 (pointwise `pseudoCharFun` form on `[ρ(G), ∞)`): for every
`x ≥ G.adjSpectralRadius`, `pseudoCharFun G x ≤ G.matchingPoly.eval x`, with equality if and only
if `(signedCharpoly ℝ G π).eval x` is constant in `π`. -/
theorem pseudoCharFun_le_matchingPoly_of_ge_spectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : ℝ} (hx : G.adjSpectralRadius ≤ x) :
    pseudoCharFun G x ≤ G.matchingPoly.eval x ∧
      (pseudoCharFun G x = G.matchingPoly.eval x ↔
        ∀ π₁ π₂ : EdgeSign G,
          (signedCharpoly ℝ G π₁).eval x = (signedCharpoly ℝ G π₂).eval x) := by
  rw [pseudoCharFun_eq_signedGeomMean_of_ge_spectralRadius G hx]
  exact signedGeomMean_le_matchingPoly G fun π ↦
    signedCharpoly_eval_nonneg_of_ge_adjSpectralRadius G π hx

end Papers.arxiv_2302_10496
