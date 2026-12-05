module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2307_16133.SearchFramework

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cartesian Products and Rook Graphs (Applications, `main.tex:376-377`)

Formalizes the graph Cartesian-product spectral theory and Rook-graph application in Wang, Jiang,
Feng, and Li (`arXiv:2307.16133`, `main.tex:376-377`) on Mathlib's
canonical `SimpleGraph.boxProd` (`G □ H`):

* General Kronecker Laplacian spectrum of `G □ H`, connectedness, and vertex-transitivity.
* **Rook graphs** `K_m □ K_n`: connected, vertex-transitive, `m * n` vertices, at most `4` distinct
  integer Laplacian eigenvalues; deterministic `O(√(mn))` search (`p ≤ (25/2) √(mn)`) for all
  `m, n ≥ 8` via a 3-case 2-adic proof and `theorem1_search_of_separated_splits`; plus a witness
  that `K_2 □ K_4` hits a non-final `1/2` split (`|Λ_1| / |Λ_0| = 4 / 8`).

## Main definitions

* `Papers.arxiv_2307_16133.rookGraph`: `K_m □ K_n` on `Fin m × Fin n`.

## Main results

* `Papers.arxiv_2307_16133.lapMatrix_boxProd_eigenvalues`: exact integer Laplacian multiset of
  `G □ H` equals `{ λ_a + μ_b }`.
* `Papers.arxiv_2307_16133.rookGraph_deterministic_search`: deterministic search on `K_m □ K_n`
  for all `m, n ≥ 8` with `p ≤ (25 / 2) * √(m * n)` and exact probability `1`.
* `Papers.arxiv_2307_16133.rookGraph_two_four_split_half`: `K_2 □ K_4` hits `|Λ_1|/|Λ_0| = 1/2`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum SimpleGraph

namespace Papers.arxiv_2307_16133

/-! ### 1. Cartesian Product `G □ H`: Connectedness, Vertex-Transitivity, and Laplacian Spectrum -/

section BoxProdSpectrum

/-- The Cartesian product of connected graphs is connected. -/
theorem connected_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) : (G □ H).Connected := by
  have : Nonempty (V × W) := ⟨(hG.nonempty.some, hH.nonempty.some)⟩
  refine SimpleGraph.Connected.mk fun p q ↦ ?_
  have hw1 : (G □ H).Reachable (p.1, p.2) (q.1, p.2) :=
    (hG p.1 q.1).map ⟨fun x ↦ (x, p.2), fun h ↦ Or.inl ⟨h, rfl⟩⟩
  have hw2 : (G □ H).Reachable (q.1, p.2) (q.1, q.2) :=
    (hH p.2 q.2).map ⟨fun y ↦ (q.1, y), fun h ↦ Or.inr ⟨h, rfl⟩⟩
  exact hw1.trans hw2

/-- The Cartesian product of vertex-transitive graphs is vertex-transitive (`main.tex:376`). -/
theorem isVertexTransitive_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsVertexTransitive G) (hH : IsVertexTransitive H) : IsVertexTransitive (G □ H) := by
  rw [isVertexTransitive_iff]
  intro p q
  obtain ⟨φ, hφ⟩ := hG.exists_iso p.1 q.1
  obtain ⟨ψ, hψ⟩ := hH.exists_iso p.2 q.2
  refine ⟨{
    toEquiv := Equiv.prodCongr φ.toEquiv ψ.toEquiv
    map_rel_iff' := by
      intro a b
      simp only [SimpleGraph.boxProd_adj, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨φ.map_rel_iff.mp h1, ψ.injective h2⟩
        · right; exact ⟨ψ.map_rel_iff.mp h1, φ.injective h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨φ.map_rel_iff.mpr h1, congrArg ψ h2⟩
        · right; exact ⟨ψ.map_rel_iff.mpr h1, congrArg φ h2⟩ }, ?_⟩
  exact Prod.ext hφ hψ

/-- Kronecker product of two real Euclidean vectors. -/
private noncomputable def kronVec {V W : Type*} (x : EuclideanSpace ℝ V) (y : EuclideanSpace ℝ W) :
    EuclideanSpace ℝ (V × W) :=
  WithLp.toLp 2 fun p ↦ x.ofLp p.1 * y.ofLp p.2

private lemma inner_kronVec {V W : Type*} [Fintype V] [Fintype W]
    (x₁ x₂ : EuclideanSpace ℝ V) (y₁ y₂ : EuclideanSpace ℝ W) :
    inner ℝ (kronVec x₁ y₁) (kronVec x₂ y₂) = inner ℝ x₁ x₂ * inner ℝ y₁ y₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [kronVec, RCLike.inner_apply, conj_trivial]
  ring

private lemma degree_boxProd {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (v : W)
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet v)]
    [Fintype ((G □ H).neighborSet (u, v))] :
    (G □ H).degree (u, v) = G.degree u + H.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (G □ H).neighborFinset (u, v) =
      (G.neighborFinset u ×ˢ ({v} : Finset W)) ∪ (({u} : Finset V) ×ˢ H.neighborFinset v) := by
    ext ⟨a, b⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.boxProd_adj, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint (G.neighborFinset u ×ˢ ({v} : Finset W))
      (({u} : Finset V) ×ˢ H.neighborFinset v) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    rw [Finset.mem_product, SimpleGraph.mem_neighborFinset] at h1
    rw [Finset.mem_product, Finset.mem_singleton] at h2
    exact G.loopless.irrefl u (h2.1 ▸ h1.1)
  rw [hnb, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  simp only [Finset.card_singleton, mul_one, one_mul]

private lemma lapMatrix_boxProd_kronVec {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (x : EuclideanSpace ℝ V) (y : EuclideanSpace ℝ W) :
    (G □ H).lapMatrix ℝ *ᵥ (kronVec x y).ofLp =
      fun p ↦ (G.lapMatrix ℝ *ᵥ x.ofLp) p.1 * y.ofLp p.2 +
        x.ofLp p.1 * (H.lapMatrix ℝ *ᵥ y.ofLp) p.2 := by
  funext ⟨u, v⟩
  rw [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal]
  rw [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal]
  rw [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal]
  have hadj : ((G □ H).adjMatrix ℝ *ᵥ (kronVec x y).ofLp) (u, v) =
      (G.adjMatrix ℝ *ᵥ x.ofLp) u * y.ofLp v + x.ofLp u * (H.adjMatrix ℝ *ᵥ y.ofLp) v := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, SimpleGraph.adjMatrix_apply,
      SimpleGraph.boxProd_adj, kronVec]
    have hsplit : ∀ (a : V) (b : W),
        (if G.Adj u a ∧ v = b ∨ H.Adj v b ∧ u = a then (1 : ℝ) else 0) * (x.ofLp a * y.ofLp b) =
        (if G.Adj u a ∧ v = b then (1 : ℝ) else 0) * (x.ofLp a * y.ofLp b) +
        (if H.Adj v b ∧ u = a then (1 : ℝ) else 0) * (x.ofLp a * y.ofLp b) := by
      intro a b
      by_cases h1 : G.Adj u a ∧ v = b
      · have h2 : ¬ (H.Adj v b ∧ u = a) := fun h ↦ G.loopless.irrefl u (h.2 ▸ h1.1)
        simp [h1]
      · by_cases h2 : H.Adj v b ∧ u = a
        · simp [h2]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single v]
      · by_cases h : G.Adj u a <;> simp [h]
      · intro b _ hbv; simp [Ne.symm hbv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · rw [Finset.mul_sum, Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases h : H.Adj v b <;> simp [h, mul_comm]
      · intro a _ hau
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Ne.symm hau]
      · intro hu; exact absurd (Finset.mem_univ u) hu
  dsimp only
  rw [degree_boxProd, Nat.cast_add, hadj]
  simp only [kronVec]
  ring

/-- **Exact Kronecker Laplacian Spectrum of `G □ H`**: if `G` and `H` have integer Laplacian
eigenvalues `lamG` and `lamH`, then `G □ H` has integer Laplacian eigenvalues `lam : V × W → ℤ`
whose multiplicity of every integer `z` equals `|{(a, b) | lamG a + lamH b = z}|`. -/
theorem lapMatrix_boxProd_eigenvalues {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {lamG : V → ℤ} {lamH : W → ℤ}
    (hlamG : ∀ a, (G.isHermitian_lapMatrix ℝ).eigenvalues a = (lamG a : ℝ))
    (hlamH : ∀ b, (H.isHermitian_lapMatrix ℝ).eigenvalues b = (lamH b : ℝ)) :
    ∃ lam : V × W → ℤ,
      (∀ p, ((G □ H).isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) ∧
      ∀ z : ℤ,
        (Finset.univ.filter fun p : V × W ↦ lam p = z).card =
          (Finset.univ.filter fun p : V × W ↦ lamG p.1 + lamH p.2 = z).card := by
  let hG := G.isHermitian_lapMatrix ℝ
  let hH := H.isHermitian_lapMatrix ℝ
  let hGH := (G □ H).isHermitian_lapMatrix ℝ
  let e : V × W → EuclideanSpace ℝ (V × W) :=
    fun p ↦ kronVec (hG.eigenvectorBasis p.1) (hH.eigenvectorBasis p.2)
  have he_orth : Orthonormal ℝ e := by
    refine orthonormal_iff_ite.mpr fun p q ↦ ?_
    rw [inner_kronVec, orthonormal_iff_ite.mp hG.eigenvectorBasis.orthonormal p.1 q.1,
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal p.2 q.2]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2
      simp [hpq]
    · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
      simp [h1, h2, hpq]
    · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, hpq]
    · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, hpq]
  have he_eig : ∀ p : V × W,
      e p ∈ (G □ H).lapEuclideanEigenspace (((lamG p.1 + lamH p.2 : ℤ) : ℝ)) := by
    intro p
    rw [SimpleGraph.mem_lapEuclideanEigenspace_iff, lapMatrix_boxProd_kronVec,
      hG.mulVec_eigenvectorBasis p.1, hH.mulVec_eigenvectorBasis p.2, hlamG p.1, hlamH p.2]
    funext q
    simp only [e, kronVec, Pi.smul_apply, smul_eq_mul, Int.cast_add]
    ring
  have hfin_eq_card : ∀ r : ℝ,
      Module.finrank ℝ ((G □ H).lapEuclideanEigenspace r) =
        (Finset.univ.filter fun p : V × W ↦ hGH.eigenvalues p = r).card := by
    intro r
    rw [(G □ H).finrank_lapEuclideanEigenspace_eq_count_roots, hGH.roots_charpoly_eq_eigenvalues,
      Multiset.count_map]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.card_def, Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  let Z : Finset ℤ := Finset.univ.image fun p : V × W ↦ lamG p.1 + lamH p.2
  let S : ℤ → Finset (V × W) := fun z ↦
    Finset.univ.filter fun p : V × W ↦ hGH.eigenvalues p = (z : ℝ)
  let T : ℤ → Finset (V × W) := fun z ↦
    Finset.univ.filter fun p : V × W ↦ lamG p.1 + lamH p.2 = z
  have hcard_ge : ∀ z : ℤ, (T z).card ≤ (S z).card := by
    intro z
    rw [← hfin_eq_card (z : ℝ)]
    have hsub : Submodule.span ℝ (e '' (T z : Set (V × W))) ≤
        (G □ H).lapEuclideanEigenspace (z : ℝ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, hp, rfl⟩
      have hpz : lamG p.1 + lamH p.2 = z := (Finset.mem_filter.mp hp).2
      rw [← hpz]
      exact he_eig p
    have hli : LinearIndependent ℝ (fun p : T z ↦ e p.1) :=
      he_orth.linearIndependent.comp Subtype.val Subtype.val_injective
    have hdim : Module.finrank ℝ (Submodule.span ℝ (e '' (T z : Set (V × W)))) = (T z).card := by
      have hrange : Set.range (fun p : T z ↦ e p.1) = e '' (T z : Set (V × W)) := by
        ext v; simp [Set.mem_image]
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
    rw [← hdim]
    exact Submodule.finrank_mono hsub
  have hdisjS : Set.PairwiseDisjoint (↑Z : Set ℤ) S := by
    intro z₁ _ z₂ _ hne
    refine Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ hne (Int.cast_injective (h1.symm.trans h2))
  have hdisjT : Set.PairwiseDisjoint (↑Z : Set ℤ) T := by
    intro z₁ _ z₂ _ hne
    refine Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hunivT : Z.biUnion T = Finset.univ := by
    ext p
    simp only [Finset.mem_biUnion, Z, T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact ⟨lamG p.1 + lamH p.2, ⟨p, rfl⟩, rfl⟩
  have hsumT : ∑ z ∈ Z, (T z).card = Fintype.card (V × W) := by
    rw [← Finset.card_biUnion hdisjT, hunivT, Finset.card_univ]
  have hsumS_le : ∑ z ∈ Z, (S z).card ≤ Fintype.card (V × W) := by
    rw [← Finset.card_biUnion hdisjS]
    exact Finset.card_le_univ _
  have hsumS_ge : ∑ z ∈ Z, (T z).card ≤ ∑ z ∈ Z, (S z).card :=
    Finset.sum_le_sum fun z _ ↦ hcard_ge z
  have hsum_eq : ∑ z ∈ Z, (T z).card = ∑ z ∈ Z, (S z).card := by omega
  have hcard_eq_Z : ∀ z ∈ Z, (S z).card = (T z).card := fun z hz ↦
    ((Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hcard_ge w)).mp hsum_eq z hz).symm
  have hunivS : Z.biUnion S = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion hdisjS]; omega
  have hall_Z : ∀ p : V × W, ∃ z ∈ Z, hGH.eigenvalues p = (z : ℝ) := by
    intro p
    have hp : p ∈ Z.biUnion S := by rw [hunivS]; exact Finset.mem_univ p
    obtain ⟨z, hz, hpS⟩ := Finset.mem_biUnion.mp hp
    exact ⟨z, hz, (Finset.mem_filter.mp hpS).2⟩
  classical
  let lam : V × W → ℤ := fun p ↦ Classical.choose (hall_Z p)
  have hlam : ∀ p, hGH.eigenvalues p = (lam p : ℝ) := fun p ↦ (Classical.choose_spec (hall_Z p)).2
  refine ⟨lam, hlam, fun z ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun p : V × W ↦ lam p = z) = S z := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hlam p, Int.cast_inj]
  rw [hfilt]
  by_cases hz : z ∈ Z
  · exact hcard_eq_Z z hz
  · have hT0 : T z = ∅ := by
      ext p; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hp; exact hz (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
    have hS0 : S z = ∅ := by
      ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hp
      obtain ⟨w, hw, hpw⟩ := hall_Z p
      have : w = z := Int.cast_injective (hpw.symm.trans hp)
      exact hz (this ▸ hw)
    change (S z).card = (T z).card
    rw [hS0, hT0]

/-- Utility: any predicate count on `lam` depends only on the multiset of `lam`. -/
theorem filter_card_eq_of_count_eq {ι : Type*} [Fintype ι] {f g : ι → ℤ}
    (hcount : ∀ z : ℤ, (Finset.univ.filter fun i ↦ f i = z).card =
      (Finset.univ.filter fun i ↦ g i = z).card)
    (P : ℤ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : ι ↦ P (f i)).card =
      (Finset.univ.filter fun i : ι ↦ P (g i)).card := by
  classical
  let Z : Finset ℤ := (Finset.univ.image f ∪ Finset.univ.image g).filter P
  have hpart_f : (Finset.univ.filter fun i ↦ P (f i)).card =
      ∑ z ∈ Z, (Finset.univ.filter fun i ↦ f i = z).card := by
    have hdisj : Set.PairwiseDisjoint (↑Z : Set ℤ) (fun z ↦ Finset.univ.filter fun i ↦ f i = z) :=
      fun z₁ _ z₂ _ hne ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Z,
      Finset.mem_union, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨f i, ⟨Or.inl ⟨i, rfl⟩, hi⟩, rfl⟩, fun ⟨_, ⟨_, hP⟩, heq⟩ ↦ heq ▸ hP⟩
  have hpart_g : (Finset.univ.filter fun i ↦ P (g i)).card =
      ∑ z ∈ Z, (Finset.univ.filter fun i ↦ g i = z).card := by
    have hdisj : Set.PairwiseDisjoint (↑Z : Set ℤ) (fun z ↦ Finset.univ.filter fun i ↦ g i = z) :=
      fun z₁ _ z₂ _ hne ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Z,
      Finset.mem_union, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨g i, ⟨Or.inr ⟨i, rfl⟩, hi⟩, rfl⟩, fun ⟨_, ⟨_, hP⟩, heq⟩ ↦ heq ▸ hP⟩
  rw [hpart_f, hpart_g]
  exact Finset.sum_congr rfl fun z _ ↦ hcount z

end BoxProdSpectrum

/-! ### 2. Rook Graphs `K_m □ K_n` (`main.tex:377`) -/

section RookGraphs

/-- The `m × n` rook graph `K_m □ K_n` (`main.tex:377`). -/
abbrev rookGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  (⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin n))

/-- Decidable adjacency instance for `rookGraph m n`. -/
local instance instDecidableRelRookGraph (m n : ℕ) : DecidableRel (rookGraph m n).Adj :=
  fun p q ↦ by
    simp only [rookGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
    infer_instance

theorem connected_rookGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : (rookGraph m n).Connected :=
  connected_boxProd (connected_completeGraph hm) (connected_completeGraph hn)

theorem isVertexTransitive_rookGraph (m n : ℕ) : IsVertexTransitive (rookGraph m n) :=
  isVertexTransitive_boxProd (isVertexTransitive_completeGraph m)
    (isVertexTransitive_completeGraph n)

/-- **Rook graph Laplacian spectrum (`main.tex:377`)**: `K_m □ K_n` (`m, n ≥ 1`) has at most `4`
distinct integer Laplacian eigenvalues `{0, m, n, m + n}`, with exact weighted predicate count. -/
theorem lapMatrix_rookGraph_eigenvalues {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ lam : Fin m × Fin n → ℤ,
      (∀ p, ((rookGraph m n).isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) ∧
      (∀ p, lam p = 0 ∨ lam p = (m : ℤ) ∨ lam p = (n : ℤ) ∨ lam p = (m : ℤ) + (n : ℤ)) ∧
      (Finset.univ.image lam).card ≤ 4 ∧
      ∀ (P : ℤ → Prop) [DecidablePred P],
        (Finset.univ.filter fun p : Fin m × Fin n ↦ P (lam p)).card =
          (if P 0 then 1 else 0) +
          (if P (m : ℤ) then m - 1 else 0) +
          (if P (n : ℤ) then n - 1 else 0) +
          (if P ((m : ℤ) + (n : ℤ)) then (m - 1) * (n - 1) else 0) := by
  obtain ⟨lamG, hlamG, hmemG, hcG0, hcGm⟩ := lapMatrix_completeGraph_eigenvalues hm
  obtain ⟨lamH, hlamH, hmemH, hcH0, hcHn⟩ := lapMatrix_completeGraph_eigenvalues hn
  obtain ⟨lam, hlam, hcount⟩ := lapMatrix_boxProd_eigenvalues
    (G := (⊤ : SimpleGraph (Fin m))) (H := (⊤ : SimpleGraph (Fin n))) hlamG hlamH
  have hP_formula : ∀ (P : ℤ → Prop) [DecidablePred P],
      (Finset.univ.filter fun p : Fin m × Fin n ↦ P (lam p)).card =
        (if P 0 then 1 else 0) +
        (if P (m : ℤ) then m - 1 else 0) +
        (if P (n : ℤ) then n - 1 else 0) +
        (if P ((m : ℤ) + (n : ℤ)) then (m - 1) * (n - 1) else 0) := by
    intro P _
    rw [filter_card_eq_of_count_eq hcount P]
    let A0 := Finset.univ.filter fun a : Fin m ↦ lamG a = 0
    let Am := Finset.univ.filter fun a : Fin m ↦ lamG a = (m : ℤ)
    let B0 := Finset.univ.filter fun b : Fin n ↦ lamH b = 0
    let Bn := Finset.univ.filter fun b : Fin n ↦ lamH b = (n : ℤ)
    have hA_disj : Disjoint A0 Am := Finset.disjoint_filter.mpr fun a _ h0 hm' ↦ by
      have : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
      exact this (hm'.symm.trans h0)
    have hB_disj : Disjoint B0 Bn := Finset.disjoint_filter.mpr fun b _ h0 hn' ↦ by
      have : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
      exact this (hn'.symm.trans h0)
    have hA_univ : A0 ∪ Am = Finset.univ := by
      ext a; simp only [A0, Am, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact hmemG a
    have hB_univ : B0 ∪ Bn = Finset.univ := by
      ext b; simp only [B0, Bn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact hmemH b
    have hsum : (Finset.univ.filter fun p : Fin m × Fin n ↦ P (lamG p.1 + lamH p.2)).card =
        ∑ a : Fin m, ∑ b : Fin n, if P (lamG a + lamH b) then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum, ← hA_univ, Finset.sum_union hA_disj]
    simp_rw [← hB_univ, Finset.sum_union hB_disj]
    have h1 : ∑ a ∈ A0, ∑ b ∈ B0, (if P (lamG a + lamH b) then 1 else 0) =
        if P 0 then 1 else 0 := by
      have hc : ∀ a ∈ A0, ∀ b ∈ B0, lamG a + lamH b = 0 := fun a ha b hb ↦ by
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, add_zero]
      rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [hc a ha b hb]]
      simp [A0, B0, hcG0, hcH0]
    have h2 : ∑ a ∈ A0, ∑ b ∈ Bn, (if P (lamG a + lamH b) then 1 else 0) =
        if P (n : ℤ) then n - 1 else 0 := by
      have hc : ∀ a ∈ A0, ∀ b ∈ Bn, lamG a + lamH b = (n : ℤ) := fun a ha b hb ↦ by
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, zero_add]
      rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [hc a ha b hb]]
      by_cases hP : P (n : ℤ) <;> simp [A0, Bn, hcG0, hcHn, hP]
    have h3 : ∑ a ∈ Am, ∑ b ∈ B0, (if P (lamG a + lamH b) then 1 else 0) =
        if P (m : ℤ) then m - 1 else 0 := by
      have hc : ∀ a ∈ Am, ∀ b ∈ B0, lamG a + lamH b = (m : ℤ) := fun a ha b hb ↦ by
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, add_zero]
      rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [hc a ha b hb]]
      by_cases hP : P (m : ℤ) <;> simp [Am, B0, hcGm, hcH0, hP]
    have h4 : ∑ a ∈ Am, ∑ b ∈ Bn, (if P (lamG a + lamH b) then 1 else 0) =
        if P ((m : ℤ) + (n : ℤ)) then (m - 1) * (n - 1) else 0 := by
      have hc : ∀ a ∈ Am, ∀ b ∈ Bn, lamG a + lamH b = (m : ℤ) + (n : ℤ) := fun a ha b hb ↦ by
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [hc a ha b hb]]
      by_cases hP : P ((m : ℤ) + (n : ℤ)) <;> simp [Am, Bn, hcGm, hcHn, hP]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3, h4]
    ring
  have hmem : ∀ p : Fin m × Fin n,
      lam p = 0 ∨ lam p = (m : ℤ) ∨ lam p = (n : ℤ) ∨ lam p = (m : ℤ) + (n : ℤ) := by
    intro p
    have h0 := hP_formula (fun z ↦ ¬ (z = 0 ∨ z = (m : ℤ) ∨ z = (n : ℤ) ∨ z = (m : ℤ) + (n : ℤ)))
    simp only [true_or, or_true, not_true_eq_false, ↓reduceIte, add_zero] at h0
    by_contra hnot
    have hmem_f : p ∈ Finset.univ.filter (fun q : Fin m × Fin n ↦
        ¬ (lam q = 0 ∨ lam q = (m : ℤ) ∨ lam q = (n : ℤ) ∨ lam q = (m : ℤ) + (n : ℤ))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnot⟩
    have hpos := Finset.card_pos.mpr ⟨p, hmem_f⟩
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  have hcard_le : (Finset.univ.image lam).card ≤ 4 := by
    have hsub : Finset.univ.image lam ⊆ ({0, (m : ℤ), (n : ℤ), (m : ℤ) + (n : ℤ)} : Finset ℤ) := by
      intro z hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hmem p
    have h4 : ({0, (m : ℤ), (n : ℤ), (m : ℤ) + (n : ℤ)} : Finset ℤ).card ≤ 4 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (by simp)))))
    exact le_trans (Finset.card_le_card hsub) h4
  exact ⟨lam, hlam, hmem, hcard_le, hP_formula⟩

/-- Helper: 2-adic factorization of any positive natural number `m = 2 ^ a * u` with `u` odd. -/
private lemma exists_two_pow_mul_odd {m : ℕ} (hm : 0 < m) :
    ∃ a u : ℕ, u % 2 = 1 ∧ m = 2 ^ a * u := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hpar : m % 2 = 1
    · exact ⟨0, m, hpar, by simp⟩
    · have heven : m % 2 = 0 := by omega
      have hhalf_pos : 0 < m / 2 := by omega
      obtain ⟨a, u, hu, hrec⟩ := ih (m / 2) (by omega) hhalf_pos
      refine ⟨a + 1, u, hu, ?_⟩
      rw [pow_succ', mul_assoc, ← hrec]
      omega

/-- Helper: `2 ^ a ∣ 2 ^ a * u` and `¬ (2 ^ (a + 1) ∣ 2 ^ a * u)` when `u` is odd. -/
private lemma not_two_pow_succ_dvd_mul_odd {a u : ℕ} (hu : u % 2 = 1) :
    ¬ (2 ^ (a + 1) ∣ 2 ^ a * u) := by
  rintro ⟨c, hc⟩
  rw [pow_succ, mul_assoc] at hc
  have h2pos : 0 < 2 ^ a := by positivity
  have hu_eq : u = 2 * c := mul_left_cancel₀ h2pos.ne' hc
  omega

/-- **Deterministic spatial search on Rook graphs `K_m □ K_n` (`main.tex:377`)**:
For every `m ≥ 8` and `n ≥ 8`, `K_m □ K_n` has spectral depth `d_L = 2` with all splits separated
(`|Λ_{k+1}| / |Λ_k| ∉ (1/4, 3/4)`), so Theorem 1 yields marked-vertex-independent schedules with
`p ≤ (25 / 2) * √(m * n)` and exact measurement probability `1`. -/
theorem rookGraph_deterministic_search {m n : ℕ} (hm : 8 ≤ m) (hn : 8 ≤ n) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ (25 / 2 : ℝ) * Real.sqrt ((m * n : ℕ) : ℝ) ∧
      ∀ v : Fin m × Fin n,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph m n).lapMatrix ℂ) v θ t) (uniformState (Fin m × Fin n))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  obtain ⟨lam, hlam, hmem, _, hP⟩ := lapMatrix_rookGraph_eigenvalues (m := m) (n := n)
    (by omega) (by omega)
  obtain ⟨a, u, hu, hm_eq⟩ := exists_two_pow_mul_odd (m := m) (by omega)
  obtain ⟨b, v, hv, hn_eq⟩ := exists_two_pow_mul_odd (m := n) (by omega)
  -- Exact image `Finset.univ.image lam = {0, m, n, m + n}`.
  have himg0 : Finset.univ.image lam = {0, (m : ℤ), (n : ℤ), (m : ℤ) + (n : ℤ)} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl⟩; exact hmem p
    · rintro (rfl | rfl | rfl | rfl)
      · have hc := hP (· = 0); have hpos : 0 < (Finset.univ.filter fun p ↦ lam p = 0).card := by
          rw [hc]; simp
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos; exact ⟨p, (Finset.mem_filter.mp hp).2⟩
      · have hc := hP (· = (m : ℤ))
        have hpos : 0 < (Finset.univ.filter fun p ↦ lam p = (m : ℤ)).card := by
          rw [hc]; simp only [↓reduceIte]; omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos; exact ⟨p, (Finset.mem_filter.mp hp).2⟩
      · have hc := hP (· = (n : ℤ))
        have hpos : 0 < (Finset.univ.filter fun p ↦ lam p = (n : ℤ)).card := by
          rw [hc]; simp only [↓reduceIte]; omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos; exact ⟨p, (Finset.mem_filter.mp hp).2⟩
      · have hc := hP (· = (m : ℤ) + (n : ℤ))
        have hpos : 0 < (Finset.univ.filter fun p ↦ lam p = (m : ℤ) + (n : ℤ)).card := by
          rw [hc]; simp only [↓reduceIte]
          have hmul_pos : 0 < (m - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
          omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos; exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  -- Compute `g0 = setGcd {0, m, n, m + n} = Nat.gcd m n`.
  set g0 : ℕ := setGcd ((lambdaIdx lam 0).image lam)
  have hg0_eq : g0 = Nat.gcd m n := by
    have h0_mem : (m : ℤ) ∈ (lambdaIdx lam 0).image lam := by
      rw [lambdaIdx_zero, himg0]; simp
    have h1_mem : (n : ℤ) ∈ (lambdaIdx lam 0).image lam := by
      rw [lambdaIdx_zero, himg0]; simp
    have hdvd_m : g0 ∣ m := Int.natCast_dvd_natCast.mp (setGcd_dvd h0_mem)
    have hdvd_n : g0 ∣ n := Int.natCast_dvd_natCast.mp (setGcd_dvd h1_mem)
    have hle : g0 ∣ Nat.gcd m n := Nat.dvd_gcd hdvd_m hdvd_n
    have hge : Nat.gcd m n ∣ g0 := by
      have hd_all : ∀ z ∈ (lambdaIdx lam 0).image lam, ((Nat.gcd m n : ℕ) : ℤ) ∣ z := by
        intro z hz
        rw [lambdaIdx_zero, himg0, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact dvd_zero _
        · exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n)
        · exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n)
        · exact dvd_add (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n))
            (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n))
      have hne0 : (((lambdaIdx lam 0).image lam).filter (· ≠ 0)).Nonempty :=
        ⟨(m : ℤ), Finset.mem_filter.mpr ⟨h0_mem, by omega⟩⟩
      rw [show g0 = (((lambdaIdx lam 0).image lam).filter (· ≠ 0)).gcd Int.natAbs by
        rw [show g0 = setGcd ((lambdaIdx lam 0).image lam) from rfl, setGcd_eq]
        simp only [hne0, ↓reduceIte]]
      exact Finset.dvd_gcd fun z hz ↦ by
        have hdz := hd_all z (Finset.mem_filter.mp hz).1
        exact Int.natCast_dvd.mp hdz
    exact Nat.dvd_antisymm hle hge
  have hg0_pos : 0 < g0 := by rw [hg0_eq]; exact Nat.gcd_pos_of_pos_left n (by omega)
  -- Helper: compute `2 * g0 ∣ x` for `x ∈ {m, n, m + n}` in terms of `a` and `b`.
  have hdvd_iff_int : ∀ x : ℕ, ((2 * g0 : ℕ) : ℤ) ∣ (x : ℤ) ↔ 2 * g0 ∣ x := fun x ↦
    Int.natCast_dvd_natCast
  -- Helper: common finish once we know `Λ_1 = {p | lam p = 0 ∨ lam p = t}` for some `t > 0`.
  have hfinish : ∀ (t_val : ℕ), 0 < t_val →
      (∀ p : Fin m × Fin n, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = (t_val : ℤ)) →
      (4 * (lambdaIdx lam 1).card ≤ m * n ∨ 3 * (m * n) ≤ 4 * (lambdaIdx lam 1).card) →
      4 ≤ (lambdaIdx lam 1).card →
      (∃ p : Fin m × Fin n, lam p = (t_val : ℤ)) →
      ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
        (p : ℝ) ≤ (25 / 2 : ℝ) * Real.sqrt ((m * n : ℕ) : ℝ) ∧
        ∀ v : Fin m × Fin n,
          let ψ := Matrix.toEuclideanLin
            (altSearchProd ((rookGraph m n).lapMatrix ℂ) v θ t) (uniformState (Fin m × Fin n))
          ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
    intro t_val ht_pos hL1 hsep0 hL1_ge4 ht_ex
    have himg1 : (lambdaIdx lam 1).image lam = {0, (t_val : ℤ)} := by
      ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact (hL1 p).mp hp
      · rintro (rfl | rfl)
        · have hc := hP (· = 0)
          have hpos : 0 < (Finset.univ.filter fun p ↦ lam p = 0).card := by rw [hc]; simp
          obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
          have hp0 : lam p = 0 := (Finset.mem_filter.mp hp).2
          exact ⟨p, (hL1 p).mpr (Or.inl hp0), hp0⟩
        · obtain ⟨p, hp⟩ := ht_ex
          exact ⟨p, (hL1 p).mpr (Or.inr hp), hp⟩
    have hg1 : setGcd ((lambdaIdx lam 1).image lam) = t_val := by
      have hne : (({0, (t_val : ℤ)} : Finset ℤ).filter (· ≠ 0)) = {(t_val : ℤ)} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne0⟩
          · exact absurd rfl hne0
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by omega⟩
      rw [himg1, setGcd_eq, hne]
      simp [Int.natAbs_natCast]
    have hL2 : ∀ p, p ∈ lambdaIdx lam 2 ↔ lam p = 0 := by
      intro p
      rw [lambdaIdx_succ, Finset.mem_filter, hL1 p, hg1]
      constructor
      · rintro ⟨h0 | ht, hdvd⟩
        · exact h0
        · rw [ht] at hdvd
          have h2 : 2 * t_val ∣ t_val := Int.natCast_dvd_natCast.mp hdvd
          have := Nat.le_of_dvd ht_pos h2; omega
      · intro h0; exact ⟨Or.inl h0, h0 ▸ dvd_zero _⟩
    have hd : spectralDepth lam = 2 := by
      rw [spectralDepth_eq_iff]
      refine ⟨fun p hp ↦ (hL2 p).mp hp, fun r hr ↦ ?_⟩
      interval_cases r
      · obtain ⟨p, hp⟩ := ht_ex
        exact ⟨p, by rw [lambdaIdx_zero]; exact Finset.mem_univ p, by omega⟩
      · obtain ⟨p, hp⟩ := ht_ex
        exact ⟨p, (hL1 p).mpr (Or.inr hp), by omega⟩
    have hcard0 : (lambdaIdx lam 0).card = m * n := by
      rw [lambdaIdx_zero, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hcard2 : (lambdaIdx lam 2).card = 1 := by
      have heq : lambdaIdx lam 2 = Finset.univ.filter fun p ↦ lam p = 0 := by
        ext p; simp [hL2 p]
      rw [heq, hP (· = 0)]
      have hne_m : (m : ℤ) ≠ 0 := by omega
      have hne_n : (n : ℤ) ≠ 0 := by omega
      have hne_mn : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
      simp only [hne_m, hne_n, hne_mn, ↓reduceIte, add_zero]
    obtain ⟨p, γ, θ, t, hp, hsearch⟩ := theorem1_search_of_separated_splits
      (connected_rookGraph (by omega) (by omega)) (isVertexTransitive_rookGraph m n) hlam
      (fun r hr ↦ by
        rw [hd] at hr
        interval_cases r
        · rw [hcard0]; rcases hsep0 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · left; rw [hcard2]; omega)
    rw [hd, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hp
    have h25 : (5 : ℝ) ^ 2 / 2 = 25 / 2 := by norm_num
    rw [h25] at hp
    exact ⟨p, γ, θ, t, hp, hsearch⟩
  -- 3-case 2-adic split on `a` vs `b`.
  rcases lt_trichotomy a b with hab | rfl | hba
  · -- Case 1: `a < b`, so `2^a ‖ g0`, `m / g0` odd, `n / g0` even, `(m+n) / g0` odd.
    have h2a_g0 : 2 ^ a ∣ g0 := by
      rw [hg0_eq]; exact Nat.dvd_gcd ⟨u, hm_eq⟩ ⟨2 ^ (b - a) * v, by
        rw [hn_eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hab)]⟩
    have h2a1_ng0 : ¬ (2 ^ (a + 1) ∣ g0) := fun hd ↦
      not_two_pow_succ_dvd_mul_odd hu (hm_eq ▸ hd.trans (hg0_eq ▸ Nat.gcd_dvd_left m n))
    have h2g0_nm : ¬ (2 * g0 ∣ m) := by
      intro hd
      have h2a1 : 2 ^ (a + 1) ∣ m := by
        have h1 : 2 ^ (a + 1) ∣ 2 * g0 := by
          rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 h2a_g0
        exact h1.trans hd
      exact not_two_pow_succ_dvd_mul_odd hu (hm_eq ▸ h2a1)
    have h2g0_n : 2 * g0 ∣ n := by
      obtain ⟨q, hq⟩ := h2a_g0
      have hq_odd : q % 2 = 1 := by
        by_contra hev
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨r, rfl⟩ := h2q
        exact h2a1_ng0 ⟨r, by rw [hq, pow_succ]; ring⟩
      have hq_dvd_n : q ∣ n := dvd_trans ⟨2 ^ a, by rw [hq, mul_comm]⟩
        (hg0_eq ▸ Nat.gcd_dvd_right m n)
      have h2a1_n : 2 ^ (a + 1) ∣ n := ⟨2 ^ (b - (a + 1)) * v, by
        rw [hn_eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
      have hcop : Nat.Coprime (2 ^ (a + 1)) q := by
        refine Nat.Coprime.pow_left _ ?_
        exact (Nat.prime_two.coprime_iff_not_dvd).mpr fun h2q ↦ by
          obtain ⟨r, hr⟩ := h2q; omega
      have hprod_dvd : 2 ^ (a + 1) * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd h2a1_n hq_dvd_n
      have heq : 2 * g0 = 2 ^ (a + 1) * q := by rw [hq, pow_succ']; ring
      rwa [heq]
    have h2g0_nmn : ¬ (2 * g0 ∣ m + n) := fun h ↦ h2g0_nm ((Nat.dvd_add_left h2g0_n).mp h)
    have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = (n : ℤ) := by
      intro p
      rw [lambdaIdx_succ, Finset.mem_filter]
      change p ∈ lambdaIdx lam 0 ∧ ((2 * g0 : ℕ) : ℤ) ∣ lam p ↔ _
      rw [lambdaIdx_zero]
      simp only [Finset.mem_univ, true_and]
      rcases hmem p with h | h | h | h
      · simp [h]
      · have hne1 : (m : ℤ) ≠ 0 := by omega
        have hne2 : (m : ℤ) ≠ (n : ℤ) := fun heq ↦
          h2g0_nm ((by exact_mod_cast heq : m = n) ▸ h2g0_n)
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ (m : ℤ) := fun d ↦ h2g0_nm (Int.natCast_dvd_natCast.mp d)
        simp only [h, hne1, hne2, hnd, or_self]
      · simp only [h, Int.natCast_dvd_natCast.mpr h2g0_n, or_true]
      · have hne0 : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
        have hnen : (m : ℤ) + (n : ℤ) ≠ (n : ℤ) := by omega
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ ((m : ℤ) + (n : ℤ)) := fun d ↦ by
          have d' : ((2 * g0 : ℕ) : ℤ) ∣ ((m + n : ℕ) : ℤ) := by push_cast; exact d
          exact h2g0_nmn (Int.natCast_dvd_natCast.mp d')
        simp only [h, hne0, hnen, hnd, or_self]
    have hcard1 : (lambdaIdx lam 1).card = n := by
      have heq : lambdaIdx lam 1 = Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = (n : ℤ) := by
        ext p; simp [hL1 p]
      rw [heq, hP (fun z ↦ z = 0 ∨ z = (n : ℤ))]
      have hmn_ne : m ≠ n := fun h ↦ h2g0_nm (h ▸ h2g0_n)
      have h1 : ¬ ((m : ℤ) = 0 ∨ (m : ℤ) = (n : ℤ)) := by omega
      have h2 : ¬ ((m : ℤ) + (n : ℤ) = 0 ∨ (m : ℤ) + (n : ℤ) = (n : ℤ)) := by omega
      simp only [true_or, or_true, ↓reduceIte, h1, h2, add_zero]
      omega
    have ht_ex : ∃ p, lam p = (n : ℤ) := by
      have hc := hP (· = (n : ℤ))
      have hpos : 0 < (Finset.univ.filter fun p ↦ lam p = (n : ℤ)).card := by
        rw [hc]; simp only [↓reduceIte]; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p, (Finset.mem_filter.mp hp).2⟩
    exact hfinish n (by omega) hL1 (Or.inl (by rw [hcard1]; nlinarith)) (by omega) ht_ex
  · -- Case 2: `a = b`, so `m/g0` and `n/g0` are both odd, hence `2 * g0 ∣ m + n` only!
    have h2a_g0 : 2 ^ a ∣ g0 := by
      rw [hg0_eq]; exact Nat.dvd_gcd ⟨u, hm_eq⟩ ⟨v, hn_eq⟩
    have h2g0_nm : ¬ (2 * g0 ∣ m) := fun hd ↦
      not_two_pow_succ_dvd_mul_odd hu (hm_eq ▸
        ((by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 h2a_g0 : 2 ^ (a + 1) ∣ 2 * g0).trans hd))
    have h2g0_nn : ¬ (2 * g0 ∣ n) := fun hd ↦
      not_two_pow_succ_dvd_mul_odd hv (hn_eq ▸
        ((by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 h2a_g0 : 2 ^ (a + 1) ∣ 2 * g0).trans hd))
    have h2g0_mn : 2 * g0 ∣ m + n := by
      obtain ⟨x, hx⟩ := hg0_eq ▸ Nat.gcd_dvd_left m n
      obtain ⟨y, hy⟩ := hg0_eq ▸ Nat.gcd_dvd_right m n
      have hx_odd : x % 2 = 1 := by
        by_contra h
        obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r := ⟨x / 2, by omega⟩
        exact h2g0_nm ⟨r, by rw [hx]; ring⟩
      have hy_odd : y % 2 = 1 := by
        by_contra h
        obtain ⟨r, rfl⟩ : ∃ r, y = 2 * r := ⟨y / 2, by omega⟩
        exact h2g0_nn ⟨r, by rw [hy]; ring⟩
      obtain ⟨s, hs⟩ : ∃ s, x + y = 2 * s := ⟨(x + y) / 2, by omega⟩
      exact ⟨s, by rw [hx, hy, ← mul_add, hs]; ring⟩
    have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = ((m + n : ℕ) : ℤ) := by
      intro p
      rw [lambdaIdx_succ, Finset.mem_filter]
      change p ∈ lambdaIdx lam 0 ∧ ((2 * g0 : ℕ) : ℤ) ∣ lam p ↔ _
      rw [lambdaIdx_zero]
      simp only [Finset.mem_univ, true_and, Nat.cast_add]
      rcases hmem p with h | h | h | h
      · simp [h]
      · have hne1 : (m : ℤ) ≠ 0 := by omega
        have hne2 : (m : ℤ) ≠ (m : ℤ) + (n : ℤ) := by omega
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ (m : ℤ) := fun d ↦ h2g0_nm (Int.natCast_dvd_natCast.mp d)
        simp only [h, hne1, hne2, hnd, or_self]
      · have hne1 : (n : ℤ) ≠ 0 := by omega
        have hne2 : (n : ℤ) ≠ (m : ℤ) + (n : ℤ) := by omega
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ (n : ℤ) := fun d ↦ h2g0_nn (Int.natCast_dvd_natCast.mp d)
        simp only [h, hne1, hne2, hnd, or_self]
      · have hd : ((2 * g0 : ℕ) : ℤ) ∣ (m : ℤ) + (n : ℤ) := by
          have := Int.natCast_dvd_natCast.mpr h2g0_mn; push_cast at this; exact this
        simp only [h, hd, or_true]
    have hcard1 : (lambdaIdx lam 1).card = 1 + (m - 1) * (n - 1) := by
      have heq : lambdaIdx lam 1 =
          Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = (m : ℤ) + (n : ℤ) := by
        ext p; simp [hL1 p]
      rw [heq, hP (fun z ↦ z = 0 ∨ z = (m : ℤ) + (n : ℤ))]
      have h1 : ¬ ((m : ℤ) = 0 ∨ (m : ℤ) = (m : ℤ) + (n : ℤ)) := by omega
      have h2 : ¬ ((n : ℤ) = 0 ∨ (n : ℤ) = (m : ℤ) + (n : ℤ)) := by omega
      simp only [true_or, or_true, ↓reduceIte, h1, h2, add_zero]
    have hsep0 : 3 * (m * n) ≤ 4 * (lambdaIdx lam 1).card := by
      rw [hcard1]
      have h1 : (m - 1) * (n - 1) + m + n = m * n + 1 := by
        have hm1 : m = (m - 1) + 1 := by omega
        have hn1 : n = (n - 1) + 1 := by omega
        calc (m - 1) * (n - 1) + m + n
            = (m - 1) * (n - 1) + ((m - 1) + 1) + ((n - 1) + 1) := by rw [← hm1, ← hn1]
          _ = ((m - 1) + 1) * ((n - 1) + 1) + 1 := by ring
          _ = m * n + 1 := by rw [← hm1, ← hn1]
      have hquad : 16 ≤ (m - 4) * (n - 4) :=
        Nat.mul_le_mul (show 4 ≤ m - 4 by omega) (show 4 ≤ n - 4 by omega)
      have hexp : (m - 4) * (n - 4) + 4 * m + 4 * n = m * n + 16 := by
        have hm4 : m = (m - 4) + 4 := by omega
        have hn4 : n = (n - 4) + 4 := by omega
        calc (m - 4) * (n - 4) + 4 * m + 4 * n
            = (m - 4) * (n - 4) + 4 * ((m - 4) + 4) + 4 * ((n - 4) + 4) := by rw [← hm4, ← hn4]
          _ = ((m - 4) + 4) * ((n - 4) + 4) + 16 := by ring
          _ = m * n + 16 := by rw [← hm4, ← hn4]
      omega
    have ht_ex : ∃ p, lam p = ((m + n : ℕ) : ℤ) := by
      have hc := hP (· = (m : ℤ) + (n : ℤ))
      have hpos : 0 < (Finset.univ.filter fun p ↦ lam p = (m : ℤ) + (n : ℤ)).card := by
        rw [hc]; simp only [↓reduceIte]
        have hmul_pos : 0 < (m - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
        omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p, by push_cast; exact (Finset.mem_filter.mp hp).2⟩
    have hcard1_ge4 : 4 ≤ (lambdaIdx lam 1).card := by
      rw [hcard1]
      have hmul_ge : 4 ≤ (m - 1) * (n - 1) :=
        Nat.mul_le_mul (show 2 ≤ m - 1 by omega) (show 2 ≤ n - 1 by omega)
      omega
    exact hfinish (m + n) (by omega) hL1 (Or.inr hsep0) hcard1_ge4 ht_ex
  · -- Case 3: `b < a`, symmetric to Case 1: `2 * g0 ∣ m` only!
    have h2b_g0 : 2 ^ b ∣ g0 := by
      rw [hg0_eq]; exact Nat.dvd_gcd ⟨2 ^ (a - b) * u, by
        rw [hm_eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hba)]⟩ ⟨v, hn_eq⟩
    have h2b1_ng0 : ¬ (2 ^ (b + 1) ∣ g0) := fun hd ↦
      not_two_pow_succ_dvd_mul_odd hv (hn_eq ▸ hd.trans (hg0_eq ▸ Nat.gcd_dvd_right m n))
    have h2g0_nn : ¬ (2 * g0 ∣ n) := fun hd ↦
      not_two_pow_succ_dvd_mul_odd hv (hn_eq ▸
        ((by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 h2b_g0 : 2 ^ (b + 1) ∣ 2 * g0).trans hd))
    have h2g0_m : 2 * g0 ∣ m := by
      obtain ⟨q, hq⟩ := h2b_g0
      have hq_odd : q % 2 = 1 := by
        by_contra hev
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨r, rfl⟩ := h2q
        exact h2b1_ng0 ⟨r, by rw [hq, pow_succ]; ring⟩
      have hq_dvd_m : q ∣ m := dvd_trans ⟨2 ^ b, by rw [hq, mul_comm]⟩
        (hg0_eq ▸ Nat.gcd_dvd_left m n)
      have h2b1_m : 2 ^ (b + 1) ∣ m := ⟨2 ^ (a - (b + 1)) * u, by
        rw [hm_eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
      have hcop : Nat.Coprime (2 ^ (b + 1)) q := by
        refine Nat.Coprime.pow_left _ ?_
        exact (Nat.prime_two.coprime_iff_not_dvd).mpr fun h2q ↦ by
          obtain ⟨r, hr⟩ := h2q; omega
      have hprod_dvd : 2 ^ (b + 1) * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd h2b1_m hq_dvd_m
      have heq : 2 * g0 = 2 ^ (b + 1) * q := by rw [hq, pow_succ']; ring
      rwa [heq]
    have h2g0_nmn : ¬ (2 * g0 ∣ m + n) := fun h ↦ h2g0_nn ((Nat.dvd_add_right h2g0_m).mp h)
    have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = (m : ℤ) := by
      intro p
      rw [lambdaIdx_succ, Finset.mem_filter]
      change p ∈ lambdaIdx lam 0 ∧ ((2 * g0 : ℕ) : ℤ) ∣ lam p ↔ _
      rw [lambdaIdx_zero]
      simp only [Finset.mem_univ, true_and]
      rcases hmem p with h | h | h | h
      · simp [h]
      · simp only [h, Int.natCast_dvd_natCast.mpr h2g0_m, or_true]
      · have hne1 : (n : ℤ) ≠ 0 := by omega
        have hne2 : (n : ℤ) ≠ (m : ℤ) := fun heq ↦
          h2g0_nn ((by exact_mod_cast heq : n = m) ▸ h2g0_m)
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ (n : ℤ) := fun d ↦ h2g0_nn (Int.natCast_dvd_natCast.mp d)
        simp only [h, hne1, hne2, hnd, or_self]
      · have hne0 : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
        have hnem : (m : ℤ) + (n : ℤ) ≠ (m : ℤ) := by omega
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ ((m : ℤ) + (n : ℤ)) := fun d ↦ by
          have d' : ((2 * g0 : ℕ) : ℤ) ∣ ((m + n : ℕ) : ℤ) := by push_cast; exact d
          exact h2g0_nmn (Int.natCast_dvd_natCast.mp d')
        simp only [h, hne0, hnem, hnd, or_self]
    have hcard1 : (lambdaIdx lam 1).card = m := by
      have heq : lambdaIdx lam 1 = Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = (m : ℤ) := by
        ext p; simp [hL1 p]
      rw [heq, hP (fun z ↦ z = 0 ∨ z = (m : ℤ))]
      have hmn_ne : n ≠ m := fun h ↦ h2g0_nn (h ▸ h2g0_m)
      have h1 : ¬ ((n : ℤ) = 0 ∨ (n : ℤ) = (m : ℤ)) := by omega
      have h2 : ¬ ((m : ℤ) + (n : ℤ) = 0 ∨ (m : ℤ) + (n : ℤ) = (m : ℤ)) := by omega
      simp only [true_or, or_true, ↓reduceIte, h1, h2, add_zero]
      omega
    have ht_ex : ∃ p, lam p = (m : ℤ) := by
      have hc := hP (· = (m : ℤ))
      have hpos : 0 < (Finset.univ.filter fun p ↦ lam p = (m : ℤ)).card := by
        rw [hc]; simp only [↓reduceIte]; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p, (Finset.mem_filter.mp hp).2⟩
    exact hfinish m (by omega) hL1 (Or.inl (by rw [hcard1]; nlinarith)) (by omega) ht_ex

/-- **Small Rook graph `1/2`-split witness (`K_2 □ K_4`)**: on `K_2 □ K_4` (`N = 8`, eigenvalues
`0(1), 2(1), 4(3), 6(3)`), `|Λ_1| = 4` and `|Λ_0| = 8`, hitting a non-final `1/2` split at level 0
(`d_L = 2`). -/
theorem rookGraph_two_four_split_half :
    ∃ lam : Fin 2 × Fin 4 → ℤ,
      (∀ p, ((rookGraph 2 4).isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) ∧
      spectralDepth lam = 2 ∧
      2 * (lambdaIdx lam 1).card = (lambdaIdx lam 0).card := by
  obtain ⟨lam, hlam, hmem, _, hP⟩ := lapMatrix_rookGraph_eigenvalues (m := 2) (n := 4)
    (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hmem hP
  have himg0 : Finset.univ.image lam = {0, 2, 4, 6} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl⟩; rcases hmem p with h | h | h | h <;> simp [h]
    · rintro (rfl | rfl | rfl | rfl)
      · obtain ⟨p, hp⟩ := Finset.card_pos.mp
          (by rw [hP (· = 0)]; norm_num : 0 < (Finset.univ.filter fun p ↦ lam p = 0).card)
        exact ⟨p, (Finset.mem_filter.mp hp).2⟩
      · obtain ⟨p, hp⟩ := Finset.card_pos.mp
          (by rw [hP (· = 2)]; norm_num : 0 < (Finset.univ.filter fun p ↦ lam p = 2).card)
        exact ⟨p, (Finset.mem_filter.mp hp).2⟩
      · obtain ⟨p, hp⟩ := Finset.card_pos.mp
          (by rw [hP (· = 4)]; norm_num : 0 < (Finset.univ.filter fun p ↦ lam p = 4).card)
        exact ⟨p, (Finset.mem_filter.mp hp).2⟩
      · obtain ⟨p, hp⟩ := Finset.card_pos.mp
          (by rw [hP (· = 6)]; norm_num : 0 < (Finset.univ.filter fun p ↦ lam p = 6).card)
        exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  have hg0 : setGcd ((lambdaIdx lam 0).image lam) = 2 := by
    rw [lambdaIdx_zero, himg0, setGcd_eq]; decide
  have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = 4 := by
    intro p
    rw [lambdaIdx_succ, hg0, lambdaIdx_zero, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rcases hmem p with h | h | h | h <;> simp [h]
  have himg1 : (lambdaIdx lam 1).image lam = {0, 4} := by
    ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (hL1 p).mp hp
    · rintro (rfl | rfl)
      · obtain ⟨p, hp⟩ := Finset.card_pos.mp
          (by rw [hP (· = 0)]; norm_num : 0 < (Finset.univ.filter fun p ↦ lam p = 0).card)
        have h0 := (Finset.mem_filter.mp hp).2
        exact ⟨p, (hL1 p).mpr (Or.inl h0), h0⟩
      · obtain ⟨p, hp⟩ := Finset.card_pos.mp
          (by rw [hP (· = 4)]; norm_num : 0 < (Finset.univ.filter fun p ↦ lam p = 4).card)
        have h4 := (Finset.mem_filter.mp hp).2
        exact ⟨p, (hL1 p).mpr (Or.inr h4), h4⟩
  have hg1 : setGcd ((lambdaIdx lam 1).image lam) = 4 := by
    rw [himg1, setGcd_eq]; decide
  have hL2 : ∀ p, p ∈ lambdaIdx lam 2 ↔ lam p = 0 := by
    intro p
    rw [lambdaIdx_succ, Finset.mem_filter, hL1 p, hg1]
    rcases hmem p with h | h | h | h <;> simp [h]
  have hd : spectralDepth lam = 2 := by
    rw [spectralDepth_eq_iff]
    refine ⟨fun p hp ↦ (hL2 p).mp hp, fun r hr ↦ ?_⟩
    obtain ⟨p, hp⟩ := Finset.card_pos.mp
      (by rw [hP (· = 4)]; norm_num : 0 < (Finset.univ.filter fun p ↦ lam p = 4).card)
    have h4 := (Finset.mem_filter.mp hp).2
    interval_cases r
    · exact ⟨p, by rw [lambdaIdx_zero]; exact Finset.mem_univ p, by omega⟩
    · exact ⟨p, (hL1 p).mpr (Or.inr h4), by omega⟩
  have hc1 : (lambdaIdx lam 1).card = 4 := by
    have heq : lambdaIdx lam 1 = Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = 4 := by
      ext p; simp [hL1 p]
    rw [heq, hP (fun z ↦ z = 0 ∨ z = 4)]; norm_num
  have hc0 : (lambdaIdx lam 0).card = 8 := by
    rw [lambdaIdx_zero, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact ⟨lam, hlam, hd, by omega⟩

end RookGraphs

/-! ### 3. Square Graph `Q_2` and Complete-Square Graphs `K_n □ Q_2` (`main.tex:378`) -/

end Papers.arxiv_2307_16133
