module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2307_16133.EigenbasisFrame
public import Papers.arxiv_2307_16133.TwoDimReachability

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cartesian Products and Rook Graphs (Applications, `main.tex:376-377`)

Formalizes the graph Cartesian-product spectral theory and Rook-graph application in Wang, Jiang,
Feng, and Li (`arXiv:2307.16133v4`, `main.tex:376-377`) on Mathlib's
canonical `SimpleGraph.boxProd` (`G □ H`):

* General Kronecker Laplacian spectrum of `G □ H`, connectedness, and vertex-transitivity.
* **Rook graphs** `K_m □ K_n`: connected, vertex-transitive, `m * n` vertices, at most `4`
  distinct integer Laplacian eigenvalues; deterministic `O(√(mn))` search for `m, n ≥ 8`
  (`rookGraph_deterministic_search`, `p ≤ (25/2) √(mn)`) and unconditionally for all
  `m, n ≥ 1` (`rookGraph_deterministic_search_all`); plus a witness that `K_2 □ K_4` hits a
  non-final `1/2` split (`|Λ_1| / |Λ_0| = 4 / 8`).

## Main definitions

* `Papers.arxiv_2307_16133.rookGraph`: `K_m □ K_n` on `Fin m × Fin n`.

## Main results

* `Papers.arxiv_2307_16133.lapMatrix_boxProd_eigenvalues`: exact integer Laplacian multiset of
  `G □ H` equals `{ λ_a + μ_b }`.
* `Papers.arxiv_2307_16133.rookGraph_deterministic_search`: deterministic search on `K_m □ K_n`
  for all `m, n ≥ 8` with `p ≤ (25 / 2) * √(m * n)` and exact probability `1`.
* `Papers.arxiv_2307_16133.rookGraph_deterministic_search_all`: deterministic `O(√(mn))` spatial
  search on `K_m □ K_n` for **all** `m ≥ 1, n ≥ 1`.
* `Papers.arxiv_2307_16133.rookGraph_two_four_split_half`: `K_2 □ K_4` hits `|Λ_1|/|Λ_0| = 1/2`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum SimpleGraph

namespace Papers.arxiv_2307_16133

/-! ### 1. Cartesian Product `G □ H`: Connectedness, Vertex-Transitivity, Spectrum -/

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
    (hG : G.IsVertexTransitive) (hH : H.IsVertexTransitive) : (G □ H).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro p q
  obtain ⟨φ, hφ⟩ := hG p.1 q.1
  obtain ⟨ψ, hψ⟩ := hH p.2 q.2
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
private noncomputable def kronVec {V W : Type*}
    (x : EuclideanSpace ℝ V) (y : EuclideanSpace ℝ W) : EuclideanSpace ℝ (V × W) :=
  WithLp.toLp 2 fun p ↦ x.ofLp p.1 * y.ofLp p.2

private lemma inner_kronVec {V W : Type*} [Fintype V] [Fintype W]
    (x₁ x₂ : EuclideanSpace ℝ V) (y₁ y₂ : EuclideanSpace ℝ W) :
    inner ℝ (kronVec x₁ y₁) (kronVec x₂ y₂) =
      inner ℝ x₁ x₂ * inner ℝ y₁ y₂ := by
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
      (G.neighborFinset u ×ˢ ({v} : Finset W)) ∪
        (({u} : Finset V) ×ˢ H.neighborFinset v) := by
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
  iterate 3
    rw [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.mulVec_diagonal]
  have hadj : ((G □ H).adjMatrix ℝ *ᵥ (kronVec x y).ofLp) (u, v) =
      (G.adjMatrix ℝ *ᵥ x.ofLp) u * y.ofLp v + x.ofLp u * (H.adjMatrix ℝ *ᵥ y.ofLp) v := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, SimpleGraph.adjMatrix_apply,
      SimpleGraph.boxProd_adj, kronVec]
    have hsplit : ∀ (a : V) (b : W),
        (if G.Adj u a ∧ v = b ∨ H.Adj v b ∧ u = a then (1 : ℝ) else 0) *
          (x.ofLp a * y.ofLp b) =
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
eigenvalues `lamG` and `lamH`, then `G □ H` has integer eigenvalues `lam : V × W → ℤ`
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
    have hdim : Module.finrank ℝ (Submodule.span ℝ (e '' (T z : Set (V × W)))) =
        (T z).card := by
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
  have hlam : ∀ p, hGH.eigenvalues p = (lam p : ℝ) :=
    fun p ↦ (Classical.choose_spec (hall_Z p)).2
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
  have hpart : ∀ (h : ι → ℤ), (∀ i, P (h i) → h i ∈ Z) →
      (Finset.univ.filter fun i ↦ P (h i)).card =
        ∑ z ∈ Z, (Finset.univ.filter fun i ↦ h i = z).card := by
    intro h hsub
    have hdisj : Set.PairwiseDisjoint (↑Z : Set ℤ)
        (fun z ↦ Finset.univ.filter fun i ↦ h i = z) :=
      fun z₁ _ z₂ _ hne ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hi ↦ ⟨h i, hsub i hi, rfl⟩,
      fun ⟨z, hz, heq⟩ ↦ heq ▸ (Finset.mem_filter.mp hz).2⟩
  rw [hpart f (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), hi⟩),
      hpart g (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), hi⟩)]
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

theorem isVertexTransitive_rookGraph (m n : ℕ) : (rookGraph m n).IsVertexTransitive :=
  isVertexTransitive_boxProd (isVertexTransitive_completeGraph m)
    (isVertexTransitive_completeGraph n)

/-- **Rook graph Laplacian spectrum (`main.tex:377`)**: `K_m □ K_n` (`m, n ≥ 1`) has at most `4`
distinct integer Laplacian eigenvalues `{0, m, n, m + n}`, with exact weighted predicate count. -/
theorem lapMatrix_rookGraph_eigenvalues {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ lam : Fin m × Fin n → ℤ,
      (∀ p, ((rookGraph m n).isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) ∧
      (∀ p, lam p = 0 ∨ lam p = (m : ℤ) ∨
        lam p = (n : ℤ) ∨ lam p = (m : ℤ) + (n : ℤ)) ∧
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
      have hc : ∀ a ∈ Am, ∀ b ∈ Bn, lamG a + lamH b = (m : ℤ) + (n : ℤ) :=
        fun a ha b hb ↦ by rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [hc a ha b hb]]
      by_cases hP : P ((m : ℤ) + (n : ℤ)) <;> simp [Am, Bn, hcGm, hcHn, hP]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3, h4]
    ring
  have hmem : ∀ p : Fin m × Fin n,
      lam p = 0 ∨ lam p = (m : ℤ) ∨ lam p = (n : ℤ) ∨ lam p = (m : ℤ) + (n : ℤ) := by
    intro p
    have h0 := hP_formula
      (fun z ↦ ¬ (z = 0 ∨ z = (m : ℤ) ∨ z = (n : ℤ) ∨ z = (m : ℤ) + (n : ℤ)))
    simp only [true_or, or_true, not_true_eq_false, ↓reduceIte, add_zero] at h0
    by_contra hnot
    have hmem_f : p ∈ Finset.univ.filter (fun q : Fin m × Fin n ↦
        ¬ (lam q = 0 ∨ lam q = (m : ℤ) ∨ lam q = (n : ℤ) ∨
          lam q = (m : ℤ) + (n : ℤ))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnot⟩
    have hpos := Finset.card_pos.mpr ⟨p, hmem_f⟩
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  have hcard_le : (Finset.univ.image lam).card ≤ 4 := by
    have hsub : Finset.univ.image lam ⊆
        ({0, (m : ℤ), (n : ℤ), (m : ℤ) + (n : ℤ)} : Finset ℤ) := by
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

/-- Shared 2-adic spectral partition analysis for `rookGraph m n` (`2 ≤ m, 2 ≤ n`). -/
private lemma rookGraph_2adic_cases {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ lam : Fin m × Fin n → ℤ,
      (∀ p, ((rookGraph m n).isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) ∧
      spectralDepth lam = 2 ∧
      (lambdaIdx lam 0).card = m * n ∧
      (lambdaIdx lam 2).card = 1 ∧
      (((lambdaIdx lam 1).card = n ∧ (m = 2 → 4 ∣ n) ∧ m ≠ n) ∨
       ((lambdaIdx lam 1).card = 1 + (m - 1) * (n - 1) ∧ (m = 2 → n % 2 = 0)) ∨
       ((lambdaIdx lam 1).card = m ∧ (m = 2 → n % 2 = 1) ∧ n ≠ m)) := by
  obtain ⟨lam, hlam, hmem, _, hP⟩ := lapMatrix_rookGraph_eigenvalues (m := m) (n := n)
    (by omega) (by omega)
  obtain ⟨a, u, hu, hm_eq⟩ := exists_two_pow_mul_odd (m := m) (by omega)
  obtain ⟨b, v, hv, hn_eq⟩ := exists_two_pow_mul_odd (m := n) (by omega)
  have hcard_pos_eq : ∀ z : ℤ, 0 < (Finset.univ.filter fun p ↦ lam p = z).card →
      ∃ p, lam p = z :=
    fun z hpos ↦ let ⟨p, hp⟩ := Finset.card_pos.mp hpos; ⟨p, (Finset.mem_filter.mp hp).2⟩
  have himg0 : Finset.univ.image lam = {0, (m : ℤ), (n : ℤ), (m : ℤ) + (n : ℤ)} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ hmem p, ?_⟩
    rintro (rfl | rfl | rfl | rfl) <;> refine hcard_pos_eq _ ?_
    · rw [hP (· = 0)]; simp
    · rw [hP (· = (m : ℤ))]; simp only [↓reduceIte]; omega
    · rw [hP (· = (n : ℤ))]; simp only [↓reduceIte]; omega
    · rw [hP (· = (m : ℤ) + (n : ℤ))]; simp only [↓reduceIte]
      have hmul : 0 < (m - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega); omega
  set g0 : ℕ := setGcd ((lambdaIdx lam 0).image lam)
  have hg0_eq : g0 = Nat.gcd m n := by
    have h0_mem : (m : ℤ) ∈ (lambdaIdx lam 0).image lam := by rw [lambdaIdx_zero, himg0]; simp
    have hdvd : g0 ∣ Nat.gcd m n := Nat.dvd_gcd
      (Int.natCast_dvd_natCast.mp (setGcd_dvd h0_mem))
      (Int.natCast_dvd_natCast.mp (setGcd_dvd (by rw [lambdaIdx_zero, himg0]; simp)))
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
      exact Finset.dvd_gcd fun z hz ↦ Int.natCast_dvd.mp (hd_all z (Finset.mem_filter.mp hz).1)
    exact Nat.dvd_antisymm hdvd hge
  have hdepth : ∀ (t_val : ℕ), 0 < t_val →
      (∀ p : Fin m × Fin n, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = (t_val : ℤ)) →
      (∃ p : Fin m × Fin n, lam p = (t_val : ℤ)) →
      spectralDepth lam = 2 ∧ (lambdaIdx lam 0).card = m * n ∧ (lambdaIdx lam 2).card = 1 := by
    intro t_val ht_pos hL1 ht_ex
    have himg1 : (lambdaIdx lam 1).image lam = {0, (t_val : ℤ)} := by
      ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ (hL1 p).mp hp, ?_⟩
      rintro (rfl | rfl)
      · obtain ⟨p, hp⟩ := hcard_pos_eq 0 (by rw [hP (· = 0)]; simp)
        exact ⟨p, (hL1 p).mpr (Or.inl hp), hp⟩
      · obtain ⟨p, hp⟩ := ht_ex; exact ⟨p, (hL1 p).mpr (Or.inr hp), hp⟩
    have hg1 : setGcd ((lambdaIdx lam 1).image lam) = t_val := by
      have hne : (({0, (t_val : ℤ)} : Finset ℤ).filter (· ≠ 0)) = {(t_val : ℤ)} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h, h0⟩ ↦ h.resolve_left h0, fun h ↦ ⟨Or.inr h, by omega⟩⟩
      rw [himg1, setGcd_eq, hne]; simp [Int.natAbs_natCast]
    have hL2 : ∀ p, p ∈ lambdaIdx lam 2 ↔ lam p = 0 := fun p ↦ by
      rw [lambdaIdx_succ, Finset.mem_filter, hL1 p, hg1]
      refine ⟨?_, fun h0 ↦ ⟨Or.inl h0, h0 ▸ dvd_zero _⟩⟩
      rintro ⟨h0 | ht, hdvd⟩
      · exact h0
      · rw [ht] at hdvd; have := Nat.le_of_dvd ht_pos (Int.natCast_dvd_natCast.mp hdvd); omega
    have hd : spectralDepth lam = 2 := by
      rw [spectralDepth_eq_iff]
      refine ⟨fun p hp ↦ (hL2 p).mp hp, fun r hr ↦ ?_⟩
      obtain ⟨p, hp⟩ := ht_ex
      interval_cases r
      · exact ⟨p, by rw [lambdaIdx_zero]; exact Finset.mem_univ p, by omega⟩
      · exact ⟨p, (hL1 p).mpr (Or.inr hp), by omega⟩
    have hcard0 : (lambdaIdx lam 0).card = m * n := by
      rw [lambdaIdx_zero, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hcard2 : (lambdaIdx lam 2).card = 1 := by
      have heq : lambdaIdx lam 2 = Finset.univ.filter fun p ↦ lam p = 0 := by
        ext p; simp [hL2 p]
      rw [heq, hP (· = 0)]
      have hne1 : (m : ℤ) ≠ 0 := by omega
      have hne2 : (n : ℤ) ≠ 0 := by omega
      have hne3 : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
      simp only [hne1, hne2, hne3, ↓reduceIte, add_zero]
    exact ⟨hd, hcard0, hcard2⟩
  have hlt_dvd : ∀ {a₁ b₁ u₁ v₁ x₁ y₁ : ℕ}, x₁ = 2 ^ a₁ * u₁ → y₁ = 2 ^ b₁ * v₁ →
      u₁ % 2 = 1 → v₁ % 2 = 1 → a₁ < b₁ → g0 = Nat.gcd x₁ y₁ →
      ¬ (2 * g0 ∣ x₁) ∧ 2 * g0 ∣ y₁ ∧ ¬ (2 * g0 ∣ x₁ + y₁) ∧ x₁ ≠ y₁ := by
    intro a₁ b₁ u₁ v₁ x₁ y₁ hx hy hu₁ hv₁ hab₁ hgcd
    have h2a_g0 : 2 ^ a₁ ∣ g0 := by
      rw [hgcd]; exact Nat.dvd_gcd ⟨u₁, hx⟩ ⟨2 ^ (b₁ - a₁) * v₁, by
        rw [hy, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hab₁)]⟩
    have h2a1_ng0 : ¬ (2 ^ (a₁ + 1) ∣ g0) := fun hd ↦
      not_two_pow_succ_dvd_mul_odd hu₁ (hx ▸ hd.trans (hgcd ▸ Nat.gcd_dvd_left x₁ y₁))
    have hnx : ¬ (2 * g0 ∣ x₁) := fun hd ↦ not_two_pow_succ_dvd_mul_odd hu₁ (hx ▸
      ((by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 h2a_g0 : 2 ^ (a₁ + 1) ∣ 2 * g0).trans hd))
    have hy_dvd : 2 * g0 ∣ y₁ := by
      obtain ⟨q, hq⟩ := h2a_g0
      have hq_odd : q % 2 = 1 := by
        by_contra hev
        obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
        exact h2a1_ng0 ⟨r, by rw [hq, pow_succ]; ring⟩
      have hq_dvd_y : q ∣ y₁ :=
        dvd_trans ⟨2 ^ a₁, by rw [hq, mul_comm]⟩ (hgcd ▸ Nat.gcd_dvd_right x₁ y₁)
      have h2a1_y : 2 ^ (a₁ + 1) ∣ y₁ := ⟨2 ^ (b₁ - (a₁ + 1)) * v₁, by
        rw [hy, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
      have hcop : Nat.Coprime (2 ^ (a₁ + 1)) q := Nat.Coprime.pow_left _
        ((Nat.prime_two.coprime_iff_not_dvd).mpr fun ⟨_, hr⟩ ↦ by omega)
      rw [show 2 * g0 = 2 ^ (a₁ + 1) * q by rw [hq, pow_succ']; ring]
      exact hcop.mul_dvd_of_dvd_of_dvd h2a1_y hq_dvd_y
    exact ⟨hnx, hy_dvd, fun h ↦ hnx ((Nat.dvd_add_left hy_dvd).mp h), fun h ↦ hnx (h ▸ hy_dvd)⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨h2g0_nm, h2g0_n, h2g0_nmn, hmn_ne⟩ := hlt_dvd hm_eq hn_eq hu hv hab hg0_eq
    have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = (n : ℤ) := by
      intro p; rw [lambdaIdx_succ, Finset.mem_filter]
      change p ∈ lambdaIdx lam 0 ∧ ((2 * g0 : ℕ) : ℤ) ∣ lam p ↔ _
      rw [lambdaIdx_zero]; simp only [Finset.mem_univ, true_and]
      rcases hmem p with h | h | h | h
      · simp [h]
      · have hne1 : (m : ℤ) ≠ 0 := by omega
        have hne2 : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hmn_ne
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ (m : ℤ) :=
          fun d ↦ h2g0_nm (Int.natCast_dvd_natCast.mp d)
        simp only [h, hne1, hne2, hnd, or_self]
      · simp only [h, Int.natCast_dvd_natCast.mpr h2g0_n, or_true]
      · have hne0 : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
        have hnen : (m : ℤ) + (n : ℤ) ≠ (n : ℤ) := by omega
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ ((m : ℤ) + (n : ℤ)) := fun d ↦ by
          have d' : ((2 * g0 : ℕ) : ℤ) ∣ ((m + n : ℕ) : ℤ) := by push_cast; exact d
          exact h2g0_nmn (Int.natCast_dvd_natCast.mp d')
        simp only [h, hne0, hnen, hnd, or_self]
    have hcard1 : (lambdaIdx lam 1).card = n := by
      rw [show lambdaIdx lam 1 = Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = (n : ℤ) by
        ext p; simp [hL1 p], hP (fun z ↦ z = 0 ∨ z = (n : ℤ))]
      have h1 : ¬ ((m : ℤ) = 0 ∨ (m : ℤ) = (n : ℤ)) := by omega
      have h2 : ¬ ((m : ℤ) + (n : ℤ) = 0 ∨ (m : ℤ) + (n : ℤ) = (n : ℤ)) := by omega
      simp only [true_or, or_true, ↓reduceIte, h1, h2, add_zero]; omega
    obtain ⟨p_ex, hp_ex⟩ :=
      hcard_pos_eq (n : ℤ) (by rw [hP (· = (n : ℤ))]; simp only [↓reduceIte]; omega)
    have hm2_4n : m = 2 → 4 ∣ n := by
      intro hm2; subst hm2
      have ha1 : a = 1 := by
        rcases Nat.lt_trichotomy a 1 with ha0 | rfl | ha2
        · simp [show a = 0 by omega] at hm_eq; omega
        · rfl
        · have : 4 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) ha2)
          nlinarith [show 0 < u by omega]
      exact ⟨2 ^ (b - 2) * v, by
        rw [hn_eq, show (4 : ℕ) = 2 ^ 2 by norm_num, ← mul_assoc, ← pow_add,
          show 2 + (b - 2) = b by omega]⟩
    obtain ⟨hd, h0, h2⟩ := hdepth n (by omega) hL1 ⟨p_ex, hp_ex⟩
    exact ⟨lam, hlam, hd, h0, h2, Or.inl ⟨hcard1, hm2_4n, hmn_ne⟩⟩
  · have h2a_g0 : 2 ^ a ∣ g0 := by rw [hg0_eq]; exact Nat.dvd_gcd ⟨u, hm_eq⟩ ⟨v, hn_eq⟩
    have h2g0_nm : ¬ (2 * g0 ∣ m) := fun hd ↦ not_two_pow_succ_dvd_mul_odd hu (hm_eq ▸
      ((by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 h2a_g0 : 2 ^ (a + 1) ∣ 2 * g0).trans hd))
    have h2g0_nn : ¬ (2 * g0 ∣ n) := fun hd ↦ not_two_pow_succ_dvd_mul_odd hv (hn_eq ▸
      ((by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 h2a_g0 : 2 ^ (a + 1) ∣ 2 * g0).trans hd))
    have h2g0_mn : 2 * g0 ∣ m + n := by
      obtain ⟨x, hx⟩ := hg0_eq ▸ Nat.gcd_dvd_left m n
      obtain ⟨y, hy⟩ := hg0_eq ▸ Nat.gcd_dvd_right m n
      have hx_odd : x % 2 = 1 := by
        by_contra h
        have hxm : 2 * (x / 2) = x := by omega
        exact h2g0_nm ⟨x / 2, by calc m = g0 * x := hx
          _ = g0 * (2 * (x / 2)) := by rw [hxm]
          _ = 2 * g0 * (x / 2) := by ring⟩
      have hy_odd : y % 2 = 1 := by
        by_contra h
        have hym : 2 * (y / 2) = y := by omega
        exact h2g0_nn ⟨y / 2, by calc n = g0 * y := hy
          _ = g0 * (2 * (y / 2)) := by rw [hym]
          _ = 2 * g0 * (y / 2) := by ring⟩
      exact ⟨(x + y) / 2, by
        have hxy : 2 * ((x + y) / 2) = x + y := by omega
        calc m + n = g0 * (x + y) := by rw [hx, hy, mul_add]
          _ = g0 * (2 * ((x + y) / 2)) := by rw [hxy]
          _ = 2 * g0 * ((x + y) / 2) := by ring⟩
    have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = ((m + n : ℕ) : ℤ) := by
      intro p; rw [lambdaIdx_succ, Finset.mem_filter]
      change p ∈ lambdaIdx lam 0 ∧ ((2 * g0 : ℕ) : ℤ) ∣ lam p ↔ _
      rw [lambdaIdx_zero]; simp only [Finset.mem_univ, true_and, Nat.cast_add]
      rcases hmem p with h | h | h | h
      · simp [h]
      · have hne1 : (m : ℤ) ≠ 0 := by omega
        have hne2 : (m : ℤ) ≠ (m : ℤ) + (n : ℤ) := by omega
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ (m : ℤ) :=
          fun d ↦ h2g0_nm (Int.natCast_dvd_natCast.mp d)
        simp only [h, hne1, hne2, hnd, or_self]
      · have hne1 : (n : ℤ) ≠ 0 := by omega
        have hne2 : (n : ℤ) ≠ (m : ℤ) + (n : ℤ) := by omega
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ (n : ℤ) :=
          fun d ↦ h2g0_nn (Int.natCast_dvd_natCast.mp d)
        simp only [h, hne1, hne2, hnd, or_self]
      · have hd : ((2 * g0 : ℕ) : ℤ) ∣ (m : ℤ) + (n : ℤ) := by
          have := Int.natCast_dvd_natCast.mpr h2g0_mn; push_cast at this; exact this
        simp only [h, hd, or_true]
    have hcard1 : (lambdaIdx lam 1).card = 1 + (m - 1) * (n - 1) := by
      rw [show lambdaIdx lam 1 =
          Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = (m : ℤ) + (n : ℤ) by
          ext p; simp [hL1 p],
        hP (fun z ↦ z = 0 ∨ z = (m : ℤ) + (n : ℤ))]
      have h1 : ¬ ((m : ℤ) = 0 ∨ (m : ℤ) = (m : ℤ) + (n : ℤ)) := by omega
      have h2 : ¬ ((n : ℤ) = 0 ∨ (n : ℤ) = (m : ℤ) + (n : ℤ)) := by omega
      simp only [true_or, or_true, ↓reduceIte, h1, h2, add_zero]
    obtain ⟨p_ex, hp_ex⟩ := hcard_pos_eq ((m : ℤ) + (n : ℤ)) (by
      rw [hP (· = (m : ℤ) + (n : ℤ))]; simp only [↓reduceIte]
      have hmul_pos : 0 < (m - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega); omega)
    have hm2_ev : m = 2 → n % 2 = 0 := by
      intro hm2; subst hm2
      have ha1 : 1 ≤ a := by
        by_contra hlt; simp [show a = 0 by omega] at hm_eq; omega
      have h2n : 2 ∣ n := ⟨2 ^ (a - 1) * v, by
        rw [hn_eq, ← mul_assoc, ← pow_succ', show a - 1 + 1 = a by omega]⟩
      omega
    obtain ⟨hd, h0, h2⟩ := hdepth (m + n) (by omega) hL1 ⟨p_ex, by push_cast; exact hp_ex⟩
    exact ⟨lam, hlam, hd, h0, h2, Or.inr (Or.inl ⟨hcard1, hm2_ev⟩)⟩
  · obtain ⟨h2g0_nn, h2g0_m, h2g0_nmn, hnm_ne⟩ :=
      hlt_dvd hn_eq hm_eq hv hu hba (hg0_eq.trans (Nat.gcd_comm m n))
    have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = (m : ℤ) := by
      intro p; rw [lambdaIdx_succ, Finset.mem_filter]
      change p ∈ lambdaIdx lam 0 ∧ ((2 * g0 : ℕ) : ℤ) ∣ lam p ↔ _
      rw [lambdaIdx_zero]; simp only [Finset.mem_univ, true_and]
      rcases hmem p with h | h | h | h
      · simp [h]
      · simp only [h, Int.natCast_dvd_natCast.mpr h2g0_m, or_true]
      · have hne1 : (n : ℤ) ≠ 0 := by omega
        have hne2 : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast hnm_ne
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ (n : ℤ) :=
          fun d ↦ h2g0_nn (Int.natCast_dvd_natCast.mp d)
        simp only [h, hne1, hne2, hnd, or_self]
      · have hne0 : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
        have hnem : (m : ℤ) + (n : ℤ) ≠ (m : ℤ) := by omega
        have hnd : ¬ ((2 * g0 : ℕ) : ℤ) ∣ ((m : ℤ) + (n : ℤ)) := fun d ↦ by
          have d' : ((2 * g0 : ℕ) : ℤ) ∣ ((m + n : ℕ) : ℤ) := by push_cast; exact d
          exact h2g0_nmn (Nat.add_comm m n ▸ Int.natCast_dvd_natCast.mp d')
        simp only [h, hne0, hnem, hnd, or_self]
    have hcard1 : (lambdaIdx lam 1).card = m := by
      rw [show lambdaIdx lam 1 = Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = (m : ℤ) by
        ext p; simp [hL1 p], hP (fun z ↦ z = 0 ∨ z = (m : ℤ))]
      have h1 : ¬ ((n : ℤ) = 0 ∨ (n : ℤ) = (m : ℤ)) := by omega
      have h2 : ¬ ((m : ℤ) + (n : ℤ) = 0 ∨ (m : ℤ) + (n : ℤ) = (m : ℤ)) := by omega
      simp only [true_or, or_true, ↓reduceIte, h1, h2, add_zero]; omega
    obtain ⟨p_ex, hp_ex⟩ :=
      hcard_pos_eq (m : ℤ) (by rw [hP (· = (m : ℤ))]; simp only [↓reduceIte]; omega)
    have hm2_odd : m = 2 → n % 2 = 1 := by
      intro hm2; subst hm2
      have ha1 : a = 1 := by
        rcases Nat.lt_trichotomy a 1 with ha0 | rfl | ha2
        · simp [show a = 0 by omega] at hm_eq; omega
        · rfl
        · have : 4 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) ha2)
          nlinarith [show 0 < u by omega]
      rw [hn_eq, show b = 0 by omega]; simpa using hv
    obtain ⟨hd, h0, h2⟩ := hdepth m (by omega) hL1 ⟨p_ex, hp_ex⟩
    exact ⟨lam, hlam, hd, h0, h2, Or.inr (Or.inr ⟨hcard1, hm2_odd, hnm_ne⟩)⟩

/-- **Deterministic spatial search on Rook graphs `K_m □ K_n` (`main.tex:377`)**:
For every `m ≥ 8` and `n ≥ 8`, `K_m □ K_n` has spectral depth `d_L = 2` with all splits
separated (`|Λ_{k+1}| / |Λ_k| ∉ (1/4, 3/4)`), so Theorem 1 yields marked-vertex-independent
schedules with `p ≤ (25 / 2) * √(m * n)` and exact measurement probability `1`. -/
theorem rookGraph_deterministic_search {m n : ℕ} (hm : 8 ≤ m) (hn : 8 ≤ n) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ (25 / 2 : ℝ) * Real.sqrt ((m * n : ℕ) : ℝ) ∧
      ∀ v : Fin m × Fin n,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph m n).lapMatrix ℂ) v θ t) (uniformState (Fin m × Fin n))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  obtain ⟨lam, hlam, hd, hcard0, hcard2, hcases⟩ :=
    rookGraph_2adic_cases (m := m) (n := n) (by omega) (by omega)
  have hL1_ge4 : 4 ≤ (lambdaIdx lam 1).card := by
    rcases hcases with ⟨hc1, _, _⟩ | ⟨hc1, _⟩ | ⟨hc1, _⟩
    · omega
    · have := Nat.mul_le_mul (show 2 ≤ m - 1 by omega) (show 2 ≤ n - 1 by omega); omega
    · omega
  have hsep0 : 4 * (lambdaIdx lam 1).card ≤ m * n ∨
      3 * (m * n) ≤ 4 * (lambdaIdx lam 1).card := by
    rcases hcases with ⟨hc1, _, _⟩ | ⟨hc1, _⟩ | ⟨hc1, _⟩
    · left; rw [hc1]; nlinarith
    · right; rw [hc1]
      have h1 : (m - 1) * (n - 1) + m + n = m * n + 1 := by
        zify [show 1 ≤ m by omega, show 1 ≤ n by omega]; ring
      have hquad : 16 ≤ (m - 4) * (n - 4) :=
        Nat.mul_le_mul (show 4 ≤ m - 4 by omega) (show 4 ≤ n - 4 by omega)
      have hexp : (m - 4) * (n - 4) + 4 * m + 4 * n = m * n + 16 := by
        zify [show 4 ≤ m by omega, show 4 ≤ n by omega]; ring
      omega
    · left; rw [hc1]; nlinarith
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
  rw [show ((5 : ℝ) ^ 2 / 2 : ℝ) = 25 / 2 by norm_num] at hp
  exact ⟨p, γ, θ, t, hp, hsearch⟩

/-- **Small Rook graph `1/2`-split witness (`K_2 □ K_4`)**: on `K_2 □ K_4` (`N = 8`, eigenvalues
`0(1), 2(1), 4(3), 6(3)`), `|Λ_1| = 4` and `|Λ_0| = 8`, hitting a non-final `1/2` split at level 0
(`d_L = 2`). -/
theorem rookGraph_two_four_split_half :
    ∃ lam : Fin 2 × Fin 4 → ℤ,
      (∀ p, ((rookGraph 2 4).isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) ∧
      spectralDepth lam = 2 ∧
      2 * (lambdaIdx lam 1).card = (lambdaIdx lam 0).card := by
  obtain ⟨lam, hlam, hd, hcard0, _, hcases⟩ :=
    rookGraph_2adic_cases (m := 2) (n := 4) (by omega) (by omega)
  refine ⟨lam, hlam, hd, ?_⟩
  rcases hcases with ⟨hc1, _, _⟩ | ⟨hc1, _⟩ | ⟨hc1, hm2_odd, _⟩
  · rw [hc1, hcard0]
  · norm_num at hc1; rw [hc1, hcard0]
  · have := hm2_odd rfl; omega

/-- Symmetry swap `rookGraph m n ≃g rookGraph n m` transporting deterministic search solutions. -/
private lemma rookGraph_swap_search {m n : ℕ} {B : ℝ}
    (h : ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ B * Real.sqrt ((n * m : ℕ) : ℝ) ∧
      ∀ v : Fin n × Fin m,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph n m).lapMatrix ℂ) v θ t) (uniformState (Fin n × Fin m))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ B * Real.sqrt ((m * n : ℕ) : ℝ) ∧
      ∀ v : Fin m × Fin n,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph m n).lapMatrix ℂ) v θ t) (uniformState (Fin m × Fin n))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  obtain ⟨p, γ, θ, t, hp, hnm⟩ := h
  let e : rookGraph n m ≃g rookGraph m n :=
    { toEquiv := Equiv.prodComm (Fin n) (Fin m)
      map_rel_iff' := by
        intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [rookGraph, SimpleGraph.boxProd_adj, Equiv.prodComm_apply, Prod.swap_prod_mk]
        tauto }
  rw [Nat.mul_comm n m] at hp
  exact ⟨p, γ, θ, t, hp, altSearchProd_of_iso e hnm⟩

/-- Universal deterministic search for `rookGraph 1 n` (`1 ≤ n`). -/
private lemma rookGraph_one_any_search {n : ℕ} (hn : 1 ≤ n) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 300 * Real.sqrt ((1 * n : ℕ) : ℝ) ∧
      ∀ v : Fin 1 × Fin n,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph 1 n).lapMatrix ℂ) v θ t) (uniformState (Fin 1 × Fin n))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  let e : (⊤ : SimpleGraph (Fin n)) ≃g rookGraph 1 n :=
    { toEquiv := ⟨fun x ↦ (0, x), Prod.snd, fun _ ↦ rfl,
        fun ⟨a, b⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl⟩
      map_rel_iff' := by intro a b; simp [rookGraph, SimpleGraph.boxProd_adj] }
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨0, 0, Fin.elim0, Fin.elim0, by simp, fun v ↦ ?_⟩
    have hv : ket v = uniformState (Fin 1 × Fin 1) := by
      ext ⟨a, b⟩; simp [ket_apply, uniformState_apply, Subsingleton.elim a v.1,
        Subsingleton.elim b v.2]
    have hrev : ket v = Complex.exp (-Complex.I * (0 : ℂ)) •
        Matrix.toEuclideanLin (altSearchProd ((rookGraph 1 1).lapMatrix ℂ) v Fin.elim0 Fin.elim0)
          (uniformState (Fin 1 × Fin 1)) := by
      simp [altSearchProd_zero, hv]
    exact ⟨hrev, measureProb_singleton_eq_one_of_phase hrev⟩
  · by_cases hn2 : n = 2
    · subst hn2
      obtain ⟨p, γ, θ, t, hp, hK2⟩ := completeGraph_two_deterministic_search
      have hK2s : ∀ u : Fin 2,
          let ψ := Matrix.toEuclideanLin
            (altSearchProd ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ) u
              (fun k ↦ -θ k.rev) (fun k ↦ -t k.rev)) (uniformState (Fin 2))
          ket u =
            Complex.exp (-Complex.I * ((-γ : ℝ) : ℂ)) • ψ ∧ measureProb ψ {u} = 1 := by
        intro u
        have h := altSearchProd_of_altWalkProd
          ((⊤ : SimpleGraph (Fin 2)).isHermitian_lapMatrix ℂ) (hK2 u)
        exact ⟨h, measureProb_singleton_eq_one_of_phase h⟩
      refine ⟨p, -γ, fun k ↦ -θ k.rev, fun k ↦ -t k.rev, ?_, altSearchProd_of_iso e hK2s⟩
      simp only [Nat.one_mul, Nat.cast_ofNat]; linarith [Real.sqrt_nonneg (2 : ℝ)]
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨lam, hlam, hmem, hc0, _⟩ :=
        lapMatrix_completeGraph_eigenvalues (n := n) (by omega)
      have ⟨i_n, hi_n⟩ : ∃ i : Fin n, lam i = (n : ℤ) := by
        have hlt : (Finset.univ.filter fun i : Fin n ↦ lam i = 0).card < Fintype.card (Fin n) := by
          rw [hc0, Fintype.card_fin]; omega
        by_contra hall; push Not at hall
        have hsub : Finset.univ ⊆ Finset.univ.filter fun i : Fin n ↦ lam i = 0 := fun i _ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmem i).resolve_right (hall i)⟩
        have := Finset.card_le_card hsub; rw [Finset.card_univ] at this; omega
      have himg_all : (Finset.univ.image lam) = {0, (n : ℤ)} := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hmem i, ?_⟩
        rintro (rfl | rfl)
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc0]; omega :
            0 < (Finset.univ.filter fun i : Fin n ↦ lam i = 0).card)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        · exact ⟨i_n, hi_n⟩
      have hg0 : setGcd (Finset.univ.image lam) = n := by
        have hne : (({0, (n : ℤ)} : Finset ℤ).filter (· ≠ 0)) = {(n : ℤ)} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, h0⟩ ↦ h.resolve_left h0, fun h ↦ ⟨Or.inr h, by omega⟩⟩
        rw [himg_all, setGcd_eq, hne]; simp [Int.natAbs_natCast]
      have hL1 : ∀ i, i ∈ lambdaIdx lam 1 ↔ lam i = 0 := by
        intro i; rw [lambdaIdx_succ, lambdaIdx_zero, Finset.mem_filter, hg0]
        simp only [Finset.mem_univ, true_and]
        rcases hmem i with h | h
        · simp [h]
        · have hne : (n : ℤ) ≠ 0 := by omega
          have hnd : ¬ ((2 * n : ℕ) : ℤ) ∣ (n : ℤ) := fun d ↦ by
            have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp d); omega
          simp only [h, hne, hnd]
      have hd : spectralDepth lam = 1 := by
        rw [spectralDepth_eq_iff]
        refine ⟨fun i hi ↦ (hL1 i).mp hi, fun r hr ↦ ?_⟩
        interval_cases r
        exact ⟨i_n, by rw [lambdaIdx_zero]; exact Finset.mem_univ i_n, by omega⟩
      have hc1 : (lambdaIdx lam 1).card = 1 := by
        rw [show lambdaIdx lam 1 = Finset.univ.filter fun i : Fin n ↦ lam i = 0 by
          ext i; simp [hL1 i], hc0]
      obtain ⟨p, γ, θ, t, hp, hK⟩ := theorem1_search_of_bounded_away_from_half
        (connected_completeGraph (by omega)) (isVertexTransitive_completeGraph n) hlam
        (δ := 1 / 6) (by norm_num) (fun r hr ↦ by
          rw [hd] at hr; interval_cases r; left
          rw [lambdaIdx_zero, Finset.card_univ, Fintype.card_fin, hc1]
          have h13 : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn3)
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
      rw [hd, Fintype.card_fin] at hp
      refine ⟨p, γ, θ, t, ?_, altSearchProd_of_iso e hK⟩
      have hcoef : ((Real.pi / (3 * (1 / 6 : ℝ)) + 5) ^ 1 / 2 : ℝ) ≤ 300 := by
        norm_num; linarith [Real.pi_lt_d2]
      rw [one_mul]
      exact le_trans hp (mul_le_mul_of_nonneg_right hcoef (by positivity))

/-- Deterministic `p = 2` search on `K_2 □ K_2`. -/
private lemma rookGraph_two_two_search :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 300 * Real.sqrt ((2 * 2 : ℕ) : ℝ) ∧
      ∀ v : Fin 2 × Fin 2,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph 2 2).lapMatrix ℂ) v θ t) (uniformState (Fin 2 × Fin 2))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  obtain ⟨lam, hlam, hmem, _, hP⟩ := lapMatrix_rookGraph_eigenvalues (m := 2) (n := 2)
    (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hmem hP
  let vals : Fin 3 → ℤ := ![0, 2, 4]
  have hinj : Function.Injective vals := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [vals] at hab <;> rfl
  have hcov : ∀ i : Fin 2 × Fin 2, ∃ j : Fin 3, lam i = vals j := fun i ↦ by
    rcases hmem i with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, by simpa [vals] using h⟩
  have hc0 : (Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = vals 0).card = 1 := by
    rw [hP (· = vals 0)]; simp [vals]
  have hc1 : (Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = vals 1).card = 2 := by
    rw [hP (· = vals 1)]; simp [vals]
  have hc2 : (Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = vals 2).card = 1 := by
    rw [hP (· = vals 2)]; simp [vals]
  have hpos : ∀ j : Fin 3,
      0 < (Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = vals j).card := fun j ↦ by
    fin_cases j <;> simp [hc0, hc1, hc2]
  obtain ⟨e, sgn, hsgn, horth, hwalk, hunif, hket⟩ := vt_eigenbasis_frame
    (connected_rookGraph (by omega) (by omega)) (isVertexTransitive_rookGraph 2 2)
    hlam vals hinj rfl hcov hpos (0, 0)
  let w : Fin 3 → ℝ := fun j ↦ Real.sqrt
    (((Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = vals j).card : ℝ) /
      (Fintype.card (Fin 2 × Fin 2) : ℝ))
  have hw_vals : w 0 = 1 / 2 ∧ w 1 = (Real.sqrt 2)⁻¹ ∧ w 2 = 1 / 2 := by
    simp only [w, hc0, hc1, hc2, Fintype.card_prod, Fintype.card_fin]
    refine ⟨?_, ?_, ?_⟩
    · rw [show ((1 : ℕ) : ℝ) / ((2 * 2 : ℕ) : ℝ) = (1 / 2) ^ 2 by norm_num]; simp
    · rw [show ((2 : ℕ) : ℝ) / ((2 * 2 : ℕ) : ℝ) = (Real.sqrt 2)⁻¹ ^ 2 by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
    · rw [show ((1 : ℕ) : ℝ) / ((2 * 2 : ℕ) : ℝ) = (1 / 2) ^ 2 by norm_num]; simp
  change ket ((0 : Fin 2), (0 : Fin 2)) = ∑ j : Fin 3, (w j : ℂ) • e j at hket
  let θ : Fin 2 → ℝ := ![Real.pi / 2, -(Real.pi / 2)]
  let t : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 4]
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs2i : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, hs2]; norm_num
  have hwC : (w 0 : ℂ) = 1 / 2 ∧ (w 1 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ ∧ (w 2 : ℂ) = 1 / 2 :=
    ⟨by rw [hw_vals.1]; norm_num, by rw [hw_vals.2.1]; push_cast; rfl,
      by rw [hw_vals.2.2]; norm_num⟩
  have hval : (vals 0 : ℂ) = 0 ∧ (vals 1 : ℂ) = 2 ∧ (vals 2 : ℂ) = 4 := by simp [vals]
  have he1_1 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 1 : ℂ)) = -Complex.I := by
    rw [hval.2.1, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 2 =
      -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have he1_2 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 2 : ℂ)) = -1 := by
    rw [hval.2.2, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 4 = -Complex.I * (Real.pi : ℂ) by
      push_cast; ring, exp_neg_I_real]; simp
  have he2_1 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals 1 : ℂ)) = -1 := by
    rw [hval.2.1, show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 2 = -Complex.I * (Real.pi : ℂ) by
      push_cast; ring, exp_neg_I_real]; simp
  have he2_2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals 2 : ℂ)) = 1 := by
    rw [hval.2.2, show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 4 =
      -Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have hcθ1 : 1 - Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = 1 - Complex.I := by
    rw [exp_neg_I_real]; simp
  have hcθ2 : 1 - Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = 1 + Complex.I := by
    rw [exp_neg_I_real]; simp
  have heval := vt_altWalkProd_frame horth hwalk hket θ t (fun j ↦ (w j : ℂ))
  have hres : evalFrameProd vals w θ t (fun j ↦ (w j : ℂ)) = ![1, 0, 0] := by
    let v1 : Fin 3 → ℂ := ![3 / 4 + Complex.I / 4,
      (1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ)), -(1 / 4) + Complex.I / 4]
    have hstep1 : evalFrameStep vals w (-(Real.pi / 2)) (Real.pi / 4) (fun j ↦ (w j : ℂ)) =
        v1 := by
      ext j; rw [evalFrameStep_apply]; rw [Fin.sum_univ_three]
      rw [hval.1, mul_zero, Complex.exp_zero, he1_1, he1_2, hcθ1, hwC.1, hwC.2.1, hwC.2.2]
      match j with
      | 0 =>
        rw [hval.1, mul_zero, Complex.exp_zero, hwC.1, show v1 0 = 3 / 4 + Complex.I / 4 from rfl]
        ring_nf; simp only [hs2i, Complex.I_sq]; ring
      | 1 =>
        rw [he1_1, hwC.2.1, show v1 1 = (1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ)) from rfl]
        field_simp; ring_nf; simp only [hs2, Complex.I_sq]; ring
      | 2 =>
        rw [he1_2, hwC.2.2, show v1 2 = -(1 / 4) + Complex.I / 4 from rfl]
        ring_nf; simp only [hs2i, Complex.I_sq]; ring
    rw [evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_zero]
    change evalFrameStep vals w (Real.pi / 2) (Real.pi / 2)
      (evalFrameStep vals w (-(Real.pi / 2)) (Real.pi / 4) (fun j ↦ (w j : ℂ))) = ![1, 0, 0]
    rw [hstep1]; ext j; rw [evalFrameStep_apply]; rw [Fin.sum_univ_three]
    rw [hval.1, mul_zero, Complex.exp_zero, he2_1, he2_2, hcθ2, hwC.1, hwC.2.1, hwC.2.2,
      show v1 0 = 3 / 4 + Complex.I / 4 from rfl,
      show v1 1 = (1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ)) from rfl,
      show v1 2 = -(1 / 4) + Complex.I / 4 from rfl]
    match j with
    | 0 =>
      rw [hval.1, mul_zero, Complex.exp_zero, hwC.1, show v1 0 = 3 / 4 + Complex.I / 4 from rfl]
      change _ = 1; ring_nf; simp only [hs2i, Complex.I_sq]; ring
    | 1 =>
      rw [he2_1, hwC.2.1, show v1 1 = (1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ)) from rfl]
      change _ = 0; field_simp; ring_nf; simp only [hs2, Complex.I_sq]; ring
    | 2 =>
      rw [he2_2, hwC.2.2, show v1 2 = -(1 / 4) + Complex.I / 4 from rfl]
      change _ = 0; ring_nf; simp only [hs2i, Complex.I_sq]; ring
  have he0 : e 0 = Complex.exp (-Complex.I * (0 : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd ((rookGraph 2 2).lapMatrix ℂ) (0, 0) θ t)
        (ket ((0 : Fin 2), (0 : Fin 2))) := by
    rw [hket, heval, hres, Fin.sum_univ_three]
    change e 0 = _ • ((1 : ℂ) • e 0 + (0 : ℂ) • e 1 + (0 : ℂ) • e 2)
    simp only [one_smul, zero_smul, add_zero, mul_zero, Complex.exp_zero]
  obtain ⟨γ, θ', t', hsearch⟩ :=
    vt_search_of_e0_prep (isVertexTransitive_rookGraph 2 2) (0, 0) hsgn hunif he0
  refine ⟨2, γ, θ', t', ?_, hsearch⟩
  rw [show Real.sqrt ((2 * 2 : ℕ) : ℝ) = 2 by
    rw [show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- Frame-evolution helper for `K_2 □ K_4`: prepares a superposition supported on `{e₀, e₃}` with
`|z₂ 0| = 1 / 2` in 2 steps `(t = [π/4, π/8])`. -/
private lemma rookGraph_two_four_frame {w : Fin 4 → ℝ}
    (hw_sq : (w 0 : ℂ) ^ 2 = 1 / 8 ∧ (w 1 : ℂ) ^ 2 = 1 / 8 ∧
      (w 2 : ℂ) ^ 2 = 3 / 8 ∧ (w 3 : ℂ) ^ 2 = 3 / 8)
    (hw0_eq : (w 0 : ℂ) * (Real.sqrt 2 : ℂ) = Complex.ofReal ((1 / 2 : ℝ))) :
    ∃ (θ_vec t_vec : Fin 2 → ℝ),
      let vals : Fin 4 → ℤ := ![0, 2, 4, 6]
      let z₂ := evalFrameProd vals w θ_vec t_vec (fun j ↦ (w j : ℂ))
      z₂ 1 = 0 ∧ z₂ 2 = 0 ∧ ‖z₂ 0‖ = 1 / 2 := by
  let vals : Fin 4 → ℤ := ![0, 2, 4, 6]
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hval : (vals 0 : ℂ) = 0 ∧ (vals 1 : ℂ) = 2 ∧ (vals 2 : ℂ) = 4 ∧ (vals 3 : ℂ) = 6 := by
    simp [vals]
  have hex1_1 : Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * (vals 1 : ℂ)) =
      (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [hval.2.1, show -Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * 2 =
      -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]
    simp only [Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; field_simp; ring_nf
    simp only [hs2]; ring
  have hex1_2 : Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * (vals 2 : ℂ)) =
      -Complex.I := by
    rw [hval.2.2.1, show -Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * 4 =
      -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have hex1_3 : Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * (vals 3 : ℂ)) =
      (-1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [hval.2.2.2, show -Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * 6 =
      -Complex.I * ((Real.pi - Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]
    simp only [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; field_simp; ring_nf; simp only [hs2]; ring
  have hex2_1 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 1 : ℂ)) =
      -Complex.I := by
    rw [hval.2.1, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 2 =
      -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have hex2_2 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 2 : ℂ)) = -1 := by
    rw [hval.2.2.1, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 4 = -Complex.I * (Real.pi : ℂ) by
      push_cast; ring, exp_neg_I_real]; simp
  have hex2_3 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 3 : ℂ)) = Complex.I := by
    rw [hval.2.2.2, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 6 =
      -Complex.I * ((Real.pi + Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real,
      Real.cos_add, Real.sin_add]; simp
  let θ₀ : ℝ := Real.arccos (-3 / 5)
  have hcos₀ : Real.cos θ₀ = -3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin₀ : Real.sin θ₀ = 4 / 5 := by
    rw [Real.sin_arccos, show (1 - (-3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  let c0_val : ℂ := 1 / 2 - Complex.I * (1 + (Real.sqrt 2 : ℂ)) / 2
  let u₁ : Fin 4 → ℂ := ![1 - c0_val, (1 - Complex.I) / (Real.sqrt 2 : ℂ) - c0_val,
    -Complex.I - c0_val, (-1 - Complex.I) / (Real.sqrt 2 : ℂ) - c0_val]
  have hstep1 : evalFrameStep vals w θ₀ (Real.pi / 8) (fun j ↦ (w j : ℂ)) =
      fun j ↦ (w j : ℂ) * u₁ j := by
    have hdot0 : (∑ l : Fin 4, (w l : ℂ) * ((w l : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * (vals l : ℂ)))) =
        (1 - (Real.sqrt 2 : ℂ)) / 8 - Complex.I * (3 + 2 * (Real.sqrt 2 : ℂ)) / 8 := by
      rw [Fin.sum_univ_four]
      simp_rw [show ∀ l : Fin 4, (w l : ℂ) * ((w l : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * (vals l : ℂ))) = (w l : ℂ) ^ 2 *
          Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * (vals l : ℂ)) by intro l; ring]
      rw [hw_sq.1, hw_sq.2.1, hw_sq.2.2.1, hw_sq.2.2.2, hval.1, mul_zero, Complex.exp_zero,
        hex1_1, hex1_2, hex1_3]
      field_simp; ring_nf; simp only [hs2]; ring
    have hc0_dot : (1 - Complex.exp (-Complex.I * (θ₀ : ℂ))) *
        ((1 - (Real.sqrt 2 : ℂ)) / 8 - Complex.I * (3 + 2 * (Real.sqrt 2 : ℂ)) / 8) =
        c0_val := by
      rw [exp_neg_I_real, hcos₀, hsin₀]; dsimp [c0_val]; push_cast; ring_nf
      simp only [Complex.I_sq]; ring
    ext j; rw [evalFrameStep_apply]; rw [hdot0, hc0_dot]
    match j with
    | 0 => rw [hval.1, mul_zero, Complex.exp_zero, show u₁ 0 = 1 - c0_val from rfl]; ring
    | 1 => rw [hex1_1, show u₁ 1 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) - c0_val from rfl]; ring
    | 2 => rw [hex1_2, show u₁ 2 = -Complex.I - c0_val from rfl]; ring
    | 3 => rw [hex1_3, show u₁ 3 = (-1 - Complex.I) / (Real.sqrt 2 : ℂ) - c0_val from rfl]; ring
  let d1 : ℂ := 1 / 8 - Complex.I * (3 * (Real.sqrt 2 : ℂ) - 1) / 8
  let a12 : ℂ := 1 / 2 - Complex.I * ((Real.sqrt 2 : ℂ) - 1) / 2
  have hd1_ne : d1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [d1] at this
  have hnorm_eq : ‖d1‖ = ‖d1 - a12‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp [d1, a12]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  obtain ⟨φ, hφ⟩ := exists_phase_between_of_norm_eq hd1_ne hnorm_eq
  let θ₁ : ℝ := -φ
  have hc1_dot : (1 - Complex.exp (-Complex.I * (θ₁ : ℂ))) * d1 = a12 := by
    rw [show -Complex.I * (θ₁ : ℂ) = Complex.I * (φ : ℂ) by simp [θ₁], sub_mul, one_mul, ← hφ]
    ring
  refine ⟨![θ₁, θ₀], ![Real.pi / 4, Real.pi / 8], ?_⟩
  dsimp only
  set z₂ := evalFrameProd vals w ![θ₁, θ₀] ![Real.pi / 4, Real.pi / 8] (fun j ↦ (w j : ℂ))
  have hstep2 : z₂ =
      evalFrameStep vals w θ₁ (Real.pi / 4) (fun j ↦ (w j : ℂ) * u₁ j) := by
    dsimp [z₂]; rw [evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_zero]
    change evalFrameStep vals w θ₁ (Real.pi / 4)
      (evalFrameStep vals w θ₀ (Real.pi / 8) (fun j ↦ (w j : ℂ))) = _
    rw [hstep1]
  have hdot1 : (∑ l : Fin 4, (w l : ℂ) * ((w l : ℂ) * u₁ l *
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals l : ℂ)))) = d1 := by
    rw [Fin.sum_univ_four]
    have hterm : ∀ l : Fin 4, (w l : ℂ) * ((w l : ℂ) * u₁ l *
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals l : ℂ))) =
        (w l : ℂ) ^ 2 * (u₁ l * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
          (vals l : ℂ))) := fun l ↦ by ring
    rw [hterm 0, hterm 1, hterm 2, hterm 3, hw_sq.1, hw_sq.2.1, hw_sq.2.2.1, hw_sq.2.2.2,
      hval.1, mul_zero, Complex.exp_zero, hex2_1, hex2_2, hex2_3,
      show u₁ 0 = 1 - c0_val from rfl,
      show u₁ 1 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) - c0_val from rfl,
      show u₁ 2 = -Complex.I - c0_val from rfl,
      show u₁ 3 = (-1 - Complex.I) / (Real.sqrt 2 : ℂ) - c0_val from rfl]
    dsimp only [c0_val, d1]; field_simp; ring_nf; simp only [Complex.I_sq, hs2]; ring
  have hz1_0 : z₂ 0 = (w 0 : ℂ) * (Complex.I * (Real.sqrt 2 : ℂ)) := by
    rw [hstep2]; rw [evalFrameStep_apply]
    rw [hdot1, hc1_dot, hval.1, mul_zero, Complex.exp_zero, show u₁ 0 = 1 - c0_val from rfl]
    dsimp only [c0_val, a12]; ring
  have hz1_1 : z₂ 1 = 0 := by
    rw [hstep2]; rw [evalFrameStep_apply]; rw [hdot1, hc1_dot, hex2_1,
      show u₁ 1 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) - c0_val from rfl]
    dsimp only [c0_val, a12]; field_simp; ring_nf; simp only [Complex.I_sq, hs2]; ring
  have hz1_2 : z₂ 2 = 0 := by
    rw [hstep2]; rw [evalFrameStep_apply]; rw [hdot1, hc1_dot, hex2_2,
      show u₁ 2 = -Complex.I - c0_val from rfl]
    dsimp only [c0_val, a12]; ring
  refine ⟨hz1_1, hz1_2, ?_⟩
  rw [hz1_0, show (w 0 : ℂ) * (Complex.I * (Real.sqrt 2 : ℂ)) =
    Complex.I * ((w 0 : ℂ) * (Real.sqrt 2 : ℂ)) by ring, hw0_eq, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real]
  norm_num

/-- Deterministic `O(1)` (`p ≤ 12`) search on `K_2 □ K_4` bypassing its `1/2` split. -/
private lemma rookGraph_two_four_search :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 300 * Real.sqrt ((2 * 4 : ℕ) : ℝ) ∧
      ∀ v : Fin 2 × Fin 4,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph 2 4).lapMatrix ℂ) v θ t) (uniformState (Fin 2 × Fin 4))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  obtain ⟨lam, hlam, hmem, -, hP⟩ := lapMatrix_rookGraph_eigenvalues (m := 2) (n := 4)
    (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hmem hP
  let vals : Fin 4 → ℤ := ![0, 2, 4, 6]
  have hinj : Function.Injective vals := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [vals] at hab <;> rfl
  have hcov : ∀ i : Fin 2 × Fin 4, ∃ j : Fin 4, lam i = vals j := fun i ↦ by
    rcases hmem i with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, by simpa [vals] using h⟩
  have hcard : ∀ j : Fin 4, (Finset.univ.filter fun i : Fin 2 × Fin 4 ↦ lam i = vals j).card =
      ![1, 1, 3, 3] j := fun j ↦ by
    match j with
    | 0 => rw [hP (· = vals 0)]; simp [vals]
    | 1 => rw [hP (· = vals 1)]; simp [vals]
    | 2 => rw [hP (· = vals 2)]; simp [vals]
    | 3 => rw [hP (· = vals 3)]; simp [vals]
  have hpos : ∀ j : Fin 4,
      0 < (Finset.univ.filter fun i : Fin 2 × Fin 4 ↦ lam i = vals j).card := fun j ↦ by
    rw [hcard j]; match j with | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  obtain ⟨e, sgn, hsgn, horth, hwalk, hunif, hket⟩ := vt_eigenbasis_frame
    (connected_rookGraph (by omega) (by omega)) (isVertexTransitive_rookGraph 2 4)
    hlam vals hinj rfl hcov hpos (0, 0)
  let w : Fin 4 → ℝ := fun j ↦ Real.sqrt
    (((Finset.univ.filter fun i : Fin 2 × Fin 4 ↦ lam i = vals j).card : ℝ) /
      (Fintype.card (Fin 2 × Fin 4) : ℝ))
  change ket ((0 : Fin 2), (0 : Fin 4)) = ∑ j : Fin 4, (w j : ℂ) • e j at hket
  have hw_sq : (w 0 : ℂ) ^ 2 = 1 / 8 ∧ (w 1 : ℂ) ^ 2 = 1 / 8 ∧
      (w 2 : ℂ) ^ 2 = 3 / 8 ∧ (w 3 : ℂ) ^ 2 = 3 / 8 := by
    simp only [w, hcard, Fintype.card_prod, Fintype.card_fin]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; norm_num
  have hw0_eq : (w 0 : ℂ) * (Real.sqrt 2 : ℂ) = Complex.ofReal ((1 / 2 : ℝ)) := by
    simp only [w, hcard 0, Matrix.cons_val_zero, Fintype.card_prod, Fintype.card_fin]
    rw [← Complex.ofReal_mul, show ((1 : ℕ) : ℝ) / ((2 * 4 : ℕ) : ℝ) = 1 / 8 by norm_num,
      ← Real.sqrt_mul (by norm_num), show (1 / 8 : ℝ) * 2 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨θ_vec, t_vec, hz1, hz2, hznorm⟩ := rookGraph_two_four_frame hw_sq hw0_eq
  set z₂ := evalFrameProd vals w θ_vec t_vec (fun j ↦ (w j : ℂ))
  have heval4 := vt_altWalkProd_frame horth hwalk hket θ_vec t_vec (fun j ↦ (w j : ℂ))
  set w₀ := Matrix.toEuclideanLin
    (altWalkProd ((rookGraph 2 4).lapMatrix ℂ) (0, 0) θ_vec t_vec)
    (ket ((0 : Fin 2), (0 : Fin 4)))
  have hw₀_eq : w₀ = z₂ 0 • e 0 + z₂ 3 • e 3 := by
    dsimp only [w₀]; rw [hket, heval4, Fin.sum_univ_four]
    change z₂ 0 • e 0 + z₂ 1 • e 1 + z₂ 2 • e 2 + z₂ 3 • e 3 = _
    rw [hz1, hz2]; simp only [zero_smul, add_zero]
  have hL_herm : ((rookGraph 2 4).lapMatrix ℂ).IsHermitian :=
    (rookGraph 2 4).isHermitian_lapMatrix ℂ
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [norm_toEuclideanLin_of_unitary (altWalkProd_unitary hL_herm _ _ _).2, norm_ket]
  have he0_norm : ‖e 0‖ = 1 := by
    have h0 := horth 0 0; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h0
    exact (mul_self_eq_one_iff.mp (Complex.ofReal_inj.mp (by simpa [sq] using h0))).resolve_right
      (by linarith [norm_nonneg (e 0)])
  set R := walkOp ((rookGraph 2 4).lapMatrix ℂ) (Real.pi / 6)
  have hRe0 : Matrix.toEuclideanLin R (e 0) = e 0 := by
    rw [hwalk 0, show (vals 0 : ℂ) = 0 by simp [vals], mul_zero, Complex.exp_zero, one_smul]
  have hRe3 : Matrix.toEuclideanLin R (e 3) = -e 3 := by
    rw [hwalk 3, show (vals 3 : ℂ) = 6 by simp [vals],
      show -Complex.I * ((Real.pi / 6 : ℝ) : ℂ) * 6 = -Complex.I * (Real.pi : ℂ) by
        push_cast; ring, exp_neg_I_real, Real.cos_pi, Real.sin_pi]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, sub_zero,
      neg_smul, one_smul]
  have hinner_w : ⟪e 0, w₀⟫_ℂ = z₂ 0 := by
    rw [hw₀_eq, inner_add_right, inner_smul_right, inner_smul_right, horth 0 0, horth 0 3]
    simp only [↓reduceIte, mul_one, Fin.isValue, Fin.reduceEq, mul_zero, add_zero]
  have hinner_norm : ‖⟪w₀, e 0⟫_ℂ‖ = 1 / 2 := by
    rw [← inner_conj_symm, hinner_w, Complex.norm_conj, hznorm]
  have hRw₀ : Matrix.toEuclideanLin R w₀ = (2 * ⟪e 0, w₀⟫_ℂ) • e 0 - w₀ := by
    rw [hinner_w, hw₀_eq, map_add, map_smul, map_smul, hRe0, hRe3, smul_neg, two_mul, add_smul]
    abel
  obtain ⟨p'', γ'', θ'', hpp_ge, hpp_le, _, _, hstep⟩ := lemma1_dual_of_le_half
    hw₀_norm he0_norm (by rw [hinner_norm]; norm_num) (by rw [hinner_norm]) hRe0 hRw₀
  have hA0 : w₀ = Complex.exp (-Complex.I * (0 : ℂ)) • Matrix.toEuclideanLin
      (altWalkProd ((rookGraph 2 4).lapMatrix ℂ) (0, 0) θ_vec t_vec) (ket (0, 0)) := by
    dsimp only [w₀]; rw [mul_zero, Complex.exp_zero, one_smul]
  obtain ⟨θ', t', hflat⟩ := flatten_step_var hL_herm hA0 hstep
  rw [add_zero] at hflat
  obtain ⟨γ', θ_s, t_s, hsearch⟩ :=
    vt_search_of_e0_prep (isVertexTransitive_rookGraph 2 4) (0, 0) hsgn hunif hflat
  refine ⟨p'' * (2 * 2 + 1) + 2, γ', θ_s, t_s, ?_, hsearch⟩
  have hpp_le2 : (p'' : ℝ) ≤ 2 := by rw [hinner_norm] at hpp_le; linarith
  have hsq8 : (1 : ℝ) ≤ Real.sqrt ((2 * 4 : ℕ) : ℝ) := by rw [Real.le_sqrt] <;> norm_num
  push_cast at hsq8 ⊢; nlinarith

/-- Deterministic `O(√(2n))` search on `K_2 □ K_n` for all even `n ≥ 6`. -/
private lemma rookGraph_two_even_ge6_search {n : ℕ} (hn : 6 ≤ n) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 300 * Real.sqrt ((2 * n : ℕ) : ℝ) ∧
      ∀ v : Fin 2 × Fin n,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph 2 n).lapMatrix ℂ) v θ t) (uniformState (Fin 2 × Fin n))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  have : NeZero n := ⟨by omega⟩
  refine rookGraph_swap_search (m := 2) (n := n) ?_
  let k : ℕ := if n < 16 then 1 else n / 8
  let t₀ : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hα_lo : Real.pi / 4 ≤ 2 * t₀ := by
    dsimp [t₀, k]; split_ifs with h16
    · rw [show 2 * (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ)) = 4 * Real.pi / (n : ℝ) by ring,
        le_div_iff₀ (by positivity)]
      have hn15 : (n : ℝ) ≤ 15 := by exact_mod_cast show n ≤ 15 by omega
      nlinarith [Real.pi_pos]
    · have hq : (2 : ℝ) ≤ ((n / 8 : ℕ) : ℝ) := by exact_mod_cast show 2 ≤ n / 8 by omega
      have hdiv_r : (n : ℝ) ≤ 8 * ((n / 8 : ℕ) : ℝ) + 7 := by
        exact_mod_cast (by omega : n ≤ 8 * (n / 8) + 7)
      rw [show 2 * (2 * Real.pi * ((n / 8 : ℕ) : ℝ) / (n : ℝ)) =
        4 * Real.pi * ((n / 8 : ℕ) : ℝ) / (n : ℝ) by ring, le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  have hα_hi : 2 * t₀ ≤ 3 * Real.pi / 4 := by
    dsimp [t₀, k]; split_ifs with h16
    · rw [show 2 * (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ)) = 4 * Real.pi / (n : ℝ) by ring,
        div_le_iff₀ (by positivity)]
      have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    · have hdiv_r : 8 * ((n / 8 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 8
      rw [show 2 * (2 * Real.pi * ((n / 8 : ℕ) : ℝ) / (n : ℝ)) =
        4 * Real.pi * ((n / 8 : ℕ) : ℝ) / (n : ℝ) by ring, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  have hfix : Matrix.toEuclideanLin
      (walkOp ((⊤ : SimpleGraph (Fin n)).lapMatrix ℂ) t₀) (ket (0 : Fin n)) = ket 0 := by
    refine completeGraph_walkOp_eq_self_of_exp_eq_one (by omega) t₀ ?_ (ket 0)
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : -Complex.I * (t₀ : ℂ) * (n : ℂ) = (-k : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [t₀]; push_cast; field_simp
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  obtain ⟨lam₂, hlam₂, hmem₂, hc₂0, hc₂2⟩ :=
    lapMatrix_completeGraph_eigenvalues (n := 2) (by omega)
  let vals₂ : Fin 2 → ℤ := ![0, 2]
  have hinj₂ : Function.Injective vals₂ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [vals₂] at hab <;> rfl
  have hcov₂ : ∀ i : Fin 2, ∃ j : Fin 2, lam₂ i = vals₂ j := fun i ↦ by
    rcases hmem₂ i with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, by simpa [vals₂] using h⟩
  have hpos₂ : ∀ j : Fin 2, 0 < (Finset.univ.filter fun i : Fin 2 ↦ lam₂ i = vals₂ j).card :=
    fun | 0 => by rw [show vals₂ 0 = 0 from rfl, hc₂0]; decide
        | 1 => by rw [show vals₂ 1 = (2 : ℕ) from rfl, hc₂2]; decide
  obtain ⟨e₂, sgn₂, hsgn₂, horth₂, hwalk₂, hunif₂, hket₂⟩ := vt_eigenbasis_frame
    (connected_completeGraph (by omega)) (isVertexTransitive_completeGraph 2)
    hlam₂ vals₂ hinj₂ rfl hcov₂ hpos₂ 0
  have he₂0 : ‖e₂ 0‖ = 1 := by
    have h := horth₂ 0 0; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h
    exact (mul_self_eq_one_iff.mp (Complex.ofReal_inj.mp (by simpa [sq] using h))).resolve_right
      (by linarith [norm_nonneg (e₂ 0)])
  have he₂1 : ‖e₂ 1‖ = 1 := by
    have h := horth₂ 1 1; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h
    exact (mul_self_eq_one_iff.mp (Complex.ofReal_inj.mp (by simpa [sq] using h))).resolve_right
      (by linarith [norm_nonneg (e₂ 1)])
  have hket₂' : ket (0 : Fin 2) =
      ((Real.sqrt 2)⁻¹ : ℂ) • e₂ 0 + ((Real.sqrt 2)⁻¹ : ℂ) • e₂ 1 := by
    rw [hket₂, Fin.sum_univ_two, show vals₂ 0 = 0 from rfl, show vals₂ 1 = (2 : ℕ) from rfl,
      hc₂0, hc₂2, Fintype.card_fin]; norm_num
  have hw0 : Matrix.toEuclideanLin
      (walkOp ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ) t₀) (e₂ 0) = e₂ 0 := by
    rw [hwalk₂ 0 t₀]; simp [vals₂]
  have hw1 : Matrix.toEuclideanLin
      (walkOp ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ) t₀) (e₂ 1) =
      Complex.exp (-Complex.I * ((2 * t₀ : ℝ) : ℂ)) • e₂ 1 := by
    rw [hwalk₂ 1 t₀]; congr 2; dsimp [vals₂]; push_cast; ring
  obtain ⟨γ₁, θ₁, h2step⟩ := two_step_inv_sqrt_two_of_phase he₂0 he₂1
    (by simpa using horth₂ 0 1) hket₂' hw0 hw1 hα_lo hα_hi
  have h2step_unif : uniformState (Fin 2) = Complex.exp (-Complex.I *
      ((if sgn₂ = 1 then γ₁ else γ₁ - Real.pi : ℝ) : ℂ)) • Matrix.toEuclideanLin
        (altWalkProd ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ) 0 θ₁ (fun _ ↦ t₀)) (ket 0) := by
    have hprod_eq : (finProd fun k : Fin 2 ↦ phaseOp (ket (0 : Fin 2)) (θ₁ k) *
        walkOp ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ) t₀) =
        altWalkProd ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ) 0 θ₁ (fun _ ↦ t₀) := by
      rw [altWalkProd_succ, altWalkProd_succ, altWalkProd_zero,
        finProd_succ, finProd_succ, finProd_zero]
    rw [hprod_eq] at h2step; rw [hunif₂, h2step, smul_smul]; congr 1
    rcases hsgn₂ with rfl | rfl
    · simp
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Complex.ofReal_sub,
        Complex.ofReal_neg, Complex.ofReal_one]
      rw [show -Complex.I * ((γ₁ : ℂ) - (Real.pi : ℂ)) =
        Complex.I * (Real.pi : ℂ) + -Complex.I * (γ₁ : ℂ) by ring,
        Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  have hstage1 : kronVecC (ket (0 : Fin n)) (uniformState (Fin 2)) =
      Complex.exp (-Complex.I * ((if sgn₂ = 1 then γ₁ else γ₁ - Real.pi : ℝ) : ℂ)) •
        Matrix.toEuclideanLin
          (altWalkProd ((rookGraph n 2).lapMatrix ℂ) (0, 0) θ₁ (fun _ ↦ t₀))
          (ket ((0 : Fin n), (0 : Fin 2))) := by
    dsimp only [rookGraph]
    rw [toEuclideanLin_altWalkProd_boxProd_first_fixed (⊤ : SimpleGraph (Fin n))
      (⊤ : SimpleGraph (Fin 2)) 0 0 θ₁ (fun _ ↦ t₀) (fun _ ↦ hfix),
      h2step_unif, ← kronVecC_smul_right]
  obtain ⟨p₂, γ', θ', t', _, hp₂, hstage2⟩ := boxProd_completeGraph_stage2
    (⊤ : SimpleGraph (Fin 2)) (by omega : 4 ≤ n) 0 0 hstage1
  obtain ⟨γ_f, θ_f, t_f, hsearch⟩ :=
    vt_search_of_single_vertex (isVertexTransitive_rookGraph n 2) (0, 0) hstage2
  refine ⟨p₂ * (2 * 2 + 1) + 2, γ_f, θ_f, t_f, ?_, hsearch⟩
  have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * 2) :=
    Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
  have hp₂_cast : ((2 * p₂ + 1 : ℕ) : ℝ) = 2 * (p₂ : ℝ) + 1 := by push_cast; ring
  rw [hp₂_cast] at hp₂; push_cast at hp₂ ⊢; nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- Bounded-away-from-`1/2` Rook search (`3 ≤ m, n` or `m = 2, odd n ≥ 3`). -/
private lemma rookGraph_separated_search {m n : ℕ}
    (hmn : (3 ≤ m ∧ 3 ≤ n) ∨ (m = 2 ∧ 3 ≤ n ∧ n % 2 = 1)) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 300 * Real.sqrt ((m * n : ℕ) : ℝ) ∧
      ∀ v : Fin m × Fin n,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph m n).lapMatrix ℂ) v θ t) (uniformState (Fin m × Fin n))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  have hm2 : 2 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  obtain ⟨lam, hlam, hd, hcard0, hcard2, hcases⟩ :=
    rookGraph_2adic_cases (m := m) (n := n) hm2 (by omega)
  have hL1_ge2 : 2 ≤ (lambdaIdx lam 1).card := by
    rcases hcases with ⟨hc1, _, _⟩ | ⟨hc1, _⟩ | ⟨hc1, _, _⟩
    · omega
    · have : 1 ≤ (m - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega); omega
    · omega
  have hdiv_le3 : ∀ {x : ℕ}, 3 * x ≤ m * n →
      1 / 18 ≤ |(x : ℝ) / ((m * n : ℕ) : ℝ) - 1 / 2| := by
    intro x h3x
    have h2x_r : (2 : ℝ) * (x : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
      exact_mod_cast show 2 * x ≤ m * n by omega
    have h3x_r : (3 : ℝ) * (x : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast h3x
    have h2x : (x : ℝ) / ((m * n : ℕ) : ℝ) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h13 : (x : ℝ) / ((m * n : ℕ) : ℝ) ≤ 1 / 3 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨p, γ, θ, t, hp, hsearch⟩ := theorem1_search_of_bounded_away_from_half
    (connected_rookGraph (by omega) (by omega)) (isVertexTransitive_rookGraph m n) hlam
    (δ := 1 / 18) (by norm_num) (fun r hr ↦ by
      rw [hd] at hr; interval_cases r
      · left; rw [hcard0]
        rcases hcases with ⟨hc1, hm2_4, _⟩ | ⟨hc1, hm2_ev⟩ | ⟨hc1, _, _⟩
        · have hm3 : 3 ≤ m := by
            rcases hmn with ⟨h, _⟩ | ⟨rfl, _, hodd⟩
            · exact h
            · exfalso; have := hm2_4 rfl; omega
          rw [hc1]; exact hdiv_le3 (by nlinarith)
        · have hm3 : 3 ≤ m := by
            rcases hmn with ⟨h, _⟩ | ⟨rfl, _, hodd⟩
            · exact h
            · exfalso; have := hm2_ev rfl; omega
          rw [hc1]
          have hid : 2 * (1 + (m - 1) * (n - 1)) = m * n + (m - 2) * (n - 2) := by
            zify [show 1 ≤ m by omega, show 1 ≤ n by omega, hm2, show 2 ≤ n by omega]; ring
          have hge_9 : m * n ≤ 9 * ((m - 2) * (n - 2)) := by
            have hpoly : 9 * ((m - 2) * (n - 2)) =
                m * n + 8 * (m - 3) * (n - 3) + 6 * (m - 3) + 6 * (n - 3) := by
              zify [hm3, hn3, show 2 ≤ m by omega, show 2 ≤ n by omega]; ring
            omega
          have hnonneg :
              0 ≤ ((1 + (m - 1) * (n - 1) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) - 1 / 2 := by
            rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]
            have hle : ((m * n : ℕ) : ℝ) ≤ 2 * ((1 + (m - 1) * (n - 1) : ℕ) : ℝ) := by
              exact_mod_cast show m * n ≤ 2 * (1 + (m - 1) * (n - 1)) by omega
            linarith
          rw [abs_of_nonneg hnonneg]
          have hgoal : (1 / 18 : ℝ) + 1 / 2 ≤
              ((1 + (m - 1) * (n - 1) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) := by
            rw [show (1 / 18 + 1 / 2 : ℝ) = 5 / 9 by norm_num,
              div_le_div_iff₀ (by norm_num) (by positivity)]
            have hle : 5 * ((m * n : ℕ) : ℝ) ≤ 9 * ((1 + (m - 1) * (n - 1) : ℕ) : ℝ) := by
              exact_mod_cast show 5 * (m * n) ≤ 9 * (1 + (m - 1) * (n - 1)) by omega
            linarith
          linarith
        · rw [hc1]; exact hdiv_le3 (by nlinarith)
      · by_cases hc2_eq : (lambdaIdx lam 1).card = 2
        · exact Or.inr ⟨by rw [hd], by rw [hcard2, hc2_eq]⟩
        · left; rw [hcard2]
          have hc1_ge3 : 3 ≤ (lambdaIdx lam 1).card := by omega
          have hle : (1 : ℝ) / ((lambdaIdx lam 1).card : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL1_ge2)
          have hle13 : (1 : ℝ) / ((lambdaIdx lam 1).card : ℝ) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc1_ge3)
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
  rw [hd, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hp
  refine ⟨p, γ, θ, t, ?_, hsearch⟩
  have hcoef : ((Real.pi / (3 * (1 / 18 : ℝ)) + 5) ^ 2 / 2 : ℝ) ≤ 300 := by
    have h1 : Real.pi / (3 * (1 / 18 : ℝ)) + 5 ≤ 24 := by ring_nf; linarith [Real.pi_lt_d2]
    have h0 : 0 ≤ Real.pi / (3 * (1 / 18 : ℝ)) + 5 := by positivity
    nlinarith
  exact le_trans hp (mul_le_mul_of_nonneg_right hcoef (by positivity))

/-- **Universal deterministic spatial search on ALL Rook graphs `K_m □ K_n` (`m, n ≥ 1`)**:
Every Rook graph `K_m □ K_n` (`m ≥ 1, n ≥ 1`) admits a marked-vertex-independent alternating
quantum walk search schedule with `p ≤ 300 * √(m * n)` and exact measurement probability `1`. -/
theorem rookGraph_deterministic_search_all {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 300 * Real.sqrt ((m * n : ℕ) : ℝ) ∧
      ∀ v : Fin m × Fin n,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((rookGraph m n).lapMatrix ℂ) v θ t) (uniformState (Fin m × Fin n))
        ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  by_cases hm1 : m = 1
  · subst hm1; exact rookGraph_one_any_search hn
  by_cases hn1 : n = 1
  · subst hn1; exact rookGraph_swap_search (rookGraph_one_any_search hm)
  by_cases hm2 : m = 2
  · subst hm2
    by_cases hn2 : n = 2
    · subst hn2; exact rookGraph_two_two_search
    by_cases hn4 : n = 4
    · subst hn4; exact rookGraph_two_four_search
    by_cases hn_ev : n % 2 = 0
    · exact rookGraph_two_even_ge6_search (by omega)
    · exact rookGraph_separated_search (Or.inr ⟨rfl, by omega, by omega⟩)
  by_cases hn2 : n = 2
  · subst hn2; refine rookGraph_swap_search ?_
    by_cases hm4 : m = 4
    · subst hm4; exact rookGraph_two_four_search
    by_cases hm_ev : m % 2 = 0
    · exact rookGraph_two_even_ge6_search (by omega)
    · exact rookGraph_separated_search (Or.inr ⟨rfl, by omega, by omega⟩)
  exact rookGraph_separated_search (Or.inl ⟨by omega, by omega⟩)

end RookGraphs

end Papers.arxiv_2307_16133
