module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.Defs
public import Papers.arxiv_2301_08369.IntegralityAndSoftness
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Eigenvalue-Preserving Graph Transformations

Formalizes Section 4 (`ck.tex:507-780`) of Caputo and Knippel, *Eigenvectors of graph
Laplacians: a landscape* (`arXiv:2301.08369v1`), covering link, articulation, soldering, regular
expansion, and the soft-square gadget.
-/

public section

open scoped Matrix BigOperators SimpleGraph

namespace Papers.arxiv_2301_08369

section Helpers

private lemma lapMatrix_mulVec_apply_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    (G.lapMatrix ℝ *ᵥ x) v = ∑ u : V, if G.Adj v u then x v - x u else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_filter]
  exact Finset.sum_congr (by ext u; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

private lemma isLapEigenvector_iff_forall {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} {x : V → ℝ} :
    IsLapEigenvector G lam x ↔
      x ≠ 0 ∧ ∀ v : V, (∑ u : V, if G.Adj v u then x v - x u else 0) = lam * x v := by
  classical
  rw [isLapEigenvector_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h v ↦ by simpa [lapMatrix_mulVec_apply_ite, Pi.smul_apply] using congr_fun h v,
     fun h ↦ by ext v; simpa [lapMatrix_mulVec_apply_ite, Pi.smul_apply] using h v⟩

private lemma weightedLapMatrix_mulVec_apply_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a)
    (x : V → ℝ) (v : V) :
    (G.weightedLapMatrix w *ᵥ x) v = ∑ u : V, if G.Adj v u then w v u * (x v - x u) else 0 := by
  change (∑ u : V, G.weightedLapMatrix w v u * x u) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.weightedLapMatrix_apply_same]
  have hdiag : (∑ k : V, if G.Adj k v then w k v else 0) =
      ∑ u ∈ Finset.univ.erase v, if G.Adj v u then w v u else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      show (if G.Adj v v then w v v else 0) = 0 by simp, zero_add]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [G.adj_comm, hw]
  have hoff : (∑ u ∈ Finset.univ.erase v, G.weightedLapMatrix w v u * x u) =
      ∑ u ∈ Finset.univ.erase v, (if G.Adj v u then -w v u else 0) * x u :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne G w (Finset.ne_of_mem_erase hu).symm]
  rw [hdiag, hoff, Finset.sum_mul, ← Finset.sum_add_distrib, show (∑ u ∈ Finset.univ.erase v,
      ((if G.Adj v u then w v u else 0) * x v + (if G.Adj v u then -w v u else 0) * x u)) =
      ∑ u ∈ Finset.univ.erase v, if G.Adj v u then w v u * (x v - x u) else 0 from
      Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring,
    ← Finset.add_sum_erase _ (fun u ↦ if G.Adj v u then w v u * (x v - x u) else 0)
      (Finset.mem_univ v)]
  simp

private lemma isWeightedLapEigenvector_iff_forall {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a)
    {lam : ℝ} {x : V → ℝ} :
    IsWeightedLapEigenvector G w lam x ↔
      x ≠ 0 ∧ ∀ v : V, (∑ u : V, if G.Adj v u then w v u * (x v - x u) else 0) = lam * x v := by
  classical
  rw [isWeightedLapEigenvector_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h v ↦ by
        simpa [weightedLapMatrix_mulVec_apply_ite G hw, Pi.smul_apply] using congr_fun h v,
     fun h ↦ by ext v; simpa [weightedLapMatrix_mulVec_apply_ite G hw, Pi.smul_apply] using h v⟩

private lemma isWeightedLapEigenvector_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ a b, w₁ a b = w₁ b a) (hw₂ : ∀ a b, w₂ a b = w₂ b a)
    {lam : ℝ} {x : V → ℝ} (hagree : ∀ u v, G.Adj u v → w₁ u v = w₂ u v)
    (hx : IsWeightedLapEigenvector G w₁ lam x) : IsWeightedLapEigenvector G w₂ lam x := by
  classical
  rw [isWeightedLapEigenvector_iff_forall G hw₁] at hx
  rw [isWeightedLapEigenvector_iff_forall G hw₂]
  refine ⟨hx.1, fun v ↦ (Finset.sum_congr rfl fun u _ ↦ ?_).trans (hx.2 v)⟩
  split_ifs with h
  · rw [hagree v u h]
  · rfl

private lemma isWeightedLapEigenvector_to_unweighted {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {lam : ℝ} {x : V → ℝ}
    (h1 : ∀ u v, G.Adj u v → w u v = 1) (hx : IsWeightedLapEigenvector G w lam x) :
    IsLapEigenvector G lam x :=
  (isWeightedLapEigenvector_const_one_iff G).mp
    (isWeightedLapEigenvector_congr hw (fun _ _ ↦ rfl) h1 hx)

private lemma isWeightedLapEigenvector_adj_congr {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {lam : ℝ}
    {x : V → ℝ} (h : ∀ v u, ((G₁.Adj v u ↔ G₂.Adj v u) ∨ x v = x u)) :
    IsWeightedLapEigenvector G₁ w lam x ↔ IsWeightedLapEigenvector G₂ w lam x := by
  classical
  rw [isWeightedLapEigenvector_iff_forall G₁ hw, isWeightedLapEigenvector_iff_forall G₂ hw]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hs : (∑ u : V, if G₁.Adj v u then w v u * (x v - x u) else 0) =
      ∑ u : V, if G₂.Adj v u then w v u * (x v - x u) else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by
      rcases h v u with hiff | heq
      · simp [hiff]
      · split_ifs <;> simp [heq]
  rw [hs]

private lemma sum_subtype_ne_eq {V : Type*} [Fintype V] [DecidableEq V] {f : V → ℝ} (j : V) :
    (∑ v : {v : V // v ≠ j}, f v.1) + f j = ∑ v : V, f v := by
  have hsub : (∑ v : {v : V // v ≠ j}, f v.1) = ∑ v ∈ Finset.univ.erase j, f v :=
    Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ v.1⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  rw [hsub, add_comm]; exact Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)

private lemma isWeightedLapEigenvector_ne_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} {lam : ℝ} {x : V → ℝ} (hx : IsWeightedLapEigenvector G w lam x) : x ≠ 0 := by
  classical
  exact (isWeightedLapEigenvector_iff G).mp hx |>.1

end Helpers

/-! ### Section 4.1: Link Between Two Equal Vertices -/

section LinkEqualVertices

/-- Adding an edge between two vertices where `x` agrees preserves a weighted eigenpair. -/
theorem isWeightedLapEigenvector_sup_edge_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {lam : ℝ} {x : V → ℝ} {i j : V}
    (heq : x i = x j) :
    IsWeightedLapEigenvector (G ⊔ SimpleGraph.edge i j) w lam x ↔
      IsWeightedLapEigenvector G w lam x :=
  isWeightedLapEigenvector_adj_congr (G ⊔ SimpleGraph.edge i j) G hw fun v u ↦ by
    by_cases hE : (SimpleGraph.edge i j).Adj v u
    · rw [SimpleGraph.edge_adj] at hE
      rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inr heq, Or.inr heq.symm]
    · exact Or.inl (by simp [hE])

/-- Deleting an edge between two vertices where `x` agrees preserves a weighted eigenpair. -/
theorem isWeightedLapEigenvector_sdiff_edge_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {lam : ℝ} {x : V → ℝ} {i j : V}
    (heq : x i = x j) :
    IsWeightedLapEigenvector (G \ SimpleGraph.edge i j) w lam x ↔
      IsWeightedLapEigenvector G w lam x :=
  isWeightedLapEigenvector_adj_congr (G \ SimpleGraph.edge i j) G hw fun v u ↦ by
    by_cases hE : (SimpleGraph.edge i j).Adj v u
    · rw [SimpleGraph.edge_adj] at hE
      rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inr heq, Or.inr heq.symm]
    · exact Or.inl (by simp [hE])

/-- Adding an edge between two vertices where `x` agrees preserves `IsWeightedLapEigenvector`. -/
theorem IsWeightedLapEigenvector.sup_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {lam : ℝ} {x : V → ℝ}
    (hx : IsWeightedLapEigenvector G w lam x) {i j : V} (heq : x i = x j) :
    IsWeightedLapEigenvector (G ⊔ SimpleGraph.edge i j) w lam x :=
  (isWeightedLapEigenvector_sup_edge_iff G hw heq).mpr hx

/-- Deleting an edge between two vertices where `x` agrees preserves `IsWeightedLapEigenvector`. -/
theorem IsWeightedLapEigenvector.sdiff_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {lam : ℝ} {x : V → ℝ}
    (hx : IsWeightedLapEigenvector G w lam x) {i j : V} (heq : x i = x j) :
    IsWeightedLapEigenvector (G \ SimpleGraph.edge i j) w lam x :=
  (isWeightedLapEigenvector_sdiff_edge_iff G hw heq).mpr hx

/-- Adding an edge between equal-entry vertices preserves `IsLapEigenvector`. -/
theorem isLapEigenvector_sup_edge_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} {i j : V} (heq : x i = x j) :
    IsLapEigenvector (G ⊔ SimpleGraph.edge i j) lam x ↔ IsLapEigenvector G lam x := by
  simpa only [← isWeightedLapEigenvector_const_one_iff] using
    isWeightedLapEigenvector_sup_edge_iff G (fun _ _ ↦ rfl) heq

/-- Deleting an edge between equal-entry vertices preserves `IsLapEigenvector`. -/
theorem isLapEigenvector_sdiff_edge_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} {i j : V} (heq : x i = x j) :
    IsLapEigenvector (G \ SimpleGraph.edge i j) lam x ↔ IsLapEigenvector G lam x := by
  simpa only [← isWeightedLapEigenvector_const_one_iff] using
    isWeightedLapEigenvector_sdiff_edge_iff G (fun _ _ ↦ rfl) heq

/-- Linking two equal-value vertices by an edge preserves `IsLapEigenvector`. -/
theorem IsLapEigenvector.sup_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i j : V} (heq : x i = x j) :
    IsLapEigenvector (G ⊔ SimpleGraph.edge i j) lam x :=
  (isLapEigenvector_sup_edge_iff G heq).mpr hx

/-- Deleting an edge between two equal-value vertices preserves `IsLapEigenvector`. -/
theorem IsLapEigenvector.sdiff_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i j : V} (heq : x i = x j) :
    IsLapEigenvector (G \ SimpleGraph.edge i j) lam x :=
  (isLapEigenvector_sdiff_edge_iff G heq).mpr hx

/-- Disjoint union of `G₁` and `G₂` linked by one edge between `Sum.inl i` and `Sum.inr j`. -/
def linkDisjointGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (i : V₁) (j : V₂) : SimpleGraph (V₁ ⊕ V₂) :=
  (G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl i) (Sum.inr j)

theorem linkDisjointGraph_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (i : V₁) (j : V₂) :
    linkDisjointGraph G₁ G₂ i j = (G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl i) (Sum.inr j) := by
  unfold linkDisjointGraph; rfl

@[simp]
theorem linkDisjointGraph_adj {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (i : V₁) (j : V₂) (u v : V₁ ⊕ V₂) :
    (linkDisjointGraph G₁ G₂ i j).Adj u v ↔
      (G₁ ⊕g G₂).Adj u v ∨ (u = Sum.inl i ∧ v = Sum.inr j) ∨ (u = Sum.inr j ∧ v = Sum.inl i) := by
  rw [linkDisjointGraph_def, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  exact ⟨by rintro (h | ⟨h, _⟩); exacts [Or.inl h, Or.inr h],
    by rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
       exacts [Or.inl h, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩]⟩

/-- Combined vector `(x₂ j • x₁, x₁ i • x₂)` matching `Sum.inl i` and `Sum.inr j`. -/
def linkDisjointVec {V₁ V₂ : Type*} (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) (i : V₁) (j : V₂) :
    V₁ ⊕ V₂ → ℝ :=
  Sum.elim (fun u ↦ x₂ j * x₁ u) (fun w ↦ x₁ i * x₂ w)

theorem linkDisjointVec_def {V₁ V₂ : Type*} (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) (i : V₁) (j : V₂) :
    linkDisjointVec x₁ x₂ i j = Sum.elim (fun u ↦ x₂ j * x₁ u) (fun w ↦ x₁ i * x₂ w) := by
  unfold linkDisjointVec; rfl

@[simp] theorem linkDisjointVec_inl {V₁ V₂ : Type*} (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) (i : V₁)
    (j : V₂) (u : V₁) : linkDisjointVec x₁ x₂ i j (Sum.inl u) = x₂ j * x₁ u := by
  rw [linkDisjointVec_def]; rfl

@[simp] theorem linkDisjointVec_inr {V₁ V₂ : Type*} (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) (i : V₁)
    (j : V₂) (w : V₂) : linkDisjointVec x₁ x₂ i j (Sum.inr w) = x₁ i * x₂ w := by
  rw [linkDisjointVec_def]; rfl

/-- Linking two graphs sharing eigenvalue `lam` via `i` and `j` preserves `lam` with eigenvector
`linkDisjointVec x₁ x₂ i j` whenever `x₁ i ≠ 0 ∨ x₂ j ≠ 0`. -/
theorem isLapEigenvector_linkDisjointGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {lam : ℝ} {x₁ : V₁ → ℝ} {x₂ : V₂ → ℝ}
    (hx₁ : IsLapEigenvector G₁ lam x₁) (hx₂ : IsLapEigenvector G₂ lam x₂)
    {i : V₁} {j : V₂} (hij : x₁ i ≠ 0 ∨ x₂ j ≠ 0) :
    IsLapEigenvector (linkDisjointGraph G₁ G₂ i j) lam (linkDisjointVec x₁ x₂ i j) := by
  classical
  have hsum : IsLapEigenvector (G₁ ⊕g G₂) lam (linkDisjointVec x₁ x₂ i j) := by
    rw [isLapEigenvector_iff_forall (G₁ ⊕g G₂)]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · rcases hij with hi | hj
      · exact hx₂.ne_zero (funext fun w ↦ (mul_eq_zero.mp (by
          simpa using congr_fun h0 (Sum.inr w))).resolve_left hi)
      · exact hx₁.ne_zero (funext fun u ↦ (mul_eq_zero.mp (by
          simpa using congr_fun h0 (Sum.inl u))).resolve_left hj)
    · have h1 := (isLapEigenvector_iff_forall G₁).mp hx₁ |>.2
      have h2 := (isLapEigenvector_iff_forall G₂).mp hx₂ |>.2
      rintro (u | w)
      · rw [Fintype.sum_sum_type, show (∑ v : V₂, if (G₁ ⊕g G₂).Adj (Sum.inl u) (Sum.inr v)
            then linkDisjointVec x₁ x₂ i j (Sum.inl u) - linkDisjointVec x₁ x₂ i j (Sum.inr v)
            else 0) = 0 from Finset.sum_eq_zero fun _ _ ↦ by simp, add_zero]
        have hl : (∑ u' : V₁, if (G₁ ⊕g G₂).Adj (Sum.inl u) (Sum.inl u') then
            linkDisjointVec x₁ x₂ i j (Sum.inl u) - linkDisjointVec x₁ x₂ i j (Sum.inl u')
            else 0) = x₂ j * ∑ u' : V₁, if G₁.Adj u u' then x₁ u - x₁ u' else 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u' _ ↦ by
            simp only [SimpleGraph.sum_adj_inl, linkDisjointVec_inl]; split_ifs <;> ring
        rw [hl, h1 u, linkDisjointVec_inl]; ring
      · rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h.symm (SimpleGraph.not_adj_sum_inl_inr u w), zero_add]
        have hr : (∑ w' : V₂, if (G₁ ⊕g G₂).Adj (Sum.inr w) (Sum.inr w') then
            linkDisjointVec x₁ x₂ i j (Sum.inr w) - linkDisjointVec x₁ x₂ i j (Sum.inr w')
            else 0) = x₁ i * ∑ w' : V₂, if G₂.Adj w w' then x₂ w - x₂ w' else 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w' _ ↦ by
            simp only [SimpleGraph.sum_adj_inr, linkDisjointVec_inr]; split_ifs <;> ring
        rw [hr, h2 w, linkDisjointVec_inr]; ring
  rw [linkDisjointGraph_def]; exact hsum.sup_edge (by simp [mul_comm])

end LinkEqualVertices

/-! ### Section 4.2: Articulation -/

section Articulation

/-- Extension of `x : V → ℝ` to `Option V` assigning `0` to the articulated vertex `none`. -/
def articulateVec {V : Type*} (x : V → ℝ) : Option V → ℝ
  | some v => x v | none => 0

theorem articulateVec_def {V : Type*} (x : V → ℝ) (v : Option V) :
    articulateVec x v = match v with | some u => x u | none => 0 := by
  cases v <;> unfold articulateVec <;> rfl

@[simp] theorem articulateVec_some {V : Type*} (x : V → ℝ) (v : V) :
    articulateVec x (some v) = x v := by unfold articulateVec; rfl

@[simp] theorem articulateVec_none {V : Type*} (x : V → ℝ) : articulateVec x none = 0 := by
  unfold articulateVec; rfl

/-- Weighted articulation: attaching `none` with arbitrary edge weight `w₀` to a soft node `i`
preserves `IsWeightedLapEigenvector`. -/
theorem isWeightedLapEigenvector_extendAtRoot {V : Type*} [Fintype V] (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) (w₀ : ℝ) {lam : ℝ} {x : V → ℝ}
    (hx : IsWeightedLapEigenvector G w lam x) {i : V} (hxi : x i = 0) :
    IsWeightedLapEigenvector (SimpleGraph.extendAtRoot i G)
      (SimpleGraph.coneWeight w (fun _ ↦ w₀)) lam (articulateVec x) := by
  classical
  rw [isWeightedLapEigenvector_iff_forall (SimpleGraph.extendAtRoot i G)
    (SimpleGraph.coneWeight_symm hw (fun _ ↦ w₀))]
  refine ⟨fun h0 ↦ isWeightedLapEigenvector_ne_zero hx (funext fun v ↦ by
    simpa using congr_fun h0 (some v)), ?_⟩
  have heig := (isWeightedLapEigenvector_iff_forall G hw).mp hx |>.2
  rintro (_ | v)
  · rw [Fintype.sum_option]; simp only [SimpleGraph.extendAtRoot_adj_none_none, ↓reduceIte,
      zero_add, articulateVec_none, mul_zero]
    exact Finset.sum_eq_zero fun v _ ↦ by
      simp only [SimpleGraph.extendAtRoot_adj_none_some, articulateVec_some]
      split_ifs with hv; exacts [by subst hv; simp [hxi], rfl]
  · rw [Fintype.sum_option, show (if (SimpleGraph.extendAtRoot i G).Adj (some v) none then
        SimpleGraph.coneWeight w (fun _ ↦ w₀) (some v) none *
          (articulateVec x (some v) - articulateVec x none) else 0) = 0 by
      simp only [SimpleGraph.extendAtRoot_adj_some_none, articulateVec_some, articulateVec_none]
      split_ifs with hv; exacts [by subst hv; simp [hxi], rfl], zero_add]
    simpa [SimpleGraph.extendAtRoot_adj_some_some, SimpleGraph.coneWeight_some_some] using heig v

/-- Articulation theorem: attaching a pendant vertex `none` to soft node `i` preserves `lam`. -/
theorem isLapEigenvector_extendAtRoot {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i : V} (hxi : x i = 0) :
    IsLapEigenvector (SimpleGraph.extendAtRoot i G) lam (articulateVec x) := by
  refine isWeightedLapEigenvector_to_unweighted
    (SimpleGraph.coneWeight_symm (w := fun _ _ : V ↦ (1 : ℝ)) (fun _ _ ↦ rfl) (fun _ ↦ 1))
    (fun u v hadj ↦ ?_) (isWeightedLapEigenvector_extendAtRoot G (fun _ _ ↦ rfl) 1
      ((isWeightedLapEigenvector_const_one_iff G).mpr hx) hxi)
  rcases u with _ | a <;> rcases v with _ | b
  · exact absurd hadj (SimpleGraph.extendAtRoot_adj_none_none i G)
  · simp [SimpleGraph.coneWeight_none_some]
  · simp [SimpleGraph.coneWeight_some_none]
  · simp [SimpleGraph.coneWeight_some_some]

/-- The newly articulated pendant vertex `none` is a soft node for `lam`. -/
theorem isSoftNode_extendAtRoot_none {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i : V} (hxi : x i = 0) :
    IsSoftNode (SimpleGraph.extendAtRoot i G) lam none :=
  (isSoftNode_iff _).mpr ⟨articulateVec x, isLapEigenvector_extendAtRoot G hx hxi, rfl⟩

/-- Articulating directly at a chosen soft node preserves `IsLambdaSoftGraph`. -/
theorem isLambdaSoftGraph_extendAtRoot {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} {i : V} (hi : IsSoftNode G lam i) :
    IsLambdaSoftGraph (SimpleGraph.extendAtRoot i G) lam := by
  rcases (isSoftNode_iff G).mp hi with ⟨x, hx, hxi⟩
  exact (isLambdaSoftGraph_iff _).mpr
    ⟨articulateVec x, isLapEigenvector_extendAtRoot G hx hxi, none, rfl⟩

/-- Union of `G₁` and `G₂` on `V₁ ⊕ V₂` augmented with cross-edges specified by `R`. -/
def articulateJoinGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (R : V₁ → V₂ → Prop) : SimpleGraph (V₁ ⊕ V₂) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => G₁.Adj a b | Sum.inr a, Sum.inr b => G₂.Adj a b
    | Sum.inl a, Sum.inr b => R a b | Sum.inr a, Sum.inl b => R b a
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with | inl a => exact G₁.loopless.irrefl a h | inr a => exact G₂.loopless.irrefl a h⟩

theorem articulateJoinGraph_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (R : V₁ → V₂ → Prop) (u v : V₁ ⊕ V₂) :
    (articulateJoinGraph G₁ G₂ R).Adj u v = match u, v with
      | Sum.inl a, Sum.inl b => G₁.Adj a b | Sum.inr a, Sum.inr b => G₂.Adj a b
      | Sum.inl a, Sum.inr b => R a b | Sum.inr a, Sum.inl b => R b a := by
  unfold articulateJoinGraph; rfl

@[simp] theorem articulateJoinGraph_adj_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (R : V₁ → V₂ → Prop) (a b : V₁) :
    (articulateJoinGraph G₁ G₂ R).Adj (Sum.inl a) (Sum.inl b) ↔ G₁.Adj a b := by
  rw [articulateJoinGraph_def]

@[simp] theorem articulateJoinGraph_adj_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (R : V₁ → V₂ → Prop) (a b : V₂) :
    (articulateJoinGraph G₁ G₂ R).Adj (Sum.inr a) (Sum.inr b) ↔ G₂.Adj a b := by
  rw [articulateJoinGraph_def]

@[simp] theorem articulateJoinGraph_adj_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (R : V₁ → V₂ → Prop) (a : V₁) (b : V₂) :
    (articulateJoinGraph G₁ G₂ R).Adj (Sum.inl a) (Sum.inr b) ↔ R a b := by
  rw [articulateJoinGraph_def]

@[simp] theorem articulateJoinGraph_adj_inr_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (R : V₁ → V₂ → Prop) (a : V₂) (b : V₁) :
    (articulateJoinGraph G₁ G₂ R).Adj (Sum.inr a) (Sum.inl b) ↔ R b a := by
  rw [articulateJoinGraph_def]

/-- Subgraph articulation: connecting `G₂` to `G₁` exclusively along soft nodes preserves `lam`
with eigenvector `Sum.elim x 0`. -/
theorem isLapEigenvector_articulateJoinGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (R : V₁ → V₂ → Prop)
    {lam : ℝ} {x : V₁ → ℝ} (hx : IsLapEigenvector G₁ lam x) (hR : ∀ u v, R u v → x u = 0) :
    IsLapEigenvector (articulateJoinGraph G₁ G₂ R) lam (Sum.elim x (0 : V₂ → ℝ)) := by
  classical
  rw [isLapEigenvector_iff_forall (articulateJoinGraph G₁ G₂ R)]
  refine ⟨fun h0 ↦ hx.ne_zero (funext fun u ↦ by simpa using congr_fun h0 (Sum.inl u)), ?_⟩
  have heig := (isLapEigenvector_iff_forall G₁).mp hx |>.2
  rintro (u | v)
  · rw [Fintype.sum_sum_type, show (∑ w : V₂, if (articulateJoinGraph G₁ G₂ R).Adj (Sum.inl u)
        (Sum.inr w) then Sum.elim x (0 : V₂ → ℝ) (Sum.inl u) -
          Sum.elim x (0 : V₂ → ℝ) (Sum.inr w) else 0) = 0 from Finset.sum_eq_zero fun w _ ↦ by
      simp only [articulateJoinGraph_adj_inl_inr, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        sub_zero]; split_ifs with h; exacts [hR u w h, rfl], add_zero]
    simpa using heig u
  · rw [Fintype.sum_sum_type, show (∑ u : V₁, if (articulateJoinGraph G₁ G₂ R).Adj (Sum.inr v)
        (Sum.inl u) then Sum.elim x (0 : V₂ → ℝ) (Sum.inr v) -
          Sum.elim x (0 : V₂ → ℝ) (Sum.inl u) else 0) = 0 from Finset.sum_eq_zero fun u _ ↦ by
      simp only [articulateJoinGraph_adj_inr_inl, Sum.elim_inr, Pi.zero_apply, Sum.elim_inl,
        zero_sub]; split_ifs with h; exacts [by simp [hR u v h], rfl],
      show (∑ w : V₂, if (articulateJoinGraph G₁ G₂ R).Adj (Sum.inr v) (Sum.inr w) then
        Sum.elim x (0 : V₂ → ℝ) (Sum.inr v) - Sum.elim x (0 : V₂ → ℝ) (Sum.inr w) else 0) = 0 by
      simp, add_zero, Sum.elim_inr, Pi.zero_apply, mul_zero]

/-- Every vertex in `G₂` is a soft node of `articulateJoinGraph G₁ G₂ R`. -/
theorem isLambdaSoftGraph_articulateJoinGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (R : V₁ → V₂ → Prop)
    {lam : ℝ} {x : V₁ → ℝ} (hx : IsLapEigenvector G₁ lam x) (hR : ∀ u v, R u v → x u = 0) :
    IsLambdaSoftGraph (articulateJoinGraph G₁ G₂ R) lam := by
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  exact (isLambdaSoftGraph_iff _).mpr
    ⟨Sum.elim x (0 : V₂ → ℝ), isLapEigenvector_articulateJoinGraph G₁ G₂ R hx hR, Sum.inr v₀, rfl⟩

end Articulation

/-! ### Section 4.3: Soldering -/

section Soldering

/-- Graph obtained by soldering vertex `j` onto vertex `i` inside `{v : V // v ≠ j}`. -/
def solderGraph {V : Type*} (G : SimpleGraph V) (i j : V) : SimpleGraph {v : V // v ≠ j} where
  Adj u w := u ≠ w ∧ (G.Adj u.1 w.1 ∨ (u.1 = i ∧ G.Adj j w.1) ∨ (w.1 = i ∧ G.Adj u.1 j))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    exacts [Or.inl h.symm, Or.inr (Or.inr ⟨rfl, h.symm⟩), Or.inr (Or.inl ⟨rfl, h.symm⟩)]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem solderGraph_def {V : Type*} (G : SimpleGraph V) (i j : V) (u w : {v : V // v ≠ j}) :
    (solderGraph G i j).Adj u w =
      (u ≠ w ∧ (G.Adj u.1 w.1 ∨ (u.1 = i ∧ G.Adj j w.1) ∨ (w.1 = i ∧ G.Adj u.1 j))) := by
  unfold solderGraph; rfl

@[simp] theorem solderGraph_adj {V : Type*} (G : SimpleGraph V) (i j : V)
    (u w : {v : V // v ≠ j}) : (solderGraph G i j).Adj u w ↔
      u ≠ w ∧ (G.Adj u.1 w.1 ∨ (u.1 = i ∧ G.Adj j w.1) ∨ (w.1 = i ∧ G.Adj u.1 j)) := by
  rw [solderGraph_def]

/-- Restriction of `x : V → ℝ` to `{v : V // v ≠ j}` after deleting coordinate `j`. -/
def solderVec {V : Type*} (x : V → ℝ) (j : V) : {v : V // v ≠ j} → ℝ := fun v ↦ x v.1

theorem solderVec_def {V : Type*} (x : V → ℝ) (j : V) : solderVec x j = fun v ↦ x v.1 := by
  unfold solderVec; rfl

@[simp] theorem solderVec_apply {V : Type*} (x : V → ℝ) (j : V) (v : {v : V // v ≠ j}) :
    solderVec x j v = x v.1 := by rw [solderVec_def]

/-- Coalesced symmetric edge weights on `{v : V // v ≠ j}` obtained by soldering `j` onto `i`. -/
noncomputable def solderWeight {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) (i j : V)
    (u v : {x : V // x ≠ j}) : ℝ := by
  classical
  exact if u.1 = i ∧ v.1 ≠ i then
    (if G.Adj i v.1 then w i v.1 else 0) + (if G.Adj j v.1 then w j v.1 else 0)
  else if v.1 = i ∧ u.1 ≠ i then
    (if G.Adj u.1 i then w u.1 i else 0) + (if G.Adj u.1 j then w u.1 j else 0)
  else w u.1 v.1

theorem solderWeight_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (w : V → V → ℝ) (i j : V) (u v : {x : V // x ≠ j}) :
    solderWeight G w i j u v =
      if u.1 = i ∧ v.1 ≠ i then
        (if G.Adj i v.1 then w i v.1 else 0) + (if G.Adj j v.1 then w j v.1 else 0)
      else if v.1 = i ∧ u.1 ≠ i then
        (if G.Adj u.1 i then w u.1 i else 0) + (if G.Adj u.1 j then w u.1 j else 0)
      else w u.1 v.1 := by
  classical
  unfold solderWeight; congr!

theorem solderWeight_symm {V : Type*} (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ a b, w a b = w b a) (i j : V) (u v : {x : V // x ≠ j}) :
    solderWeight G w i j u v = solderWeight G w i j v u := by
  classical
  rw [solderWeight_def, solderWeight_def]
  by_cases hui : u.1 = i <;> by_cases hvi : v.1 = i <;> simp [hui, hvi, G.adj_comm, hw]

private lemma solder_disjoint_weight_agree {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (i j : V) (hdisj : ∀ k : V, ¬(G.Adj i k ∧ G.Adj j k))
    (u v : {v : V // v ≠ j}) (hadj : (solderGraph G i j).Adj u v) :
    solderWeight G w i j u v =
      if u.1 = i ∧ v.1 ≠ i ∧ G.Adj j v.1 then w j v.1
      else if v.1 = i ∧ u.1 ≠ i ∧ G.Adj u.1 j then w u.1 j else w u.1 v.1 := by
  rw [solderGraph_adj] at hadj; rw [solderWeight_def]
  by_cases hui : u.1 = i <;> by_cases hvi : v.1 = i
  · exact absurd (Subtype.ext (hui.trans hvi.symm)) hadj.1
  · rcases hadj.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
    · have h1' : G.Adj i v.1 := hui ▸ h1
      simp [hui, hvi, h1', show ¬G.Adj j v.1 from fun h ↦ hdisj v.1 ⟨h1', h⟩]
    · simp [hui, hvi, show ¬G.Adj i v.1 from fun h ↦ hdisj v.1 ⟨h, h2⟩, h2]
    · exact absurd h3 hvi
  · rcases hadj.2 with h1 | ⟨h2, _⟩ | ⟨_, h3⟩
    · have h1' : G.Adj u.1 i := hvi ▸ h1
      simp [hui, hvi, h1', show ¬G.Adj u.1 j from fun h ↦ hdisj u.1 ⟨h1'.symm, h.symm⟩]
    · exact absurd h2 hui
    · simp [hui, hvi, show ¬G.Adj u.1 i from fun h ↦ hdisj u.1 ⟨h.symm, h3.symm⟩, h3]
  · simp [hui, hvi]

/-- Weighted soldering theorem with additively coalesced weights (without disjoint-neighbor
assumption). -/
theorem isWeightedLapEigenvector_solderGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {lam : ℝ} {x : V → ℝ}
    (hx : IsWeightedLapEigenvector G w lam x) {i j : V} (hij : i ≠ j)
    (hxi : x i = 0) (hxj : x j = 0) :
    IsWeightedLapEigenvector (solderGraph G i j) (solderWeight G w i j) lam (solderVec x j) := by
  classical
  rw [isWeightedLapEigenvector_iff_forall (solderGraph G i j) (solderWeight_symm G hw i j)]
  refine ⟨fun h0 ↦ isWeightedLapEigenvector_ne_zero hx (funext fun v ↦ by
    by_cases hvj : v = j; exacts [hvj ▸ hxj, by simpa using congr_fun h0 ⟨v, hvj⟩]), ?_⟩
  have heig := (isWeightedLapEigenvector_iff_forall G hw).mp hx |>.2
  intro u
  by_cases hui : u.1 = i
  · have hterm : ∀ v : {v : V // v ≠ j},
        (if (solderGraph G i j).Adj u v then
          solderWeight G w i j u v * (solderVec x j u - solderVec x j v) else 0) =
        (if G.Adj i v.1 then w i v.1 * (x i - x v.1) else 0) +
          (if G.Adj j v.1 then w j v.1 * (x j - x v.1) else 0) := fun v ↦ by
      by_cases hvi : v.1 = i
      · have huv : u = v := Subtype.ext (hui.trans hvi.symm); subst huv; simp [hui, hxi, hxj]
      · have huv : u ≠ v := fun h ↦ hvi (hui ▸ congrArg Subtype.val h.symm)
        by_cases hiv : G.Adj i v.1 <;> by_cases hjv : G.Adj j v.1
        · simp [solderGraph_adj, huv, hui, hvi, solderWeight_def, hxi, hxj, hiv, hjv]; ring
        · simp [solderGraph_adj, huv, hui, hvi, solderWeight_def, hxi, hiv, hjv]
        · simp [solderGraph_adj, huv, hui, hvi, solderWeight_def, hxi, hxj, hiv, hjv]
        · have hadj : ¬(solderGraph G i j).Adj u v := by
            rw [solderGraph_adj]; rintro ⟨_, h1 | ⟨_, h2⟩ | ⟨h3, _⟩⟩
            exacts [hiv (hui ▸ h1), hjv h2, hvi h3]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]; simp [hiv, hjv]
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_add_distrib]
    have hsi := sum_subtype_ne_eq (f := fun v ↦ if G.Adj i v then w i v * (x i - x v) else 0) j
    have hsj := sum_subtype_ne_eq (f := fun v ↦ if G.Adj j v then w j v * (x j - x v) else 0) j
    rw [show (if G.Adj i j then w i j * (x i - x j) else 0) = 0 by simp [hxi, hxj],
      add_zero] at hsi
    rw [show (if G.Adj j j then w j j * (x j - x j) else 0) = 0 by simp, add_zero] at hsj
    rw [hsi, hsj, heig i, heig j, solderVec_apply, hui, hxi, hxj]; ring
  · have hterm : ∀ v : {v : V // v ≠ j},
        (if (solderGraph G i j).Adj u v then
          solderWeight G w i j u v * (solderVec x j u - solderVec x j v) else 0) =
        (if G.Adj u.1 v.1 then w u.1 v.1 * (x u.1 - x v.1) else 0) +
          (if v.1 = i then (if G.Adj u.1 j then w u.1 j * (x u.1 - x j) else 0) else 0) := by
      intro v; by_cases hvi : v.1 = i
      · have huv : u ≠ v := fun h ↦ hui (hvi ▸ congrArg Subtype.val h)
        by_cases hui' : G.Adj u.1 i <;> by_cases huj : G.Adj u.1 j
        · simp [solderGraph_adj, huv, hui, hvi, solderWeight_def, hxi, hxj, hui', huj]; ring
        · simp [solderGraph_adj, huv, hui, hvi, solderWeight_def, hxi, hui', huj]
        · simp [solderGraph_adj, huv, hui, hvi, solderWeight_def, hxi, hxj, hui', huj]
        · have hadj : ¬(solderGraph G i j).Adj u v := by
            rw [solderGraph_adj]; rintro ⟨_, h1 | ⟨h2, _⟩ | ⟨_, h3⟩⟩
            exacts [hui' (hvi ▸ h1), hui h2, huj h3]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
          simp [show ¬G.Adj u.1 v.1 from hvi ▸ hui', huj]
      · by_cases huv : u = v; · subst huv; simp [hvi]
        · simp [huv, hui, hvi, solderWeight_def]
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_add_distrib]
    have huniq : (∑ v : {v : V // v ≠ j},
        if v.1 = i then (if G.Adj u.1 j then w u.1 j * (x u.1 - x j) else 0) else 0) =
        if G.Adj u.1 j then w u.1 j * (x u.1 - x j) else 0 :=
      Finset.sum_eq_single ⟨i, hij⟩ (fun v _ hv ↦ by
        simp [show v.1 ≠ i from fun h ↦ hv (Subtype.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h) |>.trans (by simp)
    rw [huniq, sum_subtype_ne_eq
      (f := fun v ↦ if G.Adj u.1 v then w u.1 v * (x u.1 - x v) else 0) j, heig u.1]; rfl

/-- Weighted soldering theorem preserving original edge weights `w` when `i, j` share no
neighbors. -/
theorem isWeightedLapEigenvector_solderGraph_of_disjoint_neighbors {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ}
    (hw : ∀ a b, w a b = w b a) {lam : ℝ} {x : V → ℝ}
    (hx : IsWeightedLapEigenvector G w lam x) {i j : V} (hij : i ≠ j)
    (hxi : x i = 0) (hxj : x j = 0) (hdisj : ∀ k : V, ¬(G.Adj i k ∧ G.Adj j k)) :
    IsWeightedLapEigenvector (solderGraph G i j)
      (fun u v ↦ if u.1 = i ∧ v.1 ≠ i ∧ G.Adj j v.1 then w j v.1
        else if v.1 = i ∧ u.1 ≠ i ∧ G.Adj u.1 j then w u.1 j else w u.1 v.1)
      lam (solderVec x j) :=
  isWeightedLapEigenvector_congr (solderWeight_symm G hw i j) (fun u v ↦ by
    by_cases hui : u.1 = i <;> by_cases hvi : v.1 = i <;> simp [hui, hvi, G.adj_comm, hw])
    (fun u v hadj ↦ solder_disjoint_weight_agree G w i j hdisj u v hadj)
    (isWeightedLapEigenvector_solderGraph G hw hx hij hxi hxj)

/-- Soldering theorem: contracting two soft nodes `i, j` without common neighbors preserves `lam`
with eigenvector `solderVec x j`. -/
theorem isLapEigenvector_solderGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i j : V} (hij : i ≠ j)
    (hxi : x i = 0) (hxj : x j = 0) (hdisj : ∀ k : V, ¬(G.Adj i k ∧ G.Adj j k)) :
    IsLapEigenvector (solderGraph G i j) lam (solderVec x j) := by
  classical
  exact isWeightedLapEigenvector_to_unweighted
    (solderWeight_symm (G := G) (w := fun _ _ : V ↦ (1 : ℝ)) (fun _ _ ↦ rfl) i j)
    (fun u v hadj ↦ by
      simpa only [ite_self] using
        solder_disjoint_weight_agree G (fun _ _ ↦ (1 : ℝ)) i j hdisj u v hadj)
    (isWeightedLapEigenvector_solderGraph G (fun _ _ ↦ rfl)
      ((isWeightedLapEigenvector_const_one_iff G).mpr hx) hij hxi hxj)

/-- The soldered vertex `⟨i, hij⟩` remains a soft node for `lam` in `solderGraph G i j`. -/
theorem isSoftNode_solderGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i j : V} (hij : i ≠ j)
    (hxi : x i = 0) (hxj : x j = 0) (hdisj : ∀ k : V, ¬(G.Adj i k ∧ G.Adj j k)) :
    IsSoftNode (solderGraph G i j) lam ⟨i, hij⟩ :=
  (isSoftNode_iff _).mpr ⟨solderVec x j, isLapEigenvector_solderGraph G hx hij hxi hxj hdisj, hxi⟩

/-- Soldering two soft nodes without common neighbors produces a `λ`-soft graph. -/
theorem isLambdaSoftGraph_solderGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i j : V} (hij : i ≠ j)
    (hxi : x i = 0) (hxj : x j = 0) (hdisj : ∀ k : V, ¬(G.Adj i k ∧ G.Adj j k)) :
    IsLambdaSoftGraph (solderGraph G i j) lam :=
  (isLambdaSoftGraph_iff _).mpr
    ⟨solderVec x j, isLapEigenvector_solderGraph G hx hij hxi hxj hdisj, ⟨i, hij⟩, hxi⟩

/-- Disjoint union `G₁ ⊕g G₂` affords shared eigenvalue `lam` on `Sum.elim x₁ x₂`. -/
theorem isLapEigenvector_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {lam : ℝ} {x₁ : V₁ → ℝ} {x₂ : V₂ → ℝ}
    (hx₁ : IsLapEigenvector G₁ lam x₁) (hx₂ : IsLapEigenvector G₂ lam x₂) :
    IsLapEigenvector (G₁ ⊕g G₂) lam (Sum.elim x₁ x₂) := by
  classical
  rw [isLapEigenvector_iff_forall (G₁ ⊕g G₂)]
  refine ⟨fun h0 ↦ hx₁.ne_zero (funext fun u ↦ by simpa using congr_fun h0 (Sum.inl u)), ?_⟩
  have h1 := (isLapEigenvector_iff_forall G₁).mp hx₁ |>.2
  have h2 := (isLapEigenvector_iff_forall G₂).mp hx₂ |>.2
  rintro (u | w)
  · rw [Fintype.sum_sum_type,
      show (∑ v : V₂, if (G₁ ⊕g G₂).Adj (Sum.inl u) (Sum.inr v) then
        Sum.elim x₁ x₂ (Sum.inl u) - Sum.elim x₁ x₂ (Sum.inr v) else 0) = 0 from
      Finset.sum_eq_zero fun _ _ ↦ by simp, add_zero]
    simpa using h1 u
  · rw [Fintype.sum_sum_type,
      show (∑ u : V₁, if (G₁ ⊕g G₂).Adj (Sum.inr w) (Sum.inl u) then
        Sum.elim x₁ x₂ (Sum.inr w) - Sum.elim x₁ x₂ (Sum.inl u) else 0) = 0 from
      Finset.sum_eq_zero fun _ _ ↦ by simp, zero_add]
    simpa using h2 w

/-- Soldering two graphs at soft nodes (`ck.tex:612-613`): if `G₁` and `G₂` afford `lam` with
soft nodes `x₁ i = 0` and `x₂ j = 0`, contracting `Sum.inl i` and `Sum.inr j` in `G₁ ⊕g G₂`
preserves `lam` and leaves a `lam`-soft graph. -/
theorem isLapEigenvector_solderGraph_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {lam : ℝ}
    {x₁ : V₁ → ℝ} {x₂ : V₂ → ℝ} (hx₁ : IsLapEigenvector G₁ lam x₁)
    (hx₂ : IsLapEigenvector G₂ lam x₂) {i : V₁} {j : V₂} (hxi : x₁ i = 0) (hxj : x₂ j = 0) :
    IsLapEigenvector (solderGraph (G₁ ⊕g G₂) (Sum.inl i) (Sum.inr j)) lam
        (solderVec (Sum.elim x₁ x₂) (Sum.inr j)) ∧
      IsLambdaSoftGraph (solderGraph (G₁ ⊕g G₂) (Sum.inl i) (Sum.inr j)) lam := by
  have hij : (Sum.inl i : V₁ ⊕ V₂) ≠ Sum.inr j := by simp
  have hdisj : ∀ k : V₁ ⊕ V₂,
      ¬((G₁ ⊕g G₂).Adj (Sum.inl i) k ∧ (G₁ ⊕g G₂).Adj (Sum.inr j) k) := by
    rintro (a | b) ⟨h1, h2⟩ <;> simp at h1 h2
  have hsum := isLapEigenvector_sum G₁ G₂ hx₁ hx₂
  exact ⟨isLapEigenvector_solderGraph (G₁ ⊕g G₂) hsum hij hxi hxj hdisj,
    isLambdaSoftGraph_solderGraph (G₁ ⊕g G₂) hsum hij hxi hxj hdisj⟩

end Soldering

/-! ### Section 4.4: Regular Expansion of a Graph -/

section RegularExpansion

/-- Replacing vertex `i` of `G` by `H : SimpleGraph W` joined to all neighbors of `i` in `G`. -/
def regularExpandGraph {V W : Type*} (G : SimpleGraph V) (i : V) (H : SimpleGraph W) :
    SimpleGraph ({v : V // v ≠ i} ⊕ W) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => G.Adj a.1 b.1 | Sum.inr a, Sum.inr b => H.Adj a b
    | Sum.inl a, Sum.inr _ => G.Adj i a.1 | Sum.inr _, Sum.inl b => G.Adj i b.1
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with | inl a => exact G.loopless.irrefl a.1 h | inr a => exact H.loopless.irrefl a h⟩

theorem regularExpandGraph_def {V W : Type*} (G : SimpleGraph V) (i : V) (H : SimpleGraph W)
    (u v : {v : V // v ≠ i} ⊕ W) :
    (regularExpandGraph G i H).Adj u v = match u, v with
      | Sum.inl a, Sum.inl b => G.Adj a.1 b.1 | Sum.inr a, Sum.inr b => H.Adj a b
      | Sum.inl a, Sum.inr _ => G.Adj i a.1 | Sum.inr _, Sum.inl b => G.Adj i b.1 := by
  unfold regularExpandGraph; rfl

@[simp] theorem regularExpandGraph_adj_inl_inl {V W : Type*} (G : SimpleGraph V) (i : V)
    (H : SimpleGraph W) (a b : {v : V // v ≠ i}) :
    (regularExpandGraph G i H).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a.1 b.1 := by
  rw [regularExpandGraph_def]

@[simp] theorem regularExpandGraph_adj_inr_inr {V W : Type*} (G : SimpleGraph V) (i : V)
    (H : SimpleGraph W) (a b : W) :
    (regularExpandGraph G i H).Adj (Sum.inr a) (Sum.inr b) ↔ H.Adj a b := by
  rw [regularExpandGraph_def]

@[simp] theorem regularExpandGraph_adj_inl_inr {V W : Type*} (G : SimpleGraph V) (i : V)
    (H : SimpleGraph W) (a : {v : V // v ≠ i}) (b : W) :
    (regularExpandGraph G i H).Adj (Sum.inl a) (Sum.inr b) ↔ G.Adj i a.1 := by
  rw [regularExpandGraph_def]

@[simp] theorem regularExpandGraph_adj_inr_inl {V W : Type*} (G : SimpleGraph V) (i : V)
    (H : SimpleGraph W) (a : W) (b : {v : V // v ≠ i}) :
    (regularExpandGraph G i H).Adj (Sum.inr a) (Sum.inl b) ↔ G.Adj i b.1 := by
  rw [regularExpandGraph_def]

/-- Vector keeping `x` off `i` and distributing `x i` equally across `W`. -/
noncomputable def regularExpandVec {V : Type*} (x : V → ℝ) (i : V) (W : Type*) [Fintype W] :
    {v : V // v ≠ i} ⊕ W → ℝ :=
  Sum.elim (fun v ↦ x v.1) (fun _ ↦ x i / (Fintype.card W : ℝ))

theorem regularExpandVec_def {V : Type*} (x : V → ℝ) (i : V) (W : Type*) [Fintype W] :
    regularExpandVec x i W =
      Sum.elim (fun v ↦ x v.1) (fun _ ↦ x i / (Fintype.card W : ℝ)) := by
  unfold regularExpandVec; rfl

@[simp] theorem regularExpandVec_inl {V : Type*} (x : V → ℝ) (i : V) (W : Type*) [Fintype W]
    (v : {v : V // v ≠ i}) : regularExpandVec x i W (Sum.inl v) = x v.1 := by
  rw [regularExpandVec_def]; rfl

@[simp] theorem regularExpandVec_inr {V : Type*} (x : V → ℝ) (i : V) (W : Type*) [Fintype W]
    (w : W) : regularExpandVec x i W (Sum.inr w) = x i / (Fintype.card W : ℝ) := by
  rw [regularExpandVec_def]; rfl

/-- On a `d`-regular graph `H`, `H.lapMatrix ℝ *ᵥ y = 0` iff `(d : ℝ) * y w = ∑ w' ∈ N(w), y w'`. -/
theorem lapMatrix_mulVec_eq_zero_iff_forall_regular {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {d : ℕ} (hd : H.IsRegularOfDegree d) (y : W → ℝ) :
    H.lapMatrix ℝ *ᵥ y = 0 ↔ ∀ w : W, (d : ℝ) * y w = ∑ w' ∈ H.neighborFinset w, y w' :=
  ⟨fun h w ↦ by
      have hw := congr_fun h w
      rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.zero_apply, hd w] at hw; linarith,
   fun h ↦ by ext w; rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.zero_apply, hd w]; linarith [h w]⟩

/-- If all neighbors of `i` in `G` are soft nodes for `x` and `x i ≠ 0`, then `lam = G.degree i`. -/
theorem eigenvalue_eq_degree_of_soft_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i : V}
    (hsoft : ∀ s : V, G.Adj i s → x s = 0) (hxi : x i ≠ 0) :
    lam = (G.degree i : ℝ) := by
  have heq := hx.degree_mul_sub_sum_eq i
  rw [Finset.sum_eq_zero fun s hs ↦ hsoft s ((G.mem_neighborFinset i s).mp hs), sub_zero] at heq
  exact mul_right_cancel₀ hxi heq.symm

private lemma isLapEigenvector_regularExpandGraph_aux {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj] {i : V} (H : SimpleGraph W)
    [DecidableRel H.Adj] {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x)
    (hsoft : ∀ s : V, G.Adj i s → x s = 0)
    {y : W → ℝ} (hy_lap : ∀ w : W, (∑ w' : W, if H.Adj w w' then y w - y w' else 0) = 0)
    (hy_sum : ∑ w : W, y w = x i) (hy_deg : ∀ w : W, (G.degree i : ℝ) * y w = lam * y w) :
    IsLapEigenvector (regularExpandGraph G i H) lam (Sum.elim (fun v ↦ x v.1) y) := by
  classical
  rw [isLapEigenvector_iff_forall (regularExpandGraph G i H)]
  refine ⟨fun h0 ↦ hx.ne_zero (funext fun v ↦ by
    by_cases hvi : v = i
    · subst hvi
      have hy0 : y = 0 := funext fun w ↦ by simpa using congr_fun h0 (Sum.inr w)
      rw [← hy_sum, hy0]; simp
    · simpa using congr_fun h0 (Sum.inl ⟨v, hvi⟩)), ?_⟩
  have heig := (isLapEigenvector_iff_forall G).mp hx |>.2
  rintro (u | w)
  · rw [Fintype.sum_sum_type]
    have hleft := sum_subtype_ne_eq (f := fun v ↦ if G.Adj u.1 v then x u.1 - x v else 0) i
    rw [heig u.1] at hleft
    have hright : (∑ w : W, if (regularExpandGraph G i H).Adj (Sum.inl u) (Sum.inr w) then
        Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inl u) -
          Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inr w) else 0) =
        if G.Adj u.1 i then x u.1 - x i else 0 := by
      by_cases hui : G.Adj u.1 i
      · simp [hui, hui.symm, hsoft u.1 hui.symm, Finset.sum_neg_distrib, hy_sum]
      · simp [hui, show ¬G.Adj i u.1 from fun h ↦ hui h.symm]
    rw [hright]; simpa using hleft
  · rw [Fintype.sum_sum_type]
    have hleft : (∑ u : {v : V // v ≠ i},
        if (regularExpandGraph G i H).Adj (Sum.inr w) (Sum.inl u) then
          Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inr w) -
            Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inl u) else 0) =
        (G.degree i : ℝ) * y w := by
      have hterm : ∀ u : {v : V // v ≠ i},
          (if (regularExpandGraph G i H).Adj (Sum.inr w) (Sum.inl u) then y w - x u.1 else 0) =
          if G.Adj i u.1 then y w else 0 := fun u ↦ by
        simp only [regularExpandGraph_adj_inr_inl]
        split_ifs with h; exacts [by simp [hsoft u.1 h], rfl]
      simp only [Sum.elim_inr, Sum.elim_inl]; simp_rw [hterm]
      have hsum := sum_subtype_ne_eq (f := fun v ↦ if G.Adj i v then y w else 0) i
      rw [show (if G.Adj i i then y w else 0) = 0 by simp, add_zero] at hsum
      rw [hsum, ← Finset.sum_filter, show Finset.univ.filter (G.Adj i) = G.neighborFinset i by
        ext v; simp [SimpleGraph.mem_neighborFinset],
        Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hleft, show (∑ w' : W, if (regularExpandGraph G i H).Adj (Sum.inr w) (Sum.inr w') then
        Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inr w) -
          Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inr w') else 0) = 0 by
      simpa using hy_lap w, add_zero, Sum.elim_inr, hy_deg w]

/-- General harmonic expansion theorem (`cond_contrac`) when `x i ≠ 0`: any `y : W → ℝ` harmonic
on `d`-regular `H` summing to `x i` extends `x` to an eigenvector of `regularExpandGraph G i H`. -/
theorem isLapEigenvector_regularExpandGraph_of_harmonic {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj] {i : V} (H : SimpleGraph W)
    [DecidableRel H.Adj] {d : ℕ} (hd : H.IsRegularOfDegree d) {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) (hsoft : ∀ s : V, G.Adj i s → x s = 0)
    (hxi : x i ≠ 0) {y : W → ℝ}
    (hy_harm : ∀ w : W, (d : ℝ) * y w = ∑ w' ∈ H.neighborFinset w, y w')
    (hy_sum : ∑ w : W, y w = x i) :
    lam = (G.degree i : ℝ) ∧
      IsLapEigenvector (regularExpandGraph G i H) lam (Sum.elim (fun v ↦ x v.1) y) := by
  classical
  have hlam := eigenvalue_eq_degree_of_soft_neighbors G hx hsoft hxi
  have hlap := (lapMatrix_mulVec_eq_zero_iff_forall_regular H hd y).mpr hy_harm
  exact ⟨hlam, isLapEigenvector_regularExpandGraph_aux G H hx hsoft
    (fun w ↦ by simpa [lapMatrix_mulVec_apply_ite] using congr_fun hlap w)
    hy_sum (fun _ ↦ by rw [hlam])⟩

/-- Matrix-Laplacian harmonic expansion theorem allowing `x i = 0` when `lam = G.degree i` or
`H` is connected. -/
theorem isLapEigenvector_regularExpandGraph_of_lapMatrix_eq_zero {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj] {i : V} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) (hsoft : ∀ s : V, G.Adj i s → x s = 0) {y : W → ℝ}
    (hy_lap : H.lapMatrix ℝ *ᵥ y = 0) (hy_sum : ∑ w : W, y w = x i)
    (hcompat : x i ≠ 0 ∨ lam = (G.degree i : ℝ) ∨ H.Connected) :
    IsLapEigenvector (regularExpandGraph G i H) lam (Sum.elim (fun v ↦ x v.1) y) := by
  classical
  refine isLapEigenvector_regularExpandGraph_aux G H hx hsoft
    (fun w ↦ by simpa [lapMatrix_mulVec_apply_ite] using congr_fun hy_lap w) hy_sum fun w ↦ ?_
  rcases hcompat with hxi | rfl | hconn
  · rw [eigenvalue_eq_degree_of_soft_neighbors G hx hsoft hxi]
  · rfl
  · by_cases hxi : x i = 0
    · have hs : ∑ w' : W, y w' = (Fintype.card W : ℝ) * y w := by
        rw [Finset.sum_congr rfl fun w' _ ↦
            (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable (G := H)).mp hy_lap
              w' w (hconn w' w), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hy_sum, hxi] at hs
      simp [(mul_eq_zero.mp hs.symm).resolve_left
        (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨w⟩).ne')]
    · rw [eigenvalue_eq_degree_of_soft_neighbors G hx hsoft hxi]

/-- Unconditional regular expansion theorem: replacing `i` (all soft neighbors) by nonempty
`d`-regular `H` preserves `lam` with eigenvector `regularExpandVec x i W`. -/
theorem isLapEigenvector_regularExpandGraph {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [Nonempty W] (G : SimpleGraph V) (i : V) (H : SimpleGraph W) [DecidableRel H.Adj]
    {d : ℕ} (_hd : H.IsRegularOfDegree d) {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x)
    (hsoft : ∀ s : V, G.Adj i s → x s = 0) :
    IsLapEigenvector (regularExpandGraph G i H) lam (regularExpandVec x i W) := by
  classical
  let c : ℝ := x i / (Fintype.card W : ℝ)
  have hcard : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [regularExpandVec_def, c] using isLapEigenvector_regularExpandGraph_aux G H hx hsoft
    (fun _ ↦ by simp) (by simp [mul_div_cancel₀ _ hcard]) fun _ ↦ by
      by_cases hxi : x i = 0; exacts [by simp [hxi], by
        rw [eigenvalue_eq_degree_of_soft_neighbors G hx hsoft hxi]]

/-- When `x i ≠ 0`, regular expansion forces `lam = G.degree i` and yields an eigenvector for
`G.degree i`. -/
theorem isLapEigenvector_regularExpandGraph_of_ne_zero {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [Nonempty W] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (H : SimpleGraph W)
    [DecidableRel H.Adj] {d : ℕ} (hd : H.IsRegularOfDegree d) {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) (hsoft : ∀ s : V, G.Adj i s → x s = 0) (hxi : x i ≠ 0) :
    lam = (G.degree i : ℝ) ∧
      IsLapEigenvector (regularExpandGraph G i H) (G.degree i : ℝ) (regularExpandVec x i W) :=
  have hlam := eigenvalue_eq_degree_of_soft_neighbors G hx hsoft hxi
  ⟨hlam, hlam ▸ isLapEigenvector_regularExpandGraph G i H hd hx hsoft⟩

/-- Complete characterization of regular-expansion eigenvectors at eigenvalue `G.degree i`
(`\label{cond_contrac}`, `ck.tex:697-699`): `Sum.elim (fun v ↦ x v.1) y` affords `G.degree i` on
`regularExpandGraph G i H` iff `y` is harmonic on `H` and sums to `x i`. -/
theorem isLapEigenvector_regularExpandGraph_iff_harmonic {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj] {i : V} (hdeg : 1 ≤ G.degree i)
    (H : SimpleGraph W) [DecidableRel H.Adj] {d : ℕ} (hd : H.IsRegularOfDegree d)
    {x : V → ℝ} (hx : IsLapEigenvector G (G.degree i : ℝ) x)
    (hsoft : ∀ s : V, G.Adj i s → x s = 0) (y : W → ℝ) :
    IsLapEigenvector (regularExpandGraph G i H) (G.degree i : ℝ) (Sum.elim (fun v ↦ x v.1) y) ↔
      (∀ w : W, (d : ℝ) * y w = ∑ w' ∈ H.neighborFinset w, y w') ∧ ∑ w : W, y w = x i := by
  classical
  constructor
  · intro hy
    have hrow := (isLapEigenvector_iff_forall (regularExpandGraph G i H)).mp hy |>.2
    refine ⟨fun w ↦ ?_, ?_⟩
    · have hleft : (∑ u : {v : V // v ≠ i},
          if (regularExpandGraph G i H).Adj (Sum.inr w) (Sum.inl u) then
            Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inr w) -
              Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inl u) else 0) =
          (G.degree i : ℝ) * y w := by
        have hterm : ∀ u : {v : V // v ≠ i},
            (if (regularExpandGraph G i H).Adj (Sum.inr w) (Sum.inl u) then y w - x u.1 else 0) =
            if G.Adj i u.1 then y w else 0 := fun u ↦ by
          simp only [regularExpandGraph_adj_inr_inl]
          split_ifs with h; exacts [by simp [hsoft u.1 h], rfl]
        simp only [Sum.elim_inr, Sum.elim_inl]; simp_rw [hterm]
        have hsum := sum_subtype_ne_eq (f := fun v ↦ if G.Adj i v then y w else 0) i
        rw [show (if G.Adj i i then y w else 0) = 0 by simp, add_zero] at hsum
        rw [hsum, ← Finset.sum_filter, show Finset.univ.filter (G.Adj i) = G.neighborFinset i by
          ext v; simp [SimpleGraph.mem_neighborFinset],
          Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hright : (∑ w' : W, if (regularExpandGraph G i H).Adj (Sum.inr w) (Sum.inr w') then
            Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inr w) -
              Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inr w') else 0) =
          (d : ℝ) * y w - ∑ w' ∈ H.neighborFinset w, y w' := by
        have hsum : (∑ w' : W, if H.Adj w w' then y w - y w' else 0) =
            ∑ w' ∈ H.neighborFinset w, (y w - y w') := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext w'; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
        simp only [regularExpandGraph_adj_inr_inr, Sum.elim_inr]
        rw [hsum, Finset.sum_sub_distrib, Finset.sum_const,
          SimpleGraph.card_neighborFinset_eq_degree, hd w, nsmul_eq_mul]
      have hw := hrow (Sum.inr w)
      rw [Fintype.sum_sum_type, hleft, hright] at hw
      simp only [Sum.elim_inr] at hw
      linarith
    · have hpos : 0 < (G.neighborFinset i).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      have his : G.Adj i s := (G.mem_neighborFinset i s).mp hs
      have hsi : s ≠ i := (G.ne_of_adj his).symm
      have hxs : x s = 0 := hsoft s his
      have heig_s := (isLapEigenvector_iff_forall G).mp hx |>.2 s
      have hsplit := sum_subtype_ne_eq (f := fun v ↦ if G.Adj s v then x s - x v else 0) i
      rw [heig_s, hxs, mul_zero, ite_eq_left_iff.mpr (fun h ↦ absurd his.symm h),
        zero_sub] at hsplit
      have hrow_s := hrow (Sum.inl ⟨s, hsi⟩)
      rw [Fintype.sum_sum_type] at hrow_s
      have hleft_s : (∑ u : {v : V // v ≠ i},
          if (regularExpandGraph G i H).Adj (Sum.inl ⟨s, hsi⟩) (Sum.inl u) then
            Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inl ⟨s, hsi⟩) -
              Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inl u) else 0) =
          ∑ v : {v : V // v ≠ i}, if G.Adj s v.1 then 0 - x v.1 else 0 := by
        simp [hxs]
      have hright_s : (∑ w : W,
          if (regularExpandGraph G i H).Adj (Sum.inl ⟨s, hsi⟩) (Sum.inr w) then
            Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inl ⟨s, hsi⟩) -
              Sum.elim (fun v : {v : V // v ≠ i} ↦ x v.1) y (Sum.inr w) else 0) =
          -∑ w : W, y w := by
        simp [his, hxs, Finset.sum_neg_distrib]
      rw [hleft_s, hright_s, Sum.elim_inl, hxs, mul_zero] at hrow_s
      linarith
  · rintro ⟨hy_harm, hy_sum⟩
    have hlap := (lapMatrix_mulVec_eq_zero_iff_forall_regular H hd y).mpr hy_harm
    exact isLapEigenvector_regularExpandGraph_of_lapMatrix_eq_zero G H hx hsoft hlap hy_sum
      (Or.inr (Or.inl rfl))

/-- Disjoint union `C₃ ⊔ C₄` is `2`-regular (`Fig. \ref{excontrac}`, `ck.tex:705-726`). -/
theorem isRegularOfDegree_cycleGraph3_sum_cycleGraph4 :
    (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 4).IsRegularOfDegree 2 := by
  have h3 : (SimpleGraph.cycleGraph 3).IsRegularOfDegree 2 :=
    ((isCycle_iff _).mp (isCycle_cycleGraph (n := 3) (by omega))).2
  have h4 : (SimpleGraph.cycleGraph 4).IsRegularOfDegree 2 :=
    ((isCycle_iff _).mp (isCycle_cycleGraph (n := 4) (by omega))).2
  intro w
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases w with a | b
  · have hmem : (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 4).neighborFinset (Sum.inl a) =
        ((SimpleGraph.cycleGraph 3).neighborFinset a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (x | y) <;> simp [SimpleGraph.mem_neighborFinset]
    rw [hmem, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, h3 a]
  · have hmem : (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 4).neighborFinset (Sum.inr b) =
        ((SimpleGraph.cycleGraph 4).neighborFinset b).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (x | y) <;> simp [SimpleGraph.mem_neighborFinset]
    rw [hmem, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, h4 b]

/-- **Section 4.4, `Fig. \ref{excontrac}` (`ck.tex:705-711, 723-726`)**: expanding a vertex `i`
with `x i = 1` and two soft neighbors (`G.degree i = 2`, `λ = 2`) by `H = C₃ ⊔ C₄` with values
constant `t` on `C₃` and `s` on `C₄` yields a `2`-eigenvector iff `3 * t + 4 * s = 1`. -/
theorem isLapEigenvector_regularExpandGraph_cycle3_sum_cycle4_iff {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {i : V} (hdeg : G.degree i = 2)
    {x : V → ℝ} (hx : IsLapEigenvector G 2 x) (hsoft : ∀ s : V, G.Adj i s → x s = 0)
    (hxi : x i = 1) (t s : ℝ) :
    IsLapEigenvector
        (regularExpandGraph G i (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 4)) 2
        (Sum.elim (fun v ↦ x v.1) (Sum.elim (fun _ ↦ t) (fun _ ↦ s))) ↔
      3 * t + 4 * s = 1 := by
  classical
  have h2 : (G.degree i : ℝ) = 2 := by exact_mod_cast hdeg
  have hiff := @isLapEigenvector_regularExpandGraph_iff_harmonic V (Fin 3 ⊕ Fin 4) _ _ _ G _ i
    (by omega) (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 4)
    (Classical.decRel _) 2
    (fun w ↦ by convert isRegularOfDegree_cycleGraph3_sum_cycleGraph4 w)
    x (h2.symm ▸ hx) hsoft (Sum.elim (fun _ ↦ t) (fun _ ↦ s))
  rw [h2] at hiff
  rw [hiff, hxi]
  have hharm : ∀ w : Fin 3 ⊕ Fin 4,
      ((2 : ℕ) : ℝ) * Sum.elim (fun _ ↦ t) (fun _ ↦ s) w =
        ∑ w' ∈ (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 4).neighborFinset w,
          Sum.elim (fun _ ↦ t) (fun _ ↦ s) w' := fun w ↦ by
    have hconst : ∀ w' ∈ (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 4).neighborFinset w,
        Sum.elim (fun _ ↦ t) (fun _ ↦ s) w' = Sum.elim (fun _ ↦ t) (fun _ ↦ s) w := by
      intro w' hw'
      rw [SimpleGraph.mem_neighborFinset] at hw'
      rcases w with a | b <;> rcases w' with a' | b' <;> simp at hw' ⊢
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      isRegularOfDegree_cycleGraph3_sum_cycleGraph4 w, nsmul_eq_mul]
  have hsum : (∑ w : Fin 3 ⊕ Fin 4, Sum.elim (fun _ ↦ t) (fun _ ↦ s) w) = 3 * t + 4 * s := by
    simp [Fintype.sum_sum_type]
  rw [hsum]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by convert hharm, h⟩⟩

/-- Concrete instantiation of `Fig. \ref{excontrac}` (`ck.tex:705-711, 723-726`) on `G = C₄`
(`i = 0`, `x = ![1, 0, -1, 0]`, `λ = 2`, `p = 2` soft neighbors `1` and `3`). -/
theorem fig_excontrac_cycle4_example :
    let x : Fin 4 → ℝ := ![1, 0, -1, 0]
    IsLapEigenvector (SimpleGraph.cycleGraph 4) 2 x ∧
      (SimpleGraph.cycleGraph 4).degree 0 = 2 ∧
      (∀ s : Fin 4, (SimpleGraph.cycleGraph 4).Adj 0 s → x s = 0) ∧
      x 0 = 1 ∧
      ∀ t s : ℝ,
        IsLapEigenvector
            (regularExpandGraph (SimpleGraph.cycleGraph 4) 0
              (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 4)) 2
            (Sum.elim (fun v ↦ x v.1) (Sum.elim (fun _ ↦ t) (fun _ ↦ s))) ↔
          3 * t + 4 * s = 1 := by
  intro x
  have hx : IsLapEigenvector (SimpleGraph.cycleGraph 4) 2 x := by
    rw [isLapEigenvector_iff_forall]
    refine ⟨fun h ↦ by have h0 := congr_fun h 0; norm_num [x] at h0, fun v ↦ ?_⟩
    have h2 : (-2 : Fin 4) ≠ 1 := by decide
    have h3 : (-3 : Fin 4) = 1 := by decide
    fin_cases v <;>
      simp [x, Fin.sum_univ_four, SimpleGraph.cycleGraph_adj, h2, h3] <;> norm_num
  have hdeg : (SimpleGraph.cycleGraph 4).degree 0 = 2 :=
    ((isCycle_iff _).mp (isCycle_cycleGraph (n := 4) (by omega))).2 0
  have hsoft : ∀ s : Fin 4, (SimpleGraph.cycleGraph 4).Adj 0 s → x s = 0 := fun s hs ↦ by
    have h2 : (-2 : Fin 4) ≠ 1 := by decide
    have h3 : (-3 : Fin 4) = 1 := by decide
    fin_cases s <;> simp [x, SimpleGraph.cycleGraph_adj, h2, h3] at hs ⊢
  exact ⟨hx, hdeg, hsoft, rfl,
    isLapEigenvector_regularExpandGraph_cycle3_sum_cycle4_iff _ hdeg hx hsoft rfl⟩

end RegularExpansion

/-! ### Section 4.5: Replace Coupling by a Soft Square -/

section SoftSquare

/-- Graph on `V ⊕ Fin 2` deleting edge `ij` from `G` and inserting a 4-cycle through `inr 0/1`. -/
def softSquareGraph {V : Type*} (G : SimpleGraph V) (i j : V) : SimpleGraph (V ⊕ Fin 2) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => (G \ SimpleGraph.edge i j).Adj a b
    | Sum.inl a, Sum.inr _ => a = i ∨ a = j
    | Sum.inr _, Sum.inl b => b = i ∨ b = j
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with | inl a => exact (G \ SimpleGraph.edge i j).loopless.irrefl a h | inr _ => exact h⟩

theorem softSquareGraph_def {V : Type*} (G : SimpleGraph V) (i j : V) (u v : V ⊕ Fin 2) :
    (softSquareGraph G i j).Adj u v = match u, v with
      | Sum.inl a, Sum.inl b => (G \ SimpleGraph.edge i j).Adj a b
      | Sum.inl a, Sum.inr _ => a = i ∨ a = j
      | Sum.inr _, Sum.inl b => b = i ∨ b = j
      | Sum.inr _, Sum.inr _ => False := by
  unfold softSquareGraph; rfl

@[simp] theorem softSquareGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (i j a b : V) :
    (softSquareGraph G i j).Adj (Sum.inl a) (Sum.inl b) ↔ (G \ SimpleGraph.edge i j).Adj a b := by
  rw [softSquareGraph_def]

@[simp] theorem softSquareGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (i j a : V)
    (k : Fin 2) : (softSquareGraph G i j).Adj (Sum.inl a) (Sum.inr k) ↔ a = i ∨ a = j := by
  rw [softSquareGraph_def]

@[simp] theorem softSquareGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (i j : V)
    (k : Fin 2) (b : V) :
    (softSquareGraph G i j).Adj (Sum.inr k) (Sum.inl b) ↔ b = i ∨ b = j := by
  rw [softSquareGraph_def]

@[simp] theorem softSquareGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V) (i j : V)
    (k₁ k₂ : Fin 2) : ¬(softSquareGraph G i j).Adj (Sum.inr k₁) (Sum.inr k₂) := by
  rw [softSquareGraph_def]; exact id

/-- Extension of `x : V → ℝ` to `V ⊕ Fin 2` assigning `0` to both new vertices. -/
def softSquareVec {V : Type*} (x : V → ℝ) : V ⊕ Fin 2 → ℝ := Sum.elim x 0

theorem softSquareVec_def {V : Type*} (x : V → ℝ) : softSquareVec x = Sum.elim x 0 := by
  unfold softSquareVec; rfl

@[simp] theorem softSquareVec_inl {V : Type*} (x : V → ℝ) (v : V) :
    softSquareVec x (Sum.inl v) = x v := by rw [softSquareVec_def]; rfl

@[simp] theorem softSquareVec_inr {V : Type*} (x : V → ℝ) (k : Fin 2) :
    softSquareVec x (Sum.inr k) = 0 := by rw [softSquareVec_def]; rfl

/-- Symmetric edge weights on `V ⊕ Fin 2` assigning `w_ik, w_il, w_jk, w_jl` to the 4-cycle. -/
noncomputable def softSquareWeight {V : Type*} (w : V → V → ℝ) (i j : V)
    (w_ik w_il w_jk w_jl : ℝ) (u v : V ⊕ Fin 2) : ℝ := by
  classical
  exact match u, v with
    | Sum.inl a, Sum.inl b => w a b
    | Sum.inl a, Sum.inr k =>
        if a = i then (if k = 0 then w_ik else w_il)
        else if a = j then (if k = 0 then w_jk else w_jl) else 0
    | Sum.inr k, Sum.inl a =>
        if a = i then (if k = 0 then w_ik else w_il)
        else if a = j then (if k = 0 then w_jk else w_jl) else 0
    | Sum.inr _, Sum.inr _ => 0

theorem softSquareWeight_def {V : Type*} [DecidableEq V] (w : V → V → ℝ) (i j : V)
    (w_ik w_il w_jk w_jl : ℝ) (u v : V ⊕ Fin 2) :
    softSquareWeight w i j w_ik w_il w_jk w_jl u v = match u, v with
      | Sum.inl a, Sum.inl b => w a b
      | Sum.inl a, Sum.inr k =>
          if a = i then (if k = 0 then w_ik else w_il)
          else if a = j then (if k = 0 then w_jk else w_jl) else 0
      | Sum.inr k, Sum.inl a =>
          if a = i then (if k = 0 then w_ik else w_il)
          else if a = j then (if k = 0 then w_jk else w_jl) else 0
      | Sum.inr _, Sum.inr _ => 0 := by
  classical
  unfold softSquareWeight; cases u <;> cases v <;> simp only [] <;> congr!

theorem softSquareWeight_symm {V : Type*} {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) (i j : V)
    (w_ik w_il w_jk w_jl : ℝ) (u v : V ⊕ Fin 2) :
    softSquareWeight w i j w_ik w_il w_jk w_jl u v =
      softSquareWeight w i j w_ik w_il w_jk w_jl v u := by
  classical
  rw [softSquareWeight_def, softSquareWeight_def]; cases u <;> cases v <;> simp [hw]

/-- Weighted soft-square replacement theorem: deleting edge `ij` with `x i = -x j` and adding a
soft square with incident weights summing to `2 * w i j` and balanced at soft nodes `k, l`
preserves `IsWeightedLapEigenvector`. -/
theorem isWeightedLapEigenvector_softSquareGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {lam : ℝ} {x : V → ℝ}
    (hx : IsWeightedLapEigenvector G w lam x) {i j : V} (hadj : G.Adj i j) (hanti : x i = -x j)
    {w_ik w_il w_jk w_jl : ℝ} (hw_i : w_ik + w_il = 2 * w i j)
    (hw_j : w_jk + w_jl = 2 * w i j)
    (hw_k : (w_ik - w_jk) * x i = 0) (hw_l : (w_il - w_jl) * x i = 0) :
    IsWeightedLapEigenvector (softSquareGraph G i j)
      (softSquareWeight w i j w_ik w_il w_jk w_jl) lam (softSquareVec x) := by
  classical
  have hij : i ≠ j := G.ne_of_adj hadj
  rw [isWeightedLapEigenvector_iff_forall (softSquareGraph G i j)
    (softSquareWeight_symm hw i j w_ik w_il w_jk w_jl)]
  refine ⟨fun h0 ↦ isWeightedLapEigenvector_ne_zero hx (funext fun v ↦ by
    simpa using congr_fun h0 (Sum.inl v)), ?_⟩
  have heig := (isWeightedLapEigenvector_iff_forall G hw).mp hx |>.2
  rintro (a | k)
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hdiff : (∑ b : V, if (G \ SimpleGraph.edge i j).Adj a b then w a b * (x a - x b) else 0) =
        (∑ b : V, if G.Adj a b then w a b * (x a - x b) else 0) -
          if a = i then w i j * (x i - x j)
          else if a = j then w j i * (x j - x i) else 0 := by
      have hed : ∀ b : V,
          (if (G \ SimpleGraph.edge i j).Adj a b then w a b * (x a - x b) else 0) =
          (if G.Adj a b then w a b * (x a - x b) else 0) -
            if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then w a b * (x a - x b) else 0 := fun b ↦ by
        by_cases hG : G.Adj a b <;> by_cases hE : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
        · have hEA : (SimpleGraph.edge i j).Adj a b := by
            rw [SimpleGraph.edge_adj]
            rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by simp, by simp [hij, hij.symm]⟩
          simp [hG, hE, hEA]
        · have hEA : ¬(SimpleGraph.edge i j).Adj a b := by
            rw [SimpleGraph.edge_adj]; rintro ⟨h1, _⟩; exact hE h1
          simp [hG, hE, hEA]
        · rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [absurd hadj hG, absurd hadj.symm hG]
        · simp [hG, hE]
      rw [Finset.sum_congr rfl fun b _ ↦ hed b, Finset.sum_sub_distrib]; congr 1
      by_cases hai : a = i
      · subst hai; rw [Finset.sum_eq_single j]
        · simp [hij]
        · intro b _ hbj; rw [ite_eq_right_iff]; rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
          exacts [absurd rfl hbj, absurd rfl hij]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · by_cases haj : a = j
        · subst haj; rw [Finset.sum_eq_single i]
          · simp [hai]
          · intro b _ hbi; rw [ite_eq_right_iff]; rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
            exacts [absurd h1 hai, absurd rfl hbi]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · simp [hai, haj]
    simp only [softSquareGraph_adj_inl_inl, softSquareGraph_adj_inl_inr, softSquareVec_inl,
      softSquareVec_inr, sub_zero, softSquareWeight_def]
    rw [hdiff, heig a]
    by_cases hai : a = i
    · subst hai; simp only [↓reduceIte, true_or, Fin.isValue, one_ne_zero]
      linear_combination (x a) * hw_i + (w a j) * hanti
    · by_cases haj : a = j
      · subst haj; simp only [hai, ↓reduceIte, or_true, Fin.isValue, one_ne_zero]
        rw [hw a i] at *; linear_combination (x a) * hw_j + w i a * hanti
      · simp [hai, haj]
  · rw [Fintype.sum_sum_type, show (∑ k' : Fin 2, if (softSquareGraph G i j).Adj (Sum.inr k)
        (Sum.inr k') then softSquareWeight w i j w_ik w_il w_jk w_jl (Sum.inr k) (Sum.inr k') *
          (softSquareVec x (Sum.inr k) - softSquareVec x (Sum.inr k')) else 0) = 0 by simp,
      add_zero]
    have hterm : ∀ a : V,
        (if (softSquareGraph G i j).Adj (Sum.inr k) (Sum.inl a) then
          softSquareWeight w i j w_ik w_il w_jk w_jl (Sum.inr k) (Sum.inl a) *
            (softSquareVec x (Sum.inr k) - softSquareVec x (Sum.inl a)) else 0) =
        (if a = i then (if k = 0 then w_ik else w_il) * (-x i) else 0) +
          (if a = j then (if k = 0 then w_jk else w_jl) * (-x j) else 0) := fun a ↦ by
      by_cases hai : a = i; · subst hai; simp [hij, softSquareWeight_def]
      · by_cases haj : a = j; · subst haj; simp [hij.symm, softSquareWeight_def]
        · simp [hai, haj]
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, softSquareVec_inr, mul_zero]
    rw [hanti]
    fin_cases k
    · change (if (0 : Fin 2) = 0 then w_ik else w_il) * -(-x j) +
        (if (0 : Fin 2) = 0 then w_jk else w_jl) * -x j = 0
      simp only [↓reduceIte]; linear_combination -hw_k + (w_ik - w_jk) * hanti
    · change (if (1 : Fin 2) = 0 then w_ik else w_il) * -(-x j) +
        (if (1 : Fin 2) = 0 then w_jk else w_jl) * -x j = 0
      simp only [Fin.reduceEq, ↓reduceIte]; linear_combination -hw_l + (w_il - w_jl) * hanti

/-- Weighted soft-square replacement specialized to `2 * α * w i j` and `2 * (1 - α) * w i j`. -/
theorem isWeightedLapEigenvector_softSquareGraph_alpha {V : Type*} [Fintype V]
    (G : SimpleGraph V) {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {lam : ℝ} {x : V → ℝ}
    (hx : IsWeightedLapEigenvector G w lam x) {i j : V} (hadj : G.Adj i j) (hanti : x i = -x j)
    (α : ℝ) :
    IsWeightedLapEigenvector (softSquareGraph G i j)
      (softSquareWeight w i j (2 * α * w i j) (2 * (1 - α) * w i j)
        (2 * α * w i j) (2 * (1 - α) * w i j))
      lam (softSquareVec x) :=
  isWeightedLapEigenvector_softSquareGraph G hw hx hadj hanti
    (by ring) (by ring) (by ring) (by ring)

/-- Soft-square replacement theorem (`\label{gadget}`): replacing an edge `ij` with `x i = -x j`
by a soft square preserves `lam` with eigenvector `softSquareVec x`. -/
theorem isLapEigenvector_softSquareGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i j : V} (hadj : G.Adj i j)
    (hanti : x i = -x j) :
    IsLapEigenvector (softSquareGraph G i j) lam (softSquareVec x) := by
  classical
  refine isWeightedLapEigenvector_to_unweighted
    (softSquareWeight_symm (w := fun _ _ : V ↦ (1 : ℝ)) (fun _ _ ↦ rfl) i j 1 1 1 1)
    (fun u v hadj' ↦ ?_)
    (isWeightedLapEigenvector_softSquareGraph G (fun _ _ ↦ rfl)
      ((isWeightedLapEigenvector_const_one_iff G).mpr hx) hadj hanti
      (w_ik := 1) (w_il := 1) (w_jk := 1) (w_jl := 1)
      (by norm_num) (by norm_num) (by ring) (by ring))
  rcases u with a | k <;> rcases v with b | k'
  · simp [softSquareWeight_def]
  · simp only [softSquareGraph_adj_inl_inr] at hadj'
    rcases hadj' with rfl | rfl <;> simp [softSquareWeight_def]
  · simp only [softSquareGraph_adj_inr_inl] at hadj'
    rcases hadj' with rfl | rfl <;> simp [softSquareWeight_def]
  · exact absurd hadj' (softSquareGraph_adj_inr_inr G i j k k')

/-- Both adjoined vertices `Sum.inr k` are soft nodes of `softSquareGraph G i j` for `lam`. -/
theorem isSoftNode_softSquareGraph_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i j : V} (hadj : G.Adj i j)
    (hanti : x i = -x j) (k : Fin 2) :
    IsSoftNode (softSquareGraph G i j) lam (Sum.inr k) :=
  (isSoftNode_iff _).mpr ⟨softSquareVec x, isLapEigenvector_softSquareGraph G hx hadj hanti, rfl⟩

/-- Replacing an antisymmetric edge by a soft square produces a `λ`-soft graph. -/
theorem isLambdaSoftGraph_softSquareGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) {i j : V} (hadj : G.Adj i j)
    (hanti : x i = -x j) :
    IsLambdaSoftGraph (softSquareGraph G i j) lam :=
  (isLambdaSoftGraph_iff _).mpr
    ⟨softSquareVec x, isLapEigenvector_softSquareGraph G hx hadj hanti, Sum.inr 0, rfl⟩

end SoftSquare

end Papers.arxiv_2301_08369
