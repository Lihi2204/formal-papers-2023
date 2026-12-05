module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kwaśny and Marcin Stawiski,
   "Breaking small automorphisms by list colourings", arXiv:2306.12178 (v1),
   https://arxiv.org/abs/2306.12178, DOI: https://doi.org/10.1002/jgt.23181.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2306_12178.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Papers.arxiv_2306_12178.ComponentGluing
import Papers.arxiv_2306_12178.ListCompression

/-!
# Graph Symmetries and Sharpness Bounds for $K_3$ and $K_4$ (`arXiv:2306.12178v1`)

Standing $K_2$-component-exclusion verifications for complete graphs and cycles, automorphism
building blocks (complement duality, twin transpositions, double swaps, and isolated-vertex
lifting), and sharpness lower bounds for $K_3$ and $K_4$ for Jakub Kwaśny and Marcin Stawiski,
*Breaking small automorphisms by list colourings* (`arXiv:2306.12178v1`).

## Main declarations

- **Standing-assumption verifications** (`Papers.arxiv_2306_12178`):
  `hasNoK2Component_complete_fin`, `hasNoK2Component_cycleGraph`.
- **Small automorphisms of complete graphs and symmetry-breaking criterion**:
  `isSmallAut_top_iff_ne_refl`, `three_le_smallDistinguishingIndex_of_forall_two`,
  `topIsoOfEquiv`, `fin_two_eq_iff_eq_zero`, `exists_smallAut_top_of_forall_graph_aut`.
- **Graph automorphism building blocks**:
  `exists_aut_of_compl`, `exists_aut_of_areTwins`,
  `areTwins_of_neighborFinset_eq`, `exists_aut_of_double_swap`, `exists_aut_of_isolated`.
- **Sharpness lower bounds for $K_3$ and $K_4$**:
  `exists_aut_fin_three`, `three_le_smallDistinguishingIndex_complete_three`,
  `three_le_smallListDistinguishingIndex_complete_three`, `exists_aut_fin_four`,
  `three_le_smallDistinguishingIndex_complete_four`,
  `three_le_smallListDistinguishingIndex_complete_four`.

## Source correspondence

- `main.tex` (`arXiv:2306.12178v1`):
  - Abstract and Section 1: sharpness of $D'_{l,s}(G) \le 3$ witnessed by $K_3$ and $K_4$
    (`3 ≤ D'_s(G) ≤ D'_{l,s}(G)`), together with $K_2$-component exclusion for complete graphs
    and cycles.
-/

@[expose] public section

namespace Papers.arxiv_2306_12178

open SimpleGraph

/-! ### 1. Standing Assumptions on Complete Graphs and Cycles -/

/-- The complete graph on `Fin n` has no $K_2$ connected component whenever `n ≠ 2`. -/
theorem hasNoK2Component_complete_fin {n : ℕ} (hn : n ≠ 2) :
    HasNoK2Component (⊤ : SimpleGraph (Fin n)) := by
  rcases n with _ | m
  · rw [hasNoK2Component_iff]; intro C; obtain ⟨w, -⟩ := C.exists_rep; exact w.elim0
  · have hconn : (⊤ : SimpleGraph (Fin (m + 1))).Connected :=
      ⟨fun u v ↦ if h : u = v then h ▸ Reachable.refl u
        else (show (⊤ : SimpleGraph (Fin (m + 1))).Adj u v from h).reachable⟩
    refine HasNoK2Component.of_connected_not_isK2Graph hconn fun hK2 ↦ ?_
    obtain ⟨e⟩ := isK2Graph_iff.mp hK2
    exact hn (by simpa using Fintype.card_congr e.toEquiv)

/-- Every cycle graph `SimpleGraph.cycleGraph n` of length `3 ≤ n` is connected on `n ≠ 2`
vertices and therefore has no $K_2$ connected component. -/
theorem hasNoK2Component_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    HasNoK2Component (SimpleGraph.cycleGraph n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hconn : (SimpleGraph.cycleGraph (3 + k)).Connected := by
    rw [show 3 + k = (k + 2) + 1 by omega]; exact SimpleGraph.connected_cycleGraph_add_one
  refine HasNoK2Component.of_connected_not_isK2Graph hconn fun hK2 ↦ ?_
  obtain ⟨e⟩ := isK2Graph_iff.mp hK2
  have hcard : 3 + k = 2 := by simpa using Fintype.card_congr e.toEquiv
  omega

/-! ### 2. Small Automorphisms of Complete Graphs and Automorphism Building Blocks -/

/-- On a complete graph `⊤ : SimpleGraph V`, an automorphism is small if and only if it is not the
identity automorphism. -/
theorem isSmallAut_top_iff_ne_refl {V : Type*}
    (φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V)) :
    IsSmallAut (⊤ : SimpleGraph V) φ ↔ φ ≠ Iso.refl := by
  refine ⟨fun h hrefl ↦ not_isSmallAut_refl (hrefl ▸ h), fun hne ↦ ?_⟩
  rw [isSmallAut_iff]; by_contra! hall
  refine hne (RelIso.ext fun v ↦ ?_)
  have hv : ¬ (⊤ : SimpleGraph V).Adj v (φ v) := hall v
  rw [top_adj, not_ne_iff] at hv; exact hv.symm

/-- If every $2$-edge-colouring of `G` admits a small automorphism preserving all edge colours,
then `3 ≤ smallDistinguishingIndex G`. -/
theorem three_le_smallDistinguishingIndex_of_forall_two {V : Type*} {G : SimpleGraph V}
    (h : ∀ c : G.EdgeLabeling (Fin 2), ∃ φ : G ≃g G, IsSmallAut G φ ∧ EdgePreserves c φ) :
    3 ≤ smallDistinguishingIndex G := by
  refine (le_smallDistinguishingIndex_iff (k := 3)).mpr fun m hm hadm ↦ ?_
  obtain ⟨c, hc⟩ := admitsSmallDistinguishingEdgeLabeling_iff.mp (hadm.mono (by omega : m ≤ 2))
  obtain ⟨φ, hsmall, hpres⟩ := h c
  exact edgeBreaks_iff.mp (breaksSmallAuts_iff.mp hc φ hsmall) hpres

/-- Lift a vertex permutation `e : V ≃ V` to a graph automorphism of `⊤ : SimpleGraph V`. -/
def topIsoOfEquiv {V : Type*} (e : V ≃ V) :
    (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) where
  toEquiv := e
  map_rel_iff' := by simp [e.injective.eq_iff]

/-- Two elements of `Fin 2` are equal if and only if they agree on being equal to `0`. -/
theorem fin_two_eq_iff_eq_zero {a b : Fin 2} : a = b ↔ (a = 0 ↔ b = 0) := by
  fin_cases a <;> fin_cases b <;> simp

/-- If every simple graph on `V` admits a non-identity automorphism, then every $2$-edge-colouring
of `⊤ : SimpleGraph V` admits a colour-preserving small automorphism. -/
theorem exists_smallAut_top_of_forall_graph_aut {V : Type*}
    (hV : ∀ H : SimpleGraph V, ∃ σ : H ≃g H, σ ≠ Iso.refl)
    (c : (⊤ : SimpleGraph V).EdgeLabeling (Fin 2)) :
    ∃ φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V),
      IsSmallAut (⊤ : SimpleGraph V) φ ∧ EdgePreserves c φ := by
  obtain ⟨σ, hσ⟩ := hV (c.labelGraph 0)
  let φ := topIsoOfEquiv σ.toEquiv
  have hne : φ ≠ Iso.refl := fun hrefl ↦ hσ (RelIso.ext fun x ↦ DFunLike.congr_fun hrefl x)
  refine ⟨φ, (isSmallAut_top_iff_ne_refl φ).mpr hne, edgePreserves_iff_get.mpr fun u v huv ↦ ?_⟩
  rw [fin_two_eq_iff_eq_zero]
  have h1 : (c.labelGraph 0).Adj (σ u) (σ v) ↔ (c.labelGraph 0).Adj u v := σ.map_adj_iff
  rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj] at h1
  exact ⟨fun h0 ↦ (h1.mp ⟨φ.map_adj_iff.mpr huv, h0⟩).2, fun h0 ↦ (h1.mpr ⟨huv, h0⟩).2⟩

private def isoOfComplIso {V : Type*} {H : SimpleGraph V} (σ : Hᶜ ≃g Hᶜ) : H ≃g H where
  toEquiv := σ.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    change H.Adj (σ a) (σ b) ↔ H.Adj a b
    by_cases hab : a = b; · rw [hab]; simp
    have h := σ.map_adj_iff (v := a) (w := b)
    rw [compl_adj, compl_adj, σ.injective.ne_iff] at h; tauto

/-- If the complement `Hᶜ` admits a non-identity automorphism, then so does `H`. -/
theorem exists_aut_of_compl {V : Type*} {H : SimpleGraph V}
    (h : ∃ σ : Hᶜ ≃g Hᶜ, σ ≠ Iso.refl) : ∃ σ : H ≃g H, σ ≠ Iso.refl :=
  let ⟨σ, hσ⟩ := h
  ⟨isoOfComplIso σ, fun hrefl ↦ hσ (RelIso.ext fun x ↦ DFunLike.congr_fun hrefl x)⟩

/-- A pair of twin vertices in `H` yields a non-identity automorphism of `H` via transposition. -/
theorem exists_aut_of_areTwins {V : Type*} {H : SimpleGraph V} {u v : V}
    (ht : H.AreTwins u v) : ∃ σ : H ≃g H, σ ≠ Iso.refl := by
  classical
  obtain ⟨huv, htwin⟩ := SimpleGraph.areTwins_iff.mp ht
  let e := Equiv.swap u v
  have hstep : ∀ b : V, (H.Adj v (e b) → H.Adj u b) ∧ (H.Adj u (e b) → H.Adj v b) := fun b ↦ by
    by_cases hbu : b = u; · rw [hbu, Equiv.swap_apply_left]; simp [adj_comm]
    by_cases hbv : b = v; · rw [hbv, Equiv.swap_apply_right]; simp [adj_comm]
    rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]; exact ⟨(htwin b hbu hbv).mpr, (htwin b hbu hbv).mp⟩
  have hmap : ∀ a b : V, H.Adj (e a) (e b) → H.Adj a b := fun a b hab ↦ by
    by_cases hau : a = u
    · rw [hau, Equiv.swap_apply_left] at hab; rw [hau]; exact (hstep b).1 hab
    by_cases hav : a = v
    · rw [hav, Equiv.swap_apply_right] at hab; rw [hav]; exact (hstep b).2 hab
    by_cases hbu : b = u
    · rw [hbu, Equiv.swap_apply_left] at hab; rw [hbu]; exact ((hstep a).1 hab.symm).symm
    by_cases hbv : b = v
    · rw [hbv, Equiv.swap_apply_right] at hab; rw [hbv]; exact ((hstep a).2 hab.symm).symm
    rwa [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hbu hbv] at hab
  let σ : H ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦
        ⟨hmap a b, fun h ↦ by simpa [e] using hmap (e a) (e b) (by simpa [e] using h)⟩ }
  refine ⟨σ, fun hrefl ↦ huv ?_⟩
  have h := DFunLike.congr_fun hrefl u
  rw [show σ u = v from Equiv.swap_apply_left u v, show (Iso.refl : H ≃g H) u = u from rfl] at h
  exact h.symm

/-- Distinct vertices in a finite graph with identical neighbour finsets are twins. -/
theorem areTwins_of_neighborFinset_eq {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {u v : V} (huv : u ≠ v)
    (hN : H.neighborFinset u = H.neighborFinset v) : H.AreTwins u v :=
  (SimpleGraph.isFalseTwin_iff_neighborFinset_eq.mpr ⟨huv, hN⟩).areTwins

/-- A disjoint pair of transpositions `(u₁ u₂)(v₁ v₂)` preserving cross-adjacencies and outside
neighbourhoods yields a non-identity automorphism of `H`. -/
theorem exists_aut_of_double_swap {V : Type*} {H : SimpleGraph V}
    {u₁ u₂ v₁ v₂ : V} (hu : u₁ ≠ u₂)
    (hu₁v₁ : u₁ ≠ v₁) (hu₁v₂ : u₁ ≠ v₂) (hu₂v₁ : u₂ ≠ v₁) (hu₂v₂ : u₂ ≠ v₂)
    (hcross₁ : H.Adj u₁ v₁ ↔ H.Adj u₂ v₂) (hcross₂ : H.Adj u₁ v₂ ↔ H.Adj u₂ v₁)
    (hrest : ∀ z : V, z ≠ u₁ → z ≠ u₂ → z ≠ v₁ → z ≠ v₂ →
      (H.Adj u₁ z ↔ H.Adj u₂ z) ∧ (H.Adj v₁ z ↔ H.Adj v₂ z)) :
    ∃ σ : H ≃g H, σ ≠ Iso.refl := by
  classical
  let e : V ≃ V := (Equiv.swap u₁ u₂).trans (Equiv.swap v₁ v₂)
  have he_u₁ : e u₁ = u₂ := by simp [e, Equiv.swap_apply_of_ne_of_ne hu₂v₁ hu₂v₂]
  have he_u₂ : e u₂ = u₁ := by simp [e, Equiv.swap_apply_of_ne_of_ne hu₁v₁ hu₁v₂]
  have he_v₁ : e v₁ = v₂ := by simp [e, Equiv.swap_apply_of_ne_of_ne hu₁v₁.symm hu₂v₁.symm]
  have he_v₂ : e v₂ = v₁ := by simp [e, Equiv.swap_apply_of_ne_of_ne hu₁v₂.symm hu₂v₂.symm]
  have he_other : ∀ {z : V}, z ≠ u₁ → z ≠ u₂ → z ≠ v₁ → z ≠ v₂ → e z = z :=
    fun h1 h2 h3 h4 ↦ by
      simp [e, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have he_invol : ∀ x : V, e (e x) = x := fun x ↦ by
    by_cases h1 : x = u₁; · rw [h1, he_u₁, he_u₂]
    by_cases h2 : x = u₂; · rw [h2, he_u₂, he_u₁]
    by_cases h3 : x = v₁; · rw [h3, he_v₁, he_v₂]
    by_cases h4 : x = v₂; · rw [h4, he_v₂, he_v₁]
    rw [he_other h1 h2 h3 h4, he_other h1 h2 h3 h4]
  have hcase_u : ∀ x : V,
      (H.Adj u₂ (e x) → H.Adj u₁ x) ∧ (H.Adj u₁ (e x) → H.Adj u₂ x) := fun x ↦ by
    by_cases hx1 : x = u₁; · rw [hx1, he_u₁]; simp [adj_comm]
    by_cases hx2 : x = u₂; · rw [hx2, he_u₂]; simp [adj_comm]
    by_cases hx3 : x = v₁; · rw [hx3, he_v₁]; exact ⟨hcross₁.mpr, hcross₂.mp⟩
    by_cases hx4 : x = v₂; · rw [hx4, he_v₂]; exact ⟨hcross₂.mpr, hcross₁.mp⟩
    rw [he_other hx1 hx2 hx3 hx4]
    exact ⟨(hrest x hx1 hx2 hx3 hx4).1.mpr, (hrest x hx1 hx2 hx3 hx4).1.mp⟩
  have hcase_v : ∀ x : V,
      (H.Adj v₂ (e x) → H.Adj v₁ x) ∧ (H.Adj v₁ (e x) → H.Adj v₂ x) := fun x ↦ by
    by_cases hx1 : x = u₁
    · rw [hx1, he_u₁]
      exact ⟨fun h ↦ (hcross₁.mpr h.symm).symm, fun h ↦ (hcross₂.mpr h.symm).symm⟩
    by_cases hx2 : x = u₂
    · rw [hx2, he_u₂]
      exact ⟨fun h ↦ (hcross₂.mp h.symm).symm, fun h ↦ (hcross₁.mp h.symm).symm⟩
    by_cases hx3 : x = v₁; · rw [hx3, he_v₁]; simp [adj_comm]
    by_cases hx4 : x = v₂; · rw [hx4, he_v₂]; simp [adj_comm]
    rw [he_other hx1 hx2 hx3 hx4]
    exact ⟨(hrest x hx1 hx2 hx3 hx4).2.mpr, (hrest x hx1 hx2 hx3 hx4).2.mp⟩
  have hmap : ∀ a b : V, H.Adj (e a) (e b) → H.Adj a b := fun a b hab ↦ by
    by_cases ha1 : a = u₁; · rw [ha1, he_u₁] at hab; rw [ha1]; exact (hcase_u b).1 hab
    by_cases ha2 : a = u₂; · rw [ha2, he_u₂] at hab; rw [ha2]; exact (hcase_u b).2 hab
    by_cases ha3 : a = v₁; · rw [ha3, he_v₁] at hab; rw [ha3]; exact (hcase_v b).1 hab
    by_cases ha4 : a = v₂; · rw [ha4, he_v₂] at hab; rw [ha4]; exact (hcase_v b).2 hab
    by_cases hb1 : b = u₁; · rw [hb1, he_u₁] at hab; rw [hb1]; exact ((hcase_u a).1 hab.symm).symm
    by_cases hb2 : b = u₂; · rw [hb2, he_u₂] at hab; rw [hb2]; exact ((hcase_u a).2 hab.symm).symm
    by_cases hb3 : b = v₁; · rw [hb3, he_v₁] at hab; rw [hb3]; exact ((hcase_v a).1 hab.symm).symm
    by_cases hb4 : b = v₂; · rw [hb4, he_v₂] at hab; rw [hb4]; exact ((hcase_v a).2 hab.symm).symm
    rwa [he_other ha1 ha2 ha3 ha4, he_other hb1 hb2 hb3 hb4] at hab
  let σ : H ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦
        ⟨hmap a b, fun h ↦ hmap (e a) (e b) (by rwa [he_invol, he_invol])⟩ }
  refine ⟨σ, fun hrefl ↦ hu ?_⟩
  have h := DFunLike.congr_fun hrefl u₁
  rw [show σ u₁ = u₂ from he_u₁, show (Iso.refl : H ≃g H) u₁ = u₁ from rfl] at h
  exact h.symm

/-- If every simple graph on `Fin n` admits a non-identity automorphism, then every simple graph
on `Fin (n + 1)` with an isolated vertex `w` also admits a non-identity automorphism. -/
theorem exists_aut_of_isolated {n : ℕ}
    (ih : ∀ G : SimpleGraph (Fin n), ∃ τ : G ≃g G, τ ≠ Iso.refl)
    {H : SimpleGraph (Fin (n + 1))} {w : Fin (n + 1)} (hiso : ∀ x : Fin (n + 1), ¬ H.Adj w x) :
    ∃ σ : H ≃g H, σ ≠ Iso.refl := by
  obtain ⟨τ, hτ⟩ := ih (H.comap w.succAboveOrderEmb.toEmbedding)
  have hrange : ∀ {x : Fin (n + 1)}, x ≠ w → ∃ i : Fin n, w.succAbove i = x :=
    fun hx ↦ Fin.exists_succAbove_eq hx
  let lift (π : Fin n → Fin n) (x : Fin (n + 1)) : Fin (n + 1) :=
    if hx : x ≠ w then w.succAbove (π (Classical.choose (hrange hx))) else w
  have hlift_w : ∀ π, lift π w = w := fun π ↦ by simp [lift]
  have hlift_succ : ∀ π (i : Fin n), lift π (w.succAbove i) = w.succAbove (π i) := fun π i ↦ by
    dsimp only [lift]; split_ifs with hne
    · rw [Fin.succAbove_right_injective (Classical.choose_spec (hrange hne))]
    · exact (hne (Fin.succAbove_ne w i)).elim
  have hinv : ∀ (π₁ π₂ : Fin n → Fin n), (∀ i, π₁ (π₂ i) = i) → ∀ x, lift π₁ (lift π₂ x) = x :=
    fun π₁ π₂ hπ x ↦ by
      by_cases hx : x = w; · rw [hx, hlift_w, hlift_w]
      obtain ⟨i, rfl⟩ := hrange hx; rw [hlift_succ, hlift_succ, hπ]
  let σ : H ≃g H :=
    { toFun := lift τ, invFun := lift τ.symm
      left_inv := hinv τ.symm τ τ.symm_apply_apply
      right_inv := hinv τ τ.symm τ.apply_symm_apply
      map_rel_iff' := fun {a b} ↦ by
        change H.Adj (lift τ a) (lift τ b) ↔ H.Adj a b
        by_cases ha : a = w
        · rw [ha, hlift_w]; exact ⟨fun h ↦ (hiso _ h).elim, fun h ↦ (hiso _ h).elim⟩
        by_cases hb : b = w
        · rw [hb, hlift_w]; exact ⟨fun h ↦ (hiso _ h.symm).elim, fun h ↦ (hiso _ h.symm).elim⟩
        obtain ⟨i, rfl⟩ := hrange ha; obtain ⟨j, rfl⟩ := hrange hb
        rw [hlift_succ, hlift_succ]; exact τ.map_adj_iff (v := i) (w := j) }
  refine ⟨σ, fun hrefl ↦ hτ (RelIso.ext fun i ↦ ?_)⟩
  have h : lift τ (w.succAbove i) = w.succAbove i := DFunLike.congr_fun hrefl (w.succAbove i)
  rw [hlift_succ] at h; exact Fin.succAbove_right_injective h

/-! ### 3. Sharpness Lower Bounds for $K_3$ and $K_4$ -/

/-- Every simple graph on `Fin 3` admits a non-identity automorphism. -/
theorem exists_aut_fin_three (H : SimpleGraph (Fin 3)) : ∃ σ : H ≃g H, σ ≠ Iso.refl := by
  classical
  have h012 : ∀ w : Fin 3, w = 0 ∨ w = 1 ∨ w = 2 := fun w ↦ by fin_cases w <;> simp
  by_cases h01 : (H.Adj 0 2 ↔ H.Adj 1 2)
  · refine exists_aut_of_areTwins (u := 0) (v := 1)
      (SimpleGraph.areTwins_iff.mpr ⟨by decide, fun w hw0 hw1 ↦ ?_⟩)
    rcases h012 w with rfl | rfl | rfl; · exact (hw0 rfl).elim
    · exact (hw1 rfl).elim
    · exact h01
  · by_cases h02 : (H.Adj 0 1 ↔ H.Adj 2 1)
    · exact exists_aut_of_areTwins (u := 0) (v := 2)
        (SimpleGraph.areTwins_iff.mpr ⟨by decide, fun w hw0 hw2 ↦ by
          rcases h012 w with rfl | rfl | rfl <;> tauto⟩)
    · exact exists_aut_of_areTwins (u := 1) (v := 2)
        (SimpleGraph.areTwins_iff.mpr ⟨by decide, fun w hw1 hw2 ↦ by
          have h1 := adj_comm H 1 0; have h2 := adj_comm H 2 0
          rcases h012 w with rfl | rfl | rfl <;> tauto⟩)

/-- Every $2$-edge-colouring of $K_3$ admits a small automorphism preserving all edge colours, so
`3 ≤ smallDistinguishingIndex (⊤ : SimpleGraph (Fin 3))`. -/
theorem three_le_smallDistinguishingIndex_complete_three :
    3 ≤ smallDistinguishingIndex (⊤ : SimpleGraph (Fin 3)) :=
  three_le_smallDistinguishingIndex_of_forall_two
    (exists_smallAut_top_of_forall_graph_aut exists_aut_fin_three)

/-- Sharpness lower bound `3 ≤ smallListDistinguishingIndex (⊤ : SimpleGraph (Fin 3))` for $K_3$. -/
theorem three_le_smallListDistinguishingIndex_complete_three :
    3 ≤ smallListDistinguishingIndex (⊤ : SimpleGraph (Fin 3)) :=
  three_le_smallDistinguishingIndex_complete_three.trans
    (smallDistinguishingIndex_le_smallListDistinguishingIndex _)

/-- Every simple graph on `Fin 4` admits a non-identity automorphism. -/
theorem exists_aut_fin_four (H : SimpleGraph (Fin 4)) : ∃ σ : H ≃g H, σ ≠ Iso.refl := by
  classical
  by_contra hno
  have hno_compl : ¬ ∃ σ : Hᶜ ≃g Hᶜ, σ ≠ Iso.refl := fun hc ↦ hno (exists_aut_of_compl hc)
  have hdeg : ∀ v : Fin 4, H.degree v = 1 ∨ H.degree v = 2 := fun v ↦ by
    have hlt : H.degree v < 4 := by simpa using H.degree_lt_card_verts v
    have hne0 : H.degree v ≠ 0 := fun h0 ↦
      hno (exists_aut_of_isolated exists_aut_fin_three (H.degree_eq_zero v |>.mp h0))
    have hne3 : H.degree v ≠ 3 := fun h3 ↦ by
      have hc := H.degree_compl v; simp only [Fintype.card_fin] at hc
      exact hno_compl (exists_aut_of_isolated exists_aut_fin_three
        (Hᶜ.degree_eq_zero v |>.mp (by omega)))
    omega
  by_cases hex1 : ∃ u₁ : Fin 4, H.degree u₁ = 1
  · obtain ⟨u₁, hu₁⟩ := hex1
    obtain ⟨v₁, hv₁_mem⟩ := Finset.card_eq_one.mp (show (H.neighborFinset u₁).card = 1 from hu₁)
    have hadj_u₁v₁ : H.Adj u₁ v₁ := H.mem_neighborFinset u₁ v₁ |>.mp (by simp [hv₁_mem])
    have hu₁v₁ : u₁ ≠ v₁ := hadj_u₁v₁.ne
    have hdeg_v₁ : H.degree v₁ = 2 := by
      rcases hdeg v₁ with h1 | h2; swap; · exact h2
      exfalso
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (H.neighborFinset v₁).card = 1 from h1)
      have hm : u₁ ∈ ({x} : Finset (Fin 4)) :=
        hx ▸ H.mem_neighborFinset v₁ u₁ |>.mpr hadj_u₁v₁.symm
      rw [← Finset.mem_singleton.mp hm] at hx
      refine hno (exists_aut_of_areTwins
        (SimpleGraph.areTwins_iff.mpr ⟨hu₁v₁, fun w hwu₁ hwv₁ ↦ ?_⟩))
      rw [← H.mem_neighborFinset, hv₁_mem, ← H.mem_neighborFinset, hx]; simp [hwu₁, hwv₁]
    have hcard_er : ((H.neighborFinset v₁).erase u₁).card = 1 := by
      rw [Finset.card_erase_of_mem (H.mem_neighborFinset v₁ u₁ |>.mpr hadj_u₁v₁.symm),
        card_neighborFinset_eq_degree, hdeg_v₁]
    obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hv₂_mem : v₂ ∈ (H.neighborFinset v₁).erase u₁ := by simp [hv₂_eq]
    have hv₂u₁ : v₂ ≠ u₁ := (Finset.mem_erase.mp hv₂_mem).1
    have hadj_v₁v₂ : H.Adj v₁ v₂ :=
      H.mem_neighborFinset v₁ v₂ |>.mp (Finset.mem_erase.mp hv₂_mem).2
    have hv₁v₂ : v₁ ≠ v₂ := hadj_v₁v₂.ne
    let rem : Finset (Fin 4) := Finset.univ \ {u₁, v₁, v₂}
    have hcard_rem : rem.card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [hu₁v₁, hv₂u₁.symm]), Finset.card_pair hv₁v₂]
    obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hcard_rem
    obtain ⟨hu₂u₁, hu₂v₁, hu₂v₂⟩ : u₂ ≠ u₁ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ := by
      simpa [rem] using (show u₂ ∈ rem by simp [hu₂_eq])
    have hnot_u₁u₂ : ¬ H.Adj u₁ u₂ := by
      rw [← H.mem_neighborFinset, hv₁_mem, Finset.mem_singleton]; exact hu₂v₁
    have hnot_v₁u₂ : ¬ H.Adj v₁ u₂ := fun h ↦ hu₂v₂ <| Finset.mem_singleton.mp
      (show u₂ ∈ ({v₂} : Finset (Fin 4)) from
        hv₂_eq ▸ Finset.mem_erase.mpr ⟨hu₂u₁, H.mem_neighborFinset v₁ u₂ |>.mpr h⟩)
    have hnot_u₁v₂ : ¬ H.Adj u₁ v₂ := by
      rw [← H.mem_neighborFinset, hv₁_mem, Finset.mem_singleton]; exact hv₁v₂.symm
    have hadj_u₂v₂ : H.Adj u₂ v₂ := by
      have hpos : 0 < H.degree u₂ := by rcases hdeg u₂ with h | h <;> omega
      obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj u₂).mp hpos
      by_cases hwu₁ : w = u₁; · rw [hwu₁] at hw; exact (hnot_u₁u₂ hw.symm).elim
      by_cases hwv₁ : w = v₁; · rw [hwv₁] at hw; exact (hnot_v₁u₂ hw.symm).elim
      by_cases hwv₂ : w = v₂; · rwa [← hwv₂]
      have hw_rem : w ∈ ({u₂} : Finset (Fin 4)) := hu₂_eq ▸ by simp [rem, hwu₁, hwv₁, hwv₂]
      exact (hw.ne (Finset.mem_singleton.mp hw_rem).symm).elim
    refine hno (exists_aut_of_double_swap hu₂u₁.symm hu₁v₁ hv₂u₁.symm hu₂v₁ hu₂v₂ ?_ ?_ ?_)
    · simp [hadj_u₁v₁, hadj_u₂v₂]
    · simp [hnot_u₁v₂, show ¬ H.Adj u₂ v₁ from fun h ↦ hnot_v₁u₂ h.symm]
    · intro z hz1 hz2 hz3 hz4
      have hz : z ∈ ({u₂} : Finset (Fin 4)) := hu₂_eq ▸ by simp [rem, hz1, hz3, hz4]
      exact (hz2 (Finset.mem_singleton.mp hz)).elim
  · push Not at hex1
    have hreg : ∀ v : Fin 4, H.degree v = 2 := fun v ↦ (hdeg v).resolve_left (hex1 v)
    have hnot_sub : ¬ (Finset.univ.erase (0 : Fin 4) ⊆ H.neighborFinset 0) := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      have hc1 : (Finset.univ.erase (0 : Fin 4)).card = 3 := by simp
      have hc2 : (H.neighborFinset 0).card = 2 := hreg 0
      omega
    obtain ⟨u, hu_er, hu_not⟩ := Finset.not_subset.mp hnot_sub
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu_er).1
    have hnot_0u : ¬ H.Adj 0 u := H.mem_neighborFinset 0 u |>.not.mp hu_not
    let pair : Finset (Fin 4) := (Finset.univ.erase 0).erase u
    have hcard_pair : pair.card = 2 := by simp [pair, Finset.card_erase_of_mem, hu_er]
    have hN0 : H.neighborFinset 0 = pair := Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      have hadj := H.mem_neighborFinset 0 w |>.mp hw
      exact Finset.mem_erase.mpr ⟨fun hwu ↦ hnot_0u (hwu ▸ hadj),
        Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ _⟩⟩)
      (by rw [hcard_pair]; exact (hreg 0).ge)
    have hNu : H.neighborFinset u = pair := Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      have hadj := H.mem_neighborFinset u w |>.mp hw
      exact Finset.mem_erase.mpr ⟨hadj.ne.symm,
        Finset.mem_erase.mpr ⟨fun hw0 ↦ hnot_0u (hw0 ▸ hadj).symm, Finset.mem_univ _⟩⟩)
      (by rw [hcard_pair]; exact (hreg u).ge)
    exact hno (exists_aut_of_areTwins
      (areTwins_of_neighborFinset_eq hu0.symm (hN0.trans hNu.symm)))

/-- Every $2$-edge-colouring of $K_4$ admits a small automorphism preserving all edge colours, so
`3 ≤ smallDistinguishingIndex (⊤ : SimpleGraph (Fin 4))`. -/
theorem three_le_smallDistinguishingIndex_complete_four :
    3 ≤ smallDistinguishingIndex (⊤ : SimpleGraph (Fin 4)) :=
  three_le_smallDistinguishingIndex_of_forall_two
    (exists_smallAut_top_of_forall_graph_aut exists_aut_fin_four)

/-- Sharpness lower bound `3 ≤ smallListDistinguishingIndex (⊤ : SimpleGraph (Fin 4))` for $K_4$. -/
theorem three_le_smallListDistinguishingIndex_complete_four :
    3 ≤ smallListDistinguishingIndex (⊤ : SimpleGraph (Fin 4)) :=
  three_le_smallDistinguishingIndex_complete_four.trans
    (smallDistinguishingIndex_le_smallListDistinguishingIndex _)

end Papers.arxiv_2306_12178
