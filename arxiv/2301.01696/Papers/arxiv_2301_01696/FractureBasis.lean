module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.FractureTheory

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fracture Homomorphism Basis, Fiber-Product Monotonicity, and Edge-Colour Inclusion-Exclusion

This module proves the fracture homomorphism basis theorem
`[PeyerimhoffRSSVW22, Lemma 4.1 & Corollary 4.3]`, the fiber-product complexity monotonicity
identity (`lem:complexity_monotonicty`), and the edge-colour inclusion-exclusion identity
(`lem:remove_edgecols`) unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2301_01696.colSubCount_eq_sum_colEmb`: bijection between edge-colourful
  subgraphs and fractured colour-preserving embeddings.
* `Papers.arxiv_2301_01696.colHomCount_eq_sum_colEmb`: unique factorization of colour-preserving
  homomorphisms from `Q ♯ ρ` through coarsened embeddings `Q ♯ σ` (`ρ ≤ σ`).
* `Papers.arxiv_2301_01696.colSubCount_eq_fracture_lincomb` &
  `Papers.arxiv_2301_01696.fractureCoeff_top`: exact homomorphism basis expansion with explicit
  top coefficient.
* `Papers.arxiv_2301_01696.fiberProduct`, `Papers.arxiv_2301_01696.colHomCount_fiberProduct`,
  `Papers.arxiv_2301_01696.fracture_lincomb_inversion`: exact and mod-2 inversion of fracture
  homomorphism linear combinations via fiber products.
* `Papers.arxiv_2301_01696.colSubCount_eq_alt_sum`,
  `Papers.arxiv_2301_01696.colSubCount_mod_two`: edge-colour inclusion-exclusion.
-/

public section

namespace Papers.arxiv_2301_01696

open Finset

/-! ### Bijection Between Edge-Colourful Subgraphs and Fractured Embeddings -/

section FractureEmbeddings

variable {V W U : Type*}

/-- Every edge of `Q ♯ ρ` maps to a distinct edge of `Q` under `canonicalCol Q ρ`:
in fact `inducedEdgeCol (canonicalCol Q ρ)` is a bijection `E(Q ♯ ρ) ≃ E(Q)`. -/
theorem inducedEdgeCol_canonicalCol_bijective (Q : SimpleGraph V) (ρ : Fracture Q) :
    Function.Bijective (inducedEdgeCol (canonicalCol Q ρ)) := by
  classical
  constructor
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    apply Subtype.ext
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        rcases x₁ with ⟨u₁, b₁⟩
        rcases y₁ with ⟨v₁, c₁⟩
        rcases x₂ with ⟨u₂, b₂⟩
        rcases y₂ with ⟨v₂, c₂⟩
        rcases he₁ with ⟨h1, hx1, hy1⟩
        rcases he₂ with ⟨h2, hx2, hy2⟩
        dsimp only at h1 hx1 hy1 h2 hx2 hy2
        have hsym : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val h
        change s((⟨u₁, b₁⟩ : FractureVert Q ρ), ⟨v₁, c₁⟩) = s(⟨u₂, b₂⟩, ⟨v₂, c₂⟩)
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hx1, hx2, hy1, hy2]
        · rw [hx1, hx2, hy1, hy2]
          exact Sym2.eq_swap
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : Q.Adj u v := he
      let x : FractureVert Q ρ := ⟨u, Quotient.mk (ρ.rel u) (incidentEdgeOfAdj huv)⟩
      let y : FractureVert Q ρ := ⟨v, Quotient.mk (ρ.rel v) (incidentEdgeOfAdj huv.symm)⟩
      refine ⟨⟨s(x, y), ⟨huv, rfl, rfl⟩⟩, ?_⟩
      exact Subtype.ext rfl

/-- The subgraph of `G` given by the image of a colour-preserving embedding `φ : Q ♯ ρ ↪ G`. -/
@[expose]
def ColEmb.imageSubgraph {Q : SimpleGraph V} {ρ : Fracture Q} {G : QColouredGraph Q W}
    (φ : ColEmb (canonicalCol Q ρ) G) : G.graph.Subgraph where
  verts := Set.range φ.toHom
  Adj x y := ∃ a b : FractureVert Q ρ,
    (fractureGraph Q ρ).Adj a b ∧ φ.toHom a = x ∧ φ.toHom b = y
  adj_sub := by
    rintro x y ⟨a, b, hab, rfl, rfl⟩
    exact φ.toHom.map_rel hab
  edge_vert := by
    rintro x y ⟨a, _, _, rfl, _⟩
    exact ⟨a, rfl⟩
  symm := ⟨fun _ _ ⟨a, b, hab, hax, hby⟩ => ⟨b, a, hab.symm, hby, hax⟩⟩

/-- `φ.imageSubgraph.coe` is isomorphic to `fractureGraph Q ρ`. -/
noncomputable def ColEmb.imageSubgraphIso {Q : SimpleGraph V} {ρ : Fracture Q}
    {G : QColouredGraph Q W} (φ : ColEmb (canonicalCol Q ρ) G) :
    φ.imageSubgraph.coe ≃g fractureGraph Q ρ := by
  classical
  have toRange : ∀ x : φ.imageSubgraph.verts, ∃ a : FractureVert Q ρ, φ.toHom a = x.1 :=
    fun x => x.2
  refine
    { toFun := fun x => (toRange x).choose
      invFun := fun a => ⟨φ.toHom a, ⟨a, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (toRange ⟨x, hx⟩).choose_spec
      right_inv := fun a => φ.injective (toRange ⟨φ.toHom a, ⟨a, rfl⟩⟩).choose_spec
      map_rel_iff' := ?_ }
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  constructor
  · intro hab
    exact ⟨(toRange ⟨x, hx⟩).choose, (toRange ⟨y, hy⟩).choose, hab,
      (toRange ⟨x, hx⟩).choose_spec, (toRange ⟨y, hy⟩).choose_spec⟩
  · rintro ⟨a, b, hab, hax, hby⟩
    have ha : (toRange ⟨x, hx⟩).choose = a :=
      φ.injective ((toRange ⟨x, hx⟩).choose_spec.trans hax.symm)
    have hb : (toRange ⟨y, hy⟩).choose = b :=
      φ.injective ((toRange ⟨y, hy⟩).choose_spec.trans hby.symm)
    change (fractureGraph Q ρ).Adj (toRange ⟨x, hx⟩).choose (toRange ⟨y, hy⟩).choose
    rwa [ha, hb]

theorem ColEmb.imageSubgraph_edgeCol_bijective {Q : SimpleGraph V} {ρ : Fracture Q}
    {G : QColouredGraph Q W} (φ : ColEmb (canonicalCol Q ρ) G) :
    Function.Bijective (fun e : φ.imageSubgraph.edgeSet =>
      inducedEdgeCol G ⟨e.1, φ.imageSubgraph.edgeSet_subset e.2⟩) := by
  let g : (fractureGraph Q ρ).edgeSet → φ.imageSubgraph.edgeSet := fun e =>
    ⟨Sym2.map φ.toHom e.1, by
      have he := e.2
      generalize hs : e.1 = s at he ⊢
      induction s using Sym2.ind with
      | _ a b => exact ⟨a, b, he, rfl, rfl⟩⟩
  have hmap : Function.Bijective g := by
    constructor
    · rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h
      apply Subtype.ext
      exact Sym2.map.injective φ.injective (congrArg Subtype.val h)
    · rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ x y =>
        rcases hs with ⟨a, b, hab, hax, hby⟩
        exact ⟨⟨s(a, b), hab⟩, Subtype.ext (by simp [g, hax, hby])⟩
  have hcomp :
      (fun e : φ.imageSubgraph.edgeSet =>
        inducedEdgeCol G ⟨e.1, φ.imageSubgraph.edgeSet_subset e.2⟩) ∘ g =
      inducedEdgeCol (canonicalCol Q ρ) := by
    funext ⟨s, hs⟩
    apply Subtype.ext
    induction s using Sym2.ind with
    | _ a b =>
      change (inducedEdgeCol G ⟨Sym2.map φ.toHom s(a, b), _⟩).1 =
        (inducedEdgeCol (canonicalCol Q ρ) ⟨s(a, b), hs⟩).1
      simp [inducedEdgeCol_def, φ.col_comp]
  have hbij := inducedEdgeCol_canonicalCol_bijective Q ρ
  rw [← hcomp] at hbij
  constructor
  · intro e₁ e₂ he
    obtain ⟨a₁, rfl⟩ := hmap.2 e₁
    obtain ⟨a₂, rfl⟩ := hmap.2 e₂
    exact congrArg g (hbij.1 he)
  · intro q
    obtain ⟨a, ha⟩ := hbij.2 q
    exact ⟨g a, ha⟩

private theorem colSubEndpoint_exists {Q : SimpleGraph V} {H : SimpleGraph U}
    {G : QColouredGraph Q W} {S : G.graph.Subgraph}
    (hS : S ∈ ColSub H G.graph (inducedEdgeCol G)) (v : V) (e : IncidentEdge Q v) :
    let f : S.edgeSet → Q.edgeSet := fun x => inducedEdgeCol G ⟨x.1, S.edgeSet_subset x.2⟩
    let se : S.edgeSet := (Equiv.ofBijective f hS.2).symm e.1
    ∃ w : W, w ∈ se.1 ∧ G.col w = v := by
  intro f se
  have hf : inducedEdgeCol G ⟨se.1, S.edgeSet_subset se.2⟩ = e.1 :=
    (Equiv.ofBijective f hS.2).apply_symm_apply e.1
  have hmem : v ∈ Sym2.map G.col se.1 := by
    have hval : Sym2.map G.col se.1 = e.1.1 := congrArg Subtype.val hf
    rw [hval]
    exact e.2
  exact Sym2.mem_map.mp hmem

/-- Extract the unique vertex of `S` of colour `v` incident to the unique `e`-coloured edge of `S`,
given `S ∈ ColSub H G.graph (inducedEdgeCol G)`. -/
private noncomputable def colSubEndpoint {Q : SimpleGraph V} {H : SimpleGraph U}
    {G : QColouredGraph Q W} {S : G.graph.Subgraph}
    (hS : S ∈ ColSub H G.graph (inducedEdgeCol G)) (v : V) (e : IncidentEdge Q v) : W :=
  (colSubEndpoint_exists hS v e).choose

private theorem colSubEndpoint_spec {Q : SimpleGraph V} {H : SimpleGraph U}
    {G : QColouredGraph Q W} {S : G.graph.Subgraph}
    (hS : S ∈ ColSub H G.graph (inducedEdgeCol G)) (v : V) (e : IncidentEdge Q v) :
    let f : S.edgeSet → Q.edgeSet := fun x => inducedEdgeCol G ⟨x.1, S.edgeSet_subset x.2⟩
    let se : S.edgeSet := (Equiv.ofBijective f hS.2).symm e.1
    colSubEndpoint hS v e ∈ se.1 ∧ G.col (colSubEndpoint hS v e) = v :=
  (colSubEndpoint_exists hS v e).choose_spec

private theorem colSubEndpoint_unique {Q : SimpleGraph V} {H : SimpleGraph U}
    {G : QColouredGraph Q W} {S : G.graph.Subgraph}
    (hS : S ∈ ColSub H G.graph (inducedEdgeCol G)) (v : V) (e : IncidentEdge Q v)
    {w : W} {se : S.edgeSet} (hse : inducedEdgeCol G ⟨se.1, S.edgeSet_subset se.2⟩ = e.1)
    (hw : w ∈ se.1) (hcol : G.col w = v) :
    w = colSubEndpoint hS v e := by
  classical
  let f : S.edgeSet → Q.edgeSet := fun x => inducedEdgeCol G ⟨x.1, S.edgeSet_subset x.2⟩
  have hseq : se = (Equiv.ofBijective f hS.2).symm e.1 :=
    (Equiv.ofBijective f hS.2).injective (by simpa [f] using hse)
  have hspec := colSubEndpoint_spec hS v e
  dsimp only at hspec
  rw [← hseq] at hspec
  rcases se with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ x y =>
    have hxy : G.graph.Adj x y := S.adj_sub hs
    have hne : G.col x ≠ G.col y := (G.col.map_rel hxy).ne
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hspec.1 with heq | heq
    · exact heq.symm
    · exact absurd (hcol.trans hspec.2.symm) (by rw [heq]; exact hne)
    · exact absurd (hspec.2.trans hcol.symm) (by rw [heq]; exact hne)
    · exact heq.symm

/-- Bijection between edge-colourful subgraphs `ColSub H G (c_E)` and pairs `(ρ, φ)` where
`Q ♯ ρ ≃g H` and `φ : ColEmb (Q ♯ ρ, c_ρ) (G, c)` (for `H` without isolated vertices). -/
noncomputable def colSubEquivFractureColEmb {Q : SimpleGraph V} {H : SimpleGraph U}
    (hH : NoIsolated H) (G : QColouredGraph Q W) :
    ColSub H G.graph (inducedEdgeCol G) ≃
      Σ ρ : {ρ : Fracture Q // Nonempty (fractureGraph Q ρ ≃g H)},
        ColEmb (canonicalCol Q ρ.1) G := by
  classical
  let toFrac : ∀ S : ColSub H G.graph (inducedEdgeCol G), Fracture Q := fun S =>
    { rel := fun v =>
        { r := fun e₁ e₂ => colSubEndpoint S.2 v e₁ = colSubEndpoint S.2 v e₂
          iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } }
  let toEmb : ∀ S : ColSub H G.graph (inducedEdgeCol G),
      ColEmb (canonicalCol Q (toFrac S)) G := fun S =>
    { toHom :=
        { toFun := fun x => Quotient.lift (colSubEndpoint S.2 x.1) (fun _ _ h => h) x.2
          map_rel' := by
            rintro ⟨u, bu⟩ ⟨v, bv⟩ ⟨huv, hbu, hbv⟩
            dsimp only at huv hbu hbv
            rw [hbu, hbv]
            change G.graph.Adj (colSubEndpoint S.2 u (incidentEdgeOfAdj huv))
              (colSubEndpoint S.2 v (incidentEdgeOfAdj huv.symm))
            let f : S.1.edgeSet → Q.edgeSet :=
              fun x => inducedEdgeCol G ⟨x.1, S.1.edgeSet_subset x.2⟩
            let se : S.1.edgeSet := (Equiv.ofBijective f S.2.2).symm ⟨s(u, v), huv⟩
            have hu := colSubEndpoint_spec S.2 u (incidentEdgeOfAdj huv)
            have hv := colSubEndpoint_spec S.2 v (incidentEdgeOfAdj huv.symm)
            dsimp only at hu hv
            have hsequ :
                (Equiv.ofBijective f S.2.2).symm (incidentEdgeOfAdj huv).1 = se := rfl
            have hseq :
                (Equiv.ofBijective f S.2.2).symm (incidentEdgeOfAdj huv.symm).1 = se := by
              congr 1; exact Subtype.ext Sym2.eq_swap
            rw [hsequ] at hu
            rw [hseq] at hv
            have hne : colSubEndpoint S.2 u (incidentEdgeOfAdj huv) ≠
                colSubEndpoint S.2 v (incidentEdgeOfAdj huv.symm) := by
              intro heq
              have hcol := hu.2.symm.trans ((congrArg G.col heq).trans hv.2)
              exact huv.ne hcol
            rcases hse : se with ⟨s, hs⟩
            rw [hse] at hu hv
            induction s using Sym2.ind with
            | _ x y =>
              have hxy : G.graph.Adj x y := S.1.adj_sub hs
              rcases Sym2.mem_iff.mp hu.1 with hux | huy <;>
              rcases Sym2.mem_iff.mp hv.1 with hvx | hvy
              · exact absurd (hux.trans hvx.symm) hne
              · rwa [hux, hvy]
              · rwa [huy, hvx, SimpleGraph.adj_comm]
              · exact absurd (huy.trans hvy.symm) hne }
      col_comp := by
        rintro ⟨v, b⟩
        induction b using Quotient.inductionOn with
        | _ e => exact (colSubEndpoint_spec S.2 v e).2
      injective := by
        rintro ⟨u, bu⟩ ⟨v, bv⟩ heq
        change Quotient.lift (colSubEndpoint S.2 u) (fun _ _ h => h) bu =
          Quotient.lift (colSubEndpoint S.2 v) (fun _ _ h => h) bv at heq
        have huv : u = v := by
          have h1 : G.col (Quotient.lift (colSubEndpoint S.2 u) (fun _ _ h => h) bu) = u := by
            induction bu using Quotient.inductionOn with
            | _ e => exact (colSubEndpoint_spec S.2 u e).2
          have h2 : G.col (Quotient.lift (colSubEndpoint S.2 v) (fun _ _ h => h) bv) = v := by
            induction bv using Quotient.inductionOn with
            | _ e => exact (colSubEndpoint_spec S.2 v e).2
          rw [← h1, ← h2, heq]
        subst huv
        refine Sigma.ext rfl (heq_of_eq ?_)
        induction bu using Quotient.inductionOn with
        | _ e₁ =>
          induction bv using Quotient.inductionOn with
          | _ e₂ => exact Quotient.sound heq }
  have himg_eq : ∀ S : ColSub H G.graph (inducedEdgeCol G), (toEmb S).imageSubgraph = S.1 := by
    intro S
    have hSnoIso : NoIsolated S.1.coe := noIsolated_of_iso S.2.1.some.symm hH
    ext x y
    · constructor
      · rintro ⟨⟨v, b⟩, rfl⟩
        induction b using Quotient.inductionOn with
        | _ e =>
          have hspec := colSubEndpoint_spec S.2 v e
          dsimp only at hspec
          let f : S.1.edgeSet → Q.edgeSet :=
            fun z => inducedEdgeCol G ⟨z.1, S.1.edgeSet_subset z.2⟩
          rcases hse : (Equiv.ofBijective f S.2.2).symm e.1 with ⟨s, hs⟩
          rw [hse] at hspec
          change colSubEndpoint S.2 v e ∈ S.1.verts
          induction s using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp hspec.1 with h1 | h1
            · rw [h1]; exact S.1.edge_vert hs
            · rw [h1]; exact S.1.edge_vert hs.symm
      · intro hx
        obtain ⟨⟨y, hy⟩, hxy⟩ := hSnoIso ⟨x, hx⟩
        have hadj : S.1.Adj x y := hxy
        let e : Q.edgeSet := inducedEdgeCol G ⟨s(x, y), S.1.edgeSet_subset hadj⟩
        let ie : IncidentEdge Q (G.col x) := ⟨e, Sym2.mem_mk_left _ _⟩
        refine ⟨⟨G.col x, Quotient.mk ((toFrac S).rel (G.col x)) ie⟩, ?_⟩
        exact (colSubEndpoint_unique S.2 (G.col x) ie
          (se := ⟨s(x, y), hadj⟩) rfl (Sym2.mem_mk_left x y) rfl).symm
    · constructor
      · rintro ⟨⟨u, bu⟩, ⟨v, bv⟩, ⟨huv, hbu, hbv⟩, rfl, rfl⟩
        dsimp only at huv hbu hbv
        rw [hbu, hbv]
        let f : S.1.edgeSet → Q.edgeSet :=
          fun z => inducedEdgeCol G ⟨z.1, S.1.edgeSet_subset z.2⟩
        let se : S.1.edgeSet := (Equiv.ofBijective f S.2.2).symm ⟨s(u, v), huv⟩
        have hu := colSubEndpoint_spec S.2 u (incidentEdgeOfAdj huv)
        have hv := colSubEndpoint_spec S.2 v (incidentEdgeOfAdj huv.symm)
        dsimp only at hu hv
        have hsequ :
            (Equiv.ofBijective f S.2.2).symm (incidentEdgeOfAdj huv).1 = se := rfl
        have hseq :
            (Equiv.ofBijective f S.2.2).symm (incidentEdgeOfAdj huv.symm).1 = se := by
          congr 1; exact Subtype.ext Sym2.eq_swap
        rw [hsequ] at hu
        rw [hseq] at hv
        have hne : colSubEndpoint S.2 u (incidentEdgeOfAdj huv) ≠
            colSubEndpoint S.2 v (incidentEdgeOfAdj huv.symm) := by
          intro heq
          exact huv.ne (hu.2.symm.trans ((congrArg G.col heq).trans hv.2))
        rcases hse : se with ⟨s, hs⟩
        rw [hse] at hu hv
        change S.1.Adj (colSubEndpoint S.2 u (incidentEdgeOfAdj huv))
          (colSubEndpoint S.2 v (incidentEdgeOfAdj huv.symm))
        induction s using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hu.1 with h1 | h1 <;>
          rcases Sym2.mem_iff.mp hv.1 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · simpa [h1, h2] using hs
          · simpa [h1, h2] using hs.symm
          · exact absurd (h1.trans h2.symm) hne
      · intro hxy
        have hcolAdj : Q.Adj (G.col x) (G.col y) := G.col.map_rel (S.1.adj_sub hxy)
        let ax : FractureVert Q (toFrac S) :=
          ⟨G.col x, Quotient.mk ((toFrac S).rel (G.col x)) (incidentEdgeOfAdj hcolAdj)⟩
        let ay : FractureVert Q (toFrac S) :=
          ⟨G.col y, Quotient.mk ((toFrac S).rel (G.col y)) (incidentEdgeOfAdj hcolAdj.symm)⟩
        refine ⟨ax, ay, ⟨hcolAdj, rfl, rfl⟩, ?_, ?_⟩
        · exact (colSubEndpoint_unique S.2 (G.col x) (incidentEdgeOfAdj hcolAdj)
            (se := ⟨s(x, y), hxy⟩) rfl (Sym2.mem_mk_left x y) rfl).symm
        · exact (colSubEndpoint_unique S.2 (G.col y) (incidentEdgeOfAdj hcolAdj.symm)
            (se := ⟨s(x, y), hxy⟩) (Subtype.ext Sym2.eq_swap) (Sym2.mem_mk_right x y) rfl).symm
  refine
    { toFun := fun S =>
        ⟨⟨toFrac S, ⟨by
          have hiso := (toEmb S).imageSubgraphIso
          rw [himg_eq S] at hiso
          exact hiso.symm.trans S.2.1.some⟩⟩, toEmb S⟩
      invFun := fun ⟨⟨ρ, hρ⟩, φ⟩ =>
        ⟨φ.imageSubgraph, ⟨φ.imageSubgraphIso.trans hρ.some⟩, φ.imageSubgraph_edgeCol_bijective⟩
      left_inv := fun S => Subtype.ext (himg_eq S)
      right_inv := ?_ }
  rintro ⟨⟨ρ, hρ⟩, φ⟩
  let S : ColSub H G.graph (inducedEdgeCol G) :=
    ⟨φ.imageSubgraph, ⟨φ.imageSubgraphIso.trans hρ.some⟩, φ.imageSubgraph_edgeCol_bijective⟩
  have hpt : ∀ (v : V) (e : IncidentEdge Q v),
      colSubEndpoint S.2 v e = φ.toHom ⟨v, Quotient.mk (ρ.rel v) e⟩ := by
    intro v e
    rcases e with ⟨⟨s, hs⟩, hvs⟩
    induction s using Sym2.ind with
    | _ x y =>
      have hxy : Q.Adj x y := hs
      rcases Sym2.mem_iff.mp hvs with rfl | rfl
      · let a : FractureVert Q ρ := ⟨v, Quotient.mk (ρ.rel v) (incidentEdgeOfAdj hxy)⟩
        let b : FractureVert Q ρ := ⟨y, Quotient.mk (ρ.rel y) (incidentEdgeOfAdj hxy.symm)⟩
        have hab : (fractureGraph Q ρ).Adj a b := ⟨hxy, rfl, rfl⟩
        have hse : S.1.Adj (φ.toHom a) (φ.toHom b) := ⟨a, b, hab, rfl, rfl⟩
        have ha : G.col (φ.toHom a) = v := φ.col_comp a
        have hb : G.col (φ.toHom b) = y := φ.col_comp b
        have huniq := colSubEndpoint_unique S.2 v ⟨⟨s(v, y), hs⟩, hvs⟩
          (se := ⟨s(φ.toHom a, φ.toHom b), hse⟩)
          (Subtype.ext (by simp [inducedEdgeCol_def, ha, hb]))
          (Sym2.mem_mk_left _ _) ha
        exact huniq.symm
      · let a : FractureVert Q ρ := ⟨x, Quotient.mk (ρ.rel x) (incidentEdgeOfAdj hxy)⟩
        let b : FractureVert Q ρ := ⟨v, Quotient.mk (ρ.rel v) (incidentEdgeOfAdj hxy.symm)⟩
        have hab : (fractureGraph Q ρ).Adj a b := ⟨hxy, rfl, rfl⟩
        have hse : S.1.Adj (φ.toHom a) (φ.toHom b) := ⟨a, b, hab, rfl, rfl⟩
        have ha : G.col (φ.toHom a) = x := φ.col_comp a
        have hb : G.col (φ.toHom b) = v := φ.col_comp b
        have huniq := colSubEndpoint_unique S.2 v ⟨⟨s(x, v), hs⟩, hvs⟩
          (se := ⟨s(φ.toHom a, φ.toHom b), hse⟩)
          (Subtype.ext (by simp [inducedEdgeCol_def, ha, hb]))
          (Sym2.mem_mk_right _ _) hb
        have hbe : b = ⟨v, Quotient.mk (ρ.rel v) ⟨⟨s(x, v), hs⟩, hvs⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk (ρ.rel v))
            (Subtype.ext (Subtype.ext Sym2.eq_swap))))
        rw [← hbe]
        exact huniq.symm
  have hfracEq : toFrac S = ρ := by
    ext v e₁ e₂
    change colSubEndpoint S.2 v e₁ = colSubEndpoint S.2 v e₂ ↔ (ρ.rel v).r e₁ e₂
    rw [hpt v e₁, hpt v e₂]
    constructor
    · intro h
      have h1 := φ.injective h
      exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
    · intro h
      have hq : Quotient.mk (ρ.rel v) e₁ = Quotient.mk (ρ.rel v) e₂ := Quotient.sound h
      exact congrArg (fun q => φ.toHom ⟨v, q⟩) hq
  refine Sigma.ext (Subtype.ext hfracEq) ?_
  have hcast : ∀ (ρ' : Fracture Q) (_ : ρ' = ρ) (ψ : ColEmb (canonicalCol Q ρ') G),
      (∀ (v : V) (e : IncidentEdge Q v),
        ψ.toHom ⟨v, Quotient.mk (ρ'.rel v) e⟩ = φ.toHom ⟨v, Quotient.mk (ρ.rel v) e⟩) →
      HEq ψ φ := by
    rintro _ rfl ψ hψ
    refine heq_of_eq (ColEmb.ext (RelHom.ext fun ⟨v, b⟩ => ?_))
    induction b using Quotient.inductionOn with
    | _ e => exact hψ v e
  exact hcast (toFrac S) hfracEq (toEmb S) hpt

/-- Counting identity: `#ColSub(H → (G, c_E)) = ∑_{Q ♯ ρ ≃g H} #ColEmb((Q ♯ ρ, c_ρ) → (G, c))`. -/
theorem colSubCount_eq_sum_colEmb [Fintype V] [Finite W] {Q : SimpleGraph V} {H : SimpleGraph U}
    (hH : NoIsolated H) (G : QColouredGraph Q W) :
    colSubCount H G.graph (inducedEdgeCol G) =
      ∑ ρ : Fracture Q,
        @ite ℕ (Nonempty (fractureGraph Q ρ ≃g H)) (Classical.propDecidable _)
          (colEmbCount (canonicalCol Q ρ) G) 0 := by
  classical
  cases nonempty_fintype W
  simp only [colSubCount_def, colEmbCount_def]
  rw [Nat.card_congr (colSubEquivFractureColEmb hH G)]
  have hfin : ∀ ρ : Fracture Q, Finite (ColEmb (canonicalCol Q ρ) G) := fun ρ =>
    Finite.of_injective (fun φ : ColEmb (canonicalCol Q ρ) G => (φ.toHom : FractureVert Q ρ → W))
      fun _ _ h => ColEmb.ext (RelHom.ext (congrFun h))
  let : ∀ ρ : Fracture Q, Fintype (ColEmb (canonicalCol Q ρ) G) := fun ρ =>
    @Fintype.ofFinite _ (hfin ρ)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [show (∑ ρ : {ρ : Fracture Q // Nonempty (fractureGraph Q ρ ≃g H)},
        Fintype.card (ColEmb (canonicalCol Q ρ.1) G)) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Fracture Q => Nonempty (fractureGraph Q ρ ≃g H)),
        Fintype.card (ColEmb (canonicalCol Q ρ) G) by
    refine Finset.sum_nbij Subtype.val
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun ρ hρ => ⟨⟨ρ, (Finset.mem_filter.mp hρ).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hρ : Nonempty (fractureGraph Q ρ ≃g H)
  · simp [hρ, Nat.card_eq_fintype_card]
  · simp [hρ]

end FractureEmbeddings

/-! ### Fracture Homomorphism Basis (`[PeyerimhoffRSSVW22, Lemma 4.1 & Corollary 4.3]`) -/

section HomomorphismBasis

variable {V W U : Type*}

/-- Canonical colour-preserving quotient map `Q ♯ ρ →g Q ♯ σ` when `ρ ≤ σ`. -/
@[expose]
def fractureQuotHom {Q : SimpleGraph V} {ρ σ : Fracture Q} (h : ρ ≤ σ) :
    ColHom (canonicalCol Q ρ) (canonicalCol Q σ) where
  toHom :=
    { toFun := fun ⟨v, b⟩ =>
        ⟨v, Quotient.lift (Quotient.mk (σ.rel v)) (fun _ _ hab => Quotient.sound (h v hab)) b⟩
      map_rel' := by
        rintro ⟨u, bu⟩ ⟨v, bv⟩ ⟨huv, hbu, hbv⟩
        dsimp only at huv hbu hbv
        rw [hbu, hbv]
        exact ⟨huv, rfl, rfl⟩ }
  col_comp _ := rfl

/-- Every colour-preserving homomorphism `φ : Q ♯ ρ → G` factors uniquely through a
colour-preserving embedding `Q ♯ σ ↪ G` for a coarsening `σ ≥ ρ`. -/
noncomputable def colHomEquivSigmaColEmb {Q : SimpleGraph V} (ρ : Fracture Q)
    (G : QColouredGraph Q W) :
    ColHom (canonicalCol Q ρ) G ≃
      Σ σ : {σ : Fracture Q // ρ ≤ σ}, ColEmb (canonicalCol Q σ.1) G := by
  classical
  let coarsen : ColHom (canonicalCol Q ρ) G → Fracture Q := fun φ =>
    { rel := fun v =>
        { r := fun e₁ e₂ =>
            φ.toHom ⟨v, Quotient.mk (ρ.rel v) e₁⟩ = φ.toHom ⟨v, Quotient.mk (ρ.rel v) e₂⟩
          iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } }
  have hle : ∀ φ : ColHom (canonicalCol Q ρ) G, ρ ≤ coarsen φ := fun φ v e₁ e₂ h =>
    congrArg (fun b => φ.toHom ⟨v, b⟩) (Quotient.sound h)
  let factor : ∀ φ : ColHom (canonicalCol Q ρ) G,
      ColEmb (canonicalCol Q (coarsen φ)) G := fun φ =>
    { toHom :=
        { toFun := fun ⟨v, b⟩ =>
            Quotient.lift (fun e => φ.toHom ⟨v, Quotient.mk (ρ.rel v) e⟩) (fun _ _ h => h) b
          map_rel' := by
            rintro ⟨u, bu⟩ ⟨v, bv⟩ ⟨huv, hbu, hbv⟩
            dsimp only at huv hbu hbv
            rw [hbu, hbv]
            exact φ.toHom.map_rel ⟨huv, rfl, rfl⟩ }
      col_comp := by
        rintro ⟨v, b⟩
        induction b using Quotient.inductionOn with
        | _ e => exact φ.col_comp ⟨v, Quotient.mk (ρ.rel v) e⟩
      injective := by
        rintro ⟨u, bu⟩ ⟨v, bv⟩ heq
        change Quotient.lift (fun e => φ.toHom ⟨u, Quotient.mk (ρ.rel u) e⟩) (fun _ _ h => h) bu =
          Quotient.lift (fun e => φ.toHom ⟨v, Quotient.mk (ρ.rel v) e⟩) (fun _ _ h => h) bv at heq
        have huv : u = v := by
          have h1 : G.col (Quotient.lift (fun e => φ.toHom ⟨u, Quotient.mk (ρ.rel u) e⟩)
              (fun _ _ h => h) bu) = u := by
            induction bu using Quotient.inductionOn with
            | _ e => exact φ.col_comp ⟨u, Quotient.mk (ρ.rel u) e⟩
          have h2 : G.col (Quotient.lift (fun e => φ.toHom ⟨v, Quotient.mk (ρ.rel v) e⟩)
              (fun _ _ h => h) bv) = v := by
            induction bv using Quotient.inductionOn with
            | _ e => exact φ.col_comp ⟨v, Quotient.mk (ρ.rel v) e⟩
          rw [← h1, ← h2, heq]
        subst huv
        refine Sigma.ext rfl (heq_of_eq ?_)
        induction bu using Quotient.inductionOn with
        | _ e₁ =>
          induction bv using Quotient.inductionOn with
          | _ e₂ => exact Quotient.sound heq }
  refine
    { toFun := fun φ => ⟨⟨coarsen φ, hle φ⟩, factor φ⟩
      invFun := fun ⟨⟨σ, hρσ⟩, ψ⟩ =>
        { toHom := ψ.toHom.comp (fractureQuotHom hρσ).toHom
          col_comp := fun x => ψ.col_comp ((fractureQuotHom hρσ).toHom x) }
      left_inv := ?_
      right_inv := ?_ }
  · intro φ
    refine ColHom.ext (RelHom.ext fun ⟨v, b⟩ => ?_)
    induction b using Quotient.inductionOn with
    | _ e => rfl
  · rintro ⟨⟨σ, hρσ⟩, ψ⟩
    let φ : ColHom (canonicalCol Q ρ) G :=
      { toHom := ψ.toHom.comp (fractureQuotHom hρσ).toHom
        col_comp := fun x => ψ.col_comp ((fractureQuotHom hρσ).toHom x) }
    have hσeq : coarsen φ = σ := by
      ext v e₁ e₂
      change ψ.toHom ⟨v, Quotient.mk (σ.rel v) e₁⟩ = ψ.toHom ⟨v, Quotient.mk (σ.rel v) e₂⟩ ↔
        (σ.rel v).r e₁ e₂
      constructor
      · intro h
        have h1 := ψ.injective h
        have h2 : Quotient.mk (σ.rel v) e₁ = Quotient.mk (σ.rel v) e₂ :=
          eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        exact Quotient.exact h2
      · intro h
        exact congrArg (fun q => ψ.toHom ⟨v, q⟩) (Quotient.sound h)
    refine Sigma.ext (Subtype.ext hσeq) ?_
    have hcast : ∀ (σ' : Fracture Q) (_ : σ' = σ) (ξ : ColEmb (canonicalCol Q σ') G),
        (∀ (v : V) (e : IncidentEdge Q v),
          ξ.toHom ⟨v, Quotient.mk (σ'.rel v) e⟩ = ψ.toHom ⟨v, Quotient.mk (σ.rel v) e⟩) →
        HEq ξ ψ := by
      rintro _ rfl ξ hξ
      refine heq_of_eq (ColEmb.ext (RelHom.ext fun ⟨v, b⟩ => ?_))
      induction b using Quotient.inductionOn with
      | _ e => exact hξ v e
    exact hcast (coarsen φ) hσeq (factor φ) fun _ _ => rfl

/-- `#ColHom((Q ♯ ρ, c_ρ) → (G, c)) = ∑_{σ ≥ ρ} #ColEmb((Q ♯ σ, c_σ) → (G, c))`. -/
theorem colHomCount_eq_sum_colEmb [Fintype V] [Finite W] {Q : SimpleGraph V} (ρ : Fracture Q)
    (G : QColouredGraph Q W) :
    colHomCount (canonicalCol Q ρ) G =
      ∑ σ : Fracture Q,
        @ite ℕ (ρ ≤ σ) (Classical.propDecidable _) (colEmbCount (canonicalCol Q σ) G) 0 := by
  classical
  cases nonempty_fintype W
  simp only [colHomCount_def, colEmbCount_def]
  rw [Nat.card_congr (colHomEquivSigmaColEmb ρ G)]
  have hfin : ∀ σ : Fracture Q, Finite (ColEmb (canonicalCol Q σ) G) := fun σ =>
    Finite.of_injective (fun φ : ColEmb (canonicalCol Q σ) G => (φ.toHom : FractureVert Q σ → W))
      fun _ _ h => ColEmb.ext (RelHom.ext (congrFun h))
  let : ∀ σ : Fracture Q, Fintype (ColEmb (canonicalCol Q σ) G) := fun σ =>
    @Fintype.ofFinite _ (hfin σ)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [show (∑ σ : {σ : Fracture Q // ρ ≤ σ},
        Fintype.card (ColEmb (canonicalCol Q σ.1) G)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fracture Q => ρ ≤ σ),
        Fintype.card (ColEmb (canonicalCol Q σ) G) by
    refine Finset.sum_nbij Subtype.val
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : ρ ≤ σ
  · simp [hσ, Nat.card_eq_fintype_card]
  · simp [hσ]

/-- Möbius inversion expresses `#ColEmb(Q ♯ ρ, G)` as an integer linear combination of
`#ColHom(Q ♯ τ, G)` for `τ ≥ ρ`. -/
theorem colEmbCount_eq_sum_colHom [Fintype V] [Finite W] {Q : SimpleGraph V} (ρ : Fracture Q)
    (G : QColouredGraph Q W) :
    (colEmbCount (canonicalCol Q ρ) G : ℤ) =
      ∑ τ : Fracture Q,
        @ite ℤ (ρ ≤ τ) (Classical.propDecidable _)
          (fractureMobius ρ τ * (colHomCount (canonicalCol Q τ) G : ℤ)) 0 := by
  classical
  have hsub : ∀ τ : Fracture Q,
      (if ρ ≤ τ then fractureMobius ρ τ * (colHomCount (canonicalCol Q τ) G : ℤ) else 0) =
        ∑ σ : Fracture Q,
          if ρ ≤ τ ∧ τ ≤ σ then
            fractureMobius ρ τ * (colEmbCount (canonicalCol Q σ) G : ℤ) else 0 := by
    intro τ
    by_cases hρτ : ρ ≤ τ
    · simp only [hρτ, true_and, ↓reduceIte, colHomCount_eq_sum_colEmb τ G, Nat.cast_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> simp
    · simp only [hρτ, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hsub]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Fracture Q,
      (∑ τ : Fracture Q,
        if ρ ≤ τ ∧ τ ≤ σ then fractureMobius ρ τ * (colEmbCount (canonicalCol Q σ) G : ℤ)
        else 0) =
      if ρ = σ then (colEmbCount (canonicalCol Q σ) G : ℤ) else 0 := by
    intro σ
    by_cases hρσ : ρ ≤ σ
    · have h1 :
          (∑ τ : Fracture Q,
            if ρ ≤ τ ∧ τ ≤ σ then fractureMobius ρ τ * (colEmbCount (canonicalCol Q σ) G : ℤ)
            else 0) =
          (∑ τ : Fracture Q, if ρ ≤ τ ∧ τ ≤ σ then fractureMobius ρ τ else 0) *
            (colEmbCount (canonicalCol Q σ) G : ℤ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        split_ifs <;> ring
      rw [h1, sum_fractureMobius_right ρ σ hρσ]
      split_ifs <;> ring
    · have hne : ρ ≠ σ := fun h => hρσ (h ▸ le_rfl)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun τ _ => ?_
      have hneg : ¬(ρ ≤ τ ∧ τ ≤ σ) := fun ⟨h1, h2⟩ => hρσ (h1.trans h2)
      simp only [hneg, ↓reduceIte]
  simp_rw [hinner]
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro σ _ hσρ; simp [Ne.symm hσρ]
  · intro h; exact absurd (Finset.mem_univ ρ) h

/-- The coefficient `a_H(τ)` of `#ColHom((Q ♯ τ, c_τ) → (G, c))` in the fracture homomorphism
expansion of `#ColSub(H → (G, c_E))`. -/
@[expose]
noncomputable def fractureCoeff [Fintype V] (Q : SimpleGraph V) (H : SimpleGraph U)
    (τ : Fracture Q) : ℤ := by
  classical
  exact ∑ ρ : Fracture Q,
    if ρ ≤ τ ∧ Nonempty (fractureGraph Q ρ ≃g H) then fractureMobius ρ τ else 0

/-- `[PeyerimhoffRSSVW22, Corollary 4.3]`: Explicit formula for the top coefficient `a_H(⊤)` as the
sum of `ρ.mobiusTop` over all fractures `ρ` with `Q ♯ ρ ≃g H`. -/
theorem fractureCoeff_top [Fintype V] (Q : SimpleGraph V) (H : SimpleGraph U) :
    fractureCoeff Q H (Fracture.top Q) =
      ∑ ρ : Fracture Q,
        @ite ℤ (Nonempty (fractureGraph Q ρ ≃g H)) (Classical.propDecidable _) ρ.mobiusTop 0 := by
  classical
  unfold fractureCoeff
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp [Fracture.le_top ρ, fractureMobius_top]

/-- `[PeyerimhoffRSSVW22, Lemma 4.1]`: Exact homomorphism basis expansion of edge-colourful
subgraph counts over fractured graphs. -/
theorem colSubCount_eq_fracture_lincomb [Fintype V] [Finite W] {Q : SimpleGraph V}
    {H : SimpleGraph U} (hH : NoIsolated H) (G : QColouredGraph Q W) :
    (colSubCount H G.graph (inducedEdgeCol G) : ℤ) =
      ∑ τ : Fracture Q, fractureCoeff Q H τ * (colHomCount (canonicalCol Q τ) G : ℤ) := by
  classical
  rw [colSubCount_eq_sum_colEmb hH G, Nat.cast_sum]
  have h1 : ∀ ρ : Fracture Q,
      ((if Nonempty (fractureGraph Q ρ ≃g H) then
          colEmbCount (canonicalCol Q ρ) G else 0 : ℕ) : ℤ) =
        ∑ τ : Fracture Q,
          if ρ ≤ τ ∧ Nonempty (fractureGraph Q ρ ≃g H) then
            fractureMobius ρ τ * (colHomCount (canonicalCol Q τ) G : ℤ) else 0 := by
    intro ρ
    by_cases hρ : Nonempty (fractureGraph Q ρ ≃g H)
    · simp only [hρ, and_true, ↓reduceIte, colEmbCount_eq_sum_colHom ρ G]
    · simp only [hρ, and_false, ↓reduceIte, Nat.cast_zero, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold fractureCoeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  split_ifs <;> ring

end HomomorphismBasis

/-! ### Fiber Products and Complexity Monotonicity (`lem:complexity_monotonicty`) -/

section FiberProductMonotonicity

variable {V W U T : Type*}

/-- The fiber product (categorical pullback over `Q`) of two `Q`-coloured graphs `(G, c_G)` and
`(F, c_F)`. Its vertices are colour-matching pairs `(w, u)` with `c_G(w) = c_F(u)`, and two pairs
are adjacent iff both coordinates are adjacent. -/
@[expose]
def fiberProduct {Q : SimpleGraph V} (G : QColouredGraph Q W) (F : QColouredGraph Q U) :
    QColouredGraph Q {p : W × U // G.col p.1 = F.col p.2} where
  graph :=
    { Adj := fun p q => G.graph.Adj p.1.1 q.1.1 ∧ F.graph.Adj p.1.2 q.1.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun p ⟨h1, _⟩ => G.graph.loopless.irrefl p.1.1 h1⟩ }
  col :=
    { toFun := fun p => G.col p.1.1
      map_rel' := fun ⟨h1, _⟩ => G.col.map_rel h1 }

/-- Universal property of the fiber product: `ColHom A (G ×_Q F) ≃ ColHom A G × ColHom A F`. -/
@[expose]
def colHomFiberProductEquiv {Q : SimpleGraph V} (A : QColouredGraph Q T)
    (G : QColouredGraph Q W) (F : QColouredGraph Q U) :
    ColHom A (fiberProduct G F) ≃ ColHom A G × ColHom A F where
  toFun φ :=
    ( { toHom := ⟨fun t => (φ.toHom t).1.1, fun h => (φ.toHom.map_rel h).1⟩
        col_comp := fun t => φ.col_comp t },
      { toHom := ⟨fun t => (φ.toHom t).1.2, fun h => (φ.toHom.map_rel h).2⟩
        col_comp := fun t => (φ.toHom t).2.symm.trans (φ.col_comp t) } )
  invFun p :=
    { toHom :=
        { toFun := fun t => ⟨(p.1.toHom t, p.2.toHom t),
            (p.1.col_comp t).trans (p.2.col_comp t).symm⟩
          map_rel' := fun h => ⟨p.1.toHom.map_rel h, p.2.toHom.map_rel h⟩ }
      col_comp := fun t => p.1.col_comp t }
  left_inv φ := ColHom.ext (RelHom.ext fun _ => Subtype.ext (Prod.ext rfl rfl))
  right_inv p := by
    cases p
    rfl

theorem colHomCount_fiberProduct {Q : SimpleGraph V} (A : QColouredGraph Q T)
    (G : QColouredGraph Q W) (F : QColouredGraph Q U) :
    colHomCount A (fiberProduct G F) = colHomCount A G * colHomCount A F := by
  simp only [colHomCount_def]
  rw [Nat.card_congr (colHomFiberProductEquiv A G F), Nat.card_prod]

/-- Between two fractured graphs of `Q`, there is a unique colour-preserving homomorphism
`Q ♯ ρ → Q ♯ σ` if `ρ ≤ σ`, and none otherwise. -/
theorem colHomCount_fracture_fracture {Q : SimpleGraph V} (ρ σ : Fracture Q) :
    colHomCount (canonicalCol Q ρ) (canonicalCol Q σ) =
      @ite ℕ (ρ ≤ σ) (Classical.propDecidable _) 1 0 := by
  classical
  have hval : ∀ φ : ColHom (canonicalCol Q ρ) (canonicalCol Q σ),
      ∀ (u : V) (e : IncidentEdge Q u),
        φ.toHom ⟨u, Quotient.mk (ρ.rel u) e⟩ = ⟨u, Quotient.mk (σ.rel u) e⟩ := by
    intro φ u e
    rcases e with ⟨⟨s, hs⟩, hus⟩
    induction s using Sym2.ind with
    | _ x y =>
      have hxy : Q.Adj x y := hs
      rcases Sym2.mem_iff.mp hus with rfl | rfl
      · let a : FractureVert Q ρ := ⟨u, Quotient.mk (ρ.rel u) (incidentEdgeOfAdj hxy)⟩
        let b' : FractureVert Q ρ := ⟨y, Quotient.mk (ρ.rel y) (incidentEdgeOfAdj hxy.symm)⟩
        have hφab : (fractureGraph Q σ).Adj (φ.toHom a) (φ.toHom b') :=
          φ.toHom.map_rel ⟨hxy, rfl, rfl⟩
        have hfst : (φ.toHom a).1 = u := φ.col_comp a
        have hfst' : (φ.toHom b').1 = y := φ.col_comp b'
        rcases hfa : φ.toHom a with ⟨u', bu'⟩
        rcases hfb : φ.toHom b' with ⟨y', by'⟩
        rw [hfa] at hφab hfst
        rw [hfb] at hφab hfst'
        dsimp only at hfst hfst'
        subst hfst; subst hfst'
        rcases hφab with ⟨_, hφa, -⟩
        dsimp only at hφa
        change φ.toHom a = _
        rw [hfa]
        exact Sigma.ext rfl (heq_of_eq hφa)
      · let a : FractureVert Q ρ := ⟨x, Quotient.mk (ρ.rel x) (incidentEdgeOfAdj hxy)⟩
        let b' : FractureVert Q ρ := ⟨u, Quotient.mk (ρ.rel u) (incidentEdgeOfAdj hxy.symm)⟩
        have hφab : (fractureGraph Q σ).Adj (φ.toHom a) (φ.toHom b') :=
          φ.toHom.map_rel ⟨hxy, rfl, rfl⟩
        have hfst : (φ.toHom a).1 = x := φ.col_comp a
        have hfst' : (φ.toHom b').1 = u := φ.col_comp b'
        have hbe : b' = ⟨u, Quotient.mk (ρ.rel u) ⟨⟨s(x, u), hs⟩, hus⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk (ρ.rel u))
            (Subtype.ext (Subtype.ext Sym2.eq_swap))))
        rw [← hbe]
        rcases hfa : φ.toHom a with ⟨x', bx'⟩
        rcases hfb : φ.toHom b' with ⟨u', bu'⟩
        rw [hfa] at hφab hfst
        rw [hfb] at hφab hfst'
        dsimp only at hfst hfst'
        subst hfst; subst hfst'
        rcases hφab with ⟨_, -, hφb⟩
        dsimp only at hφb
        refine Sigma.ext rfl (heq_of_eq ?_)
        rw [hφb]
        exact congrArg (Quotient.mk (σ.rel u')) (Subtype.ext (Subtype.ext Sym2.eq_swap))
  simp only [colHomCount_def]
  by_cases h : ρ ≤ σ
  · simp only [h, ↓reduceIte]
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun φ₁ φ₂ => ?_⟩, ⟨fractureQuotHom h⟩⟩
    refine ColHom.ext (RelHom.ext fun ⟨v, b⟩ => ?_)
    induction b using Quotient.inductionOn with
    | _ e => rw [hval φ₁ v e, hval φ₂ v e]
  · simp only [h, ↓reduceIte]
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun φ => h fun v e₁ e₂ he => ?_⟩
    have hq : Quotient.mk (ρ.rel v) e₁ = Quotient.mk (ρ.rel v) e₂ := Quotient.sound he
    have heq := congrArg (fun b => φ.toHom ⟨v, b⟩) hq
    rw [hval φ v e₁, hval φ v e₂] at heq
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)

/-- Fiber product with `Q ♯ σ` truncates the homomorphism count to `{ρ | ρ ≤ σ}`. -/
theorem colHomCount_fiberProduct_fracture {Q : SimpleGraph V} (G : QColouredGraph Q W)
    (ρ σ : Fracture Q) :
    colHomCount (canonicalCol Q ρ) (fiberProduct G (canonicalCol Q σ)) =
      @ite ℕ (ρ ≤ σ) (Classical.propDecidable _) (colHomCount (canonicalCol Q ρ) G) 0 := by
  classical
  rw [colHomCount_fiberProduct, colHomCount_fracture_fracture]
  split_ifs <;> simp

/-- **Exact complexity monotonicity inversion** (`lem:complexity_monotonicty` core):
for any linear combination `L(G') = ∑_ρ a(ρ) #ColHom(Q ♯ ρ, G')` and any fracture `τ`,
evaluating `L` at `G ×_Q (Q ♯ σ)` for `σ ≤ τ` recovers `a(τ) * #ColHom(Q ♯ τ, G)` via Möbius
inversion. -/
theorem fracture_lincomb_inversion [Fintype V] {Q : SimpleGraph V} (G : QColouredGraph Q W)
    (a : Fracture Q → ℤ) (τ : Fracture Q) :
    (∑ σ : Fracture Q,
      @ite ℤ (σ ≤ τ) (Classical.propDecidable _)
        (fractureMobius σ τ *
          (∑ ρ : Fracture Q,
            a ρ * (colHomCount (canonicalCol Q ρ) (fiberProduct G (canonicalCol Q σ)) : ℤ)))
        0) =
      a τ * (colHomCount (canonicalCol Q τ) G : ℤ) := by
  classical
  have h1 : ∀ σ : Fracture Q,
      (if σ ≤ τ then
        fractureMobius σ τ *
          (∑ ρ : Fracture Q,
            a ρ * (colHomCount (canonicalCol Q ρ) (fiberProduct G (canonicalCol Q σ)) : ℤ))
      else 0) =
        ∑ ρ : Fracture Q,
          if ρ ≤ σ ∧ σ ≤ τ then
            fractureMobius σ τ * (a ρ * (colHomCount (canonicalCol Q ρ) G : ℤ)) else 0 := by
    intro σ
    by_cases hστ : σ ≤ τ
    · simp only [hστ, and_true, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [colHomCount_fiberProduct_fracture]
      split_ifs <;> simp
    · simp only [hστ, and_false, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hinner : ∀ ρ : Fracture Q,
      (∑ σ : Fracture Q,
        if ρ ≤ σ ∧ σ ≤ τ then
          fractureMobius σ τ * (a ρ * (colHomCount (canonicalCol Q ρ) G : ℤ)) else 0) =
        if ρ = τ then a ρ * (colHomCount (canonicalCol Q ρ) G : ℤ) else 0 := by
    intro ρ
    by_cases hρτ : ρ ≤ τ
    · have h2 :
          (∑ σ : Fracture Q,
            if ρ ≤ σ ∧ σ ≤ τ then
              fractureMobius σ τ * (a ρ * (colHomCount (canonicalCol Q ρ) G : ℤ)) else 0) =
            (∑ σ : Fracture Q, if ρ ≤ σ ∧ σ ≤ τ then fractureMobius σ τ else 0) *
              (a ρ * (colHomCount (canonicalCol Q ρ) G : ℤ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring
      rw [h2, sum_fractureMobius_left ρ τ hρτ]
      split_ifs <;> ring
    · have hne : ρ ≠ τ := fun h => hρτ (h ▸ le_rfl)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hneg : ¬(ρ ≤ σ ∧ σ ≤ τ) := fun ⟨h1, h2⟩ => hρτ (h1.trans h2)
      simp only [hneg, ↓reduceIte]
  simp_rw [hinner]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro ρ _ hρτ; simp [hρτ]
  · intro h; exact absurd (Finset.mem_univ τ) h

/-- **Modulo-2 complexity monotonicity inversion**: if `a τ` is odd, then `#ColHom(Q ♯ τ, G)` mod 2
is the parity of the sum over `{σ ≤ τ | Odd (μ(σ, τ))}` of the oracle values
`L(G ×_Q (Q ♯ σ))` mod 2. -/
theorem fracture_lincomb_inversion_mod_two [Fintype V] {Q : SimpleGraph V}
    (G : QColouredGraph Q W) (a : Fracture Q → ℤ) (τ : Fracture Q) (ha : Odd (a τ)) :
    Odd (colHomCount (canonicalCol Q τ) G) ↔
      Odd (∑ σ : Fracture Q,
        @ite ℤ (σ ≤ τ ∧ Odd (fractureMobius σ τ))
          (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))
          (@ite ℤ (Odd (∑ ρ : Fracture Q,
              a ρ * (colHomCount (canonicalCol Q ρ) (fiberProduct G (canonicalCol Q σ)) : ℤ)))
            (Classical.propDecidable _) (1 : ℤ) 0)
          0) := by
  classical
  have hcast : ∀ z : ℤ, ((z : ZMod 2) = 1) ↔ Odd z := by
    intro z
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.intCast_eq_intCast_iff_dvd_sub]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨-k, by omega⟩
    · rintro ⟨k, rfl⟩; exact ⟨-k, by omega⟩
  have hnat : ∀ n : ℕ, ((n : ZMod 2) = 1) ↔ Odd n := fun n => by
    have h1 := hcast (n : ℤ)
    simp only [Int.cast_natCast, Int.odd_natCast] at h1
    exact h1
  have hzmod : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [← hnat, ← hcast]
  have ha1 : (a τ : ZMod 2) = 1 := (hcast _).mpr ha
  have hinv := congrArg (Int.cast (R := ZMod 2)) (fracture_lincomb_inversion G a τ)
  push_cast at hinv
  rw [ha1, one_mul] at hinv
  rw [← hinv]
  push_cast
  suffices hsum :
      (∑ σ : Fracture Q,
        if σ ≤ τ then
          (fractureMobius σ τ : ZMod 2) *
            ∑ ρ : Fracture Q,
              (a ρ : ZMod 2) *
                (colHomCount (canonicalCol Q ρ) (fiberProduct G (canonicalCol Q σ)) : ZMod 2)
        else 0) =
      ∑ σ : Fracture Q,
        if σ ≤ τ ∧ Odd (fractureMobius σ τ) then
          if Odd (∑ ρ : Fracture Q,
              a ρ * (colHomCount (canonicalCol Q ρ) (fiberProduct G (canonicalCol Q σ)) : ℤ))
          then (1 : ZMod 2) else 0
        else 0 by
    rw [hsum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hστ : σ ≤ τ
  · simp only [hστ, true_and, ↓reduceIte]
    by_cases hm : Odd (fractureMobius σ τ)
    · have hm1 : (fractureMobius σ τ : ZMod 2) = 1 := (hcast _).mpr hm
      simp only [hm, ↓reduceIte, hm1, one_mul]
      by_cases hL : Odd (∑ ρ : Fracture Q,
          a ρ * (colHomCount (canonicalCol Q ρ) (fiberProduct G (canonicalCol Q σ)) : ℤ))
      · have hL1 := (hcast _).mpr hL
        push_cast at hL1
        simp [hL, hL1]
      · have hL0 : ((∑ ρ : Fracture Q,
            a ρ * (colHomCount (canonicalCol Q ρ) (fiberProduct G (canonicalCol Q σ)) : ℤ) : ℤ) :
              ZMod 2) = 0 := by
          rcases hzmod _ with h0 | h1
          · exact h0
          · exact absurd ((hcast _).mp h1) hL
        push_cast at hL0
        simp [hL, hL0]
    · have hm0 : (fractureMobius σ τ : ZMod 2) = 0 := by
        rcases hzmod _ with h0 | h1
        · exact h0
        · exact absurd ((hcast _).mp h1) hm
      simp [hm, hm0]
  · simp [hστ]

end FiberProductMonotonicity

/-! ### Edge-Colour Inclusion-Exclusion (`lem:remove_edgecols`) -/

section InclusionExclusion

variable {V W C : Type*}

/-- Spanning subgraph of `G` retaining only edges whose colour under `γ` lies in `J ⊆ C`. -/
@[expose]
def edgeSubgraph (G : SimpleGraph W) (γ : G.edgeSet → C) (J : Finset C) : SimpleGraph W where
  Adj u v := ∃ h : G.Adj u v, γ ⟨s(u, v), h⟩ ∈ J
  symm := ⟨fun u v ⟨h, hmem⟩ => ⟨h.symm, by
    have heq : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [heq]⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

/-- Alternating sum over supersets `I ⊆ J ⊆ univ`: equals `1` if `I = univ` and `0` otherwise. -/
private theorem sum_powerset_neg_one_pow [Fintype C] [DecidableEq C] (I : Finset C) :
    ∑ J : Finset C, (if I ⊆ J then (-1 : ℤ) ^ (Fintype.card C - J.card) else 0) =
      if I = Finset.univ then 1 else 0 := by
  let comp := Finset.univ \ I
  have hbij :
      ∑ J : Finset C, (if I ⊆ J then (-1 : ℤ) ^ (Fintype.card C - J.card) else 0) =
        ∑ K ∈ comp.powerset, (-1 : ℤ) ^ (comp.card - K.card) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun J => J \ I) (fun K => I ∪ K) ?_ ?_ ?_ ?_ ?_
    · intro J _
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.subset_univ J) Subset.rfl
    · intro K _
      simp
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      exact Finset.union_sdiff_of_subset hJ
    · intro K hK
      rw [Finset.mem_powerset] at hK
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxn⟩
        · exact absurd hx hxn
        · exact hx
      · intro hx
        have hxc := hK hx
        simp only [comp, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxc
        exact ⟨Or.inr hx, hxc⟩
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      congr 1
      have hcardJ : J.card = I.card + (J \ I).card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hJ]
      have hcardC : Fintype.card C = I.card + comp.card := by
        rw [← Finset.card_univ, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ I)]
      omega
  rw [hbij]
  have hbinom :
      ∑ K ∈ comp.powerset, (-1 : ℤ) ^ (comp.card - K.card) =
        (1 + (-1 : ℤ)) ^ comp.card := by
    rw [add_pow]
    have hsum :
        ∑ K ∈ comp.powerset, (-1 : ℤ) ^ (comp.card - K.card) =
          ∑ m ∈ Finset.range (comp.card + 1),
            (comp.powersetCard m).card * (-1 : ℤ) ^ (comp.card - m) := by
      rw [Finset.sum_powerset]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc :
          ∑ t ∈ comp.powersetCard m, (-1 : ℤ) ^ (comp.card - t.card) =
            ∑ _t ∈ comp.powersetCard m, (-1 : ℤ) ^ (comp.card - m) :=
        Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_powersetCard.mp ht).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.card_powersetCard, one_pow, one_mul, mul_comm]
  rw [hbinom, add_neg_cancel]
  by_cases hI : I = Finset.univ
  · subst hI
    have hc : comp = ∅ := Finset.sdiff_self Finset.univ
    simp [hc]
  · have hc : comp.card ≠ 0 := by
      intro h0
      apply hI
      have hce : comp = ∅ := Finset.card_eq_zero.mp h0
      exact le_antisymm (Finset.subset_univ I) (Finset.sdiff_eq_empty_iff_subset.mp hce)
    simp [hI, zero_pow hc]

/-- Exact edge-colour inclusion-exclusion (`lem:remove_edgecols`): if `|E(H)| = |C|`, then
`#ColSub(H → (G, γ)) = ∑_{J ⊆ C} (-1)^{|C| - |J|} #Sub(H → G_J)`. -/
theorem colSubCount_eq_alt_sum [Finite V] [Finite W] [Fintype C]
    {H : SimpleGraph V} {G : SimpleGraph W} (γ : G.edgeSet → C)
    (hcard : Nat.card H.edgeSet = Fintype.card C) :
    (colSubCount H G γ : ℤ) =
      ∑ J : Finset C, (-1 : ℤ) ^ (Fintype.card C - J.card) *
        (subgraphCount H (edgeSubgraph G γ J) : ℤ) := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  let colSet : G.Subgraph → Finset C := fun S =>
    Finset.univ.image (fun e : S.edgeSet => γ ⟨e.1, S.edgeSet_subset e.2⟩)
  have hsub_eq : ∀ J : Finset C,
      subgraphCount H (edgeSubgraph G γ J) =
        (Finset.univ.filter (fun S : {S : G.Subgraph // Nonempty (S.coe ≃g H)} =>
          colSet S.1 ⊆ J)).card := by
    intro J
    simp only [subgraphCount_def]
    have hcard_fin :
        Nat.card {S : {S : G.Subgraph // Nonempty (S.coe ≃g H)} // colSet S.1 ⊆ J} =
        (Finset.univ.filter (fun S : {S : G.Subgraph // Nonempty (S.coe ≃g H)} =>
          colSet S.1 ⊆ J)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hcard_fin]
    refine Nat.card_congr
      { toFun := fun ⟨S, hS⟩ =>
          ⟨⟨{ verts := S.verts
              Adj := fun u v => S.Adj u v
              adj_sub := fun h => (S.adj_sub h).1
              edge_vert := S.edge_vert
              symm := S.symm }, hS⟩, by
            intro c hc
            simp only [colSet, Finset.mem_image, Finset.mem_univ, true_and] at hc
            rcases hc with ⟨⟨e, he⟩, rfl⟩
            induction e using Sym2.ind with
            | _ u v => exact (S.adj_sub he).2⟩
        invFun := fun ⟨⟨S, hS⟩, hmem⟩ =>
          ⟨{ verts := S.verts
             Adj := fun u v => S.Adj u v
             adj_sub := fun {u v} h => ⟨S.adj_sub h,
               hmem (Finset.mem_image.mpr ⟨⟨s(u, v), h⟩, Finset.mem_univ _, rfl⟩)⟩
             edge_vert := S.edge_vert
             symm := S.symm }, hS⟩
        left_inv := fun ⟨S, _⟩ => Subtype.ext (by ext <;> rfl)
        right_inv := fun ⟨⟨S, _⟩, _⟩ => Subtype.ext (Subtype.ext (by ext <;> rfl)) }
  have hcol_eq :
      colSubCount H G γ =
        (Finset.univ.filter (fun S : {S : G.Subgraph // Nonempty (S.coe ≃g H)} =>
          colSet S.1 = Finset.univ)).card := by
    simp only [colSubCount_def]
    have hbij_iff : ∀ S : {S : G.Subgraph // Nonempty (S.coe ≃g H)},
        Function.Bijective (fun e : S.1.edgeSet => γ ⟨e.1, S.1.edgeSet_subset e.2⟩) ↔
          colSet S.1 = Finset.univ := by
      intro ⟨S, hS⟩
      have hScard : Fintype.card S.edgeSet = Fintype.card C := by
        rw [← Nat.card_eq_fintype_card, ← hcard]
        let e1 : S.coe.edgeSet ≃ S.edgeSet :=
          { toFun := fun ⟨e, he⟩ => ⟨Sym2.map Subtype.val e, by
              induction e using Sym2.ind with
              | _ x y => exact he⟩
            invFun := fun ⟨e, he⟩ =>
              ⟨Sym2.pmap (fun w hw => ⟨w, hw⟩) e (fun w hw => by
                induction e using Sym2.ind with
                | _ x y =>
                  rcases Sym2.mem_iff.mp hw with rfl | rfl
                  · exact S.edge_vert he
                  · exact S.edge_vert he.symm), by
                induction e using Sym2.ind with
                | _ x y => exact he⟩
            left_inv := fun ⟨e, _⟩ => Subtype.ext (by
              induction e using Sym2.ind with
              | _ x y => rfl)
            right_inv := fun ⟨e, _⟩ => Subtype.ext (by
              induction e using Sym2.ind with
              | _ x y => rfl) }
        let iso := hS.some
        let e2 : S.coe.edgeSet ≃ H.edgeSet :=
          { toFun := fun ⟨e, he⟩ => ⟨Sym2.map iso e, by
              induction e using Sym2.ind with
              | _ x y => exact iso.map_rel_iff.mpr he⟩
            invFun := fun ⟨e, he⟩ => ⟨Sym2.map iso.symm e, by
              induction e using Sym2.ind with
              | _ x y => exact iso.symm.map_rel_iff.mpr he⟩
            left_inv := fun ⟨e, _⟩ => Subtype.ext (by
              induction e using Sym2.ind with
              | _ x y => simp)
            right_inv := fun ⟨e, _⟩ => Subtype.ext (by
              induction e using Sym2.ind with
              | _ x y => simp) }
        exact Nat.card_congr (e1.symm.trans e2)
      rw [Fintype.bijective_iff_surjective_and_card, and_iff_left hScard]
      constructor
      · intro hsurj
        ext c
        simp only [colSet, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hsurj c
      · intro heq c
        have hc : c ∈ colSet S := by rw [heq]; exact Finset.mem_univ c
        simp only [colSet, Finset.mem_image, Finset.mem_univ, true_and] at hc
        exact hc
    have hcard_fin :
        Nat.card {S : {S : G.Subgraph // Nonempty (S.coe ≃g H)} // colSet S.1 = Finset.univ} =
        (Finset.univ.filter (fun S : {S : G.Subgraph // Nonempty (S.coe ≃g H)} =>
          colSet S.1 = Finset.univ)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hcard_fin]
    refine Nat.card_congr
      { toFun := fun ⟨S, hS1, hS2⟩ => ⟨⟨S, hS1⟩, (hbij_iff ⟨S, hS1⟩).mp hS2⟩
        invFun := fun ⟨⟨S, hS1⟩, hmem⟩ => ⟨S, hS1, (hbij_iff ⟨S, hS1⟩).mpr hmem⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [hcol_eq]
  have hlhs :
      (((Finset.univ.filter (fun S : {S : G.Subgraph // Nonempty (S.coe ≃g H)} =>
        colSet S.1 = Finset.univ)).card : ℕ) : ℤ) =
        ∑ S : {S : G.Subgraph // Nonempty (S.coe ≃g H)},
          if colSet S.1 = Finset.univ then (1 : ℤ) else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have hrhs :
      (∑ J : Finset C, (-1 : ℤ) ^ (Fintype.card C - J.card) *
        (subgraphCount H (edgeSubgraph G γ J) : ℤ)) =
      ∑ J : Finset C, ∑ S : {S : G.Subgraph // Nonempty (S.coe ≃g H)},
        if colSet S.1 ⊆ J then (-1 : ℤ) ^ (Fintype.card C - J.card) else 0 := by
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hsub_eq J, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sum_powerset_neg_one_pow]

/-- Modulo-2 edge-colour inclusion-exclusion (`lem:remove_edgecols`): if `|E(H)| = |C|`, then
`#ColSub(H → (G, γ)) ≡ ∑_{J ⊆ C} #Sub(H → G_J) (mod 2)`. -/
theorem colSubCount_mod_two [Finite V] [Finite W] [Fintype C]
    {H : SimpleGraph V} {G : SimpleGraph W} (γ : G.edgeSet → C)
    (hcard : Nat.card H.edgeSet = Fintype.card C) :
    Odd (colSubCount H G γ) ↔
      Odd (∑ J : Finset C, subgraphCount H (edgeSubgraph G γ J)) := by
  classical
  have hnat : ∀ n : ℕ, ((n : ZMod 2) = 1) ↔ Odd n := fun n => by
    have h1 : ((n : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) ↔ (2 : ℤ) ∣ (1 - (n : ℤ)) :=
      ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) 1 2
    simp only [Int.cast_natCast, Int.cast_one] at h1
    rw [h1]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(-k).toNat, by omega⟩
    · rintro ⟨k, rfl⟩
      exact ⟨-(k : ℤ), by omega⟩
  rw [← hnat, ← hnat]
  have h := congrArg (Int.cast (R := ZMod 2)) (colSubCount_eq_alt_sum γ hcard)
  push_cast at h
  rw [h]
  push_cast
  suffices hsum :
      (∑ J : Finset C, (-1 : ZMod 2) ^ (Fintype.card C - J.card) *
        (subgraphCount H (edgeSubgraph G γ J) : ZMod 2)) =
      ∑ J : Finset C, (subgraphCount H (edgeSubgraph G γ J) : ZMod 2) by
    rw [hsum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hneg : ((-1 : ZMod 2)) = 1 := by decide
  rw [hneg, one_pow, one_mul]

end InclusionExclusion

end Papers.arxiv_2301_01696

