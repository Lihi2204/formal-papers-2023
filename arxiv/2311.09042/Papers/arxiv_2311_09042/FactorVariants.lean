module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Papers.arxiv_2311_09042.Defs

/-!
# Rainbow-Component Factors, Distance-$d$-Coloured Factors, and $1$-in-$3$ Hypergraph Colourings

Formalizes the edge-colouring and hypergraph-colouring predicates introduced in Sections 1 and 3 of
Čada, Furuya, Kimura, Ozeki, Purcell, and Yashima (`arXiv:2311.09042`), stated on canonical
`SimpleGraph`, `SimpleGraph.EdgeLabeling`, `SimpleGraph.lineGraph`, `SimpleGraph.graphPower`, and
`TauCeti.UniformHypergraph 3` carriers.

## Main declarations

- `Papers.arxiv_2311_09042.IsRainbowEdgeColoring`,
  `Papers.arxiv_2311_09042.IsRainbowComponentEdgeColoring`,
  `Papers.arxiv_2311_09042.IsRainbowComponentFFactor`,
  `Papers.arxiv_2311_09042.HasRainbowComponentFFactor`: rainbow edge-colourings and rainbow
  component $f$-factors (`rc-$f$-factors`).
- `Papers.arxiv_2311_09042.IsDistanceEdgeColoring`,
  `Papers.arxiv_2311_09042.isDistanceEdgeColoring_iff_coloring_lineGraph_graphPower`,
  `Papers.arxiv_2311_09042.isDistanceEdgeColoring_one_iff_isProperEdgeColoring`,
  `Papers.arxiv_2311_09042.IsDistanceColoredFFactor`,
  `Papers.arxiv_2311_09042.HasDistanceColoredFFactor`: distance-$d$-coloured graphs and
  distance-$d$-coloured $f$-factors (`d$d$c-$f$-factors`), together with proper vertex colouring
  equivalence on $(L(G))^d$ and agreement with proper edge-colouring at $d = 1$.
- `Papers.arxiv_2311_09042.IsRainbowComponentFFactor.isDistanceColoredFFactor`: every
  `rc-$f$-factor` is a distance-$d$-coloured $f$-factor for all $d \in \mathbb{N}$.
- `Papers.arxiv_2311_09042.IsOneInThreeColoring`,
  `Papers.arxiv_2311_09042.HasOneInThreeColoring`,
  `Papers.arxiv_2311_09042.hasOneInThreeColoring_iff_pmOne`: $1$-in-$3$-colourings of $3$-uniform
  hypergraphs (`TauCeti.UniformHypergraph 3 V`) in both Boolean and $\{-1, 1\}$ form.

## Source correspondence

- Section 1: definitions of rainbow edge-coloured graph, rainbow component
  $f$-factor, and distance-$d$-coloured graph (including $(L(G))^d$ vertex-colouring equivalence
  and $d = 1$ specialization).
- Section 3: problem definitions for `rc-fac`, `h-1-in-3-col`, `rc-$r$-fac`,
  and `d$d$c-$r$-fac`, plus the inclusion of `rc-$f$-factors` into distance-$d$-coloured
  $f$-factors.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset

/-! ### Section 1: Rainbow and Rainbow-Component $f$-Factors -/

section RainbowComponent

variable {V κ : Type*}

/-- An edge-coloured graph `(G, c)` is **rainbow** if every edge receives a distinct colour. -/
def IsRainbowEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling κ) : Prop :=
  Function.Injective c

/-- Definitional unfolding of `IsRainbowEdgeColoring`. -/
lemma isRainbowEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling κ) :
    IsRainbowEdgeColoring G c = Function.Injective c := by rfl

/-- Characterization of `IsRainbowEdgeColoring`. -/
@[simp, grind =]
theorem isRainbowEdgeColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling κ} :
    IsRainbowEdgeColoring G c ↔ ∀ e₁ e₂ : G.edgeSet, c e₁ = c e₂ → e₁ = e₂ := by rfl

/-- An edge-coloured graph `(F, c)` has **rainbow components** if on every connected component of
`F`, distinct edges receive distinct colours under `c`. -/
def IsRainbowComponentEdgeColoring (F : SimpleGraph V) (c : F.EdgeLabeling κ) : Prop :=
  ∀ C : F.ConnectedComponent,
    IsRainbowEdgeColoring (F.induce C.supp) (c.pullback (Embedding.induce C.supp).toHom)

/-- Definitional unfolding of `IsRainbowComponentEdgeColoring`. -/
lemma isRainbowComponentEdgeColoring_def (F : SimpleGraph V) (c : F.EdgeLabeling κ) :
    IsRainbowComponentEdgeColoring F c =
      ∀ C : F.ConnectedComponent,
        IsRainbowEdgeColoring (F.induce C.supp)
          (c.pullback (Embedding.induce C.supp).toHom) := by rfl

/-- Reachability characterization of `IsRainbowComponentEdgeColoring`: two edges lying in the same
connected component of `F` have equal colour only if they are the same edge. -/
theorem isRainbowComponentEdgeColoring_iff_reachable {F : SimpleGraph V} {c : F.EdgeLabeling κ} :
    IsRainbowComponentEdgeColoring F c ↔
      ∀ (e₁ e₂ : F.edgeSet),
        (∃ u ∈ e₁.1, ∃ v ∈ e₂.1, F.Reachable u v) → c e₁ = c e₂ → e₁ = e₂ := by
  constructor
  · intro hrc e₁ e₂ ⟨u, hu₁, v, hv₂, huv⟩ hceq
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hu₁
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv₂
    have he₁_adj : F.Adj u w₁ := by
      have hm := e₁.2; rw [hw₁] at hm; exact F.mem_edgeSet.mp hm
    have he₂_adj : F.Adj v w₂ := by
      have hm := e₂.2; rw [hw₂] at hm; exact F.mem_edgeSet.mp hm
    let C := F.connectedComponentMk u
    have huC : u ∈ C.supp := (ConnectedComponent.mem_supp_iff C u).mpr rfl
    have hw₁C : w₁ ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact he₁_adj.symm.reachable
    have hvC : v ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact huv.symm
    have hw₂C : w₂ ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact he₂_adj.symm.reachable.trans huv.symm
    let e₁' : (F.induce C.supp).edgeSet :=
      ⟨s(⟨u, huC⟩, ⟨w₁, hw₁C⟩), (F.induce C.supp).mem_edgeSet.mpr he₁_adj⟩
    let e₂' : (F.induce C.supp).edgeSet :=
      ⟨s(⟨v, hvC⟩, ⟨w₂, hw₂C⟩), (F.induce C.supp).mem_edgeSet.mpr he₂_adj⟩
    have he₁_val : Sym2.map Subtype.val e₁'.1 = e₁.1 := by simp [e₁', hw₁]
    have he₂_val : Sym2.map Subtype.val e₂'.1 = e₂.1 := by simp [e₂', hw₂]
    have hc₁ : c.pullback (Embedding.induce C.supp).toHom e₁' = c e₁ := by
      change c ⟨Sym2.map Subtype.val e₁'.1, _⟩ = c e₁
      congr 1; exact Subtype.ext he₁_val
    have hc₂ : c.pullback (Embedding.induce C.supp).toHom e₂' = c e₂ := by
      change c ⟨Sym2.map Subtype.val e₂'.1, _⟩ = c e₂
      congr 1; exact Subtype.ext he₂_val
    have heq' := hrc C (hc₁.trans (hceq.trans hc₂.symm))
    have hmap : Sym2.map Subtype.val e₁'.1 = Sym2.map Subtype.val e₂'.1 :=
      congrArg (fun x ↦ Sym2.map Subtype.val x.1) heq'
    exact Subtype.ext (he₁_val.symm.trans (hmap.trans he₂_val))
  · intro hreach C e₁ e₂ hceq
    rcases e₁ with ⟨s₁, hs₁⟩
    rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction s₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hadj₁ : F.Adj x₁.1 y₁.1 := (F.induce C.supp).mem_edgeSet.mp hs₁
        have hadj₂ : F.Adj x₂.1 y₂.1 := (F.induce C.supp).mem_edgeSet.mp hs₂
        have hx₁C := (ConnectedComponent.mem_supp_iff C x₁.1).mp x₁.2
        have hx₂C := (ConnectedComponent.mem_supp_iff C x₂.1).mp x₂.2
        have hr : F.Reachable x₁.1 x₂.1 :=
          ConnectedComponent.eq.mp (hx₁C.trans hx₂C.symm)
        let f₁ : F.edgeSet := ⟨s(x₁.1, y₁.1), F.mem_edgeSet.mpr hadj₁⟩
        let f₂ : F.edgeSet := ⟨s(x₂.1, y₂.1), F.mem_edgeSet.mpr hadj₂⟩
        have hf_eq : f₁ = f₂ :=
          hreach f₁ f₂ ⟨x₁.1, Sym2.mem_mk_left _ _, x₂.1, Sym2.mem_mk_left _ _, hr⟩ hceq
        have hs_val : s(x₁.1, y₁.1) = s(x₂.1, y₂.1) := congrArg Subtype.val hf_eq
        apply Subtype.ext
        rcases Sym2.eq_iff.mp hs_val with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩)

/-- A spanning subgraph `F` of `(G, c)` is a **rainbow component `f`-factor** (`rc-$f$-factor`) if
`F` is an `f`-factor of `G` and every connected component of `F` is rainbow under `c`. -/
def IsRainbowComponentFFactor (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (F : SimpleGraph V) : Prop :=
  ∃ hF : IsFFactor G f F, IsRainbowComponentEdgeColoring F (restrictEdgeLabeling hF.1 c)

/-- Definitional unfolding of `IsRainbowComponentFFactor`. -/
lemma isRainbowComponentFFactor_def (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (F : SimpleGraph V) :
    IsRainbowComponentFFactor G c f F =
      ∃ hF : IsFFactor G f F,
        IsRainbowComponentEdgeColoring F (restrictEdgeLabeling hF.1 c) := by rfl

/-- `(G, c)` **has a rainbow component `f`-factor** if some spanning subgraph `F` satisfies
`IsRainbowComponentFFactor G c f F`. -/
def HasRainbowComponentFFactor (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) : Prop :=
  ∃ F : SimpleGraph V, IsRainbowComponentFFactor G c f F

/-- Definitional unfolding of `HasRainbowComponentFFactor`. -/
lemma hasRainbowComponentFFactor_def (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) :
    HasRainbowComponentFFactor G c f =
      ∃ F : SimpleGraph V, IsRainbowComponentFFactor G c f F := by rfl

end RainbowComponent

/-! ### Section 2: Distance-$d$-Coloured Graphs and Distance-$d$-Coloured $f$-Factors -/

section DistanceColoring

variable {V κ : Type*}

/-- An edge-coloured graph `(G, c)` is **distance-`d`-coloured** if `c` defines a proper vertex
colouring of the `d`-th power `(G.lineGraph).graphPower d` of the line graph of `G`. -/
def IsDistanceEdgeColoring (G : SimpleGraph V) (d : ℕ) (c : G.EdgeLabeling κ) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, (G.lineGraph.graphPower d).Adj e₁ e₂ → c e₁ ≠ c e₂

/-- Definitional unfolding of `IsDistanceEdgeColoring`. -/
lemma isDistanceEdgeColoring_def (G : SimpleGraph V) (d : ℕ) (c : G.EdgeLabeling κ) :
    IsDistanceEdgeColoring G d c =
      (∀ ⦃e₁ e₂ : G.edgeSet⦄, (G.lineGraph.graphPower d).Adj e₁ e₂ → c e₁ ≠ c e₂) := by rfl

/-- Characterization of `IsDistanceEdgeColoring` as a proper vertex colouring of `(L(G))^d`. -/
theorem isDistanceEdgeColoring_iff_coloring_lineGraph_graphPower {G : SimpleGraph V} {d : ℕ}
    {c : G.EdgeLabeling κ} :
    IsDistanceEdgeColoring G d c ↔
      ∃ C : (G.lineGraph.graphPower d).Coloring κ, ∀ e : G.edgeSet, C e = c e :=
  ⟨fun h ↦ ⟨Coloring.mk c fun {_ _} hadj ↦ h hadj, fun _ ↦ rfl⟩,
    fun ⟨C, hC⟩ e₁ e₂ hadj ↦ by rw [← hC e₁, ← hC e₂]; exact C.valid hadj⟩

/-- Distance-`1`-colouring coincides with proper edge-colouring (`G.IsProperEdgeColoring c`). -/
@[simp]
theorem isDistanceEdgeColoring_one_iff_isProperEdgeColoring {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} :
    IsDistanceEdgeColoring G 1 c ↔ G.IsProperEdgeColoring c := by
  rw [isDistanceEdgeColoring_def, SimpleGraph.graphPower_one, SimpleGraph.isProperEdgeColoring_iff]

/-- Monotonicity of `IsDistanceEdgeColoring` in the distance parameter: if `d₁ ≤ d₂`, every
distance-`d₂`-colouring is also a distance-`d₁`-colouring. -/
theorem IsDistanceEdgeColoring.anti_dist {G : SimpleGraph V} {d₁ d₂ : ℕ} {c : G.EdgeLabeling κ}
    (hd : d₁ ≤ d₂) (hc : IsDistanceEdgeColoring G d₂ c) :
    IsDistanceEdgeColoring G d₁ c := by
  intro e₁ e₂ hadj
  rw [SimpleGraph.graphPower_adj] at hadj
  exact hc (SimpleGraph.graphPower_adj.mpr ⟨hadj.1, hadj.2.trans (ENat.natCast_le_natCast.mpr hd)⟩)

/-- Every rainbow-component edge-colouring is distance-`d`-coloured for every `d : ℕ`. -/
theorem IsRainbowComponentEdgeColoring.isDistanceEdgeColoring {F : SimpleGraph V}
    {c : F.EdgeLabeling κ} (hrc : IsRainbowComponentEdgeColoring F c) (d : ℕ) :
    IsDistanceEdgeColoring F d c := by
  rw [isRainbowComponentEdgeColoring_iff_reachable] at hrc
  intro e₁ e₂ hadj hceq
  rw [SimpleGraph.graphPower_adj] at hadj
  have hreachL : F.lineGraph.Reachable e₁ e₂ := by
    by_contra hnr
    have htop : F.lineGraph.edist e₁ e₂ = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable hnr
    rw [htop] at hadj
    exact ENat.natCast_ne_top d (top_le_iff.mp hadj.2)
  have hreachV : ∀ {a b : F.edgeSet}, F.lineGraph.Walk a b →
      ∃ u ∈ a.1, ∃ v ∈ b.1, F.Reachable u v := by
    intro a b p
    induction p with
    | @nil a =>
      rcases a with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ x y => exact ⟨x, Sym2.mem_mk_left x y, x, Sym2.mem_mk_left x y, Reachable.refl x⟩
    | @cons a m b ham p ih =>
      obtain ⟨u_m, hum, v_b, hvb, hm_reach⟩ := ih
      obtain ⟨_, w, hwa, hwm⟩ := lineGraph_adj_iff_exists.mp ham
      by_cases hwu : w = u_m
      · subst hwu
        exact ⟨w, hwa, v_b, hvb, hm_reach⟩
      · obtain ⟨z, hz_eq⟩ := Sym2.mem_iff_exists.mp hwm
        have hzu : u_m = z := by
          have hmem := hum; rw [hz_eq] at hmem
          exact (Sym2.mem_iff.mp hmem).resolve_left (Ne.symm hwu)
        subst hzu
        have hadj_wu : F.Adj w u_m := F.mem_edgeSet.mp (hz_eq ▸ m.2)
        exact ⟨w, hwa, v_b, hvb, hadj_wu.reachable.trans hm_reach⟩
  exact hadj.1 (hrc e₁ e₂ (hreachV hreachL.some) hceq)

/-- A spanning subgraph `F` of `(G, c)` is a **distance-`d`-coloured `f`-factor** if `F` is an
`f`-factor of `G` and the restricted edge-colouring on `F` is distance-`d`-coloured. -/
def IsDistanceColoredFFactor (G : SimpleGraph V) (d : ℕ) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (F : SimpleGraph V) : Prop :=
  ∃ hF : IsFFactor G f F, IsDistanceEdgeColoring F d (restrictEdgeLabeling hF.1 c)

/-- Definitional unfolding of `IsDistanceColoredFFactor`. -/
lemma isDistanceColoredFFactor_def (G : SimpleGraph V) (d : ℕ) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (F : SimpleGraph V) :
    IsDistanceColoredFFactor G d c f F =
      ∃ hF : IsFFactor G f F, IsDistanceEdgeColoring F d (restrictEdgeLabeling hF.1 c) := by rfl

/-- `(G, c)` **has a distance-`d`-coloured `f`-factor** if some spanning subgraph `F` satisfies
`IsDistanceColoredFFactor G d c f F`. -/
def HasDistanceColoredFFactor (G : SimpleGraph V) (d : ℕ) (c : G.EdgeLabeling κ) (f : V → ℕ) :
    Prop :=
  ∃ F : SimpleGraph V, IsDistanceColoredFFactor G d c f F

/-- Definitional unfolding of `HasDistanceColoredFFactor`. -/
lemma hasDistanceColoredFFactor_def (G : SimpleGraph V) (d : ℕ) (c : G.EdgeLabeling κ)
    (f : V → ℕ) :
    HasDistanceColoredFFactor G d c f =
      ∃ F : SimpleGraph V, IsDistanceColoredFFactor G d c f F := by rfl

/-- Every rainbow component `f`-factor is a distance-`d`-coloured `f`-factor for every `d : ℕ`. -/
theorem IsRainbowComponentFFactor.isDistanceColoredFFactor {G F : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (h : IsRainbowComponentFFactor G c f F) (d : ℕ) :
    IsDistanceColoredFFactor G d c f F :=
  let ⟨hF, hrc⟩ := h; ⟨hF, hrc.isDistanceEdgeColoring d⟩

/-- Every rainbow component `f`-factor is a properly coloured `f`-factor. -/
theorem IsRainbowComponentFFactor.isProperlyColoredFFactor {G F : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (h : IsRainbowComponentFFactor G c f F) :
    IsProperlyColoredFFactor G c f F := by
  obtain ⟨hF, hd⟩ := h.isDistanceColoredFFactor 1
  exact isProperlyColoredFFactor_iff_isProperEdgeColoring.mpr
    ⟨hF, isDistanceEdgeColoring_one_iff_isProperEdgeColoring.mp hd⟩

end DistanceColoring

/-! ### Section 3: $1$-in-$3$-Colourings of $3$-Uniform Hypergraphs -/

section HypergraphOneInThree

variable {V : Type*}

/-- A Boolean vertex assignment `φ : V → Bool` is a **`1`-in-`3`-colouring** of a `3`-uniform
hypergraph `H` (`TauCeti.UniformHypergraph 3 V`) if every hyperedge of `H` contains a unique vertex
`v` with `φ v = true`. -/
def IsOneInThreeColoring (H : TauCeti.UniformHypergraph 3 V) (φ : V → Bool) : Prop :=
  ∀ e ∈ H.edges, (e.filter fun v ↦ φ v).card = 1

/-- Definitional unfolding of `IsOneInThreeColoring`. -/
lemma isOneInThreeColoring_def (H : TauCeti.UniformHypergraph 3 V) (φ : V → Bool) :
    IsOneInThreeColoring H φ = ∀ e ∈ H.edges, (e.filter fun v ↦ φ v).card = 1 := by rfl

/-- Characterization of `IsOneInThreeColoring` via unique existence `∃! v ∈ e, φ v = true`. -/
theorem isOneInThreeColoring_iff_existsUnique {H : TauCeti.UniformHypergraph 3 V}
    {φ : V → Bool} :
    IsOneInThreeColoring H φ ↔ ∀ e ∈ H.edges, ∃! v, v ∈ e ∧ φ v = true := by
  refine forall₂_congr fun e _ ↦ ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : a ∈ e ∧ φ a = true := Finset.mem_filter.mp (ha.symm ▸ Finset.mem_singleton_self a)
    refine ⟨a, hmem, fun b hb ↦ ?_⟩
    have hb' : b ∈ ({a} : Finset V) := ha ▸ Finset.mem_filter.mpr hb
    exact Finset.mem_singleton.mp hb'
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, Finset.ext fun b ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hb ↦ huniq b hb, fun hba ↦ hba ▸ ha⟩

/-- A `3`-uniform hypergraph `H` **has a `1`-in-`3`-colouring** if there exists `φ : V → Bool`
satisfying `IsOneInThreeColoring H φ`. -/
def HasOneInThreeColoring (H : TauCeti.UniformHypergraph 3 V) : Prop :=
  ∃ φ : V → Bool, IsOneInThreeColoring H φ

/-- Definitional unfolding of `HasOneInThreeColoring`. -/
lemma hasOneInThreeColoring_def (H : TauCeti.UniformHypergraph 3 V) :
    HasOneInThreeColoring H = ∃ φ : V → Bool, IsOneInThreeColoring H φ := by rfl

/-- Equivalence between Boolean `HasOneInThreeColoring` and the paper's `φ : V → {-1, 1}`
formulation (`φ(v) ∈ {-1, 1}` with a unique vertex `v ∈ e` having `φ(v) = 1` in each hyperedge). -/
theorem hasOneInThreeColoring_iff_pmOne (H : TauCeti.UniformHypergraph 3 V) :
    HasOneInThreeColoring H ↔
      ∃ φ : V → ℤ, (∀ v, φ v = -1 ∨ φ v = 1) ∧ ∀ e ∈ H.edges, ∃! v, v ∈ e ∧ φ v = 1 := by
  simp_rw [HasOneInThreeColoring, isOneInThreeColoring_iff_existsUnique]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun v ↦ if φ v then 1 else -1, fun v ↦ by cases φ v <;> simp, fun e he ↦ ?_⟩
    obtain ⟨a, ha, huniq⟩ := hφ e he
    refine ⟨a, ⟨ha.1, by simp [ha.2]⟩, fun b ⟨hb, hbv⟩ ↦ huniq b ⟨hb, ?_⟩⟩
    cases h : φ b <;> simp_all
  · rintro ⟨φ, hpm, hφ⟩
    refine ⟨fun v ↦ decide (φ v = 1), fun e he ↦ ?_⟩
    obtain ⟨a, ha, huniq⟩ := hφ e he
    exact ⟨a, ⟨ha.1, decide_eq_true ha.2⟩,
      fun b ⟨hb, hbv⟩ ↦ huniq b ⟨hb, of_decide_eq_true hbv⟩⟩

end HypergraphOneInThree

/-! ### Section 4: Concrete Witnesses (`fig:Gfc` and Monochromatic $K_3$) -/

section Witness

private def figGfcAdj (u v : Fin 5) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && (b == 1 || b == 2 || b == 3 || b == 4)) ||
  (a == 1 && (b == 2 || b == 4)) ||
  (a == 2 && b == 3) ||
  (a == 3 && b == 4)

/-- The 5-vertex graph from Figure 1 (`fig:Gfc`): a `4`-cycle `1-2-3-4-1` joined to a hub `0`. -/
private def figGfcGraph : SimpleGraph (Fin 5) where
  Adj u v := figGfcAdj u v = true
  symm.symm u v h := by
    dsimp only [figGfcAdj] at h ⊢
    rw [Nat.min_comm, Nat.max_comm]
    exact h
  loopless.irrefl u h := by fin_cases u <;> revert h <;> decide

private instance : DecidableRel figGfcGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (figGfcAdj u v = true))

/-- The 3-edge-colouring of `figGfcGraph` (`0` = green, `1` = orange, `2` = blue). -/
private def figGfcColoring : figGfcGraph.EdgeLabeling (Fin 3) := fun e ↦
  if e.1 = s(0, 1) ∨ e.1 = s(0, 4) ∨ e.1 = s(2, 3) then 0
  else if e.1 = s(0, 2) ∨ e.1 = s(0, 3) ∨ e.1 = s(1, 4) then 1
  else 2

/-- Target degree function `f = (2, 1, 1, 1, 1)` from Figure 1 (`fig:Gfc`). -/
private def figGfcTarget : Fin 5 → ℕ
  | 0 => 2
  | 1 | 2 | 3 | 4 => 1

private def figGfcFactorAdj (u v : Fin 5) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && (b == 1 || b == 2)) || (a == 3 && b == 4)

/-- Explicit properly coloured `f`-factor `{0-1 (green), 0-2 (orange), 3-4 (blue)}` of
`figGfcGraph`. -/
private def figGfcFactor : SimpleGraph (Fin 5) where
  Adj u v := figGfcFactorAdj u v = true
  symm.symm u v h := by
    dsimp only [figGfcFactorAdj] at h ⊢
    rw [Nat.min_comm, Nat.max_comm]
    exact h
  loopless.irrefl u h := by fin_cases u <;> revert h <;> decide

private instance : DecidableRel figGfcFactor.Adj := fun u v ↦
  inferInstanceAs (Decidable (figGfcFactorAdj u v = true))

/-- Non-vacuity witness: `figGfcGraph` with `figGfcColoring` admits a properly coloured
`(2, 1, 1, 1, 1)`-factor. -/
theorem exists_hasProperlyColoredFFactor_witness :
    ∃ (G : SimpleGraph (Fin 5)) (c : G.EdgeLabeling (Fin 3)) (f : Fin 5 → ℕ),
      HasProperlyColoredFFactor G c f := by
  refine ⟨figGfcGraph, figGfcColoring, figGfcTarget, figGfcFactor, ?_, ?_⟩
  · rw [isFFactor_iff_degree]
    refine ⟨?_, ?_⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;> revert huv <;> decide
    · intro v
      fin_cases v <;> decide
  · intro v w₁ w₂ h₁ h₂ _ _ heq
    fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;>
      revert h₁ h₂ heq <;>
      simp [figGfcFactor, figGfcFactorAdj, figGfcColoring]

/-- Negative witness: a monochromatic `K_3` admits a `2`-factor (`K_3` itself) but no properly
coloured `2`-factor. -/
theorem exists_hasFFactor_not_hasProperlyColoredFFactor_witness :
    ∃ (G : SimpleGraph (Fin 3)) (c : G.EdgeLabeling (Fin 1)) (f : Fin 3 → ℕ),
      HasFFactor G f ∧ ¬ HasProperlyColoredFFactor G c f := by
  let c0 : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 1) := fun _ ↦ 0
  refine ⟨⊤, c0, fun _ ↦ 2, ?_, ?_⟩
  · refine ⟨⊤, isFFactor_iff_degree.mpr ⟨le_rfl, fun v ↦ ?_⟩⟩
    fin_cases v <;> decide
  · rintro ⟨F, hF⟩
    have hle := le_colorDegree_of_isProperlyColoredFFactor hF 0
    have hcd : colorDegree (⊤ : SimpleGraph (Fin 3)) c0 0 ≤ 1 := by
      rw [colorDegree_def]
      exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
    omega

end Witness

end Papers.arxiv_2311_09042
