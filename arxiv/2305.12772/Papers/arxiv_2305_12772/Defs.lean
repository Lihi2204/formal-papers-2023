module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

/-!
# Colouring Templates, Gallai Templates, Minimum Positive Degree, and One-Cuts

Foundational definitions and basic API for `arXiv:2305.12772`, proved under standard Lean axioms:

1. **Colouring templates (`ColouringTemplate`, `ColouringTemplate.triple`,
   `ColouringTemplate.induce`, `ColouringTemplate.ofEdgeLabeling`)**: $r$-tuples
   `Fin r → SimpleGraph V` on a common vertex type `V`, symmetric colour swaps `swap23` / `swap13`,
   induced subtemplates `induce`, and the canonical embedding of disjoint edge colourings
   `SimpleGraph.EdgeLabeling`.
2. **Coloured and rainbow subgraphs (`ColouringTemplate.ContainsColoured`,
   `ColouringTemplate.ContainsRainbow`, `ColouringTemplate.ContainsRainbowTriangle`,
   `ColouringTemplate.IsGallai`, `ColouringTemplate.IsRainbowEdge`,
   `ColouringTemplate.IsBichromaticEdge`)**: subgraph containment via injective vertex maps,
   rainbow triangle characterization `containsRainbowTriangle_three_iff`, Gallai template
   neighborhood disjointness API, rainbow edges, and bi-chromatic edges.
3. **Minimum positive degree (`minPosDegree`)**: $\delta^+(G)$, the minimum degree over all
   non-isolated vertices of `G`, with positivity and attainment lemmas.
4. **One-cuts (`ColouringTemplate.IsOneCut`, `ColouringTemplate.IsNontrivialOneCut`)**:
   bipartitions with no crossing edges in colours $2$ or $3$.
5. **Forcing predicates (`ForcingMinDegreeBound`, `IsMinDegreeForcingTriple`)**: inductive
   formulation of the main minimum-degree bound and the Section 3 asymptotic forcing-triple
   property.

## Main declarations

* `Papers.arxiv_2305_12772.ColouringTemplate`
* `Papers.arxiv_2305_12772.ColouringTemplate.ContainsColoured`
* `Papers.arxiv_2305_12772.ColouringTemplate.ContainsRainbow`
* `Papers.arxiv_2305_12772.ColouringTemplate.ContainsRainbowTriangle`
* `Papers.arxiv_2305_12772.ColouringTemplate.IsGallai`
* `Papers.arxiv_2305_12772.ColouringTemplate.IsRainbowEdge`
* `Papers.arxiv_2305_12772.ColouringTemplate.IsBichromaticEdge`
* `Papers.arxiv_2305_12772.IsGallaiEdgeLabeling`
* `Papers.arxiv_2305_12772.minPosDegree`
* `Papers.arxiv_2305_12772.ColouringTemplate.IsOneCut`
* `Papers.arxiv_2305_12772.ColouringTemplate.IsNontrivialOneCut`
* `Papers.arxiv_2305_12772.ForcingMinDegreeBound`
* `Papers.arxiv_2305_12772.IsMinDegreeForcingTriple`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`):
  - Definition : `ColouringTemplate`, `ColouringTemplate.ofEdgeLabeling`.
  - Section 1 coloured and rainbow subgraphs: `ColouringTemplate.ContainsColoured`,
    `ColouringTemplate.ContainsRainbow`, `ColouringTemplate.ContainsRainbowTriangle`,
    `ColouringTemplate.IsGallai`, `IsGallaiEdgeLabeling`.
  - Section 1.1 (`Notation`): `ColouringTemplate.IsRainbowEdge`,
    `ColouringTemplate.IsBichromaticEdge`.
  - Section 2.2 ($1$-cut definition and $\delta^+$): `ColouringTemplate.IsOneCut`,
    `ColouringTemplate.IsNontrivialOneCut`, `minPosDegree`.
  - Section 3 (`Concluding remarks`): `IsMinDegreeForcingTriple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u v

/-! ### 1. Colouring Templates and Triples -/

/-- An $r$-colouring template on vertex type `V` is an $r$-tuple of simple graphs on `V`. -/
structure ColouringTemplate (V : Type u) (r : ℕ) : Type u where
  /-- The underlying `r`-tuple of colour-class graphs. -/
  graph : Fin r → SimpleGraph V

namespace ColouringTemplate

/-- Coercion of an $r$-colouring template to its underlying family `Fin r → SimpleGraph V`. -/
instance instCoeFun {V : Type u} {r : ℕ} :
    CoeFun (ColouringTemplate V r) (fun _ ↦ Fin r → SimpleGraph V) where
  coe G := G.graph

/-- Extensionality characterization for colouring templates. -/
@[ext]
theorem ext {V : Type u} {r : ℕ} {G H : ColouringTemplate V r}
    (h : ∀ i : Fin r, G i = H i) : G = H := by
  cases G
  cases H
  congr 1
  exact funext h

/-- Construct a colouring template from a function `Fin r → SimpleGraph V`. -/
def ofFun {V : Type u} {r : ℕ} (f : Fin r → SimpleGraph V) : ColouringTemplate V r :=
  ⟨f⟩

/-- Definitional characterization of `ColouringTemplate.ofFun`. -/
lemma ofFun_def {V : Type u} {r : ℕ} (f : Fin r → SimpleGraph V) :
    ofFun f = ⟨f⟩ := by
  rfl

@[simp, grind =]
lemma ofFun_apply {V : Type u} {r : ℕ} (f : Fin r → SimpleGraph V) (i : Fin r) :
    ofFun f i = f i := by
  rfl

/-- Bundle three simple graphs `G₁`, `G₂`, `G₃` on `V` as a `3`-colouring template. -/
def triple {V : Type u} (G₁ G₂ G₃ : SimpleGraph V) : ColouringTemplate V 3 :=
  ⟨fun i ↦ match i with | 0 => G₁ | 1 => G₂ | 2 => G₃⟩

/-- Definitional characterization of `ColouringTemplate.triple`. -/
lemma triple_def {V : Type u} (G₁ G₂ G₃ : SimpleGraph V) (i : Fin 3) :
    triple G₁ G₂ G₃ i = match i with | 0 => G₁ | 1 => G₂ | 2 => G₃ := by
  rfl

@[simp, grind =]
lemma triple_zero {V : Type u} (G₁ G₂ G₃ : SimpleGraph V) :
    triple G₁ G₂ G₃ 0 = G₁ := by
  rfl

@[simp, grind =]
lemma triple_one {V : Type u} (G₁ G₂ G₃ : SimpleGraph V) :
    triple G₁ G₂ G₃ 1 = G₂ := by
  rfl

@[simp, grind =]
lemma triple_two {V : Type u} (G₁ G₂ G₃ : SimpleGraph V) :
    triple G₁ G₂ G₃ 2 = G₃ := by
  rfl

/-- Adjacency characterization for coordinates of `ColouringTemplate.triple`. -/
lemma triple_adj_iff {V : Type u} (G₁ G₂ G₃ : SimpleGraph V) (i : Fin 3) (u v : V) :
    (triple G₁ G₂ G₃ i).Adj u v ↔
      (i = 0 ∧ G₁.Adj u v) ∨ (i = 1 ∧ G₂.Adj u v) ∨ (i = 2 ∧ G₃.Adj u v) := by
  fin_cases i <;> simp

/-- Decidability of adjacency for every colour class of `ColouringTemplate.triple`. -/
instance instDecidableRelTriple {V : Type u} (G₁ G₂ G₃ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj] (i : Fin 3) :
    DecidableRel (triple G₁ G₂ G₃ i).Adj :=
  match i with
  | 0 => by simpa only [triple_zero] using ‹DecidableRel G₁.Adj›
  | 1 => by simpa only [triple_one] using ‹DecidableRel G₂.Adj›
  | 2 => by simpa only [triple_two] using ‹DecidableRel G₃.Adj›

/-- Swap colours `2` and `3` (indices `1` and `2`) in a `3`-colouring template. -/
def swap23 {V : Type u} (G : ColouringTemplate V 3) : ColouringTemplate V 3 :=
  triple (G 0) (G 2) (G 1)

/-- Definitional equation for `ColouringTemplate.swap23`. -/
lemma swap23_def {V : Type u} (G : ColouringTemplate V 3) :
    G.swap23 = triple (G 0) (G 2) (G 1) := by
  rfl

@[simp, grind =]
lemma swap23_zero {V : Type u} (G : ColouringTemplate V 3) :
    G.swap23 0 = G 0 := by
  simp [swap23_def]

@[simp, grind =]
lemma swap23_one {V : Type u} (G : ColouringTemplate V 3) :
    G.swap23 1 = G 2 := by
  simp [swap23_def]

@[simp, grind =]
lemma swap23_two {V : Type u} (G : ColouringTemplate V 3) :
    G.swap23 2 = G 1 := by
  simp [swap23_def]

/-- Applying `swap23` twice returns the original template. -/
@[simp]
lemma swap23_swap23 {V : Type u} (G : ColouringTemplate V 3) :
    G.swap23.swap23 = G := by
  ext i
  fin_cases i <;> simp

/-- Swap colours `1` and `3` (indices `0` and `2`) in a `3`-colouring template. -/
def swap13 {V : Type u} (G : ColouringTemplate V 3) : ColouringTemplate V 3 :=
  triple (G 2) (G 1) (G 0)

/-- Definitional equation for `ColouringTemplate.swap13`. -/
lemma swap13_def {V : Type u} (G : ColouringTemplate V 3) :
    G.swap13 = triple (G 2) (G 1) (G 0) := by
  rfl

@[simp, grind =]
lemma swap13_zero {V : Type u} (G : ColouringTemplate V 3) :
    G.swap13 0 = G 2 := by
  simp [swap13_def]

@[simp, grind =]
lemma swap13_one {V : Type u} (G : ColouringTemplate V 3) :
    G.swap13 1 = G 1 := by
  simp [swap13_def]

@[simp, grind =]
lemma swap13_two {V : Type u} (G : ColouringTemplate V 3) :
    G.swap13 2 = G 0 := by
  simp [swap13_def]

/-- Applying `swap13` twice returns the original template. -/
@[simp]
lemma swap13_swap13 {V : Type u} (G : ColouringTemplate V 3) :
    G.swap13.swap13 = G := by
  ext i
  fin_cases i <;> simp

/-- Decidability of adjacency for `ColouringTemplate.swap23`. -/
instance instDecidableRelSwap23 {V : Type u} (G : ColouringTemplate V 3)
    [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj] (i : Fin 3) :
    DecidableRel (G.swap23 i).Adj :=
  match i with
  | 0 => by simpa only [swap23_zero] using ‹DecidableRel (G 0).Adj›
  | 1 => by simpa only [swap23_one] using ‹DecidableRel (G 2).Adj›
  | 2 => by simpa only [swap23_two] using ‹DecidableRel (G 1).Adj›

/-- Decidability of adjacency for `ColouringTemplate.swap13`. -/
instance instDecidableRelSwap13 {V : Type u} (G : ColouringTemplate V 3)
    [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj] (i : Fin 3) :
    DecidableRel (G.swap13 i).Adj :=
  match i with
  | 0 => by simpa only [swap13_zero] using ‹DecidableRel (G 2).Adj›
  | 1 => by simpa only [swap13_one] using ‹DecidableRel (G 1).Adj›
  | 2 => by simpa only [swap13_two] using ‹DecidableRel (G 0).Adj›

/-- Restriction of an $r$-colouring template to the vertices in a subset `A`. -/
def induce {V : Type u} {r : ℕ} (G : ColouringTemplate V r) (A : Set V) :
    ColouringTemplate A r :=
  ⟨fun i ↦ (G i).induce A⟩

/-- Definitional characterization of `ColouringTemplate.induce`. -/
lemma induce_def {V : Type u} {r : ℕ} (G : ColouringTemplate V r) (A : Set V) (i : Fin r) :
    (G.induce A) i = (G i).induce A := by
  rfl

@[simp, grind =]
lemma induce_apply {V : Type u} {r : ℕ} (G : ColouringTemplate V r) (A : Set V)
    (i : Fin r) :
    (G.induce A) i = (G i).induce A := by
  rfl

/-- Adjacency in an induced colouring template. -/
lemma induce_adj {V : Type u} {r : ℕ} (G : ColouringTemplate V r) (A : Set V)
    (i : Fin r) (u v : A) :
    ((G.induce A) i).Adj u v ↔ (G i).Adj u v := by
  simp [induce_apply]

/-- Decidability of adjacency in `ColouringTemplate.induce`. -/
instance instDecidableRelInduce {V : Type u} {r : ℕ} (G : ColouringTemplate V r)
    (A : Set V) (i : Fin r) [DecidableRel (G i).Adj] :
    DecidableRel ((G.induce A) i).Adj := by
  simpa only [induce_apply] using (inferInstance : DecidableRel ((G i).induce A).Adj)

/-- An $r$-edge-labelled simple graph viewed as an $r$-colouring template with edge-disjoint
colour classes. -/
def ofEdgeLabeling {W : Type u} {H : SimpleGraph W} {r : ℕ}
    (c : H.EdgeLabeling (Fin r)) : ColouringTemplate W r :=
  ⟨fun i ↦ c.labelGraph i⟩

/-- Definitional equation for `ColouringTemplate.ofEdgeLabeling`. -/
lemma ofEdgeLabeling_def {W : Type u} {H : SimpleGraph W} {r : ℕ}
    (c : H.EdgeLabeling (Fin r)) (i : Fin r) :
    ofEdgeLabeling c i = c.labelGraph i := by
  rfl

@[simp, grind =]
lemma ofEdgeLabeling_apply {W : Type u} {H : SimpleGraph W} {r : ℕ}
    (c : H.EdgeLabeling (Fin r)) (i : Fin r) :
    ofEdgeLabeling c i = c.labelGraph i := by
  rfl

/-- Distinct colour classes coming from an `EdgeLabeling` are edge-disjoint. -/
theorem pairwise_disjoint_ofEdgeLabeling {W : Type u} {H : SimpleGraph W} {r : ℕ}
    (c : H.EdgeLabeling (Fin r)) :
    Pairwise fun i j ↦ Disjoint (ofEdgeLabeling c i) (ofEdgeLabeling c j) := by
  intro i j hij
  simpa only [ofEdgeLabeling_apply] using EdgeLabeling.pairwise_disjoint_labelGraph hij

/-! ### 2. Coloured Subgraphs, Rainbow Triangles, and Gallai Templates -/

/-- `G` contains a copy of the $r$-coloured graph `(H, c)` as a subgraph if there exists an
injective vertex map embedding every $i$-coloured edge of `H` into `G i`. -/
def ContainsColoured {V : Type u} {W : Type v} {r : ℕ} (G : ColouringTemplate V r)
    (H : SimpleGraph W) (c : H.EdgeLabeling (Fin r)) : Prop :=
  ∃ f : W ↪ V, ∀ ⦃x y : W⦄ (h : H.Adj x y), (G (c.get x y h)).Adj (f x) (f y)

/-- Definitional equation for `ColouringTemplate.ContainsColoured`. -/
lemma containsColoured_def {V : Type u} {W : Type v} {r : ℕ} (G : ColouringTemplate V r)
    (H : SimpleGraph W) (c : H.EdgeLabeling (Fin r)) :
    G.ContainsColoured H c =
      (∃ f : W ↪ V, ∀ ⦃x y : W⦄ (h : H.Adj x y), (G (c.get x y h)).Adj (f x) (f y)) := by
  rfl

@[simp, grind =]
lemma containsColoured_iff {V : Type u} {W : Type v} {r : ℕ} (G : ColouringTemplate V r)
    (H : SimpleGraph W) (c : H.EdgeLabeling (Fin r)) :
    G.ContainsColoured H c ↔
      ∃ f : W ↪ V, ∀ ⦃x y : W⦄ (h : H.Adj x y), (G (c.get x y h)).Adj (f x) (f y) := by
  rfl

/-- `G` contains a rainbow copy of `H` if it contains `(H, c)` for some injective edge colouring
`c : H.EdgeLabeling (Fin r)`. -/
def ContainsRainbow {V : Type u} {W : Type v} {r : ℕ} (G : ColouringTemplate V r)
    (H : SimpleGraph W) : Prop :=
  ∃ c : H.EdgeLabeling (Fin r), Function.Injective c ∧ G.ContainsColoured H c

/-- Definitional equation for `ColouringTemplate.ContainsRainbow`. -/
lemma containsRainbow_def {V : Type u} {W : Type v} {r : ℕ} (G : ColouringTemplate V r)
    (H : SimpleGraph W) :
    G.ContainsRainbow H =
      (∃ c : H.EdgeLabeling (Fin r), Function.Injective c ∧ G.ContainsColoured H c) := by
  rfl

@[simp, grind =]
lemma containsRainbow_iff {V : Type u} {W : Type v} {r : ℕ} (G : ColouringTemplate V r)
    (H : SimpleGraph W) :
    G.ContainsRainbow H ↔
      ∃ c : H.EdgeLabeling (Fin r), Function.Injective c ∧ G.ContainsColoured H c := by
  rfl

/-- A `3`-colouring template `G` contains a rainbow triangle if it contains a rainbow copy of
`K_3` (`⊤ : SimpleGraph (Fin 3)`). -/
def ContainsRainbowTriangle {V : Type u} (G : ColouringTemplate V 3) : Prop :=
  G.ContainsRainbow (⊤ : SimpleGraph (Fin 3))

/-- Definitional equation for `ColouringTemplate.ContainsRainbowTriangle`. -/
lemma containsRainbowTriangle_def {V : Type u} (G : ColouringTemplate V 3) :
    G.ContainsRainbowTriangle = G.ContainsRainbow (⊤ : SimpleGraph (Fin 3)) := by
  rfl

/-- Characterization of `ColouringTemplate.ContainsRainbowTriangle` via `ContainsRainbow`. -/
lemma containsRainbowTriangle_iff {V : Type u} (G : ColouringTemplate V 3) :
    G.ContainsRainbowTriangle ↔ G.ContainsRainbow (⊤ : SimpleGraph (Fin 3)) := by
  rfl

/-- Explicit vertex-triple characterization of containing a rainbow triangle in a `3`-colouring
template: there exist `u v w : V` with `(G 0).Adj u v`, `(G 1).Adj v w`, and `(G 2).Adj u w`. -/
theorem containsRainbowTriangle_three_iff {V : Type u} (G : ColouringTemplate V 3) :
    G.ContainsRainbowTriangle ↔
      ∃ u v w : V, (G 0).Adj u v ∧ (G 1).Adj v w ∧ (G 2).Adj u w := by
  rw [containsRainbowTriangle_iff, containsRainbow_iff]
  constructor
  · rintro ⟨c, hc_inj, hcol⟩
    rw [containsColoured_iff] at hcol
    obtain ⟨f, hf⟩ := hcol
    let e₀₁ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
    let e₁₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
    let e₀₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
    have h01_12 : c e₀₁ ≠ c e₁₂ := hc_inj.ne (by decide)
    have h01_02 : c e₀₁ ≠ c e₀₂ := hc_inj.ne (by decide)
    have h12_02 : c e₁₂ ≠ c e₀₂ := hc_inj.ne (by decide)
    have hadj01 : (G (c e₀₁)).Adj (f 0) (f 1) :=
      hf (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
    have hadj12 : (G (c e₁₂)).Adj (f 1) (f 2) :=
      hf (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
    have hadj02 : (G (c e₀₂)).Adj (f 0) (f 2) :=
      hf (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
    have hc01 : c e₀₁ = 0 ∨ c e₀₁ = 1 ∨ c e₀₁ = 2 := by
      match h : c e₀₁ with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
    have hc12 : c e₁₂ = 0 ∨ c e₁₂ = 1 ∨ c e₁₂ = 2 := by
      match h : c e₁₂ with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
    have hc02 : c e₀₂ = 0 ∨ c e₀₂ = 1 ∨ c e₀₂ = 2 := by
      match h : c e₀₂ with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
    rcases hc01 with h01 | h01 | h01 <;>
      rcases hc12 with h12 | h12 | h12 <;>
      rcases hc02 with h02 | h02 | h02
    all_goals first
      | exact (h01_12 (h01.trans h12.symm)).elim
      | exact (h01_02 (h01.trans h02.symm)).elim
      | exact (h12_02 (h12.trans h02.symm)).elim
      | exact ⟨f 0, f 1, f 2, h01 ▸ hadj01, h12 ▸ hadj12, h02 ▸ hadj02⟩
      | exact ⟨f 1, f 0, f 2, h01 ▸ hadj01.symm, h02 ▸ hadj02, h12 ▸ hadj12⟩
      | exact ⟨f 2, f 1, f 0, h12 ▸ hadj12.symm, h01 ▸ hadj01.symm, h02 ▸ hadj02.symm⟩
      | exact ⟨f 1, f 2, f 0, h12 ▸ hadj12, h02 ▸ hadj02.symm, h01 ▸ hadj01.symm⟩
      | exact ⟨f 0, f 2, f 1, h02 ▸ hadj02, h12 ▸ hadj12.symm, h01 ▸ hadj01⟩
      | exact ⟨f 2, f 0, f 1, h02 ▸ hadj02.symm, h01 ▸ hadj01, h12 ▸ hadj12.symm⟩
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    have huv_ne : u ≠ v := (G 0).ne_of_adj huv
    have hvw_ne : v ≠ w := (G 1).ne_of_adj hvw
    have huw_ne : u ≠ w := (G 2).ne_of_adj huw
    let fn : Fin 3 → V
      | 0 => u
      | 1 => v
      | 2 => w
    have hfn_inj : Function.Injective fn := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [fn] at hab
      all_goals first
        | rfl
        | exact (huv_ne hab).elim
        | exact (huw_ne hab).elim
        | exact (huv_ne hab.symm).elim
        | exact (hvw_ne hab).elim
        | exact (huw_ne hab.symm).elim
        | exact (hvw_ne hab.symm).elim
    let cfun : Fin 3 → Fin 3 → Fin 3 := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
      else 2
    let c : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 3) :=
      EdgeLabeling.mk (fun i j _ ↦ cfun i j) (by
        intro x y _
        fin_cases x <;> fin_cases y <;> rfl)
    refine ⟨c, ?_, ?_⟩
    · intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hce
      induction e₁ using Sym2.inductionOn with | _ a₁ b₁
      induction e₂ using Sym2.inductionOn with | _ a₂ b₂
      have hne₁ : a₁ ≠ b₁ := by simpa using he₁
      have hne₂ : a₂ ≠ b₂ := by simpa using he₂
      have hce' : cfun a₁ b₁ = cfun a₂ b₂ := by
        have h1 : c ⟨s(a₁, b₁), he₁⟩ = cfun a₁ b₁ :=
          (c.get_eq a₁ b₁ hne₁).symm.trans (EdgeLabeling.get_mk _ _ a₁ b₁ hne₁)
        have h2 : c ⟨s(a₂, b₂), he₂⟩ = cfun a₂ b₂ :=
          (c.get_eq a₂ b₂ hne₂).symm.trans (EdgeLabeling.get_mk _ _ a₂ b₂ hne₂)
        exact h1.symm.trans (hce.trans h2)
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
      all_goals first
        | exact (hne₁ rfl).elim
        | exact (hne₂ rfl).elim
        | exact Subtype.ext Sym2.eq_swap
        | exact Subtype.ext rfl
        | (exfalso; simp [cfun] at hce')
    · rw [containsColoured_iff]
      refine ⟨⟨fn, hfn_inj⟩, ?_⟩
      intro x y hxy
      fin_cases x <;> fin_cases y
      · exact (hxy rfl).elim
      · simpa [c, EdgeLabeling.get_mk, cfun, fn] using huv
      · simpa [c, EdgeLabeling.get_mk, cfun, fn] using huw
      · simpa [c, EdgeLabeling.get_mk, cfun, fn] using huv.symm
      · exact (hxy rfl).elim
      · simpa [c, EdgeLabeling.get_mk, cfun, fn] using hvw
      · simpa [c, EdgeLabeling.get_mk, cfun, fn] using huw.symm
      · simpa [c, EdgeLabeling.get_mk, cfun, fn] using hvw.symm
      · exact (hxy rfl).elim

/-- A `3`-colouring template is Gallai if it contains no rainbow triangle. -/
def IsGallai {V : Type u} (G : ColouringTemplate V 3) : Prop :=
  ¬ G.ContainsRainbowTriangle

/-- Definitional equation for `ColouringTemplate.IsGallai`. -/
lemma isGallai_def {V : Type u} (G : ColouringTemplate V 3) :
    G.IsGallai = ¬ G.ContainsRainbowTriangle := by
  rfl

/-- Equivalence characterization for `ColouringTemplate.IsGallai`. -/
lemma isGallai_iff {V : Type u} (G : ColouringTemplate V 3) :
    G.IsGallai ↔ ¬ G.ContainsRainbowTriangle := by
  rfl

/-- Vertex-triple characterization of a Gallai `3`-colouring template: no `u v w` can have
`(G 0).Adj u v`, `(G 1).Adj v w`, and `(G 2).Adj u w`. -/
theorem isGallai_three_iff {V : Type u} (G : ColouringTemplate V 3) :
    G.IsGallai ↔ ¬ ∃ u v w : V, (G 0).Adj u v ∧ (G 1).Adj v w ∧ (G 2).Adj u w := by
  rw [isGallai_iff, containsRainbowTriangle_three_iff]

section IsGallaiAPI

variable {V : Type u} {G : ColouringTemplate V 3}

/-- In a Gallai template, `(G 1).Adj v w` and `(G 2).Adj u w` forbid `(G 0).Adj u v`. -/
lemma IsGallai.not_adj₀ (hG : G.IsGallai) {u v w : V} (h1 : (G 1).Adj v w) (h2 : (G 2).Adj u w) :
    ¬ (G 0).Adj u v :=
  fun h0 ↦ (isGallai_three_iff G).mp hG ⟨u, v, w, h0, h1, h2⟩

/-- In a Gallai template, `(G 0).Adj u v` and `(G 2).Adj u w` forbid `(G 1).Adj v w`. -/
lemma IsGallai.not_adj₁ (hG : G.IsGallai) {u v w : V} (h0 : (G 0).Adj u v) (h2 : (G 2).Adj u w) :
    ¬ (G 1).Adj v w :=
  fun h1 ↦ (isGallai_three_iff G).mp hG ⟨u, v, w, h0, h1, h2⟩

/-- In a Gallai template, `(G 0).Adj u v` and `(G 1).Adj v w` forbid `(G 2).Adj u w`. -/
lemma IsGallai.not_adj₂ (hG : G.IsGallai) {u v w : V} (h0 : (G 0).Adj u v) (h1 : (G 1).Adj v w) :
    ¬ (G 2).Adj u w :=
  fun h2 ↦ (isGallai_three_iff G).mp hG ⟨u, v, w, h0, h1, h2⟩

/-- Permutation-invariant Gallai triangle obstruction for pairwise distinct colour indices
`i, j, k : Fin 3`. -/
lemma IsGallai.not_adj_of_ne (hG : G.IsGallai) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {u v w : V}
    (hi : (G i).Adj u v) (hj : (G j).Adj v w) :
    ¬ (G k).Adj u w := by
  intro hk
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact hij rfl
    | exact hik rfl
    | exact hjk rfl
    | exact (isGallai_three_iff G).mp hG ⟨u, v, w, hi, hj, hk⟩
    | exact (isGallai_three_iff G).mp hG ⟨v, u, w, hi.symm, hk, hj⟩
    | exact (isGallai_three_iff G).mp hG ⟨u, w, v, hk, hj.symm, hi⟩
    | exact (isGallai_three_iff G).mp hG ⟨w, u, v, hk.symm, hi, hj.symm⟩
    | exact (isGallai_three_iff G).mp hG ⟨v, w, u, hj, hk.symm, hi.symm⟩
    | exact (isGallai_three_iff G).mp hG ⟨w, v, u, hj.symm, hi.symm, hk.symm⟩

/-- Swapping colours `2` and `3` preserves the Gallai property. -/
theorem IsGallai.swap23 (hG : G.IsGallai) : G.swap23.IsGallai := by
  rw [isGallai_three_iff]
  rintro ⟨u, v, w, h0, h1, h2⟩
  simp only [swap23_zero, swap23_one, swap23_two] at h0 h1 h2
  exact hG.not_adj₂ h0.symm h2 h1

/-- Equivalence characterization of `IsGallai` under swapping colours `2` and `3`. -/
@[simp]
theorem isGallai_swap23_iff : G.swap23.IsGallai ↔ G.IsGallai :=
  ⟨fun h ↦ swap23_swap23 G ▸ h.swap23, IsGallai.swap23⟩

/-- Swapping colours `1` and `3` preserves the Gallai property. -/
theorem IsGallai.swap13 (hG : G.IsGallai) : G.swap13.IsGallai := by
  rw [isGallai_three_iff]
  rintro ⟨u, v, w, h0, h1, h2⟩
  simp only [swap13_zero, swap13_one, swap13_two] at h0 h1 h2
  exact hG.not_adj₀ h1.symm h0 h2

/-- Equivalence characterization of `IsGallai` under swapping colours `1` and `3`. -/
@[simp]
theorem isGallai_swap13_iff : G.swap13.IsGallai ↔ G.IsGallai :=
  ⟨fun h ↦ swap13_swap13 G ▸ h.swap13, IsGallai.swap13⟩

/-- Inducing on any vertex subset preserves the Gallai property. -/
theorem IsGallai.induce (hG : G.IsGallai) (A : Set V) : (G.induce A).IsGallai := by
  rw [isGallai_three_iff]
  rintro ⟨u, v, w, h0, h1, h2⟩
  simp only [induce_apply, SimpleGraph.induce_adj] at h0 h1 h2
  exact (isGallai_three_iff G).mp hG ⟨u.1, v.1, w.1, h0, h1, h2⟩

section FiniteDisjoint

variable [Fintype V]

/-- If `(G 2).Adj u v` in a Gallai template, then `(G 0).neighborFinset u` and
`(G 1).neighborFinset v` are disjoint. -/
lemma IsGallai.disjoint_neighborFinset₀₁ [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    (hG : G.IsGallai) {u v : V} (h : (G 2).Adj u v) :
    Disjoint ((G 0).neighborFinset u) ((G 1).neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro w hw0 hw1
  rw [SimpleGraph.mem_neighborFinset] at hw0 hw1
  exact hG.not_adj₂ hw0 hw1.symm h

/-- If `(G 1).Adj u v` in a Gallai template, then `(G 0).neighborFinset u` and
`(G 2).neighborFinset v` are disjoint. -/
lemma IsGallai.disjoint_neighborFinset₀₂ [DecidableRel (G 0).Adj] [DecidableRel (G 2).Adj]
    (hG : G.IsGallai) {u v : V} (h : (G 1).Adj u v) :
    Disjoint ((G 0).neighborFinset u) ((G 2).neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro w hw0 hw2
  rw [SimpleGraph.mem_neighborFinset] at hw0 hw2
  exact hG.not_adj₁ hw0.symm hw2.symm h

/-- If `(G 0).Adj u v` in a Gallai template, then `(G 1).neighborFinset u` and
`(G 2).neighborFinset v` are disjoint. -/
lemma IsGallai.disjoint_neighborFinset₁₂ [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj]
    (hG : G.IsGallai) {u v : V} (h : (G 0).Adj u v) :
    Disjoint ((G 1).neighborFinset u) ((G 2).neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
  exact hG.not_adj₀ hw1 hw2 h.symm

/-- Permutation-invariant neighborhood disjointness in a Gallai template: if `i, j, k` are
pairwise distinct and `(G k).Adj u v`, then `(G i).neighborFinset u` and `(G j).neighborFinset v`
are disjoint. -/
lemma IsGallai.disjoint_neighborFinset_of_ne {i j k : Fin 3}
    [DecidableRel (G i).Adj] [DecidableRel (G j).Adj]
    (hG : G.IsGallai) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u v : V} (h : (G k).Adj u v) :
    Disjoint ((G i).neighborFinset u) ((G j).neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro w hwi hwj
  rw [SimpleGraph.mem_neighborFinset] at hwi hwj
  exact hG.not_adj_of_ne hij hik hjk hwi hwj.symm h

end FiniteDisjoint

end IsGallaiAPI

/-- A pair `{u, v}` is a rainbow edge in `G` if `u` and `v` are adjacent in all three colour
classes. -/
def IsRainbowEdge {V : Type u} (G : ColouringTemplate V 3) (u v : V) : Prop :=
  (G 0).Adj u v ∧ (G 1).Adj u v ∧ (G 2).Adj u v

/-- Definitional equation for `ColouringTemplate.IsRainbowEdge`. -/
lemma isRainbowEdge_def {V : Type u} (G : ColouringTemplate V 3) (u v : V) :
    G.IsRainbowEdge u v = ((G 0).Adj u v ∧ (G 1).Adj u v ∧ (G 2).Adj u v) := by
  rfl

@[simp, grind =]
lemma isRainbowEdge_iff {V : Type u} (G : ColouringTemplate V 3) (u v : V) :
    G.IsRainbowEdge u v ↔ (G 0).Adj u v ∧ (G 1).Adj u v ∧ (G 2).Adj u v := by
  rfl

/-- Symmetry of rainbow edges. -/
lemma IsRainbowEdge.symm {V : Type u} {G : ColouringTemplate V 3} {u v : V}
    (h : G.IsRainbowEdge u v) : G.IsRainbowEdge v u := by
  rw [isRainbowEdge_iff] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- A pair `{u, v}` is a bi-chromatic edge in `G` if `u` and `v` are adjacent in at least two of
the three colour classes. -/
def IsBichromaticEdge {V : Type u} (G : ColouringTemplate V 3) (u v : V) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ (G i).Adj u v ∧ (G j).Adj u v

/-- Definitional equation for `ColouringTemplate.IsBichromaticEdge`. -/
lemma isBichromaticEdge_def {V : Type u} (G : ColouringTemplate V 3) (u v : V) :
    G.IsBichromaticEdge u v = (∃ i j : Fin 3, i ≠ j ∧ (G i).Adj u v ∧ (G j).Adj u v) := by
  rfl

@[simp, grind =]
lemma isBichromaticEdge_iff {V : Type u} (G : ColouringTemplate V 3) (u v : V) :
    G.IsBichromaticEdge u v ↔ ∃ i j : Fin 3, i ≠ j ∧ (G i).Adj u v ∧ (G j).Adj u v := by
  rfl

/-- Symmetry of bi-chromatic edges. -/
lemma IsBichromaticEdge.symm {V : Type u} {G : ColouringTemplate V 3} {u v : V}
    (h : G.IsBichromaticEdge u v) : G.IsBichromaticEdge v u := by
  rw [isBichromaticEdge_iff] at h ⊢
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, hi.symm, hj.symm⟩

end ColouringTemplate

/-- An edge labelling of `H` with `3` colours is Gallai if its associated `3`-colouring template
contains no rainbow triangle. -/
def IsGallaiEdgeLabeling {W : Type u} {H : SimpleGraph W}
    (c : H.EdgeLabeling (Fin 3)) : Prop :=
  (ColouringTemplate.ofEdgeLabeling c).IsGallai

/-- Definitional equation for `IsGallaiEdgeLabeling`. -/
lemma isGallaiEdgeLabeling_def {W : Type u} {H : SimpleGraph W}
    (c : H.EdgeLabeling (Fin 3)) :
    IsGallaiEdgeLabeling c = (ColouringTemplate.ofEdgeLabeling c).IsGallai := by
  rfl

@[simp, grind =]
lemma isGallaiEdgeLabeling_iff {W : Type u} {H : SimpleGraph W}
    (c : H.EdgeLabeling (Fin 3)) :
    IsGallaiEdgeLabeling c ↔ (ColouringTemplate.ofEdgeLabeling c).IsGallai := by
  rfl

/-! ### 3. Minimum Positive Degree (`\delta^+(G)`) -/

/-- The minimum positive degree $\delta^+(G)$ of a finite simple graph, returning the minimum of
`G.degree v` over non-isolated vertices `v` (and `0` when `G = ⊥`). -/
def minPosDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  WithTop.untopD 0 ((Finset.univ.filter fun v : V ↦ 0 < G.degree v).image (G.degree ·)).min

/-- Definitional equation for `minPosDegree`. -/
lemma minPosDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    minPosDegree G =
      WithTop.untopD 0
        ((Finset.univ.filter fun v : V ↦ 0 < G.degree v).image (G.degree ·)).min := by
  rfl

/-- The empty graph has minimum positive degree `0`. -/
@[simp]
lemma minPosDegree_bot {V : Type*} [Fintype V] :
    minPosDegree (⊥ : SimpleGraph V) = 0 := by
  simp [minPosDegree]

/-- Every non-isolated vertex has degree at least `minPosDegree G`. -/
theorem minPosDegree_le_degree_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (hv : 0 < G.degree v) :
    minPosDegree G ≤ G.degree v := by
  rw [minPosDegree]
  refine WithTop.untopD_le (Finset.min_le ?_)
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

/-- Every non-empty finite graph possesses a non-isolated vertex achieving `minPosDegree G`. -/
theorem exists_minPosDegree_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G ≠ ⊥) :
    ∃ v : V, 0 < G.degree v ∧ minPosDegree G = G.degree v := by
  classical
  have hpos_ex : ∃ v : V, 0 < G.degree v := by
    by_contra hno
    push Not at hno
    apply hne
    ext u v
    refine ⟨fun hadj ↦ ?_, False.elim⟩
    exact absurd hadj.degree_pos_left (Nat.not_lt.mpr (hno u))
  let s : Finset ℕ := (Finset.univ.filter fun v : V ↦ 0 < G.degree v).image (G.degree ·)
  obtain ⟨v₀, hv₀⟩ := hpos_ex
  have hs_ne : s.Nonempty :=
    ⟨G.degree v₀, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩)⟩
  obtain ⟨m, hm_eq⟩ := Finset.min_of_nonempty hs_ne
  have hm_mem : m ∈ s := Finset.mem_of_min hm_eq
  obtain ⟨v, hv_filt, hv_eq⟩ := Finset.mem_image.mp hm_mem
  have hv_pos : 0 < G.degree v := (Finset.mem_filter.mp hv_filt).2
  refine ⟨v, hv_pos, ?_⟩
  rw [minPosDegree, hm_eq, WithTop.untopD_coe, hv_eq]

/-- A non-empty finite simple graph has strictly positive `minPosDegree`. -/
theorem minPosDegree_pos_of_ne_bot {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G ≠ ⊥) :
    0 < minPosDegree G := by
  obtain ⟨v, hv_pos, hv_eq⟩ := exists_minPosDegree_eq G hne
  exact hv_eq ▸ hv_pos

/-- Lower-bound criterion for `minPosDegree G` on a non-empty finite simple graph. -/
theorem le_minPosDegree_of_forall_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G ≠ ⊥) (k : ℕ) (hk : ∀ v : V, 0 < G.degree v → k ≤ G.degree v) :
    k ≤ minPosDegree G := by
  obtain ⟨v, hv_pos, hv_eq⟩ := exists_minPosDegree_eq G hne
  exact hv_eq ▸ hk v hv_pos

/-- Strict real lower-bound criterion for `minPosDegree G` on a non-empty finite simple graph. -/
theorem lt_minPosDegree_of_forall_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G ≠ ⊥) {c : ℝ}
    (hc : ∀ v : V, 0 < G.degree v → c < G.degree v) :
    c < (minPosDegree G : ℝ) := by
  obtain ⟨v, hv_pos, hv_eq⟩ := exists_minPosDegree_eq G hne
  exact hv_eq ▸ hc v hv_pos

/-- When every vertex has positive degree, `minPosDegree G` coincides with `G.minDegree`. -/
theorem minPosDegree_eq_minDegree_of_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpos : 0 < G.minDegree) :
    minPosDegree G = G.minDegree := by
  have hne : G ≠ ⊥ := by
    intro hbot
    subst hbot
    have h0 : (⊥ : SimpleGraph V).degree (Classical.arbitrary V) = 0 := by simp
    have hle := (⊥ : SimpleGraph V).minDegree_le_degree (Classical.arbitrary V)
    omega
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    exact hv ▸ minPosDegree_le_degree_of_pos G (hv ▸ hpos)
  · exact le_minPosDegree_of_forall_pos G hne G.minDegree fun v _ ↦ G.minDegree_le_degree v

/-! ### 4. One-Cuts and Forcing Predicates -/

namespace ColouringTemplate

/-- A partition `A ⊔ B` of `V` is a $1$-cut of `G` if there are no edges of colour `2` or `3`
(indices `1` or `2`) between `A` and `B`. -/
def IsOneCut {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) : Prop :=
  IsCompl A B ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ (G 1).Adj a b) ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ (G 2).Adj a b)

/-- Definitional equation for `ColouringTemplate.IsOneCut`. -/
lemma isOneCut_def {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) :
    G.IsOneCut A B =
      (IsCompl A B ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ (G 1).Adj a b) ∧
        (∀ a ∈ A, ∀ b ∈ B, ¬ (G 2).Adj a b)) := by
  rfl

/-- Logical characterization for `ColouringTemplate.IsOneCut`. -/
lemma isOneCut_iff {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) :
    G.IsOneCut A B ↔
      IsCompl A B ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ (G 1).Adj a b) ∧
        (∀ a ∈ A, ∀ b ∈ B, ¬ (G 2).Adj a b) := by
  rfl

/-- Symmetry of $1$-cuts in the two parts. -/
theorem isOneCut_comm {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) :
    G.IsOneCut A B ↔ G.IsOneCut B A := by
  rw [isOneCut_iff, isOneCut_iff]
  refine ⟨fun h ↦ ⟨h.1.symm, fun b hb a ha hadj ↦ h.2.1 a ha b hb hadj.symm,
      fun b hb a ha hadj ↦ h.2.2 a ha b hb hadj.symm⟩,
    fun h ↦ ⟨h.1.symm, fun a ha b hb hadj ↦ h.2.1 b hb a ha hadj.symm,
      fun a ha b hb hadj ↦ h.2.2 b hb a ha hadj.symm⟩⟩

/-- Swapping colours `2` and `3` preserves $1$-cuts. -/
@[simp]
theorem isOneCut_swap23_iff {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) :
    G.swap23.IsOneCut A B ↔ G.IsOneCut A B := by
  rw [isOneCut_iff, isOneCut_iff, swap23_one, swap23_two]
  tauto

/-- Characterization of a $1$-cut via the empty bipartite subgraphs `(G 1).between A B = ⊥` and
`(G 2).between A B = ⊥`. -/
theorem isOneCut_iff_between_eq_bot {V : Type u} (G : ColouringTemplate V 3) {A B : Set V}
    (hcompl : IsCompl A B) :
    G.IsOneCut A B ↔ (G 1).between A B = ⊥ ∧ (G 2).between A B = ⊥ := by
  rw [isOneCut_iff]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hcompl, fun a ha b hb hadj ↦ ?_,
      fun a ha b hb hadj ↦ ?_⟩⟩
  · ext u v
    simp only [SimpleGraph.between_adj, bot_adj, iff_false, not_and]
    rintro hadj (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact h1 u hu v hv hadj
    · exact h1 v hv u hu hadj.symm
  · ext u v
    simp only [SimpleGraph.between_adj, bot_adj, iff_false, not_and]
    rintro hadj (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact h2 u hu v hv hadj
    · exact h2 v hv u hu hadj.symm
  · have hadj' : ((G 1).between A B).Adj a b := ⟨hadj, Or.inl ⟨ha, hb⟩⟩
    rw [h1] at hadj'
    exact hadj'
  · have hadj' : ((G 2).between A B).Adj a b := ⟨hadj, Or.inl ⟨ha, hb⟩⟩
    rw [h2] at hadj'
    exact hadj'

/-- Finite-graph characterization of a $1$-cut via zero crossing-edge counts in colours `2` and
`3`. -/
theorem isOneCut_iff_card_between_eq_zero {V : Type u} [Fintype V] (G : ColouringTemplate V 3)
    [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj]
    {A B : Set V} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (hcompl : IsCompl A B) :
    G.IsOneCut A B ↔
      #((G 1).between A B).edgeFinset = 0 ∧ #((G 2).between A B).edgeFinset = 0 := by
  rw [isOneCut_iff_between_eq_bot G hcompl]
  simp [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]

/-- A $1$-cut `A ⊔ B` is non-trivial if both `A` and `B` are non-empty. -/
def IsNontrivialOneCut {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) : Prop :=
  G.IsOneCut A B ∧ A.Nonempty ∧ B.Nonempty

/-- Definitional equation for `ColouringTemplate.IsNontrivialOneCut`. -/
lemma isNontrivialOneCut_def {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) :
    G.IsNontrivialOneCut A B = (G.IsOneCut A B ∧ A.Nonempty ∧ B.Nonempty) := by
  rfl

/-- Logical characterization for `ColouringTemplate.IsNontrivialOneCut`. -/
lemma isNontrivialOneCut_iff {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) :
    G.IsNontrivialOneCut A B ↔ G.IsOneCut A B ∧ A.Nonempty ∧ B.Nonempty := by
  rfl

/-- Symmetry of non-trivial $1$-cuts in the two parts. -/
theorem isNontrivialOneCut_comm {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) :
    G.IsNontrivialOneCut A B ↔ G.IsNontrivialOneCut B A := by
  rw [isNontrivialOneCut_iff, isNontrivialOneCut_iff, isOneCut_comm]
  tauto

/-- Swapping colours `2` and `3` preserves non-trivial $1$-cuts. -/
@[simp]
theorem isNontrivialOneCut_swap23_iff {V : Type u} (G : ColouringTemplate V 3) (A B : Set V) :
    G.swap23.IsNontrivialOneCut A B ↔ G.IsNontrivialOneCut A B := by
  rw [isNontrivialOneCut_iff, isNontrivialOneCut_iff, isOneCut_swap23_iff]

end ColouringTemplate

/-- Inductive statement of the main minimum-degree bound at positive integer parameter `r`
(symmetric in colours `2` and `3` so colour swaps and vertex-subset induction apply directly). -/
def ForcingMinDegreeBound (r : ℕ) : Prop :=
  0 < r →
    ∀ {V : Type u} [Fintype V] (G : ColouringTemplate V 3)
      [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
      G.IsGallai → (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree →
        0 < (G 1).minDegree → 0 < (G 2).minDegree →
        ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ 2 * Fintype.card V / (r + 1)

/-- Definitional equation for `ForcingMinDegreeBound`. -/
lemma forcingMinDegreeBound_def (r : ℕ) :
    ForcingMinDegreeBound.{u} r =
      (0 < r →
        ∀ {V : Type u} [Fintype V] (G : ColouringTemplate V 3)
          [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
          G.IsGallai → (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree →
            0 < (G 1).minDegree → 0 < (G 2).minDegree →
            ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ 2 * Fintype.card V / (r + 1)) := by
  rfl

/-- Logical characterization for `ForcingMinDegreeBound`. -/
lemma forcingMinDegreeBound_iff (r : ℕ) :
    ForcingMinDegreeBound.{u} r ↔
      (0 < r →
        ∀ {V : Type u} [Fintype V] (G : ColouringTemplate V 3)
          [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
          G.IsGallai → (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree →
            0 < (G 1).minDegree → 0 < (G 2).minDegree →
            ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ 2 * Fintype.card V / (r + 1)) := by
  rfl

/-- A triple `(δ₁, δ₂, δ₃)` with `δ₁ ≥ δ₂ ≥ δ₃` is a mindegree forcing triple if for all
sufficiently large `n`, every `n`-vertex `3`-colouring template `G` satisfying
`δ(G_i) > δ_i n` for each `i` contains a rainbow triangle. -/
def IsMinDegreeForcingTriple (δ₁ δ₂ δ₃ : ℝ) : Prop :=
  δ₃ ≤ δ₂ ∧ δ₂ ≤ δ₁ ∧
    ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      ∀ (G : ColouringTemplate (Fin n) 3)
        [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
        δ₁ * n < (G 0).minDegree → δ₂ * n < (G 1).minDegree → δ₃ * n < (G 2).minDegree →
        G.ContainsRainbowTriangle

/-- Definitional equation for `IsMinDegreeForcingTriple`. -/
lemma isMinDegreeForcingTriple_def (δ₁ δ₂ δ₃ : ℝ) :
    IsMinDegreeForcingTriple δ₁ δ₂ δ₃ =
      (δ₃ ≤ δ₂ ∧ δ₂ ≤ δ₁ ∧
        ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n →
          ∀ (G : ColouringTemplate (Fin n) 3)
            [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
            δ₁ * n < (G 0).minDegree → δ₂ * n < (G 1).minDegree → δ₃ * n < (G 2).minDegree →
            G.ContainsRainbowTriangle) := by
  rfl

/-- Logical characterization for `IsMinDegreeForcingTriple`. -/
@[simp]
lemma isMinDegreeForcingTriple_iff (δ₁ δ₂ δ₃ : ℝ) :
    IsMinDegreeForcingTriple δ₁ δ₂ δ₃ ↔
      δ₃ ≤ δ₂ ∧ δ₂ ≤ δ₁ ∧
        ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n →
          ∀ (G : ColouringTemplate (Fin n) 3)
            [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
            δ₁ * n < (G 0).minDegree → δ₂ * n < (G 1).minDegree → δ₃ * n < (G 2).minDegree →
            G.ContainsRainbowTriangle := by
  rfl

end Papers.arxiv_2305_12772
