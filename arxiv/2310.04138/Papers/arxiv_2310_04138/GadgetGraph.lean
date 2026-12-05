module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138,
   https://arxiv.org/abs/2310.04138, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PatternCollection

/-!
# The Absorbing Gadget Graph $F_\ell$ and Path-Absorption Property

This module formalizes the $L$-absorbing gadget predicate, the explicit edge-colored absorbing
gadget graph $F_\ell$, and its rainbow path-absorption property in *Universality for transversal
Hamilton cycles* under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_04138.IsAbsorbingGadget`: predicate asserting that `(L, R, x, y)` is an
  `L`-absorbing gadget in a graph collection `G : Fin (4 * ℓ + 2) → SimpleGraph V`, together with
  `isAbsorbingGadget_def`, `isAbsorbingGadget_iff`, and accessors `IsAbsorbingGadget.disjoint`,
  `IsAbsorbingGadget.start_mem`, `IsAbsorbingGadget.end_mem`, `IsAbsorbingGadget.card_left`,
  `IsAbsorbingGadget.card_right`, and `IsAbsorbingGadget.exists_path`.
- `Papers.arxiv_2310_04138.absorbingGadgetGraph`: the explicit gadget graph $F_\ell$ on
  `Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ`, together with `absorbingGadgetGraph_def`,
  `instDecidableRelAbsorbingGadgetGraphAdj`, and `@[simp]` adjacency and non-adjacency
  characterizations across the vertex parts `A`, `B`, and `C`.
- `Papers.arxiv_2310_04138.absorbingGadgetColor`: the explicit edge coloring of
  `absorbingGadgetGraph ℓ` with colors in `Fin (4 * ℓ + 2)`, together with
  `absorbingGadgetColor_def` and `@[simp]` color characterizations.
- `Papers.arxiv_2310_04138.isAbsorbingGadget_of_isPatternEmbedding`: any pattern embedding of
  `(absorbingGadgetGraph ℓ, absorbingGadgetColor ℓ)` into `G` yields an absorbing gadget for the
  image of `A` (`Fin (ℓ + 1)`).

## Source correspondence

Corresponds to Subsection 5.1 of `colour_patterns_arxiv.tex`:

- Definition of $L$-absorbing gadget (lines 428–432) and construction of $F_\ell$ (lines 434–439):
  `IsAbsorbingGadget`, `absorbingGadgetGraph`, `absorbingGadgetColor`.
- `\label{prop:absgag}` (lines 447–458):
  `isAbsorbingGadget_of_isPatternEmbedding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04138

open SimpleGraph

/-! ### 1. Absorbing Gadget Predicate -/

section IsAbsorbingGadget

variable {V : Type*} [DecidableEq V] {ℓ : ℕ}

/-- A quadruple `(L, R, x, y)` is an `L`-absorbing gadget in a graph collection
`G : Fin (4 * ℓ + 2) → SimpleGraph V` if `L` and `R` are disjoint with `x, y ∈ R`,
`L.card = ℓ + 1`, `R.card = 4 * ℓ + 2`, and every `v ∈ L` admits a rainbow `id`-colored
pattern path of length `4 * ℓ + 2` from `x` to `y` visiting `insert v R`. -/
def IsAbsorbingGadget (G : Fin (4 * ℓ + 2) → SimpleGraph V) (L R : Finset V) (x y : V) : Prop :=
  Disjoint L R ∧ x ∈ R ∧ y ∈ R ∧ L.card = ℓ + 1 ∧ R.card = 4 * ℓ + 2 ∧
    ∀ v ∈ L, ∃ p : Fin (4 * ℓ + 2 + 1) → V,
      IsPatternPath G id p ∧ p 0 = x ∧ p (Fin.last (4 * ℓ + 2)) = y ∧
        patternPathVerts p = insert v R

/-- Definitional unfolding of `IsAbsorbingGadget`. -/
lemma isAbsorbingGadget_def (G : Fin (4 * ℓ + 2) → SimpleGraph V) (L R : Finset V) (x y : V) :
    IsAbsorbingGadget G L R x y ↔
      Disjoint L R ∧ x ∈ R ∧ y ∈ R ∧ L.card = ℓ + 1 ∧ R.card = 4 * ℓ + 2 ∧
        ∀ v ∈ L, ∃ p : Fin (4 * ℓ + 2 + 1) → V,
          IsPatternPath G id p ∧ p 0 = x ∧ p (Fin.last (4 * ℓ + 2)) = y ∧
            patternPathVerts p = insert v R := Iff.rfl

/-- Characterization of `IsAbsorbingGadget`. -/
@[simp, grind =]
lemma isAbsorbingGadget_iff (G : Fin (4 * ℓ + 2) → SimpleGraph V) (L R : Finset V) (x y : V) :
    IsAbsorbingGadget G L R x y ↔
      Disjoint L R ∧ x ∈ R ∧ y ∈ R ∧ L.card = ℓ + 1 ∧ R.card = 4 * ℓ + 2 ∧
        ∀ v ∈ L, ∃ p : Fin (4 * ℓ + 2 + 1) → V,
          IsPatternPath G id p ∧ p 0 = x ∧ p (Fin.last (4 * ℓ + 2)) = y ∧
            patternPathVerts p = insert v R := Iff.rfl

/-- The sets `L` and `R` of an absorbing gadget are disjoint. -/
lemma IsAbsorbingGadget.disjoint {G : Fin (4 * ℓ + 2) → SimpleGraph V} {L R : Finset V}
    {x y : V} (h : IsAbsorbingGadget G L R x y) : Disjoint L R :=
  h.1

/-- The entry vertex `x` of an absorbing gadget belongs to `R`. -/
lemma IsAbsorbingGadget.start_mem {G : Fin (4 * ℓ + 2) → SimpleGraph V} {L R : Finset V}
    {x y : V} (h : IsAbsorbingGadget G L R x y) : x ∈ R :=
  h.2.1

/-- The exit vertex `y` of an absorbing gadget belongs to `R`. -/
lemma IsAbsorbingGadget.end_mem {G : Fin (4 * ℓ + 2) → SimpleGraph V} {L R : Finset V}
    {x y : V} (h : IsAbsorbingGadget G L R x y) : y ∈ R :=
  h.2.2.1

/-- The absorbed set `L` of an absorbing gadget has cardinality `ℓ + 1`. -/
lemma IsAbsorbingGadget.card_left {G : Fin (4 * ℓ + 2) → SimpleGraph V} {L R : Finset V}
    {x y : V} (h : IsAbsorbingGadget G L R x y) : L.card = ℓ + 1 :=
  h.2.2.2.1

/-- The gadget body `R` of an absorbing gadget has cardinality `4 * ℓ + 2`. -/
lemma IsAbsorbingGadget.card_right {G : Fin (4 * ℓ + 2) → SimpleGraph V} {L R : Finset V}
    {x y : V} (h : IsAbsorbingGadget G L R x y) : R.card = 4 * ℓ + 2 :=
  h.2.2.2.2.1

/-- Every vertex `v ∈ L` admits a rainbow `id`-colored pattern path from `x` to `y` covering
`insert v R`. -/
lemma IsAbsorbingGadget.exists_path {G : Fin (4 * ℓ + 2) → SimpleGraph V} {L R : Finset V}
    {x y : V} (h : IsAbsorbingGadget G L R x y) {v : V} (hv : v ∈ L) :
    ∃ p : Fin (4 * ℓ + 2 + 1) → V,
      IsPatternPath G id p ∧ p 0 = x ∧ p (Fin.last (4 * ℓ + 2)) = y ∧
        patternPathVerts p = insert v R :=
  h.2.2.2.2.2 v hv

end IsAbsorbingGadget

/-! ### 2. The Edge-Colored Gadget Graph `F_ℓ` -/

section GadgetGraph

/-- The explicit absorbing gadget graph $F_\ell$ on `Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ`,
with parts `A` (`Sum.inl i`), `B` (`Sum.inr (Sum.inl j)`), and `C` (`Sum.inr (Sum.inr k)`). -/
def absorbingGadgetGraph (ℓ : ℕ) : SimpleGraph (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) where
  Adj u v :=
    match u, v with
    | .inl i, .inr (.inl j) => j.val = 3 * i.val ∨ j.val = 3 * i.val + 1
    | .inr (.inl j), .inl i => j.val = 3 * i.val ∨ j.val = 3 * i.val + 1
    | .inr (.inr k), .inr (.inl j) =>
        j.val = 3 * k.val ∨ j.val = 3 * k.val + 1 ∨
          j.val = 3 * (k.val + 1) ∨ j.val = 3 * (k.val + 1) + 1
    | .inr (.inl j), .inr (.inr k) =>
        j.val = 3 * k.val ∨ j.val = 3 * k.val + 1 ∨
          j.val = 3 * (k.val + 1) ∨ j.val = 3 * (k.val + 1) + 1
    | .inr (.inl j₁), .inr (.inl j₂) =>
        min j₁.val j₂.val % 3 ≠ 0 ∧ max j₁.val j₂.val = min j₁.val j₂.val + 1
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i₁ | (j₁ | k₁) <;> rcases v with i₂ | (j₂ | k₂)
    · exact h
    · exact h
    · exact h
    · exact h
    · simpa only [min_comm j₂.val j₁.val, max_comm j₂.val j₁.val] using h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless :=
    ⟨fun u h ↦ by
      rcases u with i | (j | k)
      · exact h
      · simp only [min_self, max_self] at h
        omega
      · exact h⟩

/-- Definitional unfolding of adjacency in `absorbingGadgetGraph ℓ`. -/
lemma absorbingGadgetGraph_def (ℓ : ℕ) (u v : Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) :
    (absorbingGadgetGraph ℓ).Adj u v ↔
      match u, v with
      | .inl i, .inr (.inl j) => j.val = 3 * i.val ∨ j.val = 3 * i.val + 1
      | .inr (.inl j), .inl i => j.val = 3 * i.val ∨ j.val = 3 * i.val + 1
      | .inr (.inr k), .inr (.inl j) =>
          j.val = 3 * k.val ∨ j.val = 3 * k.val + 1 ∨
            j.val = 3 * (k.val + 1) ∨ j.val = 3 * (k.val + 1) + 1
      | .inr (.inl j), .inr (.inr k) =>
          j.val = 3 * k.val ∨ j.val = 3 * k.val + 1 ∨
            j.val = 3 * (k.val + 1) ∨ j.val = 3 * (k.val + 1) + 1
      | .inr (.inl j₁), .inr (.inl j₂) =>
          min j₁.val j₂.val % 3 ≠ 0 ∧ max j₁.val j₂.val = min j₁.val j₂.val + 1
      | _, _ => False := Iff.rfl

/-- Decidable adjacency instance for `absorbingGadgetGraph`. -/
instance instDecidableRelAbsorbingGadgetGraphAdj (ℓ : ℕ) :
    DecidableRel (absorbingGadgetGraph ℓ).Adj := fun u v ↦ by
  rcases u with i₁ | (j₁ | k₁) <;> rcases v with i₂ | (j₂ | k₂) <;>
    exact decidable_of_iff' _ (absorbingGadgetGraph_def ℓ _ _)

/-- Adjacency in `absorbingGadgetGraph ℓ` between `a_i ∈ A` and `b_j ∈ B`. -/
@[simp, grind =]
lemma absorbingGadgetGraph_adj_inl_inr_inl {ℓ : ℕ} (i : Fin (ℓ + 1)) (j : Fin (3 * ℓ + 2)) :
    (absorbingGadgetGraph ℓ).Adj (.inl i) (.inr (.inl j)) ↔
      j.val = 3 * i.val ∨ j.val = 3 * i.val + 1 := Iff.rfl

/-- Adjacency in `absorbingGadgetGraph ℓ` between `b_j ∈ B` and `a_i ∈ A`. -/
@[simp, grind =]
lemma absorbingGadgetGraph_adj_inr_inl_inl {ℓ : ℕ} (j : Fin (3 * ℓ + 2)) (i : Fin (ℓ + 1)) :
    (absorbingGadgetGraph ℓ).Adj (.inr (.inl j)) (.inl i) ↔
      j.val = 3 * i.val ∨ j.val = 3 * i.val + 1 := Iff.rfl

/-- Adjacency in `absorbingGadgetGraph ℓ` between `c_k ∈ C` and `b_j ∈ B`. -/
@[simp, grind =]
lemma absorbingGadgetGraph_adj_inr_inr_inr_inl {ℓ : ℕ} (k : Fin ℓ) (j : Fin (3 * ℓ + 2)) :
    (absorbingGadgetGraph ℓ).Adj (.inr (.inr k)) (.inr (.inl j)) ↔
      j.val = 3 * k.val ∨ j.val = 3 * k.val + 1 ∨
        j.val = 3 * (k.val + 1) ∨ j.val = 3 * (k.val + 1) + 1 := Iff.rfl

/-- Adjacency in `absorbingGadgetGraph ℓ` between `b_j ∈ B` and `c_k ∈ C`. -/
@[simp, grind =]
lemma absorbingGadgetGraph_adj_inr_inl_inr_inr {ℓ : ℕ} (j : Fin (3 * ℓ + 2)) (k : Fin ℓ) :
    (absorbingGadgetGraph ℓ).Adj (.inr (.inl j)) (.inr (.inr k)) ↔
      j.val = 3 * k.val ∨ j.val = 3 * k.val + 1 ∨
        j.val = 3 * (k.val + 1) ∨ j.val = 3 * (k.val + 1) + 1 := Iff.rfl

/-- Adjacency in `absorbingGadgetGraph ℓ` between two vertices `b_{j₁}, b_{j₂} ∈ B`. -/
@[simp, grind =]
lemma absorbingGadgetGraph_adj_inr_inl_inr_inl {ℓ : ℕ} (j₁ j₂ : Fin (3 * ℓ + 2)) :
    (absorbingGadgetGraph ℓ).Adj (.inr (.inl j₁)) (.inr (.inl j₂)) ↔
      min j₁.val j₂.val % 3 ≠ 0 ∧ max j₁.val j₂.val = min j₁.val j₂.val + 1 := Iff.rfl

/-- The absorbed part `A` is an independent set in `absorbingGadgetGraph ℓ`. -/
@[simp]
lemma not_absorbingGadgetGraph_adj_inl_inl {ℓ : ℕ} (i₁ i₂ : Fin (ℓ + 1)) :
    ¬ (absorbingGadgetGraph ℓ).Adj (.inl i₁) (.inl i₂) := id

/-- No edge in `absorbingGadgetGraph ℓ` joins `A` directly to `C`. -/
@[simp]
lemma not_absorbingGadgetGraph_adj_inl_inr_inr {ℓ : ℕ} (i : Fin (ℓ + 1)) (k : Fin ℓ) :
    ¬ (absorbingGadgetGraph ℓ).Adj (.inl i) (.inr (.inr k)) := id

/-- No edge in `absorbingGadgetGraph ℓ` joins `C` directly to `A`. -/
@[simp]
lemma not_absorbingGadgetGraph_adj_inr_inr_inl {ℓ : ℕ} (k : Fin ℓ) (i : Fin (ℓ + 1)) :
    ¬ (absorbingGadgetGraph ℓ).Adj (.inr (.inr k)) (.inl i) := id

/-- The auxiliary part `C` is an independent set in `absorbingGadgetGraph ℓ`. -/
@[simp]
lemma not_absorbingGadgetGraph_adj_inr_inr_inr_inr {ℓ : ℕ} (k₁ k₂ : Fin ℓ) :
    ¬ (absorbingGadgetGraph ℓ).Adj (.inr (.inr k₁)) (.inr (.inr k₂)) := id

/-- The explicit edge coloring of `absorbingGadgetGraph ℓ` with colors in `Fin (4 * ℓ + 2)`. -/
def absorbingGadgetColor (ℓ : ℕ) :
    (absorbingGadgetGraph ℓ).edgeSet → Fin (4 * ℓ + 2) :=
  fun e ↦
    Sym2.lift (α := Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) (β := Fin (4 * ℓ + 2))
      ⟨fun u v ↦
        match u, v with
        | .inl _, .inr (.inl j) => ⟨4 * (j.val / 3) + j.val % 3, by omega⟩
        | .inr (.inl j), .inl _ => ⟨4 * (j.val / 3) + j.val % 3, by omega⟩
        | .inr (.inr _), .inr (.inl j) => ⟨4 * (j.val / 3) + j.val % 3, by omega⟩
        | .inr (.inl j), .inr (.inr _) => ⟨4 * (j.val / 3) + j.val % 3, by omega⟩
        | .inr (.inl j₁), .inr (.inl j₂) =>
            ⟨(4 * (min j₁.val j₂.val / 3) + min j₁.val j₂.val % 3 + 1) % (4 * ℓ + 2),
              Nat.mod_lt _ (by omega)⟩
        | _, _ => 0,
       fun u v ↦ by
         rcases u with _ | (j₁ | _) <;> rcases v with _ | (j₂ | _) <;> try rfl
         ext; dsimp only; rw [min_comm]⟩
      e.1

/-- Definitional unfolding of `absorbingGadgetColor`. -/
lemma absorbingGadgetColor_def (ℓ : ℕ) :
    absorbingGadgetColor ℓ =
      fun e ↦
        Sym2.lift (α := Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) (β := Fin (4 * ℓ + 2))
          ⟨fun u v ↦
            match u, v with
            | .inl _, .inr (.inl j) => ⟨4 * (j.val / 3) + j.val % 3, by omega⟩
            | .inr (.inl j), .inl _ => ⟨4 * (j.val / 3) + j.val % 3, by omega⟩
            | .inr (.inr _), .inr (.inl j) => ⟨4 * (j.val / 3) + j.val % 3, by omega⟩
            | .inr (.inl j), .inr (.inr _) => ⟨4 * (j.val / 3) + j.val % 3, by omega⟩
            | .inr (.inl j₁), .inr (.inl j₂) =>
                ⟨(4 * (min j₁.val j₂.val / 3) + min j₁.val j₂.val % 3 + 1) % (4 * ℓ + 2),
                  Nat.mod_lt _ (by omega)⟩
            | _, _ => 0,
           fun u v ↦ by
             rcases u with _ | (j₁ | _) <;> rcases v with _ | (j₂ | _) <;> try rfl
             ext; dsimp only; rw [min_comm]⟩
          e.1 := by
  ext e; rfl

/-- Color of an edge `{a_i, b_j}` in `absorbingGadgetColor ℓ`. -/
@[simp, grind =]
lemma absorbingGadgetColor_inl_b {ℓ : ℕ} {i : Fin (ℓ + 1)} {j : Fin (3 * ℓ + 2)}
    (h : (absorbingGadgetGraph ℓ).Adj (.inl i) (.inr (.inl j))) :
    absorbingGadgetColor ℓ ⟨s(.inl i, .inr (.inl j)), h⟩ =
      ⟨4 * (j.val / 3) + j.val % 3, by omega⟩ := by
  rfl

/-- Color of an edge `{b_j, a_i}` in `absorbingGadgetColor ℓ`. -/
@[simp, grind =]
lemma absorbingGadgetColor_b_inl {ℓ : ℕ} {i : Fin (ℓ + 1)} {j : Fin (3 * ℓ + 2)}
    (h : (absorbingGadgetGraph ℓ).Adj (.inr (.inl j)) (.inl i)) :
    absorbingGadgetColor ℓ ⟨s(.inr (.inl j), .inl i), h⟩ =
      ⟨4 * (j.val / 3) + j.val % 3, by omega⟩ := by
  rfl

/-- Color of an edge `{c_k, b_j}` in `absorbingGadgetColor ℓ`. -/
@[simp, grind =]
lemma absorbingGadgetColor_inr_inr_b {ℓ : ℕ} {k : Fin ℓ} {j : Fin (3 * ℓ + 2)}
    (h : (absorbingGadgetGraph ℓ).Adj (.inr (.inr k)) (.inr (.inl j))) :
    absorbingGadgetColor ℓ ⟨s(.inr (.inr k), .inr (.inl j)), h⟩ =
      ⟨4 * (j.val / 3) + j.val % 3, by omega⟩ := by
  rfl

/-- Color of an edge `{b_j, c_k}` in `absorbingGadgetColor ℓ`. -/
@[simp, grind =]
lemma absorbingGadgetColor_b_inr_inr {ℓ : ℕ} {k : Fin ℓ} {j : Fin (3 * ℓ + 2)}
    (h : (absorbingGadgetGraph ℓ).Adj (.inr (.inl j)) (.inr (.inr k))) :
    absorbingGadgetColor ℓ ⟨s(.inr (.inl j), .inr (.inr k)), h⟩ =
      ⟨4 * (j.val / 3) + j.val % 3, by omega⟩ := by
  rfl

/-- Color of an internal `B`-edge `{b_{j₁}, b_{j₂}}` in `absorbingGadgetColor ℓ`. -/
@[simp, grind =]
lemma absorbingGadgetColor_b_b {ℓ : ℕ} {j₁ j₂ : Fin (3 * ℓ + 2)}
    (h : (absorbingGadgetGraph ℓ).Adj (.inr (.inl j₁)) (.inr (.inl j₂))) :
    absorbingGadgetColor ℓ ⟨s(.inr (.inl j₁), .inr (.inl j₂)), h⟩ =
      ⟨(4 * (min j₁.val j₂.val / 3) + min j₁.val j₂.val % 3 + 1) % (4 * ℓ + 2),
        Nat.mod_lt _ (by omega)⟩ := by
  rfl

end GadgetGraph

/-! ### 3. Path Absorption Property -/

section PropAbsGag

private def gadgetPathVert {ℓ : ℕ} (r : Fin (ℓ + 1)) (t : Fin (4 * ℓ + 2 + 1)) :
    Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ :=
  if _h0 : t.val % 4 = 0 then
    .inr (.inl ⟨3 * (t.val / 4), by omega⟩)
  else if _h1 : t.val % 4 = 1 then
    if _hlt : t.val / 4 < r.val then
      .inr (.inr ⟨t.val / 4, by omega⟩)
    else if _heq : t.val / 4 = r.val then
      .inl r
    else
      .inr (.inr ⟨t.val / 4 - 1, by omega⟩)
  else if _h2 : t.val % 4 = 2 then
    .inr (.inl ⟨3 * (t.val / 4) + 1, by omega⟩)
  else
    .inr (.inl ⟨3 * (t.val / 4) + 2, by omega⟩)

private lemma gadgetPathVert_mod_zero {ℓ : ℕ} (r : Fin (ℓ + 1)) {t : Fin (4 * ℓ + 2 + 1)}
    (ht : t.val % 4 = 0) :
    gadgetPathVert r t = .inr (.inl ⟨3 * (t.val / 4), by omega⟩) := by
  dsimp only [gadgetPathVert]
  rw [dite_eq_left_of_eq_true (eq_true ht)]

private lemma gadgetPathVert_mod_one_lt {ℓ : ℕ} (r : Fin (ℓ + 1)) {t : Fin (4 * ℓ + 2 + 1)}
    (ht : t.val % 4 = 1) (hlt : t.val / 4 < r.val) :
    gadgetPathVert r t = .inr (.inr ⟨t.val / 4, by omega⟩) := by
  dsimp only [gadgetPathVert]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true ht),
    dite_eq_left_of_eq_true (eq_true hlt)]

private lemma gadgetPathVert_mod_one_eq {ℓ : ℕ} (r : Fin (ℓ + 1)) {t : Fin (4 * ℓ + 2 + 1)}
    (ht : t.val % 4 = 1) (heq : t.val / 4 = r.val) :
    gadgetPathVert r t = .inl r := by
  dsimp only [gadgetPathVert]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true ht),
    dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true heq)]

private lemma gadgetPathVert_mod_one_gt {ℓ : ℕ} (r : Fin (ℓ + 1)) {t : Fin (4 * ℓ + 2 + 1)}
    (ht : t.val % 4 = 1) (hgt : r.val < t.val / 4) :
    gadgetPathVert r t = .inr (.inr ⟨t.val / 4 - 1, by omega⟩) := by
  dsimp only [gadgetPathVert]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true ht),
    dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

private lemma gadgetPathVert_mod_two {ℓ : ℕ} (r : Fin (ℓ + 1)) {t : Fin (4 * ℓ + 2 + 1)}
    (ht : t.val % 4 = 2) :
    gadgetPathVert r t = .inr (.inl ⟨3 * (t.val / 4) + 1, by omega⟩) := by
  dsimp only [gadgetPathVert]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true ht)]

private lemma gadgetPathVert_mod_three {ℓ : ℕ} (r : Fin (ℓ + 1)) {t : Fin (4 * ℓ + 2 + 1)}
    (ht : t.val % 4 = 3) :
    gadgetPathVert r t = .inr (.inl ⟨3 * (t.val / 4) + 2, by omega⟩) := by
  dsimp only [gadgetPathVert]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

private lemma gadgetPathVert_zero {ℓ : ℕ} (r : Fin (ℓ + 1)) :
    gadgetPathVert r 0 = .inr (.inl 0) := by
  rw [gadgetPathVert_mod_zero r (by simp)]
  congr 2; ext; simp

private lemma gadgetPathVert_last {ℓ : ℕ} (r : Fin (ℓ + 1)) :
    gadgetPathVert r (Fin.last (4 * ℓ + 2)) = .inr (.inl (Fin.last (3 * ℓ + 1))) := by
  rw [gadgetPathVert_mod_two r (by simp only [Fin.val_last]; omega)]
  congr 2; ext
  simp only [Fin.val_last]
  omega

private lemma gadgetPathVert_mem_target {ℓ : ℕ} (r : Fin (ℓ + 1)) (t : Fin (4 * ℓ + 2 + 1)) :
    gadgetPathVert r t ∈
      insert (.inl r)
        (Finset.univ.image (Sum.inr : Fin (3 * ℓ + 2) ⊕ Fin ℓ →
          Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ)) := by
  dsimp only [gadgetPathVert]
  split_ifs <;> simp

private lemma gadgetPathVert_surj_target {ℓ : ℕ} (r : Fin (ℓ + 1))
    {w : Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ}
    (hw : w ∈ insert (.inl r)
      (Finset.univ.image (Sum.inr : Fin (3 * ℓ + 2) ⊕ Fin ℓ →
        Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ))) :
    ∃ t : Fin (4 * ℓ + 2 + 1), gadgetPathVert r t = w := by
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
  have hr := r.isLt
  rcases hw with rfl | ⟨x, rfl⟩
  · refine ⟨⟨4 * r.val + 1, by omega⟩, ?_⟩
    exact gadgetPathVert_mod_one_eq r (by dsimp only; omega) (by dsimp only; omega)
  · rcases x with j | k
    · have hj := j.isLt
      by_cases h0 : j.val % 3 = 0
      · refine ⟨⟨4 * (j.val / 3), by omega⟩, ?_⟩
        rw [gadgetPathVert_mod_zero r (by dsimp only; omega)]
        congr 2; ext; dsimp only; omega
      · by_cases h1 : j.val % 3 = 1
        · refine ⟨⟨4 * (j.val / 3) + 2, by omega⟩, ?_⟩
          rw [gadgetPathVert_mod_two r (by dsimp only; omega)]
          congr 2; ext; dsimp only; omega
        · refine ⟨⟨4 * (j.val / 3) + 3, by omega⟩, ?_⟩
          rw [gadgetPathVert_mod_three r (by dsimp only; omega)]
          congr 2; ext; dsimp only; omega
    · have hk := k.isLt
      by_cases hlt : k.val < r.val
      · refine ⟨⟨4 * k.val + 1, by omega⟩, ?_⟩
        rw [gadgetPathVert_mod_one_lt r (by dsimp only; omega) (by dsimp only; omega)]
        congr 2; ext; dsimp only; omega
      · refine ⟨⟨4 * (k.val + 1) + 1, by omega⟩, ?_⟩
        rw [gadgetPathVert_mod_one_gt r (by dsimp only; omega) (by dsimp only; omega)]
        congr 2; ext; dsimp only; omega

private lemma gadgetPathVert_verts_and_injective {ℓ : ℕ} (r : Fin (ℓ + 1)) :
    Finset.univ.image (gadgetPathVert r) =
      insert (.inl r)
        (Finset.univ.image (Sum.inr : Fin (3 * ℓ + 2) ⊕ Fin ℓ →
          Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ)) ∧
    Function.Injective (gadgetPathVert r) := by
  let S : Finset (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) :=
    insert (.inl r) (Finset.univ.image Sum.inr)
  have himg : Finset.univ.image (gadgetPathVert r) = S := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ gadgetPathVert_mem_target r t, gadgetPathVert_surj_target r⟩
  have hnot : (.inl r : Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) ∉
      (Finset.univ.image Sum.inr : Finset (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ)) := by
    simp
  have hScard : S.card = 4 * ℓ + 2 + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hinjOn : Set.InjOn (gadgetPathVert r) (Finset.univ : Finset (Fin (4 * ℓ + 2 + 1))) :=
    Finset.card_image_iff.mp (by rw [himg, hScard, Finset.card_univ, Fintype.card_fin])
  exact ⟨himg, fun _ _ h ↦ hinjOn (Finset.mem_univ _) (Finset.mem_univ _) h⟩

private lemma adj_and_color_of_eq {ℓ : ℕ}
    {u u' v v' : Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ}
    (hu : u = u') (hv : v = v') (h : (absorbingGadgetGraph ℓ).Adj u' v')
    {s : Fin (4 * ℓ + 2)}
    (hc : absorbingGadgetColor ℓ ⟨s(u', v'), h⟩ = s) :
    ∃ h' : (absorbingGadgetGraph ℓ).Adj u v,
      absorbingGadgetColor ℓ ⟨s(u, v), h'⟩ = s := by
  subst hu; subst hv; exact ⟨h, hc⟩

private lemma gadgetPathVert_adj_and_color {ℓ : ℕ} (r : Fin (ℓ + 1)) (s : Fin (4 * ℓ + 2)) :
    ∃ h : (absorbingGadgetGraph ℓ).Adj (gadgetPathVert r s.castSucc) (gadgetPathVert r s.succ),
      absorbingGadgetColor ℓ
        ⟨s(gadgetPathVert r s.castSucc, gadgetPathVert r s.succ), h⟩ = s := by
  have hs := s.isLt
  have hr := r.isLt
  let m : ℕ := s.val / 4
  let q : ℕ := s.val % 4
  have hq0 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq0 with hq | hq | hq | hq
  · have hL : gadgetPathVert r s.castSucc = .inr (.inl ⟨3 * m, by omega⟩) :=
      gadgetPathVert_mod_zero r (by simp only [Fin.val_castSucc]; omega)
    have hsucc_mod : s.succ.val % 4 = 1 := by simp only [Fin.val_succ]; omega
    have hsucc_div : s.succ.val / 4 = m := by simp only [Fin.val_succ]; omega
    rcases lt_trichotomy m r.val with hm_lt | hm_eq | hm_gt
    · have hR : gadgetPathVert r s.succ = .inr (.inr ⟨m, by omega⟩) := by
        simpa only [hsucc_div] using gadgetPathVert_mod_one_lt r hsucc_mod (by omega)
      have hadj : (absorbingGadgetGraph ℓ).Adj
          (.inr (.inl ⟨3 * m, by omega⟩)) (.inr (.inr ⟨m, by omega⟩)) := by
        rw [absorbingGadgetGraph_adj_inr_inl_inr_inr]
        left; dsimp only
      refine adj_and_color_of_eq hL hR hadj ?_
      rw [absorbingGadgetColor_b_inr_inr]
      ext; dsimp only; omega
    · have hR : gadgetPathVert r s.succ = .inl r :=
        gadgetPathVert_mod_one_eq r hsucc_mod (by omega)
      have hadj : (absorbingGadgetGraph ℓ).Adj (.inr (.inl ⟨3 * m, by omega⟩)) (.inl r) := by
        rw [absorbingGadgetGraph_adj_inr_inl_inl]
        left; dsimp only; omega
      refine adj_and_color_of_eq hL hR hadj ?_
      rw [absorbingGadgetColor_b_inl]
      ext; dsimp only; omega
    · have hR : gadgetPathVert r s.succ = .inr (.inr ⟨m - 1, by omega⟩) := by
        simpa only [hsucc_div] using gadgetPathVert_mod_one_gt r hsucc_mod (by omega)
      have hadj : (absorbingGadgetGraph ℓ).Adj
          (.inr (.inl ⟨3 * m, by omega⟩)) (.inr (.inr ⟨m - 1, by omega⟩)) := by
        rw [absorbingGadgetGraph_adj_inr_inl_inr_inr]
        right; right; left; dsimp only; omega
      refine adj_and_color_of_eq hL hR hadj ?_
      rw [absorbingGadgetColor_b_inr_inr]
      ext; dsimp only; omega
  · have hcast_mod : s.castSucc.val % 4 = 1 := by simp only [Fin.val_castSucc]; omega
    have hcast_div : s.castSucc.val / 4 = m := by simp only [Fin.val_castSucc]; omega
    have hR : gadgetPathVert r s.succ = .inr (.inl ⟨3 * m + 1, by omega⟩) := by
      rw [gadgetPathVert_mod_two r (by simp only [Fin.val_succ]; omega)]
      congr 2; ext; simp only [Fin.val_succ]; omega
    rcases lt_trichotomy m r.val with hm_lt | hm_eq | hm_gt
    · have hL : gadgetPathVert r s.castSucc = .inr (.inr ⟨m, by omega⟩) := by
        simpa only [hcast_div] using gadgetPathVert_mod_one_lt r hcast_mod (by omega)
      have hadj : (absorbingGadgetGraph ℓ).Adj
          (.inr (.inr ⟨m, by omega⟩)) (.inr (.inl ⟨3 * m + 1, by omega⟩)) := by
        rw [absorbingGadgetGraph_adj_inr_inr_inr_inl]
        right; left; dsimp only
      refine adj_and_color_of_eq hL hR hadj ?_
      rw [absorbingGadgetColor_inr_inr_b]
      ext; dsimp only; omega
    · have hL : gadgetPathVert r s.castSucc = .inl r :=
        gadgetPathVert_mod_one_eq r hcast_mod (by omega)
      have hadj : (absorbingGadgetGraph ℓ).Adj (.inl r) (.inr (.inl ⟨3 * m + 1, by omega⟩)) := by
        rw [absorbingGadgetGraph_adj_inl_inr_inl]
        right; dsimp only; omega
      refine adj_and_color_of_eq hL hR hadj ?_
      rw [absorbingGadgetColor_inl_b]
      ext; dsimp only; omega
    · have hL : gadgetPathVert r s.castSucc = .inr (.inr ⟨m - 1, by omega⟩) := by
        simpa only [hcast_div] using gadgetPathVert_mod_one_gt r hcast_mod (by omega)
      have hadj : (absorbingGadgetGraph ℓ).Adj
          (.inr (.inr ⟨m - 1, by omega⟩)) (.inr (.inl ⟨3 * m + 1, by omega⟩)) := by
        rw [absorbingGadgetGraph_adj_inr_inr_inr_inl]
        right; right; right; dsimp only; omega
      refine adj_and_color_of_eq hL hR hadj ?_
      rw [absorbingGadgetColor_inr_inr_b]
      ext; dsimp only; omega
  · have hm_lt : m < ℓ := by omega
    have hL : gadgetPathVert r s.castSucc = .inr (.inl ⟨3 * m + 1, by omega⟩) :=
      gadgetPathVert_mod_two r (by simp only [Fin.val_castSucc]; omega)
    have hR : gadgetPathVert r s.succ = .inr (.inl ⟨3 * m + 2, by omega⟩) := by
      rw [gadgetPathVert_mod_three r (by simp only [Fin.val_succ]; omega)]
      congr 2; ext; simp only [Fin.val_succ]; omega
    have hadj : (absorbingGadgetGraph ℓ).Adj
        (.inr (.inl ⟨3 * m + 1, by omega⟩)) (.inr (.inl ⟨3 * m + 2, by omega⟩)) := by
      rw [absorbingGadgetGraph_adj_inr_inl_inr_inl]
      dsimp only
      omega
    refine adj_and_color_of_eq hL hR hadj ?_
    rw [absorbingGadgetColor_b_b]
    ext
    dsimp only
    have hmin : min (3 * m + 1) (3 * m + 2) = 3 * m + 1 := min_eq_left (by omega)
    rw [hmin, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hm_lt : m < ℓ := by omega
    have hL : gadgetPathVert r s.castSucc = .inr (.inl ⟨3 * m + 2, by omega⟩) :=
      gadgetPathVert_mod_three r (by simp only [Fin.val_castSucc]; omega)
    have hR : gadgetPathVert r s.succ = .inr (.inl ⟨3 * m + 3, by omega⟩) := by
      rw [gadgetPathVert_mod_zero r (by simp only [Fin.val_succ]; omega)]
      congr 2; ext; simp only [Fin.val_succ]; omega
    have hadj : (absorbingGadgetGraph ℓ).Adj
        (.inr (.inl ⟨3 * m + 2, by omega⟩)) (.inr (.inl ⟨3 * m + 3, by omega⟩)) := by
      rw [absorbingGadgetGraph_adj_inr_inl_inr_inl]
      dsimp only
      omega
    refine adj_and_color_of_eq hL hR hadj ?_
    rw [absorbingGadgetColor_b_b]
    ext
    dsimp only
    have hmin : min (3 * m + 2) (3 * m + 3) = 3 * m + 2 := min_eq_left (by omega)
    rw [hmin, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Any pattern embedding of `(absorbingGadgetGraph ℓ, absorbingGadgetColor ℓ)` into a graph
collection `G : Fin (4 * ℓ + 2) → SimpleGraph V` yields an absorbing gadget for the image of `A`
(`Fin (ℓ + 1)`) with gadget body `B ∪ C` and endpoints `g(b_0)` and `g(b_{3ℓ+1})`. -/
theorem isAbsorbingGadget_of_isPatternEmbedding {V : Type*} [DecidableEq V] {ℓ : ℕ}
    {G : Fin (4 * ℓ + 2) → SimpleGraph V}
    {g : (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) ↪ V}
    (hg : IsPatternEmbedding G (absorbingGadgetGraph ℓ) (absorbingGadgetColor ℓ) g) :
    IsAbsorbingGadget G
      (Finset.univ.image fun i ↦ g (.inl i))
      (Finset.univ.image fun r ↦ g (.inr r))
      (g (.inr (.inl 0)))
      (g (.inr (.inl (Fin.last (3 * ℓ + 1))))) := by
  rw [isAbsorbingGadget_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvL hvR
    rcases Finset.mem_image.mp hvL with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hvR with ⟨r, -, hr⟩
    exact Sum.inl_ne_inr (g.injective hr.symm)
  · exact Finset.mem_image.mpr ⟨.inl 0, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨.inl (Fin.last (3 * ℓ + 1)), Finset.mem_univ _, rfl⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (g.injective h)),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (g.injective h)),
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, -, rfl⟩
    let p : Fin (4 * ℓ + 2 + 1) → V := fun t ↦ g (gadgetPathVert r t)
    obtain ⟨hverts, hinj⟩ := gadgetPathVert_verts_and_injective r
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · rw [isPatternPath_iff]
      refine ⟨g.injective.comp hinj, fun s ↦ ?_⟩
      obtain ⟨hadj, hcol⟩ := gadgetPathVert_adj_and_color r s
      simpa only [id_eq, hcol] using hg.adj hadj
    · dsimp only [p]
      rw [gadgetPathVert_zero]
    · dsimp only [p]
      rw [gadgetPathVert_last]
    · rw [patternPathVerts_def]
      have hcomp : Finset.univ.image p = (Finset.univ.image (gadgetPathVert r)).image g := by
        rw [Finset.image_image]
        rfl
      rw [hcomp, hverts, Finset.image_insert, Finset.image_image]
      rfl

end PropAbsGag

end Papers.arxiv_2310_04138
