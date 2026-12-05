module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Truthe, "Merging two Hierarchies of
   Internal Contextual Grammars with Subregular Selection", arXiv:2309.08724,
   https://arxiv.org/abs/2309.08724, DOI: https://doi.org/10.4204/EPTCS.388.12. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.Subregular.Inclusions

import Mathlib.Data.Set.Finite.List

/-!
# Language Families and Internal Contextual Grammars with Subregular Selection

This module formalizes Section 2 of `arXiv:2309.08724` (*Merging two Hierarchies of Internal
Contextual Grammars with Subregular Selection* by Bianca Truthe):

* `LanguageFamily`, family inclusion (`⊆`), strict inclusion (`⊂`), and incomparability, together
  with the 16 subregular and regular language families of Section 2.1 (`fin`, `mon`, `nil`, `comb`,
  `def_`, `suf`, `ord`, `comm`, `circ`, `nc`, `ps`, `uf`, `reg`, `rlV`, `rlP`, `regZ`) and the
  set `subregularFamilies` (`\mathfrak{F}`, lines 336–341).
* Subalphabet-relativized selection pairs (`SelectionPair`), contextual grammars with selection in
  `F` (`ContextualGrammar`), internal derivation steps (`InternalStep`), reflexive-transitive
  internal derivations (`InternalDerives`), generated language (`internalLanguage`), and the
  operator `cIC` (`internalContextual`, Section 2.4, lines 477–517).
* **Lemma 2.2 (`l_context_gramm_monoton`)**: monotonicity `X ⊆ Y → cIC X ⊆ cIC Y`
  (`ic-hier-comp-rev.tex`, lines 666–670), together with empty-selection filtering, finite-union
  decomposition of selection pairs, and `cIC reg = cIC uf` (Figure 2 / Figure 3).
-/

public section

open scoped Computability
open PaperLib

namespace Papers.arxiv_2309_08724

/-- A family of formal languages over finite alphabets (`arXiv:2309.08724`, Section 2). -/
@[ext]
structure LanguageFamily where
  /-- Set `F.langs α` of languages over a finite alphabet `α` belonging to `F`. -/
  langs : ∀ (α : Type) [Fintype α], Set (Language α)

namespace LanguageFamily

/-- Membership predicate `F.mem α L` for a language `L : Language α` over a finite alphabet `α`. -/
abbrev mem (F : LanguageFamily) (α : Type) [Fintype α] (L : Language α) : Prop :=
  L ∈ F.langs α

/-- Set-theoretic inclusion of language families across all finite alphabets. -/
@[expose]
def Subset (X Y : LanguageFamily) : Prop :=
  ∀ (α : Type) [Fintype α] (L : Language α), X.mem α L → Y.mem α L

instance instHasSubset : HasSubset LanguageFamily := ⟨Subset⟩

/-- Characterization of `X ⊆ Y` on `LanguageFamily`. -/
theorem subset_iff (X Y : LanguageFamily) :
    X ⊆ Y ↔ ∀ (α : Type) [Fintype α] (L : Language α), X.mem α L → Y.mem α L := Iff.rfl

/-- Strict inclusion `X ⊂ Y` (`X ⊆ Y ∧ ¬ Y ⊆ X`) of language families. -/
@[expose]
def SSubset (X Y : LanguageFamily) : Prop :=
  X ⊆ Y ∧ ¬ Y ⊆ X

instance instHasSSubset : HasSSubset LanguageFamily := ⟨SSubset⟩

/-- Characterization of `X ⊂ Y` on `LanguageFamily`. -/
theorem ssubset_iff (X Y : LanguageFamily) : X ⊂ Y ↔ X ⊆ Y ∧ ¬ Y ⊆ X := Iff.rfl

/-- Set-theoretic incomparability (`¬ X ⊆ Y ∧ ¬ Y ⊆ X`) of two language families. -/
@[expose]
def Incomparable (X Y : LanguageFamily) : Prop :=
  ¬ X ⊆ Y ∧ ¬ Y ⊆ X

/-- Characterization of `LanguageFamily.Incomparable`. -/
theorem incomparable_iff (X Y : LanguageFamily) :
    Incomparable X Y ↔ ¬ X ⊆ Y ∧ ¬ Y ⊆ X := Iff.rfl

/-- Reflexivity of `LanguageFamily` inclusion. -/
theorem Subset.refl (X : LanguageFamily) : X ⊆ X :=
  fun _ _ _ h ↦ h

/-- Transitivity of `LanguageFamily` inclusion. -/
theorem Subset.trans {X Y Z : LanguageFamily} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) : X ⊆ Z :=
  fun α _ L hL ↦ hYZ α L (hXY α L hL)

/-- Antisymmetry of `LanguageFamily` inclusion. -/
theorem Subset.antisymm {X Y : LanguageFamily} (hXY : X ⊆ Y) (hYZ : Y ⊆ X) : X = Y := by
  ext α _ L
  exact ⟨hXY α L, hYZ α L⟩

/-- Underlying non-strict inclusion of a strict inclusion `X ⊂ Y`. -/
theorem SSubset.subset {X Y : LanguageFamily} (h : X ⊂ Y) : X ⊆ Y := h.1

/-- Non-reverse-inclusion witness of `X ⊂ Y`. -/
theorem SSubset.not_subset {X Y : LanguageFamily} (h : X ⊂ Y) : ¬ Y ⊆ X := h.2

/-- Strict inclusion implies inequality of language families. -/
theorem SSubset.ne {X Y : LanguageFamily} (h : X ⊂ Y) : X ≠ Y :=
  fun heq ↦ h.2 (heq ▸ Subset.refl X)

/-- Right composition of strict inclusion with inclusion. -/
theorem SSubset.trans_subset {X Y Z : LanguageFamily} (hXY : X ⊂ Y) (hYZ : Y ⊆ Z) : X ⊂ Z :=
  ⟨Subset.trans hXY.1 hYZ, fun hZX ↦ hXY.2 (Subset.trans hYZ hZX)⟩

/-- Left composition of inclusion with strict inclusion. -/
theorem Subset.trans_ssubset {X Y Z : LanguageFamily} (hXY : X ⊆ Y) (hYZ : Y ⊂ Z) : X ⊂ Z :=
  ⟨Subset.trans hXY hYZ.1, fun hZX ↦ hYZ.2 (Subset.trans hZX hXY)⟩

/-- Transitivity of strict inclusion on `LanguageFamily`. -/
theorem SSubset.trans {X Y Z : LanguageFamily} (hXY : X ⊂ Y) (hYZ : Y ⊂ Z) : X ⊂ Z :=
  SSubset.trans_subset hXY hYZ.1

/-- Symmetry of `LanguageFamily.Incomparable`. -/
theorem Incomparable.symm {X Y : LanguageFamily} (h : Incomparable X Y) : Incomparable Y X :=
  ⟨h.2, h.1⟩

/-- Incomparable language families are distinct. -/
theorem Incomparable.ne {X Y : LanguageFamily} (h : Incomparable X Y) : X ≠ Y :=
  fun heq ↦ h.1 (heq ▸ Subset.refl X)

/-- Family `FIN` of finite languages (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def fin : LanguageFamily where
  langs α _ := { L | (L : Set (List α)).Finite }

/-- Family `MON` of monoidal languages `L = V^*` (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def mon : LanguageFamily where
  langs _ _ := { L | Language.IsMonoidal L }

/-- Family `NIL` of nilpotent (finite or cofinite) languages (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def nil : LanguageFamily where
  langs _ _ := { L | Language.IsNilpotent L }

/-- Family `COMB` of combinational languages `V^* X` (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def comb : LanguageFamily where
  langs _ _ := { L | Language.IsCombinational L }

/-- Family `DEF` of definite languages `A ∪ V^* B` (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def def_ : LanguageFamily where
  langs _ _ := { L | Language.IsDefinite L }

/-- Family `SUF` of regular suffix-closed languages (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def suf : LanguageFamily where
  langs _ _ := { L | L.IsRegular ∧ Language.IsSuffixClosed L }

/-- Family `ORD` of ordered languages (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def ord : LanguageFamily where
  langs _ _ := { L | Language.IsOrdered L }

/-- Family `COMM` of regular commutative languages (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def comm : LanguageFamily where
  langs _ _ := { L | L.IsRegular ∧ Language.IsCommutative L }

/-- Family `CIRC` of regular circular languages (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def circ : LanguageFamily where
  langs _ _ := { L | L.IsRegular ∧ Language.IsCircular L }

/-- Family `NC` of regular non-counting (star-free) languages (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def nc : LanguageFamily where
  langs _ _ := { L | L.IsRegular ∧ Language.IsNonCounting L }

/-- Family `PS` of regular power-separating languages (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def ps : LanguageFamily where
  langs _ _ := { L | L.IsRegular ∧ Language.IsPowerSeparating L }

/-- Family `UF` of union-free languages (`arXiv:2309.08724`, Section 2.2). -/
@[expose]
def uf : LanguageFamily where
  langs _ _ := { L | Language.IsUnionFree L }

/-- Family `REG` of regular languages (`arXiv:2309.08724`, Section 2.1). -/
@[expose]
def reg : LanguageFamily where
  langs _ _ := { L | L.IsRegular }

/-- Family `RL_n^V` of languages generated by right-linear grammars with at most `n` nonterminals
(`arXiv:2309.08724`, Section 2.1.1). -/
@[expose]
def rlV (n : ℕ) : LanguageFamily where
  langs _ _ := { L | Language.HasRightLinearVarBound n L }

/-- Family `RL_n^P` of languages generated by right-linear grammars with at most `n` production
rules (`arXiv:2309.08724`, Section 2.1.1). -/
@[expose]
def rlP (n : ℕ) : LanguageFamily where
  langs _ _ := { L | Language.HasRightLinearRuleBound n L }

/-- Family `REG_n^Z` of languages accepted by deterministic finite automata with at most `n` states
(`arXiv:2309.08724`, Section 2.1.1). -/
@[expose]
def regZ (n : ℕ) : LanguageFamily where
  langs _ _ := { L | Language.HasDFAStateBound n L }

/-- The set `\mathfrak{F}` of all subregular language families under consideration in Section 2.2
(`ic-hier-comp-rev.tex`, lines 336–341). -/
def subregularFamilies : Set LanguageFamily :=
  {fin, mon, nil, comb, def_, suf, ord, comm, circ, nc, ps, uf} ∪
    { F | ∃ n ≥ 1, F = rlV n } ∪
    { F | ∃ n ≥ 1, F = rlP n } ∪
    { F | ∃ n ≥ 1, F = regZ n }

/-- Membership characterization for `LanguageFamily.subregularFamilies`. -/
theorem mem_subregularFamilies_iff (F : LanguageFamily) :
    F ∈ subregularFamilies ↔
      ((((F = fin ∨ F = mon ∨ F = nil ∨ F = comb ∨ F = def_ ∨ F = suf ∨ F = ord ∨
          F = comm ∨ F = circ ∨ F = nc ∨ F = ps ∨ F = uf) ∨
        (∃ n ≥ 1, F = rlV n)) ∨
        (∃ n ≥ 1, F = rlP n)) ∨
        (∃ n ≥ 1, F = regZ n)) := by
  simp [subregularFamilies, Set.mem_union]

end LanguageFamily

/-- A selection pair `(S, C)` over alphabet `V` for a language family `F` (`arXiv:2309.08724`,
Section 2.4, lines 484–486): `S` is a selection language over a subalphabet `U ⊆ V` belonging to
`F` with respect to `U`, and `C ⊆ V^* × V^*` is a finite set of non-empty contexts (`uv ≠ λ`). -/
structure SelectionPair (V : Type) [Fintype V] (F : LanguageFamily) where
  /-- Subalphabet `U ⊆ V` over which the selection language is defined. -/
  subalphabet : Finset V
  /-- Selection language over `subalphabet`. -/
  selLang : Language { x : V // x ∈ subalphabet }
  /-- Membership of `selLang` in the family `F` with respect to `subalphabet`. -/
  sel_mem : F.mem { x : V // x ∈ subalphabet } selLang
  /-- Finite set of contexts `(u, v) ∈ V^* × V^*`. -/
  contexts : Finset (List V × List V)
  /-- Non-emptiness condition `uv ≠ λ` for every context `(u, v) ∈ contexts`. -/
  contexts_nonempty : ∀ uv ∈ contexts, uv.1 ≠ [] ∨ uv.2 ≠ []

namespace SelectionPair

variable {V : Type} [Fintype V] {F : LanguageFamily}

/-- Image of `sp.selLang` inside `Language V` along the inclusion `sp.subalphabet ↪ V`. -/
@[expose]
def liftLang (sp : SelectionPair V F) : Language V :=
  Language.map Subtype.val sp.selLang

/-- Characterization of membership in `sp.liftLang`. -/
theorem mem_liftLang_iff (sp : SelectionPair V F) (w : List V) :
    w ∈ sp.liftLang ↔ ∃ u ∈ sp.selLang, u.map Subtype.val = w := Iff.rfl

/-- Every letter of a word in `sp.liftLang` belongs to `sp.subalphabet`. -/
theorem subset_subalphabet_of_mem_liftLang (sp : SelectionPair V F) {w : List V}
    (hw : w ∈ sp.liftLang) : ∀ a ∈ w, a ∈ sp.subalphabet := by
  obtain ⟨u, _, rfl⟩ := hw
  intro a ha
  obtain ⟨⟨b, hb⟩, _, rfl⟩ := List.mem_map.mp ha
  exact hb

/-- If every letter of `w` lies in `sp.subalphabet`, lifting `w` to `sp.subalphabet` characterizes
`w ∈ sp.liftLang`. -/
theorem mem_liftLang_iff_subtype (sp : SelectionPair V F) {w : List V}
    (hw : ∀ a ∈ w, a ∈ sp.subalphabet) :
    w ∈ sp.liftLang ↔ w.attach.map (fun x ↦ ⟨x.1, hw x.1 x.2⟩) ∈ sp.selLang := by
  constructor
  · rintro ⟨u, hu, heq⟩
    have hu_eq : u = w.attach.map (fun x ↦ ⟨x.1, hw x.1 x.2⟩) := by
      apply List.map_injective_iff.mpr Subtype.val_injective
      rw [heq, List.map_map]
      conv_lhs => rw [← List.attach_map_subtype_val w]
      rfl
    exact hu_eq ▸ hu
  · intro hm
    refine ⟨w.attach.map (fun x ↦ ⟨x.1, hw x.1 x.2⟩), hm, ?_⟩
    rw [List.map_map]
    exact List.attach_map_subtype_val w

/-- View a `SelectionPair V X` as a `SelectionPair V Y` along an inclusion `X ⊆ Y`. -/
def mapFamily {X Y : LanguageFamily} (hXY : X ⊆ Y) (sp : SelectionPair V X) :
    SelectionPair V Y where
  subalphabet := sp.subalphabet
  selLang := sp.selLang
  sel_mem := hXY _ sp.selLang sp.sel_mem
  contexts := sp.contexts
  contexts_nonempty := sp.contexts_nonempty

@[simp]
theorem liftLang_mapFamily {X Y : LanguageFamily} (hXY : X ⊆ Y) (sp : SelectionPair V X) :
    (sp.mapFamily hXY).liftLang = sp.liftLang := by
  rfl

end SelectionPair

/-- A contextual grammar `G = (V, S, A)` with selection in `F` (`arXiv:2309.08724`, Section 2.4,
lines 479–488). -/
structure ContextualGrammar (V : Type) [Fintype V] (F : LanguageFamily) where
  /-- Finite list of selection pairs `(S, C)` (representing a finite set `\mathcal{S}`). -/
  pairs : List (SelectionPair V F)
  /-- Finite set `A ⊆ V^*` of axiom words. -/
  axioms : Finset (List V)

namespace ContextualGrammar

variable {V : Type} [Fintype V] {F : LanguageFamily}

/-- Direct internal derivation step `x ⇒ y` in `G` (`arXiv:2309.08724`, lines 499–505):
`x = x₁ ++ x₂ ++ x₃` and `y = x₁ ++ u ++ x₂ ++ v ++ x₃` for some `(S, C) ∈ G.pairs`, `x₂ ∈ S`,
and `(u, v) ∈ C`. -/
@[expose]
def InternalStep (G : ContextualGrammar V F) (x y : List V) : Prop :=
  ∃ sp ∈ G.pairs, ∃ x₁ x₂ x₃ : List V, ∃ uv ∈ sp.contexts,
    x = x₁ ++ x₂ ++ x₃ ∧ x₂ ∈ sp.liftLang ∧ y = x₁ ++ uv.1 ++ x₂ ++ uv.2 ++ x₃

/-- Characterization of `ContextualGrammar.InternalStep`. -/
theorem internalStep_iff (G : ContextualGrammar V F) (x y : List V) :
    G.InternalStep x y ↔
      ∃ sp ∈ G.pairs, ∃ x₁ x₂ x₃ : List V, ∃ uv ∈ sp.contexts,
        x = x₁ ++ x₂ ++ x₃ ∧ x₂ ∈ sp.liftLang ∧ y = x₁ ++ uv.1 ++ x₂ ++ uv.2 ++ x₃ := Iff.rfl

/-- Every direct internal derivation step strictly increases word length (`|uv| ≥ 1`). -/
theorem InternalStep.length_lt {G : ContextualGrammar V F} {x y : List V}
    (h : G.InternalStep x y) : x.length < y.length := by
  obtain ⟨sp, _, x₁, x₂, x₃, uv, huv, rfl, _, rfl⟩ := h
  rcases sp.contexts_nonempty uv huv with hu | hv
  · have hpos : 1 ≤ uv.1.length := List.length_pos_iff.mpr hu
    simp only [List.length_append]; omega
  · have hpos : 1 ≤ uv.2.length := List.length_pos_iff.mpr hv
    simp only [List.length_append]; omega

/-- Reflexive-transitive closure `x ⇒^* z` of `G.InternalStep` (`arXiv:2309.08724`, line 510). -/
abbrev InternalDerives (G : ContextualGrammar V F) : List V → List V → Prop :=
  Relation.ReflTransGen G.InternalStep

/-- Equivalence of single-step derivations lifts to equivalence of multi-step derivations. -/
theorem internalDerives_congr {X Y : LanguageFamily} {G₁ : ContextualGrammar V X}
    {G₂ : ContextualGrammar V Y} (hstep : ∀ x y, G₁.InternalStep x y ↔ G₂.InternalStep x y)
    (x z : List V) : G₁.InternalDerives x z ↔ G₂.InternalDerives x z := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((hstep _ _).mp hs)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((hstep _ _).mpr hs)

/-- Word length is non-decreasing along `G.InternalDerives`. -/
theorem InternalDerives.length_le {G : ContextualGrammar V F} {x z : List V}
    (h : G.InternalDerives x z) : x.length ≤ z.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (Nat.le_of_lt hstep.length_lt)

/-- The language `L(G) = { z | ∃ x ∈ G.axioms, x ⇒^* z }` generated internally by `G`
(`arXiv:2309.08724`, lines 511–513). -/
@[expose]
def internalLanguage (G : ContextualGrammar V F) : Language V :=
  { z | ∃ x ∈ G.axioms, G.InternalDerives x z }

@[simp]
theorem mem_internalLanguage_iff (G : ContextualGrammar V F) (z : List V) :
    z ∈ G.internalLanguage ↔ ∃ x ∈ G.axioms, G.InternalDerives x z := Iff.rfl

/-- Every axiom of `G` belongs to `G.internalLanguage`. -/
theorem axiom_mem_internalLanguage (G : ContextualGrammar V F) {x : List V}
    (hx : x ∈ G.axioms) : x ∈ G.internalLanguage :=
  ⟨x, hx, Relation.ReflTransGen.refl⟩

/-- `G.internalLanguage` is closed under `G.InternalStep`. -/
theorem step_mem_internalLanguage (G : ContextualGrammar V F) {x y : List V}
    (hx : x ∈ G.internalLanguage) (hxy : G.InternalStep x y) : y ∈ G.internalLanguage := by
  obtain ⟨a, ha, hder⟩ := hx
  exact ⟨a, ha, hder.tail hxy⟩

/-- Decomposition of any non-axiom word in `G.internalLanguage` into its final `InternalStep`. -/
theorem exists_prev_of_mem_internalLanguage {G : ContextualGrammar V F} {z : List V}
    (hz : z ∈ G.internalLanguage) (hnot_ax : z ∉ G.axioms) :
    ∃ w ∈ G.internalLanguage, G.InternalStep w z := by
  obtain ⟨x, hx, hder⟩ := hz
  cases hder with
  | refl => exact absurd hx hnot_ax
  | tail hprev hstep => exact ⟨_, ⟨x, hx, hprev⟩, hstep⟩

/-- Maximum length among all axiom words in `G.axioms`. -/
def maxAxiomLen (G : ContextualGrammar V F) : ℕ :=
  G.axioms.sup List.length

/-- Every axiom `x ∈ G.axioms` has `x.length ≤ G.maxAxiomLen`. -/
theorem length_le_maxAxiomLen (G : ContextualGrammar V F) {x : List V} (hx : x ∈ G.axioms) :
    x.length ≤ G.maxAxiomLen :=
  Finset.le_sup (f := List.length) hx

/-- Maximum context length `|u| + |v|` across all selection pairs of `G`. -/
def maxContextLen (G : ContextualGrammar V F) : ℕ :=
  (G.pairs.map fun sp ↦ sp.contexts.sup fun uv ↦ uv.1.length + uv.2.length).foldr max 0

/-- Every context `(u, v) ∈ sp.contexts` for `sp ∈ G.pairs` has `u.length + v.length ≤
G.maxContextLen`. -/
theorem context_length_le_maxContextLen (G : ContextualGrammar V F) {sp : SelectionPair V F}
    (hsp : sp ∈ G.pairs) {uv : List V × List V} (huv : uv ∈ sp.contexts) :
    uv.1.length + uv.2.length ≤ G.maxContextLen := by
  have h1 : uv.1.length + uv.2.length ≤ sp.contexts.sup fun p ↦ p.1.length + p.2.length :=
    Finset.le_sup (f := fun p : List V × List V ↦ p.1.length + p.2.length) huv
  have h2 : ∀ (ns : List ℕ) (m : ℕ), m ∈ ns → m ≤ ns.foldr max 0 := by
    intro ns m hm
    induction ns with
    | nil => cases hm
    | cons a ns ih =>
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact le_max_left _ _
      · exact (ih hm').trans (le_max_right _ _)
  exact h1.trans (h2 _ _ (List.mem_map.mpr ⟨sp, hsp, rfl⟩))

/-- View a `ContextualGrammar V X` as a `ContextualGrammar V Y` along `X ⊆ Y`. -/
def mapFamily {X Y : LanguageFamily} (hXY : X ⊆ Y) (G : ContextualGrammar V X) :
    ContextualGrammar V Y where
  pairs := G.pairs.map (SelectionPair.mapFamily hXY)
  axioms := G.axioms

@[simp]
theorem internalLanguage_mapFamily {X Y : LanguageFamily} (hXY : X ⊆ Y)
    (G : ContextualGrammar V X) :
    (G.mapFamily hXY).internalLanguage = G.internalLanguage := by
  have hstep : ∀ x y, (G.mapFamily hXY).InternalStep x y ↔ G.InternalStep x y := by
    intro x y
    simp only [InternalStep, mapFamily, List.mem_map]
    constructor
    · rintro ⟨_, ⟨sp, hsp, rfl⟩, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
      exact ⟨sp, hsp, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
    · rintro ⟨sp, hsp, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
      exact ⟨sp.mapFamily hXY, ⟨sp, hsp, rfl⟩, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
  ext z
  rw [mem_internalLanguage_iff, mem_internalLanguage_iff]
  exact exists_congr fun x ↦ and_congr Iff.rfl (internalDerives_congr hstep x z)

end ContextualGrammar

/-- The operator `\mathcal{IC}(F)` (`internalContextual F`, `arXiv:2309.08724`, line 514): the
family of all languages generated internally by contextual grammars with selection in `F`. -/
@[expose]
def cIC (F : LanguageFamily) : LanguageFamily where
  langs V _ := { L | ∃ G : ContextualGrammar V F, G.internalLanguage = L }

/-- Alias `internalContextual` for `cIC`. -/
abbrev internalContextual : LanguageFamily → LanguageFamily := cIC

/-- **Lemma 2.2 (`l-context-gramm-monoton`, `ic-hier-comp-rev.tex` lines 666–670)**:
for any two language classes `X` and `Y` with `X ⊆ Y`, `\mathcal{IC}(X) ⊆ \mathcal{IC}(Y)`. -/
theorem l_context_gramm_monoton {X Y : LanguageFamily} (hXY : X ⊆ Y) :
    cIC X ⊆ cIC Y := by
  rintro V _ L ⟨G, rfl⟩
  exact ⟨G.mapFamily hXY, G.internalLanguage_mapFamily hXY⟩

/-- Removing selection pairs whose selection language is empty (`0`) preserves the generated
internal contextual language; if every non-empty selection language in `X` belongs to `Y`, then
`cIC X ⊆ cIC Y`. -/
theorem cIC_subset_of_nonempty_sel {X Y : LanguageFamily}
    (hXY : ∀ (α : Type) [Fintype α] (L : Language α), X.mem α L → L ≠ 0 → Y.mem α L) :
    cIC X ⊆ cIC Y := by
  classical
  rintro V _ L ⟨G, rfl⟩
  let convertPair : SelectionPair V X → List (SelectionPair V Y) := fun sp ↦
    if h0 : sp.selLang = 0 then []
    else [⟨sp.subalphabet, sp.selLang, hXY _ sp.selLang sp.sel_mem h0,
      sp.contexts, sp.contexts_nonempty⟩]
  let G' : ContextualGrammar V Y := ⟨G.pairs.flatMap convertPair, G.axioms⟩
  refine ⟨G', ?_⟩
  have hstep : ∀ x y, G'.InternalStep x y ↔ G.InternalStep x y := by
    intro x y
    simp only [ContextualGrammar.InternalStep, G', List.mem_flatMap]
    constructor
    · rintro ⟨sp', ⟨sp, hsp, hmem⟩, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
      by_cases h0 : sp.selLang = 0
      · simp [convertPair, h0] at hmem
      · simp only [convertPair, h0, ↓reduceDIte, List.mem_singleton] at hmem
        subst hmem
        exact ⟨sp, hsp, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
    · rintro ⟨sp, hsp, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
      have h0 : sp.selLang ≠ 0 := by
        intro hzero
        obtain ⟨u, hu, _⟩ := hx₂
        rw [hzero] at hu
        exact Language.notMem_zero u hu
      refine ⟨⟨sp.subalphabet, sp.selLang, hXY _ sp.selLang sp.sel_mem h0,
        sp.contexts, sp.contexts_nonempty⟩, ⟨sp, hsp, by simp [convertPair, h0]⟩,
        x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
  ext z
  rw [ContextualGrammar.mem_internalLanguage_iff, ContextualGrammar.mem_internalLanguage_iff]
  exact exists_congr fun x ↦ and_congr Iff.rfl (ContextualGrammar.internalDerives_congr hstep x z)

/-- Finite-union invariance of `cIC`: if every language in `X` decomposes as a finite `List.sum`
of languages in `Y`, then `cIC X ⊆ cIC Y`. -/
theorem cIC_subset_of_sum_decomp {X Y : LanguageFamily}
    (hsum : ∀ (α : Type) [Fintype α] (L : Language α), X.mem α L →
      ∃ Ls : List (Language α), (∀ S ∈ Ls, Y.mem α S) ∧ L = Ls.sum) :
    cIC X ⊆ cIC Y := by
  classical
  rintro V _ L ⟨G, rfl⟩
  have hmem_sum : ∀ {β : Type} (Ls : List (Language β)) (u : List β),
      u ∈ Ls.sum ↔ ∃ S ∈ Ls, u ∈ S := by
    intro β Ls u
    induction Ls with
    | nil => simp [Language.notMem_zero]
    | cons S Ls ih =>
      simp only [List.sum_cons, Language.mem_add, List.mem_cons, ih]
      exact ⟨by rintro (hu | ⟨S', hS', hu⟩); exacts [⟨S, Or.inl rfl, hu⟩, ⟨S', Or.inr hS', hu⟩],
             by rintro ⟨S', rfl | hS', hu⟩; exacts [Or.inl hu, Or.inr ⟨S', hS', hu⟩]⟩
  let expandPair (sp : SelectionPair V X) : List (SelectionPair V Y) :=
    let h := hsum _ sp.selLang sp.sel_mem
    h.choose.attach.map fun ⟨S, hS⟩ ↦
      ⟨sp.subalphabet, S, h.choose_spec.1 S hS, sp.contexts, sp.contexts_nonempty⟩
  let G' : ContextualGrammar V Y := ⟨G.pairs.flatMap expandPair, G.axioms⟩
  refine ⟨G', ?_⟩
  have hstep : ∀ x y, G'.InternalStep x y ↔ G.InternalStep x y := by
    intro x y
    simp only [ContextualGrammar.InternalStep, G', List.mem_flatMap]
    constructor
    · rintro ⟨sp', ⟨sp, hsp, hmem⟩, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
      simp only [expandPair, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨S, hS, rfl⟩ := hmem
      obtain ⟨u, huS, rfl⟩ := hx₂
      have hsum_eq := (hsum _ sp.selLang sp.sel_mem).choose_spec.2
      have hu_sum : (u : List { x : V // x ∈ sp.subalphabet }) ∈
          (hsum _ sp.selLang sp.sel_mem).choose.sum :=
        (hmem_sum _ u).mpr ⟨S, hS, huS⟩
      have hu_sel : (u : List { x : V // x ∈ sp.subalphabet }) ∈ sp.selLang :=
        (Set.ext_iff.mp hsum_eq u).mpr hu_sum
      exact ⟨sp, hsp, x₁, u.map Subtype.val, x₃, uv, huv, hx, ⟨u, hu_sel, rfl⟩, hy⟩
    · rintro ⟨sp, hsp, x₁, x₂, x₃, uv, huv, hx, ⟨u, hu_sel, rfl⟩, hy⟩
      have hsum_eq := (hsum _ sp.selLang sp.sel_mem).choose_spec.2
      have hu_sum : u ∈ (hsum _ sp.selLang sp.sel_mem).choose.sum :=
        (Set.ext_iff.mp hsum_eq u).mp hu_sel
      obtain ⟨S, hS, huS⟩ := (hmem_sum _ u).mp hu_sum
      refine ⟨⟨sp.subalphabet, S, (hsum _ sp.selLang sp.sel_mem).choose_spec.1 S hS,
        sp.contexts, sp.contexts_nonempty⟩,
        ⟨sp, hsp, List.mem_map.mpr ⟨⟨S, hS⟩, List.mem_attach _ _, rfl⟩⟩,
        x₁, u.map Subtype.val, x₃, uv, huv, hx, ⟨u, huS, rfl⟩, hy⟩
  ext z
  rw [ContextualGrammar.mem_internalLanguage_iff, ContextualGrammar.mem_internalLanguage_iff]
  exact exists_congr fun x ↦ and_congr Iff.rfl (ContextualGrammar.internalDerives_congr hstep x z)

/-- Equality `\mathcal{IC}(\mathit{REG}) = \mathcal{IC}(\mathit{UF})` depicted at the top of
Figures 2 and 3 (`ic-hier-comp-rev.tex`, lines 532 and 1135). -/
theorem cIC_reg_eq_cIC_uf : cIC .reg = cIC .uf := by
  apply LanguageFamily.Subset.antisymm
  · exact cIC_subset_of_sum_decomp fun α _ L hL ↦ Language.exists_unionFree_list_of_isRegular hL
  · exact l_context_gramm_monoton fun _ _ _ h ↦ h.isRegular

/-- Splitting a list at its first occurrence of a marker element `a` is unique. -/
theorem unique_split_of_notMem {α : Type*} {a : α} {l₁ r₁ l₂ r₂ : List α}
    (heq : l₁ ++ [a] ++ r₁ = l₂ ++ [a] ++ r₂) (hl₁ : a ∉ l₁) (hl₂ : a ∉ l₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simpa using heq
    | cons b l₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) hl₂
  | cons x l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) hl₁
    | cons y l₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨rfl, rfl⟩ := ih hrest (fun h ↦ hl₁ (List.mem_cons_of_mem _ h))
        (fun h ↦ hl₂ (List.mem_cons_of_mem _ h))
      exact ⟨rfl, rfl⟩

/-- Alias for `unique_split_of_notMem`. -/
abbrev unique_split_single {α : Type*} {a : α} {l₁ r₁ l₂ r₂ : List α}
    (heq : l₁ ++ [a] ++ r₁ = l₂ ++ [a] ++ r₂) (hl₁ : a ∉ l₁) (hl₂ : a ∉ l₂) :
    l₁ = l₂ ∧ r₁ = r₂ :=
  unique_split_of_notMem heq hl₁ hl₂

end Papers.arxiv_2309_08724
