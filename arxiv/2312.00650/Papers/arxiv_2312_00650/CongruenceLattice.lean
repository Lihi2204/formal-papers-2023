module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Bašić, Paul Ellis, Dana C. Ernst,
   Danijela Popović, Nándor Sieben, "Categories of impartial rulegraphs and gamegraphs",
   arXiv:2312.00650, https://arxiv.org/abs/2312.00650v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00650.Basic
public import Papers.arxiv_2312_00650.OptionPreserving
public import Papers.arxiv_2312_00650.Quotients
public import Papers.arxiv_2312_00650.MinimumQuotient

import Mathlib.Tactic.FinCases

/-!
# Emulational Equivalence, Congruence Lattices, and the Fourth Isomorphism Theorem

This module formalizes the second half of Section 7 of `arXiv:2312.00650`, covering emulational
equivalence, the complete lattice of
congruence relations, and the Fourth Isomorphism Theorem:

1. **Emulational equivalence**: `EmulationalEquiv`, `emulationalEquiv_equivalence`,
   `GamegraphEmulationalEquiv`, `gamegraphEmulationalEquiv_equivalence`,
   `emulationalEquiv_iff_exists_cospan`, `emulationalEquiv_iff_minimumQuotient_iso`, and the
   non-existence counterexample `fig16G`, `fig16H`, `fig16K`.
2. **Complete lattice of congruences and Erratum #2 counterexample**: `instCompleteLatticeCon`
   defined via generated joins (`completeLatticeOfSup`), `isSimple_iff_subsingleton_con`, and
   `con_inf_not_inter_counterexample` showing that pointwise intersection of congruences need not
   be a congruence.
3. **Fourth Isomorphism Theorem**: `quotientCon`, `pullbackCon`, `fourthIsoTheorem`, and the
   6-position lattice example `fig17R` / `fig17_4thIso`.

## Main declarations

- `EmulationalEquiv`, `emulationalEquiv_equivalence`, `GamegraphEmulationalEquiv`,
  `gamegraphEmulationalEquiv_equivalence`, `emulationalEquiv_iff_exists_cospan`,
  `emulationalEquiv_iff_minimumQuotient_iso`, `fig16G`, `fig16H`, `fig16K`,
  `fig16_not_exists_optionPreserving`
- `instCompleteLatticeCon`, `isSimple_iff_subsingleton_con`, `con_inf_not_inter_counterexample`
- `quotientCon`, `pullbackCon`, `fourthIsoTheorem`, `fig17R`, `fig17_4thIso`

## Source correspondence

- `main.tex`:
  - Emulational equivalence: `EmulationalEquiv`, `GamegraphEmulationalEquiv`,
    `\label{prop:equivalence between emulationally equivalent and option preserving}`
    (`emulationalEquiv_iff_exists_cospan`), `emulationalEquiv_iff_minimumQuotient_iso`,
    `\label{fig:DaniejelasCounterexample}` (`fig16G`, `fig16H`, `fig16K`,
    `fig16_not_exists_optionPreserving`).
  - Complete lattice of congruences: `instCompleteLatticeCon`, `isSimple_iff_subsingleton_con`.
  - Fourth Isomorphism Theorem: `\label{prop:fourth iso theorem}` (`fourthIsoTheorem`),
    `\label{fig:4thIso}` (`fig17R`, `fig17_4thIso`).

## Formalization Notes

- **Erratum #2** (`main.tex`, proof of the complete-lattice
  proposition, lines 1717–1719): the proof asserts that for any family `𝒜 ⊆ Con(R)`, the lattice
  meet is the pointwise intersection `⋂ 𝒜`. This assertion is false in general because the
  pointwise intersection of two congruence relations need not be a congruence relation (witnessed
  on a 6-position rulegraph by `con_inf_not_inter_counterexample`). The proposition itself holds
  by constructing `Con R` as a complete lattice from arbitrary congruence joins (the equivalence
  closure of the union), as formalized in `instCompleteLatticeCon`.
-/

@[expose] public section

open Function Relation Set

namespace Papers.arxiv_2312_00650

universe u

/-! ### 4. Emulational equivalence and non-existence counterexample -/

section EmulationalEquivalence

/-- Two rulegraphs `R` and `S` are *emulationally equivalent* if they admit isomorphic quotient
rulegraphs `R.quotient c₁ ≅ S.quotient c₂`. -/
def EmulationalEquiv (R S : Rulegraph.{u}) : Prop :=
  ∃ (c₁ : Con R) (c₂ : Con S), Nonempty ((R.quotient c₁).digraph.Iso (S.quotient c₂).digraph)

/-- Definitional unfolding of `EmulationalEquiv`. -/
lemma emulationalEquiv_def (R S : Rulegraph.{u}) :
    EmulationalEquiv R S =
      ∃ (c₁ : Con R) (c₂ : Con S),
        Nonempty ((R.quotient c₁).digraph.Iso (S.quotient c₂).digraph) := rfl

/-- Characterization of `EmulationalEquiv`. -/
@[grind =] theorem emulationalEquiv_iff {R S : Rulegraph.{u}} :
    EmulationalEquiv R S ↔
      ∃ (c₁ : Con R) (c₂ : Con S),
        Nonempty ((R.quotient c₁).digraph.Iso (S.quotient c₂).digraph) := .rfl

private def induceRangeIso {T X : Type*} {D : Digraph T} {α : X → T}
    (hαs : Function.Surjective α) :
    (D.induce (Set.range α)).Iso D where
  toFun x := x.1
  invFun t := ⟨t, hαs t⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := @fun _ _ ↦ Digraph.induce_adj.symm

/-- `R` and `S` are emulationally equivalent iff there is a rulegraph `T` receiving surjective
option-preserving maps from both `R` and `S`. -/
theorem emulationalEquiv_iff_exists_cospan {R S : Rulegraph.{u}} :
    EmulationalEquiv R S ↔
      ∃ (T : Rulegraph.{u}) (α : R → T) (β : S → T),
        IsOptionPreserving R.digraph T.digraph α ∧ Function.Surjective α ∧
        IsOptionPreserving S.digraph T.digraph β ∧ Function.Surjective β := by
  constructor
  · rintro ⟨c₁, c₂, ⟨φ⟩⟩
    refine ⟨S.quotient c₂, φ ∘ Quotient.mk c₁.toSetoid, Quotient.mk c₂.toSetoid,
      IsOptionPreserving.comp (fun p ↦ φ.outNeighborSet_apply p)
        (quotient_mk_optionPreserving R c₁),
      φ.surjective.comp Quotient.mk_surjective,
      quotient_mk_optionPreserving S c₂, Quotient.mk_surjective⟩
  · rintro ⟨T, α, β, hα, hαs, hβ, hβs⟩
    let c₁ : Con R := Con.ker α (fun p ↦ hα p)
    let c₂ : Con S := Con.ker β (fun q ↦ hβ q)
    have φ₁ : (R.quotient c₁).digraph.Iso T.digraph :=
      (firstIsoTheorem α (fun p ↦ hα p)).trans (induceRangeIso hαs)
    have φ₂ : (S.quotient c₂).digraph.Iso T.digraph :=
      (firstIsoTheorem β (fun q ↦ hβ q)).trans (induceRangeIso hβs)
    exact ⟨c₁, c₂, ⟨φ₁.trans φ₂.symm⟩⟩

/-- Two rulegraphs are emulationally equivalent iff their minimum quotients are isomorphic. -/
theorem emulationalEquiv_iff_minimumQuotient_iso {R S : Rulegraph.{u}} :
    EmulationalEquiv R S ↔ Nonempty (R.minimumQuotient.digraph.Iso S.minimumQuotient.digraph) := by
  constructor
  · intro h
    obtain ⟨T, α, β, hα, hαs, hβ, hβs⟩ := emulationalEquiv_iff_exists_cospan.mp h
    let qT : T → T.minimumQuotient := Quotient.mk (Con.bowtie T).toSetoid
    have hqT : IsOptionPreserving T.digraph T.minimumQuotient.digraph qT :=
      quotient_mk_optionPreserving T (Con.bowtie T)
    have hqTs : Function.Surjective qT := Quotient.mk_surjective
    obtain ⟨φR⟩ := iso_minimumQuotient_of_surjective_isSimple (hqT.comp hα) (hqTs.comp hαs)
      (isSimple_minimumQuotient T)
    obtain ⟨φS⟩ := iso_minimumQuotient_of_surjective_isSimple (hqT.comp hβ) (hqTs.comp hβs)
      (isSimple_minimumQuotient T)
    exact ⟨φR.trans φS.symm⟩
  · rintro ⟨φ⟩
    exact ⟨Con.bowtie R, Con.bowtie S, ⟨φ⟩⟩

/-- Emulational equivalence is an equivalence relation on `Rulegraph.{u}`. -/
theorem emulationalEquiv_equivalence : Equivalence (EmulationalEquiv.{u}) where
  refl _ := emulationalEquiv_iff_minimumQuotient_iso.mpr ⟨RelIso.refl _⟩
  symm h :=
    emulationalEquiv_iff_minimumQuotient_iso.mpr
      ⟨(emulationalEquiv_iff_minimumQuotient_iso.mp h).some.symm⟩
  trans h₁ h₂ :=
    emulationalEquiv_iff_minimumQuotient_iso.mpr
      ⟨(emulationalEquiv_iff_minimumQuotient_iso.mp h₁).some.trans
        (emulationalEquiv_iff_minimumQuotient_iso.mp h₂).some⟩

/-- Emulational equivalence on gamegraphs `G` and `H`: existence of congruences with isomorphic
quotient gamegraphs. -/
def GamegraphEmulationalEquiv (G H : Gamegraph.{u}) : Prop :=
  ∃ (c₁ : Con G.toRulegraph) (c₂ : Con H.toRulegraph),
    Nonempty ((G.quotient c₁).digraph.Iso (H.quotient c₂).digraph)

/-- Two gamegraphs are emulationally equivalent iff their underlying rulegraphs are. -/
theorem gamegraphEmulationalEquiv_iff {G H : Gamegraph.{u}} :
    GamegraphEmulationalEquiv G H ↔ EmulationalEquiv G.toRulegraph H.toRulegraph := .rfl

/-- Two gamegraphs are emulationally equivalent iff their minimum quotients are isomorphic. -/
theorem gamegraphEmulationalEquiv_iff_minimumQuotient_iso {G H : Gamegraph.{u}} :
    GamegraphEmulationalEquiv G H ↔
      Nonempty (G.minimumQuotient.digraph.Iso H.minimumQuotient.digraph) :=
  emulationalEquiv_iff_minimumQuotient_iso

/-- Emulational equivalence is an equivalence relation on `Gamegraph.{u}`. -/
theorem gamegraphEmulationalEquiv_equivalence : Equivalence (GamegraphEmulationalEquiv.{u}) :=
  emulationalEquiv_equivalence.comap Gamegraph.toRulegraph

/-- Decidable adjacency relation for `fig16GDigraph`. -/
abbrev fig16GAdj (u v : Fin 7) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
  (u = 1 ∧ (v = 4 ∨ v = 5)) ∨
  (u = 2 ∧ v = 4) ∨
  (u = 3 ∧ (v = 4 ∨ v = 6)) ∨
  (u = 4 ∧ v = 5)

/-- Move digraph for the 7-position gamegraph `fig16G` (`0=a, 1=b₁, 2=b₂, 3=b₃, 4=c, 5=d₁, 6=d₂`).
-/
def fig16GDigraph : Digraph (Fin 7) where
  Adj := fig16GAdj

instance : DecidableRel fig16GDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig16GAdj u v))

/-- The 7-position gamegraph `fig16G` from the emulational-equivalence counterexample. -/
def fig16G : Gamegraph.{0} :=
  Gamegraph.ofFiniteUniqueSource
    { carrier := Fin 7
      digraph := fig16GDigraph
      wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun x : Fin 7 ↦ 6 - x.1)
        fun {u v} h ↦ by
          rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide }
    0
    (fun u hu ↦ by
      rcases hu with ⟨_, h | h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ <;> cases h)
    (fun s hs ↦ by
      fin_cases s
      · rfl
      · exact (hs 0 (.inl ⟨rfl, .inl rfl⟩)).elim
      · exact (hs 0 (.inl ⟨rfl, .inr (.inl rfl)⟩)).elim
      · exact (hs 0 (.inl ⟨rfl, .inr (.inr rfl)⟩)).elim
      · exact (hs 2 (.inr (.inr (.inl ⟨rfl, rfl⟩)))).elim
      · exact (hs 4 (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))).elim
      · exact (hs 3 (.inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩))))).elim)

/-- Decidable adjacency relation for `fig16HDigraph`. -/
abbrev fig16HAdj (u v : Fin 8) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
  (u = 1 ∧ v = 4) ∨
  (u = 2 ∧ (v = 5 ∨ v = 6)) ∨
  (u = 3 ∧ (v = 5 ∨ v = 7)) ∨
  (u = 4 ∧ v = 6) ∨
  (u = 5 ∧ v = 7)

/-- Move digraph for the 8-position gamegraph `fig16H`
(`0=s₁, 1=s₂₁, 2=s₂₂, 3=s₂₃, 4=s₃₁, 5=s₃₂, 6=s₄₁, 7=s₄₂`). -/
def fig16HDigraph : Digraph (Fin 8) where
  Adj := fig16HAdj

instance : DecidableRel fig16HDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig16HAdj u v))

/-- The 8-position gamegraph `fig16H` from the emulational-equivalence counterexample. -/
def fig16H : Gamegraph.{0} :=
  Gamegraph.ofFiniteUniqueSource
    { carrier := Fin 8
      digraph := fig16HDigraph
      wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun x : Fin 8 ↦ 7 - x.1)
        fun {u v} h ↦ by
          rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
            ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide }
    0
    (fun u hu ↦ by
      rcases hu with ⟨_, h | h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        cases h)
    (fun s hs ↦ by
      fin_cases s
      · rfl
      · exact (hs 0 (.inl ⟨rfl, .inl rfl⟩)).elim
      · exact (hs 0 (.inl ⟨rfl, .inr (.inl rfl)⟩)).elim
      · exact (hs 0 (.inl ⟨rfl, .inr (.inr rfl)⟩)).elim
      · exact (hs 1 (.inr (.inl ⟨rfl, rfl⟩))).elim
      · exact (hs 2 (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))).elim
      · exact (hs 4 (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))).elim
      · exact (hs 5 (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))).elim)

/-- Decidable adjacency relation for `fig16KDigraph`. -/
abbrev fig16KAdj (u v : Fin 5) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ v = 3) ∨
  (u = 2 ∧ (v = 3 ∨ v = 4)) ∨
  (u = 3 ∧ v = 4)

/-- Move digraph for the 5-position simple quotient gamegraph `fig16K`
(`0=1, 1=2₁, 2=2₂, 3=3, 4=4`). -/
def fig16KDigraph : Digraph (Fin 5) where
  Adj := fig16KAdj

instance : DecidableRel fig16KDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig16KAdj u v))

/-- The 5-position common minimum quotient `fig16K`. -/
def fig16K : Gamegraph.{0} :=
  Gamegraph.ofFiniteUniqueSource
    { carrier := Fin 5
      digraph := fig16KDigraph
      wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun x : Fin 5 ↦ 4 - x.1)
        fun {u v} h ↦ by
          rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide }
    0
    (fun u hu ↦ by
      rcases hu with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ <;> cases h)
    (fun s hs ↦ by
      fin_cases s
      · rfl
      · exact (hs 0 (.inl ⟨rfl, .inl rfl⟩)).elim
      · exact (hs 0 (.inl ⟨rfl, .inr rfl⟩)).elim
      · exact (hs 1 (.inr (.inl ⟨rfl, rfl⟩))).elim
      · exact (hs 3 (.inr (.inr (.inr ⟨rfl, rfl⟩)))).elim)

/-- Surjective option-preserving map `fig16Alpha : fig16G → fig16K`. -/
def fig16Alpha : Fin 7 → Fin 5
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 4

/-- Surjective option-preserving map `fig16Beta : fig16H → fig16K`. -/
def fig16Beta : Fin 8 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 4
  | 7 => 4

/-- `fig16Alpha` and `fig16Beta` are surjective and option preserving, so `fig16G` and `fig16H`
are emulationally equivalent. -/
theorem fig16_emulationalEquiv :
    IsOptionPreserving fig16G.digraph fig16K.digraph fig16Alpha ∧
    Function.Surjective fig16Alpha ∧
    IsOptionPreserving fig16H.digraph fig16K.digraph fig16Beta ∧
    Function.Surjective fig16Beta ∧
    EmulationalEquiv fig16G.toRulegraph fig16H.toRulegraph := by
  have hα : IsOptionPreserving fig16G.digraph fig16K.digraph fig16Alpha := by
    intro (p : Fin 7); ext (w : Fin 5)
    change fig16KDigraph.Adj (fig16Alpha p) w ↔
      ∃ q : Fin 7, fig16GDigraph.Adj p q ∧ fig16Alpha q = w
    fin_cases p <;> fin_cases w <;> decide
  have hβ : IsOptionPreserving fig16H.digraph fig16K.digraph fig16Beta := by
    intro (p : Fin 8); ext (w : Fin 5)
    change fig16KDigraph.Adj (fig16Beta p) w ↔
      ∃ q : Fin 8, fig16HDigraph.Adj p q ∧ fig16Beta q = w
    fin_cases p <;> fin_cases w <;> decide
  have hαs : Function.Surjective fig16Alpha :=
    (isSourcePreserving_iff_surjective hα).mp rfl
  have hβs : Function.Surjective fig16Beta :=
    (isSourcePreserving_iff_surjective hβ).mp rfl
  exact ⟨hα, hαs, hβ, hβs,
    emulationalEquiv_iff_exists_cospan.mpr ⟨fig16K.toRulegraph, fig16Alpha, fig16Beta,
      hα, hαs, hβ, hβs⟩⟩

/-- Neither `fig16G` nor `fig16H` admits an option-preserving map to the other, showing that
emulational equivalence does not imply the existence of an option-preserving map. -/
theorem fig16_not_exists_optionPreserving :
    (¬ ∃ α : fig16G → fig16H, IsOptionPreserving fig16G.digraph fig16H.digraph α) ∧
    (¬ ∃ β : fig16H → fig16G, IsOptionPreserving fig16H.digraph fig16G.digraph β) := by
  constructor
  · rintro ⟨α, hα⟩
    let α' : Fin 7 → Fin 8 := α
    have hmem : ∀ (p : Fin 7) (w : Fin 8),
        fig16HDigraph.Adj (α' p) w ↔ ∃ q : Fin 7, fig16GDigraph.Adj p q ∧ α' q = w :=
      fun p w ↦ Set.ext_iff.mp (hα p) w
    have h5_sink : ∀ w : Fin 8, ¬ fig16HDigraph.Adj (α' 5) w := fun w hw ↦ by
      obtain ⟨q, hq, _⟩ := (hmem 5 w).mp hw
      exact (by decide : ∀ z : Fin 7, ¬ fig16GDigraph.Adj 5 z) q hq
    have h5_cases : α' 5 = 6 ∨ α' 5 = 7 :=
      (by decide : ∀ u : Fin 8, (∀ w : Fin 8, ¬ fig16HDigraph.Adj u w) → u = 6 ∨ u = 7)
        (α' 5) h5_sink
    have h4_iff : ∀ w : Fin 8, fig16HDigraph.Adj (α' 4) w ↔ w = α' 5 := fun w ↦ by
      rw [hmem 4 w]
      exact ⟨fun ⟨q, hq, hqw⟩ ↦
          ((by decide : ∀ z : Fin 7, fig16GDigraph.Adj 4 z → z = 5) q hq) ▸ hqw.symm,
        fun hw ↦ ⟨5, by decide, hw.symm⟩⟩
    have h4_cases : (α' 4 = 4 ∧ α' 5 = 6) ∨ (α' 4 = 5 ∧ α' 5 = 7) :=
      (by decide : ∀ u t : Fin 8, (t = 6 ∨ t = 7) →
          (∀ w : Fin 8, fig16HDigraph.Adj u w ↔ w = t) →
          (u = 4 ∧ t = 6) ∨ (u = 5 ∧ t = 7))
        (α' 4) (α' 5) h5_cases h4_iff
    rcases h4_cases with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · have h1_iff : ∀ w : Fin 8, fig16HDigraph.Adj (α' 1) w ↔ w = 4 ∨ w = 6 := fun w ↦ by
        rw [hmem 1 w, ← h4, ← h5]
        exact ⟨fun ⟨q, hq, hqw⟩ ↦ by
            have hq45 : q = 4 ∨ q = 5 :=
              (by decide : ∀ z : Fin 7, fig16GDigraph.Adj 1 z → z = 4 ∨ z = 5) q hq
            rcases hq45 with rfl | rfl
            · exact .inl hqw.symm
            · exact .inr hqw.symm,
          fun hw ↦ hw.elim (fun heq ↦ ⟨4, by decide, heq.symm⟩)
            (fun heq ↦ ⟨5, by decide, heq.symm⟩)⟩
      exact (by decide : ∀ u : Fin 8, ¬ ∀ w : Fin 8, fig16HDigraph.Adj u w ↔ w = 4 ∨ w = 6)
        (α' 1) h1_iff
    · have h2_iff : ∀ w : Fin 8, fig16HDigraph.Adj (α' 2) w ↔ w = 5 := fun w ↦ by
        rw [hmem 2 w, ← h4]
        exact ⟨fun ⟨q, hq, hqw⟩ ↦
            ((by decide : ∀ z : Fin 7, fig16GDigraph.Adj 2 z → z = 4) q hq) ▸ hqw.symm,
          fun hw ↦ ⟨4, by decide, hw.symm⟩⟩
      exact (by decide : ∀ u : Fin 8, ¬ ∀ w : Fin 8, fig16HDigraph.Adj u w ↔ w = 5) (α' 2) h2_iff
  · rintro ⟨β, hβ⟩
    let β' : Fin 8 → Fin 7 := β
    have hmem : ∀ (p : Fin 8) (w : Fin 7),
        fig16GDigraph.Adj (β' p) w ↔ ∃ q : Fin 8, fig16HDigraph.Adj p q ∧ β' q = w :=
      fun p w ↦ Set.ext_iff.mp (hβ p) w
    have h6_sink : ∀ w : Fin 7, ¬ fig16GDigraph.Adj (β' 6) w := fun w hw ↦ by
      obtain ⟨q, hq, _⟩ := (hmem 6 w).mp hw
      exact (by decide : ∀ z : Fin 8, ¬ fig16HDigraph.Adj 6 z) q hq
    have h7_sink : ∀ w : Fin 7, ¬ fig16GDigraph.Adj (β' 7) w := fun w hw ↦ by
      obtain ⟨q, hq, _⟩ := (hmem 7 w).mp hw
      exact (by decide : ∀ z : Fin 8, ¬ fig16HDigraph.Adj 7 z) q hq
    have h6_cases : β' 6 = 5 ∨ β' 6 = 6 :=
      (by decide : ∀ u : Fin 7, (∀ w : Fin 7, ¬ fig16GDigraph.Adj u w) → u = 5 ∨ u = 6)
        (β' 6) h6_sink
    have h7_cases : β' 7 = 5 ∨ β' 7 = 6 :=
      (by decide : ∀ u : Fin 7, (∀ w : Fin 7, ¬ fig16GDigraph.Adj u w) → u = 5 ∨ u = 6)
        (β' 7) h7_sink
    have h_sing : ∀ u t : Fin 7, (t = 5 ∨ t = 6) →
        (∀ w : Fin 7, fig16GDigraph.Adj u w ↔ w = t) → u = 2 ∨ (u = 4 ∧ t = 5) := by decide
    have h46_iff : ∀ w : Fin 7, fig16GDigraph.Adj (β' 4) w ↔ w = β' 6 := fun w ↦ by
      rw [hmem 4 w]
      exact ⟨fun ⟨q, hq, hqw⟩ ↦
          ((by decide : ∀ z : Fin 8, fig16HDigraph.Adj 4 z → z = 6) q hq) ▸ hqw.symm,
        fun hw ↦ ⟨6, by decide, hw.symm⟩⟩
    have h57_iff : ∀ w : Fin 7, fig16GDigraph.Adj (β' 5) w ↔ w = β' 7 := fun w ↦ by
      rw [hmem 5 w]
      exact ⟨fun ⟨q, hq, hqw⟩ ↦
          ((by decide : ∀ z : Fin 8, fig16HDigraph.Adj 5 z → z = 7) q hq) ▸ hqw.symm,
        fun hw ↦ ⟨7, by decide, hw.symm⟩⟩
    have h14_iff : ∀ w : Fin 7, fig16GDigraph.Adj (β' 1) w ↔ w = β' 4 := fun w ↦ by
      rw [hmem 1 w]
      exact ⟨fun ⟨q, hq, hqw⟩ ↦
          ((by decide : ∀ z : Fin 8, fig16HDigraph.Adj 1 z → z = 4) q hq) ▸ hqw.symm,
        fun hw ↦ ⟨4, by decide, hw.symm⟩⟩
    have h4_not2 : β' 4 ≠ 2 := fun h2 ↦
      (by decide : ∀ u : Fin 7, ¬ ∀ w : Fin 7, fig16GDigraph.Adj u w ↔ w = 2)
        (β' 1) (fun w ↦ by rw [h14_iff w, h2])
    have h46_eq := (h_sing (β' 4) (β' 6) h6_cases h46_iff).resolve_left h4_not2
    have hβ4 : β' 4 = 4 := h46_eq.1
    have hβ6 : β' 6 = 5 := h46_eq.2
    have h5_not2 : β' 5 ≠ 2 := fun h2 ↦ by
      have h25_iff : ∀ w : Fin 7, fig16GDigraph.Adj (β' 2) w ↔ w = 2 ∨ w = 5 := fun w ↦ by
        rw [hmem 2 w, ← h2, ← hβ6]
        exact ⟨fun ⟨q, hq, hqw⟩ ↦ by
            have hq56 : q = 5 ∨ q = 6 :=
              (by decide : ∀ z : Fin 8, fig16HDigraph.Adj 2 z → z = 5 ∨ z = 6) q hq
            rcases hq56 with rfl | rfl
            · exact .inl hqw.symm
            · exact .inr hqw.symm,
          fun hw ↦ hw.elim (fun heq ↦ ⟨5, by decide, heq.symm⟩)
            (fun heq ↦ ⟨6, by decide, heq.symm⟩)⟩
      exact (by decide : ∀ u : Fin 7, ¬ ∀ w : Fin 7, fig16GDigraph.Adj u w ↔ w = 2 ∨ w = 5)
        (β' 2) h25_iff
    have h57_eq := (h_sing (β' 5) (β' 7) h7_cases h57_iff).resolve_left h5_not2
    have hβ5 : β' 5 = 4 := h57_eq.1
    have hβ7 : β' 7 = 5 := h57_eq.2
    have hβ1 : β' 1 = 2 :=
      (by decide : ∀ u : Fin 7, (∀ w : Fin 7, fig16GDigraph.Adj u w ↔ w = 4) → u = 2)
        (β' 1) (fun w ↦ by rw [h14_iff w, hβ4])
    have hβ2 : β' 2 = 1 := by
      refine (by decide : ∀ u : Fin 7,
          (∀ w : Fin 7, fig16GDigraph.Adj u w ↔ w = 4 ∨ w = 5) → u = 1) (β' 2) (fun w ↦ ?_)
      rw [hmem 2 w, ← hβ5, ← hβ6]
      exact ⟨fun ⟨q, hq, hqw⟩ ↦ by
          have hq56 : q = 5 ∨ q = 6 :=
            (by decide : ∀ z : Fin 8, fig16HDigraph.Adj 2 z → z = 5 ∨ z = 6) q hq
          rcases hq56 with rfl | rfl
          · exact .inl hqw.symm
          · exact .inr hqw.symm,
        fun hw ↦ hw.elim (fun heq ↦ ⟨5, by decide, heq.symm⟩)
          (fun heq ↦ ⟨6, by decide, heq.symm⟩)⟩
    have hβ3 : β' 3 = 1 := by
      refine (by decide : ∀ u : Fin 7,
          (∀ w : Fin 7, fig16GDigraph.Adj u w ↔ w = 4 ∨ w = 5) → u = 1) (β' 3) (fun w ↦ ?_)
      rw [hmem 3 w, ← hβ5, ← hβ7]
      exact ⟨fun ⟨q, hq, hqw⟩ ↦ by
          have hq57 : q = 5 ∨ q = 7 :=
            (by decide : ∀ z : Fin 8, fig16HDigraph.Adj 3 z → z = 5 ∨ z = 7) q hq
          rcases hq57 with rfl | rfl
          · exact .inl hqw.symm
          · exact .inr hqw.symm,
        fun hw ↦ hw.elim (fun heq ↦ ⟨5, by decide, heq.symm⟩)
          (fun heq ↦ ⟨7, by decide, heq.symm⟩)⟩
    have h0_iff : ∀ w : Fin 7, fig16GDigraph.Adj (β' 0) w ↔ w = 1 ∨ w = 2 := fun w ↦ by
      rw [hmem 0 w]
      exact ⟨fun ⟨q, hq, hqw⟩ ↦ by
          have hq123 : q = 1 ∨ q = 2 ∨ q = 3 :=
            (by decide : ∀ z : Fin 8, fig16HDigraph.Adj 0 z → z = 1 ∨ z = 2 ∨ z = 3) q hq
          rcases hq123 with rfl | rfl | rfl
          · exact .inr (hqw.symm.trans hβ1)
          · exact .inl (hqw.symm.trans hβ2)
          · exact .inl (hqw.symm.trans hβ3),
        fun hw ↦ hw.elim (fun heq ↦ ⟨2, by decide, hβ2.trans heq.symm⟩)
          (fun heq ↦ ⟨1, by decide, hβ1.trans heq.symm⟩)⟩
    exact (by decide : ∀ u : Fin 7, ¬ ∀ w : Fin 7, fig16GDigraph.Adj u w ↔ w = 1 ∨ w = 2)
      (β' 0) h0_iff

end EmulationalEquivalence

/-! ### 5. Complete lattice of congruences and Erratum #2 counterexample -/

section CongruenceLattice

lemma eqvGen_compat {R : Rulegraph.{u}} (r : R → R → Prop)
    (hr : ∀ {p q : R}, r p q →
      (∀ x : R, R.digraph.Adj p x → ∃ y : R, R.digraph.Adj q y ∧ r x y) ∧
      (∀ y : R, R.digraph.Adj q y → ∃ x : R, R.digraph.Adj p x ∧ r x y))
    {p q : R} (hpq : Relation.EqvGen r p q) :
    (∀ x : R, R.digraph.Adj p x → ∃ y : R, R.digraph.Adj q y ∧ Relation.EqvGen r x y) ∧
    (∀ y : R, R.digraph.Adj q y → ∃ x : R, R.digraph.Adj p x ∧ Relation.EqvGen r x y) := by
  induction hpq with
  | rel a b hab =>
    exact ⟨fun x hax ↦ let ⟨y, hby, hxy⟩ := (hr hab).1 x hax; ⟨y, hby, .rel _ _ hxy⟩,
      fun y hby ↦ let ⟨x, hax, hxy⟩ := (hr hab).2 y hby; ⟨x, hax, .rel _ _ hxy⟩⟩
  | refl a =>
    exact ⟨fun x hax ↦ ⟨x, hax, .refl _⟩, fun y hay ↦ ⟨y, hay, .refl _⟩⟩
  | symm a b _ ih =>
    exact ⟨fun x hbx ↦ let ⟨y, hay, hyx⟩ := ih.2 x hbx; ⟨y, hay, .symm _ _ hyx⟩,
      fun y hay ↦ let ⟨x, hbx, hxy⟩ := ih.1 y hay; ⟨x, hbx, .symm _ _ hxy⟩⟩
  | trans a b c _ _ ih1 ih2 =>
    refine ⟨fun x hax ↦ ?_, fun z hcz ↦ ?_⟩
    · obtain ⟨y, hby, hxy⟩ := ih1.1 x hax
      obtain ⟨z, hcz, hyz⟩ := ih2.1 y hby
      exact ⟨z, hcz, .trans _ _ _ hxy hyz⟩
    · obtain ⟨y, hby, hyz⟩ := ih2.2 z hcz
      obtain ⟨x, hax, hxy⟩ := ih1.2 y hby
      exact ⟨x, hax, .trans _ _ _ hxy hyz⟩

/-- `SupSet (Con R)` defined by the equivalence closure of the union of a family of congruences.
-/
instance instSupSetCon (R : Rulegraph.{u}) : SupSet (Con R) where
  sSup A := Con.of_forall_adj (Relation.EqvGen fun p q : R ↦ ∃ c ∈ A, c p q)
    (Relation.EqvGen.is_equivalence _) (by
      intro p q hpq
      exact eqvGen_compat (fun x y : R ↦ ∃ c ∈ A, c x y)
        (fun {a b} ⟨c, hcA, hab⟩ ↦
          ⟨fun x hax ↦ let ⟨y, hby, hxy⟩ := c.exists_adj_of_con hab hax; ⟨y, hby, ⟨c, hcA, hxy⟩⟩,
           fun y hby ↦ let ⟨x, hax, hyx⟩ := c.exists_adj_of_con (c.symm hab) hby
             ⟨x, hax, ⟨c, hcA, c.symm hyx⟩⟩⟩)
        hpq)

/-- Characterization of `sSup A` on `Con R`. -/
@[simp] theorem Con.sSup_apply {R : Rulegraph.{u}} (A : Set (Con R)) (p q : R) :
    sSup A p q ↔ Relation.EqvGen (fun x y : R ↦ ∃ c ∈ A, c x y) p q := .rfl

/-- `sSup A` is the least upper bound of `A` in `Con R`. -/
theorem Con.isLUB_sSup (R : Rulegraph.{u}) (A : Set (Con R)) :
    IsLUB A (sSup A) := by
  refine ⟨fun c hc p q hpq ↦ Relation.EqvGen.rel _ _ ⟨c, hc, hpq⟩, fun u hu p q hpq ↦ ?_⟩
  rw [Con.sSup_apply] at hpq
  induction hpq with
  | rel _ _ h => obtain ⟨c, hcA, hcd⟩ := h; exact hu hcA _ _ hcd
  | refl a => exact u.refl a
  | symm _ _ _ ih => exact u.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact u.trans ih1 ih2

/-- Binary join of two congruence relations `c₁` and `c₂` on `R`, given by `Relation.EqvGen` of
their union `fun p q ↦ c₁ p q ∨ c₂ p q`. -/
def Con.join {R : Rulegraph.{u}} (c₁ c₂ : Con R) : Con R :=
  Con.of_forall_adj (Relation.EqvGen fun p q : R ↦ c₁ p q ∨ c₂ p q)
    (Relation.EqvGen.is_equivalence _) (by
      intro p q hpq
      exact eqvGen_compat (fun x y : R ↦ c₁ x y ∨ c₂ x y)
        (fun {a b} hab ↦ hab.elim
          (fun hc ↦
            ⟨fun x hax ↦ let ⟨y, hby, hxy⟩ := c₁.exists_adj_of_con hc hax; ⟨y, hby, .inl hxy⟩,
             fun y hby ↦ let ⟨x, hax, hyx⟩ := c₁.exists_adj_of_con (c₁.symm hc) hby
               ⟨x, hax, .inl (c₁.symm hyx)⟩⟩)
          (fun hc ↦
            ⟨fun x hax ↦ let ⟨y, hby, hxy⟩ := c₂.exists_adj_of_con hc hax; ⟨y, hby, .inr hxy⟩,
             fun y hby ↦ let ⟨x, hax, hyx⟩ := c₂.exists_adj_of_con (c₂.symm hc) hby
               ⟨x, hax, .inr (c₂.symm hyx)⟩⟩))
        hpq)

/-- Complete lattice structure on `Con R` under inclusion. -/
noncomputable instance instCompleteLatticeCon (R : Rulegraph.{u}) : CompleteLattice (Con R) where
  top := Con.bowtie R
  le_top c := con_le_bowtie c
  bot := Con.diag R
  bot_le := Con.diag_le
  sup := Con.join
  le_sup_left _ _ _ _ h := Relation.EqvGen.rel _ _ (.inl h)
  le_sup_right _ _ _ _ h := Relation.EqvGen.rel _ _ (.inr h)
  sup_le c₁ c₂ u h₁ h₂ p q hpq := by
    induction hpq with
    | rel _ _ h => exact h.elim (fun hc ↦ h₁ _ _ hc) (fun hc ↦ h₂ _ _ hc)
    | refl a => exact u.refl a
    | symm _ _ _ ih => exact u.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact u.trans ih1 ih2
  sInf A := sSup {c : Con R | ∀ a ∈ A, c ≤ a}
  __ := completeLatticeOfSup (Con R) (Con.isLUB_sSup R)

/-- The top congruence relation on `R` is `Con.bowtie R`. -/
@[simp] theorem Con.top_eq_bowtie (R : Rulegraph.{u}) : (⊤ : Con R) = Con.bowtie R := rfl

/-- Characterization of binary join `c₁ ⊔ c₂` on `Con R`. -/
@[simp] theorem Con.sup_apply {R : Rulegraph.{u}} (c₁ c₂ : Con R) (p q : R) :
    (c₁ ⊔ c₂) p q ↔ Relation.EqvGen (fun x y : R ↦ c₁ x y ∨ c₂ x y) p q := .rfl

/-- Characterization of `sInf A` on `Con R` as `sSup {c | ∀ a ∈ A, c ≤ a}`. -/
theorem Con.sInf_eq_sSup {R : Rulegraph.{u}} (A : Set (Con R)) :
    sInf A = sSup {c : Con R | ∀ a ∈ A, c ≤ a} := rfl

/-- A rulegraph `R` is simple iff `Con R` is a subsingleton. -/
theorem isSimple_iff_subsingleton_con {R : Rulegraph.{u}} :
    R.IsSimple ↔ Subsingleton (Con R) :=
  ⟨fun h ↦ ⟨fun c₁ c₂ ↦ (h c₁).trans (h c₂).symm⟩,
   fun _ c ↦ Subsingleton.elim c (Con.diag R)⟩

/-- Decidable adjacency relation for `erratum2Digraph`. -/
abbrev erratum2Adj (u v : Fin 6) : Prop :=
  (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ (v = 4 ∨ v = 5))

/-- Move digraph for the 6-position Erratum #2 counterexample (`0→2, 0→3, 1→4, 1→5`). -/
def erratum2Digraph : Digraph (Fin 6) where
  Adj := erratum2Adj

instance : DecidableRel erratum2Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (erratum2Adj u v))

/-- 6-position rulegraph (`0=p, 1=q, 2=r₁, 3=s₁, 4=r₂, 5=s₂` with `0→2, 0→3, 1→4, 1→5`) used for
the Erratum #2 counterexample showing pointwise intersection of congruences need not be a
congruence. -/
def erratum2Rulegraph : Rulegraph.{0} where
  carrier := Fin 6
  digraph := erratum2Digraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun x : Fin 6 ↦ 5 - x.1)
    fun {u v} h ↦ by rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

/-- Equivalence relation underlying `erratum2Con1`. -/
abbrev erratum2Rel1 (x y : Fin 6) : Prop :=
  x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
  (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) ∨ (x = 3 ∧ y = 5) ∨ (x = 5 ∧ y = 3)

/-- Equivalence relation underlying `erratum2Con2`. -/
abbrev erratum2Rel2 (x y : Fin 6) : Prop :=
  x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
  (x = 2 ∧ y = 5) ∨ (x = 5 ∧ y = 2) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)

/-- First congruence relation on `erratum2Rulegraph`, with partition `{0,1}, {2,4}, {3,5}`. -/
def erratum2Con1 : Con erratum2Rulegraph :=
  Con.mk'
    ⟨erratum2Rel1,
      ⟨fun _ ↦ .inl rfl,
       fun {a b} ↦ (by decide : ∀ x y : Fin 6, erratum2Rel1 x y → erratum2Rel1 y x) a b,
       fun {a b c} ↦
         (by decide : ∀ x y z : Fin 6,
           erratum2Rel1 x y → erratum2Rel1 y z → erratum2Rel1 x z) a b c⟩⟩
    fun {p q} hpq x hpx ↦ by
      have h : ∀ a b c : Fin 6, erratum2Rel1 a b → erratum2Digraph.Adj a c →
          ∃ d : Fin 6, erratum2Digraph.Adj b d ∧ erratum2Rel1 c d := by decide
      exact h p q x hpq hpx

/-- Second congruence relation on `erratum2Rulegraph`, with partition `{0,1}, {2,5}, {3,4}`. -/
def erratum2Con2 : Con erratum2Rulegraph :=
  Con.mk'
    ⟨erratum2Rel2,
      ⟨fun _ ↦ .inl rfl,
       fun {a b} ↦ (by decide : ∀ x y : Fin 6, erratum2Rel2 x y → erratum2Rel2 y x) a b,
       fun {a b c} ↦
         (by decide : ∀ x y z : Fin 6,
           erratum2Rel2 x y → erratum2Rel2 y z → erratum2Rel2 x z) a b c⟩⟩
    fun {p q} hpq x hpx ↦ by
      have h : ∀ a b c : Fin 6, erratum2Rel2 a b → erratum2Digraph.Adj a c →
          ∃ d : Fin 6, erratum2Digraph.Adj b d ∧ erratum2Rel2 c d := by decide
      exact h p q x hpq hpx

/-- **Erratum #2 counterexample**: `erratum2Con1` and `erratum2Con2` both relate `0` and `1`, yet
their pointwise intersection `fun x y ↦ erratum2Con1 x y ∧ erratum2Con2 x y` fails congruence
compatibility and is not a congruence relation on `erratum2Rulegraph`; their true lattice meet in
`Con erratum2Rulegraph` is `Con.diag erratum2Rulegraph`. -/
theorem con_inf_not_inter_counterexample :
    erratum2Con1 (0 : Fin 6) (1 : Fin 6) ∧ erratum2Con2 (0 : Fin 6) (1 : Fin 6) ∧
    (¬ ∃ c : Con erratum2Rulegraph,
      ∀ x y : Fin 6, c x y ↔ erratum2Con1 x y ∧ erratum2Con2 x y) ∧
    (let s : Setoid erratum2Rulegraph :=
      ⟨fun x y ↦ erratum2Con1 x y ∧ erratum2Con2 x y,
        ⟨fun x ↦ ⟨erratum2Con1.refl x, erratum2Con2.refl x⟩,
         fun h ↦ ⟨erratum2Con1.symm h.1, erratum2Con2.symm h.2⟩,
         fun h1 h2 ↦ ⟨erratum2Con1.trans h1.1 h2.1, erratum2Con2.trans h1.2 h2.2⟩⟩⟩
     Quotient.mk s '' erratum2Rulegraph.opt (0 : Fin 6) ≠
       Quotient.mk s '' erratum2Rulegraph.opt (1 : Fin 6)) ∧
    erratum2Con1 ⊓ erratum2Con2 = Con.diag erratum2Rulegraph := by
  have h01 : erratum2Con1 (0 : Fin 6) (1 : Fin 6) := by
    change erratum2Rel1 0 1; decide
  have h02 : erratum2Con2 (0 : Fin 6) (1 : Fin 6) := by
    change erratum2Rel2 0 1; decide
  have hnot_con : ∀ c : Con erratum2Rulegraph,
      (∀ x y : Fin 6, c x y ↔ erratum2Con1 x y ∧ erratum2Con2 x y) → False := by
    intro c hc
    have hc01 : c (0 : Fin 6) (1 : Fin 6) := (hc 0 1).mpr ⟨h01, h02⟩
    obtain ⟨(y : Fin 6), h1y, hc2y⟩ := c.exists_adj_of_con hc01
      (show erratum2Digraph.Adj 0 2 from by decide)
    have h2y : erratum2Rel1 2 y ∧ erratum2Rel2 2 y := (hc 2 y).mp hc2y
    exact (by decide : ∀ z : Fin 6, erratum2Digraph.Adj 1 z →
      ¬ (erratum2Rel1 2 z ∧ erratum2Rel2 2 z)) y h1y h2y
  have hnot_compat :
      let s : Setoid erratum2Rulegraph :=
        ⟨fun x y ↦ erratum2Con1 x y ∧ erratum2Con2 x y,
          ⟨fun x ↦ ⟨erratum2Con1.refl x, erratum2Con2.refl x⟩,
           fun h ↦ ⟨erratum2Con1.symm h.1, erratum2Con2.symm h.2⟩,
           fun h1 h2 ↦ ⟨erratum2Con1.trans h1.1 h2.1, erratum2Con2.trans h1.2 h2.2⟩⟩⟩
      Quotient.mk s '' erratum2Rulegraph.opt (0 : Fin 6) ≠
        Quotient.mk s '' erratum2Rulegraph.opt (1 : Fin 6) := by
    dsimp only
    intro heq
    let s : Setoid erratum2Rulegraph :=
      ⟨fun x y ↦ erratum2Con1 x y ∧ erratum2Con2 x y,
        ⟨fun x ↦ ⟨erratum2Con1.refl x, erratum2Con2.refl x⟩,
         fun h ↦ ⟨erratum2Con1.symm h.1, erratum2Con2.symm h.2⟩,
         fun h1 h2 ↦ ⟨erratum2Con1.trans h1.1 h2.1, erratum2Con2.trans h1.2 h2.2⟩⟩⟩
    have hmem : Quotient.mk s (2 : Fin 6) ∈
        Quotient.mk s '' erratum2Rulegraph.opt (1 : Fin 6) := by
      rw [← heq]
      exact ⟨(2 : Fin 6), show erratum2Digraph.Adj 0 2 from by decide, rfl⟩
    obtain ⟨(y : Fin 6), hy, hy2⟩ := hmem
    have hy' : erratum2Con1 y (2 : Fin 6) ∧ erratum2Con2 y (2 : Fin 6) := Quotient.eq.mp hy2
    change erratum2Rel1 y 2 ∧ erratum2Rel2 y 2 at hy'
    exact (by decide : ∀ z : Fin 6, erratum2Digraph.Adj 1 z →
      ¬ (erratum2Rel1 z 2 ∧ erratum2Rel2 z 2)) y hy hy'
  have hinf : erratum2Con1 ⊓ erratum2Con2 = Con.diag erratum2Rulegraph := by
    refine le_antisymm ?_ bot_le
    intro (x : Fin 6) (y : Fin 6) hxy
    have h1 : erratum2Con1 x y :=
      (@inf_le_left (Con erratum2Rulegraph) _ erratum2Con1 erratum2Con2) x y hxy
    have h2 : erratum2Con2 x y :=
      (@inf_le_right (Con erratum2Rulegraph) _ erratum2Con1 erratum2Con2) x y hxy
    change erratum2Rel1 x y at h1
    change erratum2Rel2 x y at h2
    have h01_false : ¬ (erratum2Con1 ⊓ erratum2Con2) (0 : Fin 6) (1 : Fin 6) := by
      intro h01'
      obtain ⟨(z : Fin 6), hz, h2z⟩ := (erratum2Con1 ⊓ erratum2Con2).exists_adj_of_con h01'
        (show erratum2Digraph.Adj 0 2 from by decide)
      have hz1 : erratum2Con1 (2 : Fin 6) z :=
        (@inf_le_left (Con erratum2Rulegraph) _ erratum2Con1 erratum2Con2)
          (2 : Fin 6) z h2z
      have hz2 : erratum2Con2 (2 : Fin 6) z :=
        (@inf_le_right (Con erratum2Rulegraph) _ erratum2Con1 erratum2Con2)
          (2 : Fin 6) z h2z
      change erratum2Rel1 2 z at hz1
      change erratum2Rel2 2 z at hz2
      exact (by decide : ∀ w : Fin 6, erratum2Digraph.Adj 1 w →
        ¬ (erratum2Rel1 2 w ∧ erratum2Rel2 2 w)) z hz ⟨hz1, hz2⟩
    have hcase : x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) :=
      (by decide : ∀ a b : Fin 6, erratum2Rel1 a b → erratum2Rel2 a b →
        a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) x y h1 h2
    rcases hcase with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hxy h01_false
    · exact absurd ((erratum2Con1 ⊓ erratum2Con2).symm hxy) h01_false
  exact ⟨h01, h02, fun ⟨c, hc⟩ ↦ hnot_con c hc, hnot_compat, hinf⟩

end CongruenceLattice

/-! ### 6. Fourth Isomorphism Theorem and congruence lattice example -/

section FourthIsomorphism

/-- The quotient congruence `quotientCon D C hDC : Con (R.quotient D)` induced by `C ≥ D`. -/
def quotientCon {R : Rulegraph.{u}} (D C : Con R) (hDC : D ≤ C) : Con (R.quotient D) :=
  Con.mk'
    ⟨Quotient.lift₂ (fun p q ↦ C p q) fun _ _ _ _ hp hq ↦
        propext
          ⟨fun h ↦ C.trans (C.symm (hDC _ _ hp)) (C.trans h (hDC _ _ hq)),
           fun h ↦ C.trans (hDC _ _ hp) (C.trans h (C.symm (hDC _ _ hq)))⟩,
      ⟨fun x ↦ Quotient.inductionOn x (C.refl ·),
       fun {x y} ↦ Quotient.inductionOn₂ x y fun _ _ ↦ C.symm,
       fun {x y z} ↦ Quotient.inductionOn₃ x y z fun _ _ _ ↦ C.trans⟩⟩
    fun {x y} hxy z hxz ↦ by
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y
      obtain ⟨r, rfl⟩ := Quotient.exists_rep z
      change C p q at hxy
      rw [Rulegraph.quotient_adj_mk] at hxz
      obtain ⟨r', hpr', hdr'r⟩ := hxz
      obtain ⟨s', hqs', hcrs'⟩ := C.exists_adj_of_con hxy hpr'
      refine ⟨Quotient.mk D.toSetoid s', Rulegraph.quotient_adj_of_adj D hqs', ?_⟩
      change C r s'
      exact C.trans (C.symm (hDC _ _ hdr'r)) hcrs'

/-- Characterization of `quotientCon` on equivalence classes. -/
@[simp] theorem quotientCon_mk {R : Rulegraph.{u}} (D C : Con R) (hDC : D ≤ C) (p q : R) :
    quotientCon D C hDC (Quotient.mk D.toSetoid p) (Quotient.mk D.toSetoid q) ↔ C p q := .rfl

/-- Pullback of a congruence relation `K : Con (R.quotient D)` along `Quotient.mk D.toSetoid`. -/
def pullbackCon {R : Rulegraph.{u}} (D : Con R) (K : Con (R.quotient D)) : Con R :=
  Con.mk'
    ⟨fun p q ↦ K (Quotient.mk D.toSetoid p) (Quotient.mk D.toSetoid q),
      K.iseqv.comap (Quotient.mk D.toSetoid)⟩
    fun {p q} hpq x hpx ↦ by
      have hadj : (R.quotient D).digraph.Adj
          (Quotient.mk D.toSetoid p) (Quotient.mk D.toSetoid x) :=
        Rulegraph.quotient_adj_of_adj D hpx
      obtain ⟨y', hqy', hxy'⟩ := K.exists_adj_of_con hpq hadj
      obtain ⟨y₀, rfl⟩ := Quotient.exists_rep y'
      rw [Rulegraph.quotient_adj_mk] at hqy'
      obtain ⟨y, hqy, hyy₀⟩ := hqy'
      refine ⟨y, hqy, ?_⟩
      change K (Quotient.mk D.toSetoid x) (Quotient.mk D.toSetoid y)
      have hqeq : Quotient.mk D.toSetoid y = Quotient.mk D.toSetoid y₀ := Quotient.eq.mpr hyy₀
      rw [← hqeq] at hxy'
      exact hxy'

/-- Characterization of `pullbackCon`. -/
@[simp] theorem pullbackCon_apply {R : Rulegraph.{u}} (D : Con R) (K : Con (R.quotient D))
    (p q : R) :
    pullbackCon D K p q ↔ K (Quotient.mk D.toSetoid p) (Quotient.mk D.toSetoid q) := .rfl

/-- Every pullback `pullbackCon D K` contains `D`. -/
theorem le_pullbackCon {R : Rulegraph.{u}} (D : Con R) (K : Con (R.quotient D)) :
    D ≤ pullbackCon D K := by
  intro p q hpq
  rw [pullbackCon_apply, Quotient.eq.mpr hpq]
  exact K.refl _

/-- **Fourth Isomorphism Theorem for rulegraphs**: for any rulegraph `R` and congruence `D : Con R`,
`C ↦ quotientCon D C hDC` is an order (and hence complete-lattice) isomorphism from `Set.Ici D`
onto `Con (R.quotient D)`. -/
noncomputable def fourthIsoTheorem (R : Rulegraph.{u}) (D : Con R) :
    Set.Ici D ≃o Con (R.quotient D) where
  toFun C := quotientCon D C.1 C.2
  invFun K := ⟨pullbackCon D K, le_pullbackCon D K⟩
  left_inv _ := Subtype.ext (Con.ext fun _ _ ↦ .rfl)
  right_inv _ := Con.ext fun x y ↦ by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q, rfl⟩ := Quotient.exists_rep y
    exact .rfl
  map_rel_iff' := @fun C₁ C₂ ↦ by
    constructor
    · intro h p q hpq
      exact h (Quotient.mk D.toSetoid p) (Quotient.mk D.toSetoid q) hpq
    · intro h x y hxy
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y
      exact h _ _ hxy

/-- `fourthIsoTheorem` preserves binary joins. -/
theorem fourthIsoTheorem_map_sup (R : Rulegraph.{u}) (D : Con R) (C₁ C₂ : Set.Ici D) :
    fourthIsoTheorem R D (C₁ ⊔ C₂) = fourthIsoTheorem R D C₁ ⊔ fourthIsoTheorem R D C₂ :=
  (fourthIsoTheorem R D).map_sup C₁ C₂

/-- `fourthIsoTheorem` preserves binary meets. -/
theorem fourthIsoTheorem_map_inf (R : Rulegraph.{u}) (D : Con R) (C₁ C₂ : Set.Ici D) :
    fourthIsoTheorem R D (C₁ ⊓ C₂) = fourthIsoTheorem R D C₁ ⊓ fourthIsoTheorem R D C₂ :=
  (fourthIsoTheorem R D).map_inf C₁ C₂

/-- `fourthIsoTheorem` maps the bottom congruence `⟨D, le_rfl⟩` of `Set.Ici D` to `⊥`. -/
theorem fourthIsoTheorem_map_bot (R : Rulegraph.{u}) (D : Con R) :
    fourthIsoTheorem R D ⊥ = ⊥ :=
  (fourthIsoTheorem R D).map_bot

/-- `fourthIsoTheorem` maps the top congruence `⟨⊤, le_top⟩` of `Set.Ici D` to `⊤`. -/
theorem fourthIsoTheorem_map_top (R : Rulegraph.{u}) (D : Con R) :
    fourthIsoTheorem R D ⊤ = ⊤ :=
  (fourthIsoTheorem R D).map_top

/-- Decidable adjacency relation for `fig17RDigraph`. -/
abbrev fig17RAdj (u v : Fin 6) : Prop :=
  ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3)) ∨
  (u = 2 ∧ (v = 4 ∨ v = 5)) ∨
  (u = 3 ∧ v = 5)

/-- Move digraph for the 6-position rulegraph `fig17R` (`0=1, 1=2, 2=3, 3=4, 4=5, 5=6`). -/
def fig17RDigraph : Digraph (Fin 6) where
  Adj := fig17RAdj

instance : DecidableRel fig17RDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig17RAdj u v))

/-- The 6-position rulegraph `fig17R` illustrating the Fourth Isomorphism Theorem. -/
def fig17R : Rulegraph.{0} where
  carrier := Fin 6
  digraph := fig17RDigraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun x : Fin 6 ↦ 5 - x.1)
    fun {u v} h ↦ by
      rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Boolean-parametrized family of equivalence relations on `fig17R`. -/
abbrev fig17Rel (b01 b23 b45 : Bool) (x y : Fin 6) : Prop :=
  x = y ∨
  (b01 = true ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
  (b23 = true ∧ ((x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2))) ∨
  (b45 = true ∧ ((x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)))

/-- Boolean-parametrized congruence constructor on `fig17R`. -/
def fig17ConOfBools (b01 b23 b45 : Bool) (h23 : b23 = true → b45 = true) :
    Con fig17R :=
  Con.mk'
    ⟨fig17Rel b01 b23 b45,
      ⟨fun _ ↦ .inl rfl,
       by
         intro a b hab
         cases b01 <;> cases b23 <;> cases b45 <;>
           exact (by decide : ∀ x y : Fin 6, fig17Rel _ _ _ x y → fig17Rel _ _ _ y x) a b hab,
       by
         intro a b c hab hbc
         cases b01 <;> cases b23 <;> cases b45 <;>
           exact (by decide : ∀ x y z : Fin 6,
             fig17Rel _ _ _ x y → fig17Rel _ _ _ y z → fig17Rel _ _ _ x z) a b c hab hbc⟩⟩
    (fun {p q} hpq x hpx ↦ by
      rcases hpq with rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨x, hpx, .inl rfl⟩
      · exact ⟨x,
          (by decide : ∀ z : Fin 6, fig17RDigraph.Adj 0 z → fig17RDigraph.Adj 1 z) x hpx,
          .inl rfl⟩
      · exact ⟨x,
          (by decide : ∀ z : Fin 6, fig17RDigraph.Adj 1 z → fig17RDigraph.Adj 0 z) x hpx,
          .inl rfl⟩
      · refine ⟨(5 : Fin 6), (by decide : fig17RDigraph.Adj 3 5), ?_⟩
        rcases (by decide : ∀ z : Fin 6, fig17RDigraph.Adj 2 z → z = 4 ∨ z = 5) x hpx with
            rfl | rfl
        · exact .inr (.inr (.inr ⟨h23 hb, .inl ⟨rfl, rfl⟩⟩))
        · exact .inl rfl
      · obtain rfl : x = (5 : Fin 6) :=
          (by decide : ∀ z : Fin 6, fig17RDigraph.Adj 3 z → z = 5) x hpx
        exact ⟨(5 : Fin 6), (by decide : fig17RDigraph.Adj 2 5), .inl rfl⟩
      · exact False.elim ((by decide : ∀ z : Fin 6, ¬ fig17RDigraph.Adj 4 z) x hpx)
      · exact False.elim ((by decide : ∀ z : Fin 6, ¬ fig17RDigraph.Adj 5 z) x hpx))

private theorem fig17ConOfBools_apply (b01 b23 b45 : Bool) (h23 : b23 = true → b45 = true)
    (p q : Fin 6) :
    fig17ConOfBools b01 b23 b45 h23 p q ↔ fig17Rel b01 b23 b45 p q := .rfl

/-- Congruence `12` identifying `0` and `1` on `fig17R`. -/
def fig17C12 : Con fig17R := fig17ConOfBools true false false (by decide)
/-- Congruence `56` (`D`) identifying `4` and `5` on `fig17R`. -/
def fig17D : Con fig17R := fig17ConOfBools false false true (by decide)
/-- Congruence `12|56` identifying `{0,1}` and `{4,5}` on `fig17R`. -/
def fig17C12_56 : Con fig17R := fig17ConOfBools true false true (by decide)
/-- Congruence `34|56` identifying `{2,3}` and `{4,5}` on `fig17R`. -/
def fig17C34_56 : Con fig17R := fig17ConOfBools false true true (by decide)
/-- Maximum congruence `12|34|56` (`⋈`) on `fig17R`. -/
def fig17Top : Con fig17R := fig17ConOfBools true true true (by decide)

private lemma fig17Con_cases (c : Con fig17R) :
    c = Con.diag fig17R ∨ c = fig17C12 ∨ c = fig17D ∨
      c = fig17C12_56 ∨ c = fig17C34_56 ∨ c = fig17Top := by
  have hcon_sink : ∀ u v : Fin 6, c u v → (∀ w : Fin 6, ¬ fig17RDigraph.Adj v w) →
      ∀ w : Fin 6, ¬ fig17RDigraph.Adj u w := fun u v huv hv w huw ↦ by
    obtain ⟨y, hvy, _⟩ := c.exists_adj_of_con huv huw
    exact hv y hvy
  have hsink4 : ∀ w : Fin 6, ¬ fig17RDigraph.Adj 4 w := by decide
  have hsink5 : ∀ w : Fin 6, ¬ fig17RDigraph.Adj 5 w := by decide
  have h01_23 : ∀ u ∈ ({0, 1} : Set (Fin 6)), ∀ v ∈ ({2, 3} : Set (Fin 6)), ¬ c u v := by
    intro u hu v hv h
    have h2 : fig17RDigraph.Adj u 2 := by
      rcases hu with rfl | rfl <;> decide
    obtain ⟨(y : Fin 6), hy, h2y⟩ := c.exists_adj_of_con h h2
    have hysink : ∀ w : Fin 6, ¬ fig17RDigraph.Adj y w := by
      rcases hv with rfl | rfl
      · exact (by decide : ∀ z : Fin 6,
          fig17RDigraph.Adj 2 z → ∀ w : Fin 6, ¬ fig17RDigraph.Adj z w) y hy
      · exact (by decide : ∀ z : Fin 6,
          fig17RDigraph.Adj 3 z → ∀ w : Fin 6, ¬ fig17RDigraph.Adj z w) y hy
    exact (hcon_sink 2 y h2y hysink) 4 (by decide)
  have h_only_pairs : ∀ u v : Fin 6, c u v → fig17Rel true true true u v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> dsimp only
    all_goals first
      | decide
      | exact absurd huv (h01_23 _ (by decide) _ (by decide))
      | exact absurd (c.symm huv) (h01_23 _ (by decide) _ (by decide))
      | exact absurd (hcon_sink _ 4 huv hsink4 2 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 4 (c.symm huv) hsink4 2 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 5 huv hsink5 2 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 5 (c.symm huv) hsink5 2 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 4 huv hsink4 4 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 4 (c.symm huv) hsink4 4 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 5 huv hsink5 4 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 5 (c.symm huv) hsink5 4 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 4 huv hsink4 5 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 4 (c.symm huv) hsink4 5 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 5 huv hsink5 5 (by decide)) (by decide)
      | exact absurd (hcon_sink _ 5 (c.symm huv) hsink5 5 (by decide)) (by decide)
  have h23_imp_45 : c (2 : Fin 6) (3 : Fin 6) → c (4 : Fin 6) (5 : Fin 6) := fun h23 ↦ by
    obtain ⟨(y : Fin 6), hy, h4y⟩ := c.exists_adj_of_con h23 (by decide : fig17RDigraph.Adj 2 4)
    have hy5 : y = 5 := (by decide : ∀ z : Fin 6, fig17RDigraph.Adj 3 z → z = 5) y hy
    rwa [hy5] at h4y
  have hchar : ∀ (b01 b23 b45 : Bool) (h23 : b23 = true → b45 = true),
      (c (0 : Fin 6) (1 : Fin 6) ↔ b01 = true) →
      (c (2 : Fin 6) (3 : Fin 6) ↔ b23 = true) →
      (c (4 : Fin 6) (5 : Fin 6) ↔ b45 = true) →
      c = fig17ConOfBools b01 b23 b45 h23 := by
    intro b01 b23 b45 h23 h01 h23' h45
    ext (x : Fin 6) (y : Fin 6)
    change c x y ↔ fig17Rel b01 b23 b45 x y
    constructor
    · intro hxy
      rcases h_only_pairs x y hxy with rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨h01.mp hxy, .inl ⟨rfl, rfl⟩⟩)
      · exact .inr (.inl ⟨h01.mp (c.symm hxy), .inr ⟨rfl, rfl⟩⟩)
      · exact .inr (.inr (.inl ⟨h23'.mp hxy, .inl ⟨rfl, rfl⟩⟩))
      · exact .inr (.inr (.inl ⟨h23'.mp (c.symm hxy), .inr ⟨rfl, rfl⟩⟩))
      · exact .inr (.inr (.inr ⟨h45.mp hxy, .inl ⟨rfl, rfl⟩⟩))
      · exact .inr (.inr (.inr ⟨h45.mp (c.symm hxy), .inr ⟨rfl, rfl⟩⟩))
    · rintro (rfl | ⟨hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact c.refl _
      · exact h01.mpr hb
      · exact c.symm (h01.mpr hb)
      · exact h23'.mpr hb
      · exact c.symm (h23'.mpr hb)
      · exact h45.mpr hb
      · exact c.symm (h45.mpr hb)
  by_cases h01 : c (0 : Fin 6) (1 : Fin 6) <;>
      by_cases h23 : c (2 : Fin 6) (3 : Fin 6) <;>
      by_cases h45 : c (4 : Fin 6) (5 : Fin 6)
  · exact .inr (.inr (.inr (.inr (.inr (hchar true true true (by decide)
      (iff_of_true h01 rfl) (iff_of_true h23 rfl) (iff_of_true h45 rfl))))))
  · exact absurd (h23_imp_45 h23) h45
  · exact .inr (.inr (.inr (.inl (hchar true false true (by decide)
      (iff_of_true h01 rfl) (iff_of_false h23 Bool.false_ne_true) (iff_of_true h45 rfl)))))
  · exact .inr (.inl (hchar true false false (by decide)
      (iff_of_true h01 rfl) (iff_of_false h23 Bool.false_ne_true)
      (iff_of_false h45 Bool.false_ne_true)))
  · exact .inr (.inr (.inr (.inr (.inl (hchar false true true (by decide)
      (iff_of_false h01 Bool.false_ne_true) (iff_of_true h23 rfl) (iff_of_true h45 rfl))))))
  · exact absurd (h23_imp_45 h23) h45
  · exact .inr (.inr (.inl (hchar false false true (by decide)
      (iff_of_false h01 Bool.false_ne_true) (iff_of_false h23 Bool.false_ne_true)
      (iff_of_true h45 rfl))))
  · refine .inl (Con.ext fun (x : Fin 6) (y : Fin 6) ↦ ?_)
    have heq := hchar false false false (by decide)
      (iff_of_false h01 Bool.false_ne_true) (iff_of_false h23 Bool.false_ne_true)
      (iff_of_false h45 Bool.false_ne_true)
    rw [heq]
    exact (by decide : ∀ a b : Fin 6, fig17Rel false false false a b ↔ a = b) x y

/-- Verification of the Fourth Isomorphism Theorem on the 6-position rulegraph `fig17R`:
`Con fig17R` has 6 congruences, `fig17Top = Con.bowtie fig17R`, the upper interval `Set.Ici fig17D`
has 4 congruences (`fig17D, fig17C12_56, fig17C34_56, fig17Top`), and `Con (fig17R.quotient fig17D)`
likewise has 4 congruences isomorphic to `Set.Ici fig17D` via `fourthIsoTheorem`. -/
theorem fig17_4thIso :
    fig17Top = Con.bowtie fig17R ∧
    Nat.card (Con fig17R) = 6 ∧
    Nat.card (Set.Ici fig17D) = 4 ∧
    Nat.card (Con (fig17R.quotient fig17D)) = 4 ∧
    (∀ C : Con fig17R, C ∈ Set.Ici fig17D ↔
      C = fig17D ∨ C = fig17C12_56 ∨ C = fig17C34_56 ∨ C = fig17Top) := by
  have htop_max : ∀ C : Con fig17R, C ≤ fig17Top := by
    intro C
    rcases fig17Con_cases C with rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro (x : Fin 6) (y : Fin 6) hxy
    · cases hxy; exact fig17Top.refl x
    · exact (by decide : ∀ a b : Fin 6, fig17Rel true false false a b →
        fig17Rel true true true a b) x y hxy
    · exact (by decide : ∀ a b : Fin 6, fig17Rel false false true a b →
        fig17Rel true true true a b) x y hxy
    · exact (by decide : ∀ a b : Fin 6, fig17Rel true false true a b →
        fig17Rel true true true a b) x y hxy
    · exact (by decide : ∀ a b : Fin 6, fig17Rel false true true a b →
        fig17Rel true true true a b) x y hxy
    · exact hxy
  have htop_eq : fig17Top = Con.bowtie fig17R :=
    le_antisymm (con_le_bowtie fig17Top) (htop_max (Con.bowtie fig17R))
  have hdiag : ¬ Con.diag fig17R (0 : Fin 6) (1 : Fin 6) ∧
      ¬ Con.diag fig17R (2 : Fin 6) (3 : Fin 6) ∧
      ¬ Con.diag fig17R (4 : Fin 6) (5 : Fin 6) :=
    ⟨by change (0 : Fin 6) ≠ 1; decide,
     by change (2 : Fin 6) ≠ 3; decide,
     by change (4 : Fin 6) ≠ 5; decide⟩
  have hc12 : fig17C12 (0 : Fin 6) (1 : Fin 6) ∧ ¬ fig17C12 (2 : Fin 6) (3 : Fin 6) ∧
      ¬ fig17C12 (4 : Fin 6) (5 : Fin 6) := by
    simp only [fig17C12, fig17ConOfBools_apply]; decide
  have hd : ¬ fig17D (0 : Fin 6) (1 : Fin 6) ∧ ¬ fig17D (2 : Fin 6) (3 : Fin 6) ∧
      fig17D (4 : Fin 6) (5 : Fin 6) := by
    simp only [fig17D, fig17ConOfBools_apply]; decide
  have hc1256 : fig17C12_56 (0 : Fin 6) (1 : Fin 6) ∧ ¬ fig17C12_56 (2 : Fin 6) (3 : Fin 6) ∧
      fig17C12_56 (4 : Fin 6) (5 : Fin 6) := by
    simp only [fig17C12_56, fig17ConOfBools_apply]; decide
  have hc3456 : ¬ fig17C34_56 (0 : Fin 6) (1 : Fin 6) ∧ fig17C34_56 (2 : Fin 6) (3 : Fin 6) ∧
      fig17C34_56 (4 : Fin 6) (5 : Fin 6) := by
    simp only [fig17C34_56, fig17ConOfBools_apply]; decide
  have htop_eval : fig17Top (0 : Fin 6) (1 : Fin 6) ∧ fig17Top (2 : Fin 6) (3 : Fin 6) ∧
      fig17Top (4 : Fin 6) (5 : Fin 6) := by
    simp only [fig17Top, fig17ConOfBools_apply]; decide
  let f6 : Fin 6 → Con fig17R
    | 0 => Con.diag fig17R
    | 1 => fig17C12
    | 2 => fig17D
    | 3 => fig17C12_56
    | 4 => fig17C34_56
    | 5 => fig17Top
  have hf6_bij : Function.Bijective f6 := by
    refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
    · have h01 : ∀ (a b : Con fig17R), a = b →
          ((a (0 : Fin 6) (1 : Fin 6) ↔ b (0 : Fin 6) (1 : Fin 6)) ∧
           (a (2 : Fin 6) (3 : Fin 6) ↔ b (2 : Fin 6) (3 : Fin 6)) ∧
           (a (4 : Fin 6) (5 : Fin 6) ↔ b (4 : Fin 6) (5 : Fin 6))) :=
        fun _ _ h ↦ by subst h; simp
      have hh := h01 _ _ hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | (exfalso; dsimp only [f6] at hh; tauto)
    · rcases fig17Con_cases c with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  have hIci_mem : ∀ C : Con fig17R, C ∈ Set.Ici fig17D ↔
      C = fig17D ∨ C = fig17C12_56 ∨ C = fig17C34_56 ∨ C = fig17Top := by
    intro C
    constructor
    · intro hDC
      have h45 : C (4 : Fin 6) (5 : Fin 6) :=
        hDC (4 : Fin 6) (5 : Fin 6) (by change fig17Rel false false true 4 5; decide)
      rcases fig17Con_cases C with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h45 (by change (4 : Fin 6) ≠ 5; decide)
      · exact absurd h45 (by change ¬ fig17Rel true false false 4 5; decide)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Set.mem_Ici.mpr le_rfl
      · exact Set.mem_Ici.mpr fun (x : Fin 6) (y : Fin 6) hxy ↦
          (by decide : ∀ a b : Fin 6, fig17Rel false false true a b →
            fig17Rel true false true a b) x y hxy
      · exact Set.mem_Ici.mpr fun (x : Fin 6) (y : Fin 6) hxy ↦
          (by decide : ∀ a b : Fin 6, fig17Rel false false true a b →
            fig17Rel false true true a b) x y hxy
      · exact Set.mem_Ici.mpr (htop_max fig17D)
  let f4 : Fin 4 → Set.Ici fig17D
    | 0 => ⟨fig17D, (hIci_mem _).mpr (.inl rfl)⟩
    | 1 => ⟨fig17C12_56, (hIci_mem _).mpr (.inr (.inl rfl))⟩
    | 2 => ⟨fig17C34_56, (hIci_mem _).mpr (.inr (.inr (.inl rfl)))⟩
    | 3 => ⟨fig17Top, (hIci_mem _).mpr (.inr (.inr (.inr rfl)))⟩
  have hf4_bij : Function.Bijective f4 := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
    · have hh := congrArg Subtype.val hij
      have h01 : ∀ (a b : Con fig17R), a = b →
          ((a (0 : Fin 6) (1 : Fin 6) ↔ b (0 : Fin 6) (1 : Fin 6)) ∧
           (a (2 : Fin 6) (3 : Fin 6) ↔ b (2 : Fin 6) (3 : Fin 6))) :=
        fun _ _ h ↦ by subst h; simp
      have hh' := h01 _ _ hh
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | (exfalso; dsimp only [f4] at hh'; tauto)
    · rcases (hIci_mem C).mp hC with rfl | rfl | rfl | rfl
      · exact ⟨0, Subtype.ext rfl⟩
      · exact ⟨1, Subtype.ext rfl⟩
      · exact ⟨2, Subtype.ext rfl⟩
      · exact ⟨3, Subtype.ext rfl⟩
  have hcard6 : Nat.card (Con fig17R) = 6 := by
    rw [← Nat.card_congr (Equiv.ofBijective f6 hf6_bij), Nat.card_fin]
  have hcard4 : Nat.card (Set.Ici fig17D) = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective f4 hf4_bij), Nat.card_fin]
  have hcardQ : Nat.card (Con (fig17R.quotient fig17D)) = 4 := by
    rw [← Nat.card_congr (fourthIsoTheorem fig17R fig17D).toEquiv, hcard4]
  exact ⟨htop_eq, hcard6, hcard4, hcardQ, hIci_mem⟩

end FourthIsomorphism

end Papers.arxiv_2312_00650
