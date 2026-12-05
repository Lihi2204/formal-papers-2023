module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Proof-theoretic Semantics and Tactical Proof", arXiv:2301.02302,
   https://arxiv.org/abs/2301.02302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PFun
public import Papers.arxiv_2301_02302.SequentCalculus
public import Papers.arxiv_2301_02302.TacticalProof

/-!
# Argument Spaces, Logical Argument Spaces, and Interpretations

Formalization of Section 5.1 (`sec:main:ptv`, `main.tex:692-818`) of
Alexander V. Gheorghiu and David J. Pym, *"Proof-theoretic Semantics and Tactical Proof"*
(`arXiv:2301.02302`).

## Main definitions

- `ArgumentSpace`: an argument space `⟨𝔸, ℙ, 𝒥, 𝒞⟩` (`main.tex:702-704`).
- `IsArgValid`: generalized proof-theoretic validity on an argument space (`def:ptv:valid`,
  `main.tex:708-715`).
- `Ergo`, `LogicalArgumentSpace`, `LogicalArgumentSpace.consequence`: ergos, logical argument
  spaces (LAS), and their induced consequence relations (`main.tex:752-762`).
- `IsSoundForLAS`, `IsCompleteForLAS`: soundness and completeness of a sequent calculus for a
  LAS (`def:snc:calculus`, `main.tex:766-772`).
- `ARO`, `Interpretation`, `Interpretation.IsExact`: abstract reduction operators and
  interpretations of tactical systems into argument spaces (`def:interpretation`,
  `main.tex:797-802`).

## Main results

- `isArgValid_id_iff`: characterization of `IsArgValid` when `𝒥 ⊆ {id}` and `𝒞 = {id}`.
- `isSoundForLAS_iff_isSound` and `isCompleteForLAS_iff_isComplete`: verification that
  `def:snc:calculus` is an instance of `def:snc` (`main.tex:774`).
-/

public section

namespace Papers.arxiv_2301_02302

universe u v w

/-- An argument space `⟨𝔸, ℙ, 𝒥, 𝒞⟩` consists of a carrier `Arg` of arguments, a subset
`canonicalProofs` of canonical proofs, a set `justifications` of partial justification operators,
and a set `closures` of partial closure operators (`main.tex:702-704`). -/
@[ext]
public structure ArgumentSpace (Arg : Type u) where
  /-- The subset `ℙ ⊆ 𝔸` of canonical proofs. -/
  canonicalProofs : Set Arg
  /-- The set `𝒥` of justification operators `j : 𝔸 ⇀ 𝔸`. -/
  justifications : Set (Arg →. Arg)
  /-- The set `𝒞` of closure operators `c : 𝔸 ⇀ 𝔸`. -/
  closures : Set (Arg →. Arg)

/-- Generalized proof-theoretic validity on an argument space (`def:ptv:valid`,
`main.tex:708-715`). The `hdom` guard in the `closure` clause ensures that closed arguments
outside the domain of every closure operator do not become vacuously valid. -/
public inductive IsArgValid {Arg : Type u} (A : ArgumentSpace Arg) : Arg → Prop
  /-- A canonical proof is valid. -/
  | canonical {a : Arg} (h : a ∈ A.canonicalProofs) : IsArgValid A a
  /-- An argument is valid if some justification operator maps it to a valid argument. -/
  | justify {a a' : Arg} {j : Arg →. Arg} (hj : j ∈ A.justifications)
      (hja : a' ∈ j a) (hv : IsArgValid A a') : IsArgValid A a
  /-- An open argument (in the domain of at least one closure operator) is valid if every
  applicable closure yields a valid argument. -/
  | closure {a : Arg} (hdom : ∃ c ∈ A.closures, a ∈ c.Dom)
      (hv : ∀ c ∈ A.closures, ∀ a', a' ∈ c a → IsArgValid A a') : IsArgValid A a

/-- When every justification operator is the identity and `closures = {PFun.id}`, validity
coincides with membership in `canonicalProofs`. -/
public theorem isArgValid_id_iff {Arg : Type u} {A : ArgumentSpace Arg}
    (hJ : A.justifications ⊆ {PFun.id Arg}) (hC : A.closures = {PFun.id Arg}) {a : Arg} :
    IsArgValid A a ↔ a ∈ A.canonicalProofs := by
  constructor
  · intro hv
    induction hv with
    | canonical h => exact h
    | justify hj hja _ ih =>
      have hjeq : _ = PFun.id Arg := Set.mem_singleton_iff.mp (hJ hj)
      rw [hjeq] at hja
      have heq : _ = _ := Part.mem_some_iff.mp hja
      exact heq ▸ ih
    | closure _ _ ih =>
      exact ih (PFun.id Arg) (by rw [hC]; exact Set.mem_singleton _) _ (Part.mem_some _)
  · exact IsArgValid.canonical

/-- An ergo maps arguments to sequents (`main.tex:752-754`). -/
public abbrev Ergo (Arg : Type u) (Sequent : Type v) := Arg → Sequent

/-- A logical argument space (LAS) is a pair `⟨𝔄, e⟩` consisting of an argument space and an
ergo (`main.tex:755-757`). -/
@[ext]
public structure LogicalArgumentSpace (Arg : Type u) (Sequent : Type v) where
  /-- The underlying argument space `𝔄`. -/
  space : ArgumentSpace Arg
  /-- The ergo `e : 𝔸 → 𝕊` assigning a sequent to each argument. -/
  ergo : Ergo Arg Sequent

/-- The consequence relation `⊢_ℒ` induced by a logical argument space `ℒ = ⟨𝔄, e⟩`:
`⊢_ℒ s` iff there exists an `𝔄`-valid argument `a` with `e a = s` (`main.tex:759-762`). -/
public def LogicalArgumentSpace.consequence {Arg : Type u} {Sequent : Type v}
    (L : LogicalArgumentSpace Arg Sequent) : Consequence Sequent :=
  fun s ↦ ∃ a : Arg, IsArgValid L.space a ∧ L.ergo a = s

/-- Characterization of `LogicalArgumentSpace.consequence`. -/
public theorem lasConsequence_iff {Arg : Type u} {Sequent : Type v}
    {L : LogicalArgumentSpace Arg Sequent} {s : Sequent} :
    L.consequence s ↔ ∃ a : Arg, IsArgValid L.space a ∧ L.ergo a = s := Iff.rfl

/-- A sequent calculus `calc` is sound for a LAS `L` iff every `calc`-provable sequent belongs to
`L.consequence` (`def:snc:calculus`, `main.tex:766-772`). -/
public def IsSoundForLAS {Arg : Type u} {Sequent : Type v}
    (calcL : Calculus Sequent) (L : LogicalArgumentSpace Arg Sequent) : Prop :=
  IsSound calcL L.consequence

/-- A sequent calculus `calc` is complete for a LAS `L` iff every sequent in `L.consequence` is
`calc`-provable (`def:snc:calculus`, `main.tex:766-772`). -/
public def IsCompleteForLAS {Arg : Type u} {Sequent : Type v}
    (calcL : Calculus Sequent) (L : LogicalArgumentSpace Arg Sequent) : Prop :=
  IsComplete calcL L.consequence

/-- Definition `def:snc:calculus` (soundness) is an instance of Definition `def:snc`
(`main.tex:774`). -/
public theorem isSoundForLAS_iff_isSound {Arg : Type u} {Sequent : Type v}
    {calcL : Calculus Sequent} {L : LogicalArgumentSpace Arg Sequent} :
    IsSoundForLAS calcL L ↔ IsSound calcL L.consequence := Iff.rfl

/-- Definition `def:snc:calculus` (completeness) is an instance of Definition `def:snc`
(`main.tex:774`). -/
public theorem isCompleteForLAS_iff_isComplete {Arg : Type u} {Sequent : Type v}
    {calcL : Calculus Sequent} {L : LogicalArgumentSpace Arg Sequent} :
    IsCompleteForLAS calcL L ↔ IsComplete calcL L.consequence := Iff.rfl

/-- An abstract reduction operator (ARO) is a partial function from arguments to lists of
arguments (`def:interpretation`, `main.tex:798`). -/
public abbrev ARO (Arg : Type u) := Arg →. List Arg

/-- An interpretation `⟦ - ⟧` of a tactical system `T` in an argument space `A` maps goals to
arguments, tactics to AROs, and tacticals to functions from AROs to AROs, preserving tactic
applications (`def:interpretation`, `main.tex:797-802`). -/
@[ext]
public structure Interpretation {Goal : Type u} {Event : Type v} {Arg : Type w}
    (T : TacticalSystem Goal Event) (A : ArgumentSpace Arg) where
  /-- Interpretation of goals as arguments `⟦G⟧`. -/
  goal : Goal → Arg
  /-- Interpretation of tactics as abstract reduction operators `⟦τ⟧`. -/
  tactic : Tactic Goal Event → ARO Arg
  /-- Interpretation of `n`-ary tacticals as `n`-ary operators on AROs. -/
  tactical : ∀ n : ℕ, Tactical Goal Event n → (Fin n → ARO Arg) → ARO Arg
  /-- Forward preservation law: if `τ : g ↦ ⟨gs, π⟩`, then `⟦τ⟧ ⟦g⟧ ↦ gs.map ⟦-⟧`
  (`main.tex:801`). -/
  map_tactic : ∀ τ ∈ T.tactics, ∀ g gs π,
    (gs, π) ∈ τ g → gs.map goal ∈ tactic τ (goal g)

/-- An interpretation is exact (reflects tactic applications) when every interpreted reduction
`⟦τ⟧ ⟦g⟧ ↦ gs.map ⟦-⟧` arises from an actual tactic application `τ : g ↦ ⟨gs, π⟩`. -/
public def Interpretation.IsExact {Goal : Type u} {Event : Type v} {Arg : Type w}
    {T : TacticalSystem Goal Event} {A : ArgumentSpace Arg}
    (I : Interpretation T A) : Prop :=
  ∀ τ ∈ T.tactics, ∀ g gs, gs.map I.goal ∈ I.tactic τ (I.goal g) → ∃ π, (gs, π) ∈ τ g

/-- Characterization of `Interpretation.IsExact`. -/
public theorem Interpretation.isExact_iff {Goal : Type u} {Event : Type v} {Arg : Type w}
    {T : TacticalSystem Goal Event} {A : ArgumentSpace Arg}
    {I : Interpretation T A} :
    I.IsExact ↔
      ∀ τ ∈ T.tactics, ∀ g gs, gs.map I.goal ∈ I.tactic τ (I.goal g) → ∃ π, (gs, π) ∈ τ g :=
  Iff.rfl

end Papers.arxiv_2301_02302
