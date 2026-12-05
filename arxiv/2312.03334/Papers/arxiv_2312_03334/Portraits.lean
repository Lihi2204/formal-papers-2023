module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartnick, Merlin Incerti-Medici,
   "Automorphisms of self-similar trees", arXiv:2312.03334, https://arxiv.org/abs/2312.03334.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.FunLike.Embedding
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2312_03334.Automata

import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Portraits of Automorphisms of Path Language Trees

Formalization under standard Lean axioms of Section 3 (portraits of automorphisms) and the
admissible local permutation groups `Sym(q)` of Tobias Hartnick and Merlin Incerti-Medici,
*Automorphisms of self-similar trees* (`arXiv:2312.03334`).

## Main declarations

* `OutgoingLabels`, `StateLabels`, `TransitionLabels`, `outgoingLabelsEquivStateLabels`,
  `AdmissiblePerm`, `admissiblePermMulEquivProd`, `Portrait`, `portraitOfAut`,
  `Portrait.evalWord`, `portraitOfAut_apply_word`, `portraitOfAut_injective`,
  `portrait_evalWord_mem_language_succ`, `DefinesAut`, `definesAut_tfae`:
  local label sets, admissible vertex-label permutation groups `Sym(q)`, portraits of
  automorphisms of `PathLanguageTree A`, word evaluation, and the characterization of portraits
  defining tree automorphisms over a finite alphabet.
* `twoStateDFA`, `isReduced_twoStateDFA`, `isTree_pathLanguageTree_twoStateDFA`,
  `universalCoverEquivPathLanguageTree_twoStateDFA`, `twoStateFlipAut`, `twoStateFlipAut_ne_one`:
  concrete two-state reduced partial DFA witness over `Fin 2` with a nontrivial tree
  automorphism and explicit portrait.

## Source correspondence

* Section 3 (Portraits of automorphisms):
  - Notation (`\Sigma(v)`, `\Sigma(q)`, `\Sigma(q, q')`, `\mathrm{Sym}(q)`): `OutgoingLabels`,
    `StateLabels`, `TransitionLabels`, `outgoingLabelsEquivStateLabels`, `AdmissiblePerm`,
    `admissiblePermMulEquivProd`.
  - Definition (Portrait) & Construction (Portrait of an automorphism): `Portrait`,
    `portraitOfAut`, `DefinesAut`.
  - Remark `\label{PortAut}`: `portraitOfAut_apply_word`, `portraitOfAut_injective`.
  - Construction (`\eqref{eq:definition.of.automorphism.via.portrait}`): `Portrait.evalWord`.
  - Theorem `\label{AbstractPortraitsGood}`: `definesAut_tfae`.
  - Lemma `\label{lem:induction.over.portrait}`: `portrait_evalWord_mem_language_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_03334

universe u v

section

variable {Q : Type u} {Alph : Type v}

private theorem plt_homOfEq_val {A : PartialDFA Q Alph} {u₁ u₂ v₁ v₂ : PathLanguageTree A}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (f : u₁ ⟶ v₁) : (Quiver.homOfEq f hu hv).1 = f.1 := by
  subst hu hv; rfl

/-! ### Portraits of automorphisms (Section 3) -/

/-- The type `Σ(v)` of labels of outgoing edges at a vertex `v` of `PathLanguageTree A`. -/
def OutgoingLabels (A : PartialDFA Q Alph) (v : PathLanguageTree A) : Type v :=
  { a : Alph // v.1 ++ [a] ∈ A.language }

/-- The set of outgoing edge labels at any word `w : List Alph` with respect to `A`. -/
def outgoingLabelSet (A : PartialDFA Q Alph) (w : List Alph) : Set Alph :=
  { a : Alph | w ++ [a] ∈ A.language }

@[simp, grind =]
theorem mem_outgoingLabelSet_iff (A : PartialDFA Q Alph) (w : List Alph) (a : Alph) :
    a ∈ outgoingLabelSet A w ↔ w ++ [a] ∈ A.language :=
  Iff.rfl

/-- The type `Σ(q)` of labels of outgoing transitions from a state `q` of `A`. -/
def StateLabels (A : PartialDFA Q Alph) (q : Q) : Type v :=
  { a : Alph // (A.step q a).isSome }

/-- The type `Σ(q, q')` of labels of transitions from `q` to `q'` in `A`. -/
def TransitionLabels (A : PartialDFA Q Alph) (q q' : Q) : Type v :=
  { a : Alph // A.step q a = some q' }

/-- Canonical equivalence `Σ(v) ≃ Σ(q(v))` between outgoing labels at a vertex `v` of
`PathLanguageTree A` and outgoing labels at its reached state `A.stateReached v.1 v.2`. -/
def outgoingLabelsEquivStateLabels (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    OutgoingLabels A v ≃ StateLabels A (A.stateReached v.1 v.2) where
  toFun a := ⟨a.1, (A.mem_language_append_singleton_iff v.1 v.2 a.1).mp a.2⟩
  invFun a := ⟨a.1, (A.mem_language_append_singleton_iff v.1 v.2 a.1).mpr a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem outgoingLabelsEquivStateLabels_apply_coe (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) (a : OutgoingLabels A v) :
    (outgoingLabelsEquivStateLabels A v a).1 = a.1 :=
  rfl

@[simp, grind =]
theorem outgoingLabelsEquivStateLabels_symm_apply_coe (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) (a : StateLabels A (A.stateReached v.1 v.2)) :
    ((outgoingLabelsEquivStateLabels A v).symm a).1 = a.1 :=
  rfl

/-- The subgroup `Sym(q) < Sym(Σ(q))` of admissible permutations at a state `q`, consisting of
permutations of outgoing labels that preserve the target state under `A.step q`. -/
def AdmissiblePerm (A : PartialDFA Q Alph) (q : Q) :
    Subgroup (Equiv.Perm (StateLabels A q)) where
  carrier := { π | ∀ a : StateLabels A q, A.step q (π a).1 = A.step q a.1 }
  one_mem' _ := rfl
  mul_mem' h₁ h₂ a := (h₁ _).trans (h₂ a)
  inv_mem' h a := (h _).symm.trans (by simp)

@[simp, grind =]
theorem mem_admissiblePerm_iff (A : PartialDFA Q Alph) (q : Q)
    (π : Equiv.Perm (StateLabels A q)) :
    π ∈ AdmissiblePerm A q ↔ ∀ a : StateLabels A q, A.step q (π a).1 = A.step q a.1 :=
  Iff.rfl

/-- Restrict an admissible permutation at `q` to transitions into `q'`. -/
def admissiblePermRestrict (A : PartialDFA Q Alph) (q : Q)
    (π : AdmissiblePerm A q) (q' : Q) : Equiv.Perm (TransitionLabels A q q') where
  toFun x :=
    ⟨(π.1 ⟨x.1, Option.isSome_iff_exists.mpr ⟨q', x.2⟩⟩).1,
      (π.2 ⟨x.1, Option.isSome_iff_exists.mpr ⟨q', x.2⟩⟩).trans x.2⟩
  invFun x :=
    ⟨(π⁻¹.1 ⟨x.1, Option.isSome_iff_exists.mpr ⟨q', x.2⟩⟩).1,
      (π⁻¹.2 ⟨x.1, Option.isSome_iff_exists.mpr ⟨q', x.2⟩⟩).trans x.2⟩
  left_inv x := by
    apply Subtype.ext
    have h : (π.1.symm (π.1 ⟨x.1, Option.isSome_iff_exists.mpr ⟨q', x.2⟩⟩)).1 = x.1 :=
      congrArg Subtype.val
        (π.1.symm_apply_apply ⟨x.1, Option.isSome_iff_exists.mpr ⟨q', x.2⟩⟩)
    exact h
  right_inv x := by
    apply Subtype.ext
    have h : (π.1 (π.1.symm ⟨x.1, Option.isSome_iff_exists.mpr ⟨q', x.2⟩⟩)).1 = x.1 :=
      congrArg Subtype.val
        (π.1.apply_symm_apply ⟨x.1, Option.isSome_iff_exists.mpr ⟨q', x.2⟩⟩)
    exact h

theorem transition_perm_inv_eq {A : PartialDFA Q Alph} {q q₁ q₂ : Q}
    (f : ∀ q' : Q, Equiv.Perm (TransitionLabels A q q')) (hq : q₁ = q₂)
    (a : Alph) (h₁ : A.step q a = some q₁) (h₂ : A.step q a = some q₂) :
    ((f q₁)⁻¹ ⟨a, h₁⟩).1 = ((f q₂)⁻¹ ⟨a, h₂⟩).1 := by subst hq; rfl

theorem transition_perm_eq {A : PartialDFA Q Alph} {q q₁ q₂ : Q}
    (f : ∀ q' : Q, Equiv.Perm (TransitionLabels A q q')) (hq : q₁ = q₂)
    (a : Alph) (h₁ : A.step q a = some q₁) (h₂ : A.step q a = some q₂) :
    ((f q₁) ⟨a, h₁⟩).1 = ((f q₂) ⟨a, h₂⟩).1 := by subst hq; rfl

/-- Combine fiberwise transition-label permutations into an admissible permutation at `q`. -/
def admissiblePermCombine (A : PartialDFA Q Alph) (q : Q)
    (f : ∀ q' : Q, Equiv.Perm (TransitionLabels A q q')) : AdmissiblePerm A q := by
  let toFun : StateLabels A q → StateLabels A q := fun a ↦
    let q' := Option.get (A.step q a.1) a.2
    let y := f q' ⟨a.1, (Option.some_get a.2).symm⟩
    ⟨y.1, Option.isSome_iff_exists.mpr ⟨q', y.2⟩⟩
  let invFun : StateLabels A q → StateLabels A q := fun a ↦
    let q' := Option.get (A.step q a.1) a.2
    let y := (f q')⁻¹ ⟨a.1, (Option.some_get a.2).symm⟩
    ⟨y.1, Option.isSome_iff_exists.mpr ⟨q', y.2⟩⟩
  have hq'_eq : ∀ {q' : Q} (y : TransitionLabels A q q')
      (hy : (A.step q y.1).isSome), Option.get (A.step q y.1) hy = q' := by
    intro q' y hy
    have h1 : some (Option.get (A.step q y.1) hy) = A.step q y.1 := Option.some_get hy
    exact Option.some.inj (h1.trans y.2)
  have hleft : Function.LeftInverse invFun toFun := by
    intro a; apply Subtype.ext
    set q' := Option.get (A.step q a.1) a.2
    set y := f q' ⟨a.1, (Option.some_get a.2).symm⟩
    have hq' := hq'_eq y (Option.isSome_iff_exists.mpr ⟨q', y.2⟩)
    exact (transition_perm_inv_eq f hq' y.1 _ y.2).trans
      (congrArg Subtype.val ((f q').symm_apply_apply ⟨a.1, (Option.some_get a.2).symm⟩))
  have hright : Function.RightInverse invFun toFun := by
    intro a; apply Subtype.ext
    set q' := Option.get (A.step q a.1) a.2
    set y := (f q')⁻¹ ⟨a.1, (Option.some_get a.2).symm⟩
    have hq' := hq'_eq y (Option.isSome_iff_exists.mpr ⟨q', y.2⟩)
    exact (transition_perm_eq f hq' y.1 _ y.2).trans
      (congrArg Subtype.val ((f q').apply_symm_apply ⟨a.1, (Option.some_get a.2).symm⟩))
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun a ↦ ?_⟩
  exact (f (Option.get (A.step q a.1) a.2) ⟨a.1, (Option.some_get a.2).symm⟩).2.trans
    (Option.some_get a.2)

/-- Canonical group isomorphism `Sym(q) ≃* Π q', Sym(Σ(q, q'))`. -/
def admissiblePermMulEquivProd (A : PartialDFA Q Alph) (q : Q) :
    AdmissiblePerm A q ≃* ∀ q' : Q, Equiv.Perm (TransitionLabels A q q') where
  toFun := admissiblePermRestrict A q
  invFun := admissiblePermCombine A q
  left_inv π := by ext a; rfl
  right_inv f := by
    ext q' x
    have hx : (A.step q x.1).isSome := Option.isSome_iff_exists.mpr ⟨q', x.2⟩
    have h1 : some (Option.get (A.step q x.1) hx) = A.step q x.1 := Option.some_get hx
    have hq' : Option.get (A.step q x.1) hx = q' := Option.some.inj (h1.trans x.2)
    exact Subtype.ext (transition_perm_eq f hq' x.1 _ x.2)
  map_mul' _ _ := rfl

/-- An abstract portrait `σ = (ᵥσ)_{v ∈ L_A}` over `A`, assigning to every vertex `v` of
`PathLanguageTree A` an injection `OutgoingLabels A v ↪ Alph`. -/
@[ext]
structure Portrait (A : PartialDFA Q Alph) : Type v where
  /-- The local outgoing-label injection at vertex `v`. -/
  atVertex : ∀ v : PathLanguageTree A, OutgoingLabels A v ↪ Alph

/-- Extract the portrait `σ(g)` of a rooted automorphism `g` of `PathLanguageTree A`. -/
def portraitOfAut (A : PartialDFA Q Alph) (g : RootedAut (PathLanguageTree A)) : Portrait A where
  atVertex v :=
    { toFun := fun x ↦ (g.map (⟨x.1, rfl⟩ : v ⟶ ⟨v.1 ++ [x.1], x.2⟩)).1
      inj' := by
        intro x₁ x₂ h
        let w₁ : PathLanguageTree A := ⟨v.1 ++ [x₁.1], x₁.2⟩
        let w₂ : PathLanguageTree A := ⟨v.1 ++ [x₂.1], x₂.2⟩
        have hwobj : g.obj w₁ = g.obj w₂ := Subtype.ext
          ((g.map (⟨x₁.1, rfl⟩ : v ⟶ w₁)).2.trans
            ((congrArg ((g.obj v).1 ++ [·]) h).trans
              (g.map (⟨x₂.1, rfl⟩ : v ⟶ w₂)).2.symm))
        have hw : w₁ = w₂ := g.obj_bijective.injective hwobj
        exact Subtype.ext (List.singleton_inj.mp
          (List.append_inj_right (congrArg Subtype.val hw) rfl)) }

@[simp]
theorem portraitOfAut_atVertex_apply (A : PartialDFA Q Alph)
    (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A) (x : OutgoingLabels A v) :
    (portraitOfAut A g).atVertex v x =
      (g.map (⟨x.1, rfl⟩ : v ⟶ ⟨v.1 ++ [x.1], x.2⟩)).1 :=
  rfl

theorem obj_append_singleton_eq (A : PartialDFA Q Alph) (g : RootedAut (PathLanguageTree A))
    (v : PathLanguageTree A) (x : OutgoingLabels A v) :
    (g.obj ⟨v.1 ++ [x.1], x.2⟩).1 = (g.obj v).1 ++ [(portraitOfAut A g).atVertex v x] :=
  (g.map (⟨x.1, rfl⟩ : v ⟶ ⟨v.1 ++ [x.1], x.2⟩)).2

namespace Portrait

section

variable {A : PartialDFA Q Alph}

/-- Single-step action of a portrait `σ` at prefix `pfx` on letter `a`. -/
noncomputable def evalStep (σ : Portrait A) (pfx : List Alph) (a : Alph) : Alph := by
  classical
  exact if h : pfx ++ [a] ∈ A.language then
    σ.atVertex ⟨pfx, A.prefix_mem_language h⟩ ⟨a, h⟩
  else a

/-- Auxiliary prefix-indexed word evaluation for a portrait `σ`. -/
noncomputable def evalWordAux (σ : Portrait A) (pfx : List Alph) : List Alph → List Alph
  | [] => []
  | a :: rest => evalStep σ pfx a :: evalWordAux σ (pfx ++ [a]) rest

/-- Evaluate a portrait `σ` on a word `w : List Alph` letter-by-letter along its prefixes. -/
noncomputable def evalWord (σ : Portrait A) (w : List Alph) : List Alph :=
  evalWordAux σ [] w

@[simp, grind =]
theorem evalWord_nil (σ : Portrait A) : σ.evalWord [] = [] :=
  rfl

private theorem evalWordAux_append_singleton (σ : Portrait A) (pfx u : List Alph) (a : Alph) :
    evalWordAux σ pfx (u ++ [a]) = evalWordAux σ pfx u ++ [evalStep σ (pfx ++ u) a] := by
  induction u generalizing pfx with
  | nil => simp [evalWordAux]
  | cons b u ih => simp [evalWordAux, ih (pfx ++ [b]), List.append_assoc]

theorem evalWord_append_singleton (σ : Portrait A) (v : PathLanguageTree A)
    (x : OutgoingLabels A v) :
    σ.evalWord (v.1 ++ [x.1]) = σ.evalWord v.1 ++ [σ.atVertex v x] := by
  classical
  have h := evalWordAux_append_singleton σ [] v.1 x.1
  have hstep : evalStep σ ([] ++ v.1) x.1 = σ.atVertex v x := by
    dsimp only [evalStep]; exact dite_eq_left x.2
  exact h.trans (congrArg (σ.evalWord v.1 ++ [·]) hstep)

@[simp, grind =]
theorem length_evalWord (σ : Portrait A) (w : List Alph) :
    (σ.evalWord w).length = w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    have h := evalWordAux_append_singleton σ [] u a
    change (evalWordAux σ [] (u ++ [a])).length = (u ++ [a]).length
    rw [h]; simp only [List.length_append, List.length_singleton]; exact congrArg (· + 1) ih

/-- For every portrait `σ`, word evaluation `σ.evalWord` is injective on `A.language`. -/
theorem injOn_evalWord_language (σ : Portrait A) :
    Set.InjOn σ.evalWord A.language := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hlen : w₁.length = w₂.length := by
    simpa [length_evalWord] using congrArg List.length heq
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | append_singleton u₁ a₁ ih =>
    induction w₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton u₂ a₂ _ =>
      have hu₁ : u₁ ∈ A.language := A.prefix_mem_language hw₁
      have hu₂ : u₂ ∈ A.language := A.prefix_mem_language hw₂
      have hulen : u₁.length = u₂.length := by simpa [List.length_append] using hlen
      have hev₁ := σ.evalWord_append_singleton ⟨u₁, hu₁⟩ ⟨a₁, hw₁⟩
      have hev₂ := σ.evalWord_append_singleton ⟨u₂, hu₂⟩ ⟨a₂, hw₂⟩
      rw [hev₁, hev₂] at heq
      have hevlen : (σ.evalWord u₁).length = (σ.evalWord u₂).length := by
        simp [length_evalWord, hulen]
      obtain ⟨hu_ev, ha_ev⟩ := List.append_inj heq hevlen
      obtain rfl : u₁ = u₂ := ih hu₁ hu₂ hu_ev hulen
      have ha_inj := (σ.atVertex ⟨u₁, hu₁⟩).injective (List.singleton_inj.mp ha_ev)
      obtain rfl : a₁ = a₂ := congrArg Subtype.val ha_inj
      rfl

end

end Portrait

/-- The portrait `portraitOfAut A g` evaluates every accepted word `v ∈ A.language` to `g v`. -/
theorem portraitOfAut_apply_word (A : PartialDFA Q Alph)
    (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A) :
    (portraitOfAut A g).evalWord v.1 = (g.obj v).1 := by
  rcases v with ⟨w, hw⟩
  induction w using List.reverseRecOn with
  | nil =>
    change (portraitOfAut A g).evalWord [] = (g.obj (PathLanguageTree A).root).1
    rw [g.obj_root]; rfl
  | append_singleton u a ih =>
    have hu : u ∈ A.language := A.prefix_mem_language hw
    let v₀ : PathLanguageTree A := ⟨u, hu⟩
    let x : OutgoingLabels A v₀ := ⟨a, hw⟩
    rw [(portraitOfAut A g).evalWord_append_singleton v₀ x, ih hu,
      obj_append_singleton_eq A g v₀ x]

/-- Every automorphism of `PathLanguageTree A` is uniquely determined by its portrait. -/
theorem portraitOfAut_injective (A : PartialDFA Q Alph) :
    Function.Injective (portraitOfAut A) := by
  intro g₁ g₂ h
  have hobj : ∀ v : PathLanguageTree A, g₁.obj v = g₂.obj v := by
    intro v; apply Subtype.ext
    rw [← portraitOfAut_apply_word A g₁ v, ← portraitOfAut_apply_word A g₂ v, h]
  apply RootedIso.toRootedHom_injective
  refine RootedHom.ext' hobj fun u v e ↦ ?_
  exact ((isTree_pathLanguageTree A).hom_subsingleton (g₁.obj u) (g₁.obj v)).elim _ _

/-- Inductive step over portraits: if `σ` preserves membership in `A.language` for words of
length `≤ n` and maps outgoing labels at length-`n` words `v` into outgoing labels at `σ(v)`,
then for every extension `v ++ [a] ∈ A.language` of length `n + 1`, `σ(v ++ [a]) ∈ A.language`
and `σ(v ++ [a])` is a child of `σ(v)` in `PathLanguageTree A`. -/
theorem portrait_evalWord_mem_language_succ (A : PartialDFA Q Alph) (σ : Portrait A) (n : ℕ)
    (h_le : ∀ v : List Alph, v ∈ A.language → v.length ≤ n → σ.evalWord v ∈ A.language)
    (h_map : ∀ v : PathLanguageTree A, v.1.length = n →
      ∀ x : OutgoingLabels A v, σ.evalWord v.1 ++ [σ.atVertex v x] ∈ A.language)
    {v : PathLanguageTree A} (hv : v.1.length = n) (x : OutgoingLabels A v) :
    ∃ (hσw : σ.evalWord (v.1 ++ [x.1]) ∈ A.language)
      (hσv : σ.evalWord v.1 ∈ A.language),
      (⟨σ.evalWord (v.1 ++ [x.1]), hσw⟩ : PathLanguageTree A) ∈
        (PathLanguageTree A).children ⟨σ.evalWord v.1, hσv⟩ := by
  have hσv : σ.evalWord v.1 ∈ A.language := h_le v.1 v.2 (le_of_eq hv)
  have hσw : σ.evalWord (v.1 ++ [x.1]) ∈ A.language := by
    rw [σ.evalWord_append_singleton v x]; exact h_map v hv x
  refine ⟨hσw, hσv, ⟨⟨σ.atVertex v x, σ.evalWord_append_singleton v x⟩⟩⟩

/-- A portrait `σ` defines an automorphism if it lies in the image of `portraitOfAut A`. -/
def DefinesAut (A : PartialDFA Q Alph) (σ : Portrait A) : Prop :=
  ∃ g : RootedAut (PathLanguageTree A), portraitOfAut A g = σ

private def levelWordEquivFinFun (Beta : Type v) (n : ℕ) :
    { w : List Beta // w.length = n } ≃ (Fin n → Beta) where
  toFun w i := w.1[i.1]'(Nat.lt_of_lt_of_eq i.2 w.2.symm)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv w := by rcases w with ⟨w, hw⟩; subst hw; exact Subtype.ext List.ofFn_getElem
  right_inv f := funext fun i ↦ by simp

private def levelLanguageEquiv (A : PartialDFA Q Alph) (n : ℕ) :
    { w : List Alph // w ∈ A.language ∧ w.length = n } ≃
      { w : { u : List Alph // u.length = n } // w.1 ∈ A.language } where
  toFun w := ⟨⟨w.1, w.2.2⟩, w.2.1⟩
  invFun w := ⟨w.1.1, w.2, w.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finite_levelLanguage (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ) :
    Finite { w : List Alph // w ∈ A.language ∧ w.length = n } :=
  have : Finite { w : List Alph // w.length = n } :=
    Finite.of_equiv (Fin n → Alph) (levelWordEquivFinFun Alph n).symm
  Finite.of_equiv { w : { u : List Alph // u.length = n } // w.1 ∈ A.language }
    (levelLanguageEquiv A n).symm

private theorem plt_hom_fst_eq_of_heq {A : PartialDFA Q Alph}
    {u v₁ v₂ : PathLanguageTree A} (hv : v₁ = v₂) (f₁ : u ⟶ v₁) (f₂ : u ⟶ v₂)
    (h : f₁ ≍ f₂) : f₁.1 = f₂.1 := by subst hv; cases eq_of_heq h; rfl

private theorem map_plt_hom_fst_eq {A : PartialDFA Q Alph}
    (g : RootedAut (PathLanguageTree A)) {u v₁ v₂ : PathLanguageTree A}
    (hv : v₁ = v₂) (f₁ : u ⟶ v₁) (f₂ : u ⟶ v₂) (h : f₁.1 = f₂.1) :
    (g.map f₁).1 = (g.map f₂).1 := by subst hv; cases Subtype.ext h; rfl

/-- Characterization of portraits defining automorphisms of `PathLanguageTree A` over a finite
alphabet `Alph`: `σ` defines an automorphism if and only if `σ` preserves `A.language` and maps
each `OutgoingLabels A v` onto `outgoingLabelSet A (σ.evalWord v.1)`, if and only if the
corresponding inclusions hold. -/
theorem definesAut_tfae (A : PartialDFA Q Alph) [Finite Alph] (σ : Portrait A) :
    [ DefinesAut A σ,
      σ.evalWord '' A.language = A.language ∧
        ∀ v : PathLanguageTree A,
          (σ.atVertex v) '' Set.univ = outgoingLabelSet A (σ.evalWord v.1),
      σ.evalWord '' A.language ⊆ A.language ∧
        ∀ v : PathLanguageTree A,
          (σ.atVertex v) '' Set.univ ⊆ outgoingLabelSet A (σ.evalWord v.1)
    ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨g, rfl⟩
    refine ⟨Set.ext fun w ↦ ⟨?_, ?_⟩, fun v ↦ Set.ext fun a ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩; rw [portraitOfAut_apply_word A g ⟨u, hu⟩]; exact (g.obj ⟨u, hu⟩).2
    · intro hw
      refine ⟨(g.symm.obj ⟨w, hw⟩).1, (g.symm.obj ⟨w, hw⟩).2, ?_⟩
      rw [portraitOfAut_apply_word A g (g.symm.obj ⟨w, hw⟩), g.apply_symm_apply ⟨w, hw⟩]
    · rintro ⟨x, -, rfl⟩
      rw [mem_outgoingLabelSet_iff, portraitOfAut_apply_word A g v,
        ← obj_append_singleton_eq A g v x]
      exact (g.obj ⟨v.1 ++ [x.1], x.2⟩).2
    · intro ha
      rw [mem_outgoingLabelSet_iff, portraitOfAut_apply_word A g v] at ha
      let w' : PathLanguageTree A := ⟨(g.obj v).1 ++ [a], ha⟩
      let s' : Quiver.Star (g.obj v) := ⟨w', ⟨a, rfl⟩⟩
      let s : Quiver.Star v := (g.starEquiv v).symm s'
      have hx : v.1 ++ [s.2.1] ∈ A.language := s.2.2 ▸ s.1.2
      refine ⟨⟨s.2.1, hx⟩, Set.mem_univ _, ?_⟩
      have hstar : g.starEquiv v s = s' := (g.starEquiv v).apply_symm_apply s'
      have hheq : g.map s.2 ≍ (⟨a, rfl⟩ : g.obj v ⟶ w') := (Sigma.mk.inj_iff.mp hstar).2
      have h1 : (g.map (⟨s.2.1, rfl⟩ : v ⟶ ⟨v.1 ++ [s.2.1], hx⟩)).1 = (g.map s.2).1 :=
        map_plt_hom_fst_eq g (Subtype.ext s.2.2.symm) _ _ rfl
      exact h1.trans (plt_hom_fst_eq_of_heq (Sigma.mk.inj_iff.mp hstar).1 _ _ hheq)
  tfae_have 2 → 3 := fun ⟨h₁, h₂⟩ ↦ ⟨h₁.subset, fun v ↦ (h₂ v).subset⟩
  tfae_have 3 → 1 := by
    rintro ⟨h_lang, _⟩
    let Level (n : ℕ) := { w : List Alph // w ∈ A.language ∧ w.length = n }
    let evalLevel (n : ℕ) : Level n → Level n := fun w ↦
      ⟨σ.evalWord w.1, h_lang ⟨w.1, w.2.1, rfl⟩, (σ.length_evalWord w.1).trans w.2.2⟩
    have h_level_bij : ∀ n : ℕ, Function.Bijective (evalLevel n) := fun n ↦
      have _ := finite_levelLanguage A n
      Finite.injective_iff_bijective.mp fun w₁ w₂ h ↦
        Subtype.ext (σ.injOn_evalWord_language w₁.2.1 w₂.2.1 (congrArg Subtype.val h))
    let gHom : PathLanguageTree A →rq PathLanguageTree A :=
      { toPrefunctor :=
          { obj := fun v ↦ ⟨σ.evalWord v.1, h_lang ⟨v.1, v.2, rfl⟩⟩
            map := fun {u v} e ↦
              ⟨σ.atVertex u ⟨e.1, e.2 ▸ v.2⟩, by
                have h := σ.evalWord_append_singleton u ⟨e.1, e.2 ▸ v.2⟩
                have hev : v.1 = u.1 ++ [e.1] := e.2
                simpa [hev] using h⟩ }
        map_root := rfl }
    have hstar_bij : ∀ v : PathLanguageTree A,
        Function.Bijective (gHom.toPrefunctor.star v) := by
      intro v
      refine ⟨?_, ?_⟩
      · rintro ⟨w₁, a₁, hw₁⟩ ⟨w₂, a₂, hw₂⟩ h
        have hval : σ.atVertex v ⟨a₁, hw₁ ▸ w₁.2⟩ = σ.atVertex v ⟨a₂, hw₂ ▸ w₂.2⟩ :=
          congrArg (fun s : Quiver.Star (gHom.obj v) ↦ s.2.1) h
        have ha : a₁ = a₂ := congrArg Subtype.val ((σ.atVertex v).injective hval)
        subst ha; obtain rfl : w₁ = w₂ := Subtype.ext (hw₁.trans hw₂.symm); rfl
      · rintro ⟨w', b, hw'⟩
        have hb_lang : σ.evalWord v.1 ++ [b] ∈ A.language := hw' ▸ w'.2
        have hlen : (σ.evalWord v.1 ++ [b]).length = v.1.length + 1 := by simp [σ.length_evalWord]
        obtain ⟨⟨w, hw_lang, hw_len⟩, hweq⟩ :=
          (h_level_bij (v.1.length + 1)).2 ⟨σ.evalWord v.1 ++ [b], hb_lang, hlen⟩
        have hweq' : σ.evalWord w = σ.evalWord v.1 ++ [b] := congrArg Subtype.val hweq
        have hne : w ≠ [] := fun hnil ↦ by simp [hnil] at hw_len
        let u := w.dropLast; let a := w.getLast hne
        have hw_eq : w = u ++ [a] := (List.dropLast_append_getLast hne).symm
        have hu_len : u.length = v.1.length := by simp [u, hw_len]
        have hu_lang : u ∈ A.language := A.prefix_mem_language (hw_eq ▸ hw_lang)
        have hwa_lang : u ++ [a] ∈ A.language := hw_eq ▸ hw_lang
        have hev_ua := σ.evalWord_append_singleton ⟨u, hu_lang⟩ ⟨a, hwa_lang⟩
        rw [← hw_eq, hweq'] at hev_ua
        have hev_len : (σ.evalWord v.1).length = (σ.evalWord u).length := by
          simp [σ.length_evalWord, hu_len]
        obtain ⟨hvu, hba⟩ := List.append_inj hev_ua hev_len
        have hv_eq : v = ⟨u, hu_lang⟩ := Subtype.ext (σ.injOn_evalWord_language v.2 hu_lang hvu)
        subst hv_eq
        have hba' : σ.atVertex ⟨u, hu_lang⟩ ⟨a, hwa_lang⟩ = b := (List.singleton_inj.mp hba).symm
        have hwobj_val : (gHom.obj ⟨u ++ [a], hwa_lang⟩).1 = w'.1 :=
          (σ.evalWord_append_singleton ⟨u, hu_lang⟩ ⟨a, hwa_lang⟩).trans
            ((congrArg (σ.evalWord u ++ [·]) hba').trans hw'.symm)
        have hwobj : gHom.obj ⟨u ++ [a], hwa_lang⟩ = w' := Subtype.ext hwobj_val
        refine ⟨⟨⟨u ++ [a], hwa_lang⟩, ⟨a, rfl⟩⟩, Sigma.ext hwobj ?_⟩
        cases hwobj; exact heq_of_eq (Subtype.ext hba')
    have hg_cov : IsCovering gHom :=
      (isCovering_iff_star_bijective_of_isConnected gHom
        (isTree_pathLanguageTree A).isConnected).mpr hstar_bij
    refine ⟨rootedIsoOfCoveringToTree (isTree_pathLanguageTree A).isConnected
      (isTree_pathLanguageTree A) hg_cov, ?_⟩
    ext v x; rfl
  tfae_finish

end

/-! ### Concrete nontrivial witness -/

/-- A concrete two-state reduced partial DFA over `Fin 2`: state `false` (start) transitions on
both `0` and `1` to `true`, while state `true` transitions on `0` to `false` and is undefined
on `1`. -/
def twoStateDFA : PartialDFA Bool (Fin 2) where
  step
    | false, _ => some true
    | true, ⟨0, _⟩ => some false
    | true, ⟨1, _⟩ => none
  start := false

/-- `twoStateDFA` is reduced: `false` is reached by `[]` and `true` is reached by `[0]`. -/
theorem isReduced_twoStateDFA : twoStateDFA.IsReduced
  | false => ⟨[], rfl⟩
  | true => ⟨[0], rfl⟩

/-- The path language tree of `twoStateDFA` is a tree. -/
theorem isTree_pathLanguageTree_twoStateDFA : IsTree (PathLanguageTree twoStateDFA) :=
  isTree_pathLanguageTree twoStateDFA

/-- The path language tree projection of `twoStateDFA` is a covering morphism. -/
theorem isCovering_pathLanguageTreeProj_twoStateDFA :
    IsCovering (pathLanguageTreeProj twoStateDFA) :=
  isCovering_pathLanguageTreeProj isReduced_twoStateDFA

/-- Explicit isomorphism between the universal cover of `twoStateDFA.toRootedGraph` and
`PathLanguageTree twoStateDFA`. -/
def universalCoverEquivPathLanguageTree_twoStateDFA :
    universalCover twoStateDFA.toRootedGraph ≃rq PathLanguageTree twoStateDFA :=
  universalCoverEquivPathLanguageTree twoStateDFA

/-- Swap `0` and `1` in `Fin 2`. -/
def swapBit : Fin 2 → Fin 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0

private theorem swapBit_swapBit (a : Fin 2) : swapBit (swapBit a) = a := by
  fin_cases a <;> rfl

private theorem twoStateDFA_step_false_swapBit (a : Fin 2) :
    twoStateDFA.step false (swapBit a) = some true := by
  fin_cases a <;> rfl

/-- Flip the first letter of a word over `Fin 2`. -/
def swapFirstLetter : List (Fin 2) → List (Fin 2)
  | [] => []
  | a :: w => swapBit a :: w

private theorem swapFirstLetter_swapFirstLetter :
    ∀ w : List (Fin 2), swapFirstLetter (swapFirstLetter w) = w
  | [] => rfl
  | a :: w => by simp [swapFirstLetter, swapBit_swapBit]

private theorem eval?_twoStateDFA_swapFirstLetter :
    ∀ w : List (Fin 2), twoStateDFA.eval? false (swapFirstLetter w) = twoStateDFA.eval? false w
  | [] => rfl
  | a :: w => by
    simp only [swapFirstLetter, PartialDFA.eval?_cons, twoStateDFA_step_false_swapBit]
    fin_cases a <;> rfl

theorem mem_language_twoStateDFA_swapFirstLetter {w : List (Fin 2)} :
    swapFirstLetter w ∈ twoStateDFA.language ↔ w ∈ twoStateDFA.language := by
  change (twoStateDFA.eval? false (swapFirstLetter w)).isSome ↔ (twoStateDFA.eval? false w).isSome
  rw [eval?_twoStateDFA_swapFirstLetter]

theorem swapFirstLetter_append_singleton :
    ∀ (u : List (Fin 2)) (a : Fin 2),
      swapFirstLetter (u ++ [a]) = swapFirstLetter u ++ [if u = [] then swapBit a else a]
  | [], _ => rfl
  | _ :: _, _ => rfl

/-- Endomorphism of `PathLanguageTree twoStateDFA` flipping the first letter. -/
def twoStateFlipHom :
    PathLanguageTree twoStateDFA →rq PathLanguageTree twoStateDFA where
  toPrefunctor :=
    { obj := fun v ↦ ⟨swapFirstLetter v.1, mem_language_twoStateDFA_swapFirstLetter.mpr v.2⟩
      map := fun {u _} e ↦
        ⟨if u.1 = [] then swapBit e.1 else e.1,
          (congrArg swapFirstLetter e.2).trans (swapFirstLetter_append_singleton u.1 e.1)⟩ }
  map_root := rfl

theorem twoStateFlipHom_comp_self :
    twoStateFlipHom.comp twoStateFlipHom = RootedHom.id (PathLanguageTree twoStateDFA) := by
  refine RootedHom.ext' (fun v ↦ Subtype.ext (swapFirstLetter_swapFirstLetter v.1)) fun u _ e ↦ ?_
  apply Subtype.ext; rw [plt_homOfEq_val]
  change (if (twoStateFlipHom.obj u).1 = [] then
      swapBit (if u.1 = [] then swapBit e.1 else e.1)
    else if u.1 = [] then swapBit e.1 else e.1) = e.1
  rcases u with ⟨u, hu⟩
  cases u with
  | nil => simp [twoStateFlipHom, swapFirstLetter, swapBit_swapBit]
  | cons b u' => simp [twoStateFlipHom, swapFirstLetter]

/-- Nontrivial rooted automorphism of `PathLanguageTree twoStateDFA` flipping the first letter of
every nonempty word. -/
def twoStateFlipAut : RootedAut (PathLanguageTree twoStateDFA) where
  toRootedHom := twoStateFlipHom
  invRootedHom := twoStateFlipHom
  left_inv := twoStateFlipHom_comp_self
  right_inv := twoStateFlipHom_comp_self

/-- `twoStateFlipAut` is not the identity automorphism of `PathLanguageTree twoStateDFA`. -/
theorem twoStateFlipAut_ne_one : twoStateFlipAut ≠ 1 := by
  intro h
  cases congrArg (fun g : RootedAut (PathLanguageTree twoStateDFA) ↦ (g.obj ⟨[0], rfl⟩).1) h

/-- The portrait of `twoStateFlipAut` defines an automorphism of `PathLanguageTree twoStateDFA`
and acts as `swapBit` at the root and as the identity at all non-root vertices. -/
theorem definesAut_twoStateFlipAut :
    DefinesAut twoStateDFA (portraitOfAut twoStateDFA twoStateFlipAut) ∧
      (∀ x : OutgoingLabels twoStateDFA (PathLanguageTree twoStateDFA).root,
        (portraitOfAut twoStateDFA twoStateFlipAut).atVertex
          (PathLanguageTree twoStateDFA).root x = swapBit x.1) ∧
      (∀ (v : PathLanguageTree twoStateDFA), v ≠ (PathLanguageTree twoStateDFA).root →
        ∀ x : OutgoingLabels twoStateDFA v,
          (portraitOfAut twoStateDFA twoStateFlipAut).atVertex v x = x.1) := by
  refine ⟨⟨twoStateFlipAut, rfl⟩, fun x ↦ rfl, fun v hv x ↦ ?_⟩
  have hvne : v.1 ≠ [] := fun h ↦ hv (Subtype.ext h)
  simp [twoStateFlipAut, twoStateFlipHom, hvne]

end Papers.arxiv_2312_03334
