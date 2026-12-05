module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Denecker, David S. Warren, "The Logic
   of Logic Programming", arXiv:2304.13430, https://arxiv.org/abs/2304.13430. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13430.Semantics
import Mathlib.Tactic.Basic

/-!
# Full Logic Programs, Least Herbrand Models, and Classical Negation Entailment

This file formalizes Sections 3 and 5 of Marc Denecker and David S. Warren,
*"The Logic of Logic Programming"* (`arXiv:2304.13430`):

- **Subvocabulary restriction (`restrictTerm`, `FormalDef.restrict`)**: Faithful restriction of
  terms, atoms, rules, and formal definitions into an induced subvocabulary `V.toLanguage`,
  preserving both `SatisfiesFO` and `SatisfiesDef`.
- **Full logic programs (`LogicProgram`, `main.tex:271–276`)**: A program `Π = {H(CF), D}` where
  `D` defines every predicate occurring in `Π` (`paramRels = ∅`) and `CF` contains all constant
  and function symbols occurring in `D`.
- **Least Herbrand Model (`LogicProgram.lhm`, `main.tex:275`)**: Canonical Herbrand structure
  `LHM^{CF}(Π)` on `HU(CF)` for the program vocabulary `Σ = CF ∪ Def(D)`, proved to be the
  unique least Herbrand model of `FO(D)` (`lhm_isLeast_herbrandModel`).
- **Theorem 3.1 (`main.tex:277–281`)**: A structure `M` (on a non-empty universe) satisfies `D`
  and `H(CF)` if and only if `M ≅_Σ LHM^{CF}(Π)` (`satisfies_program_iff_iso_lhm`), together with
  invariance under arbitrary interpretations of extra symbols outside `Σ` (`main.tex:282`).
- **Section 5 Classical Negation Entailment (`main.tex:367`)**: Every ground atom over `Σ` that
  is false in `LHM^{CF}(Π)` is false in every model of `Π`, so `Π` semantically entails `¬ A`
  (`groundAtom_false_in_all_models_of_not_lhm`).
-/

public section

namespace Papers.arxiv_2304_13430

open FirstOrder FirstOrder.Language

universe u v w w' uα

/-! ## Restriction of Syntax to a Subvocabulary -/

section SubVocabRestrict

variable {L : FirstOrder.Language.{u, v}} {α : Type uα}

/-- Restrict a term whose function symbols all belong to `V` to a term over `V.toLanguage`. -/
def restrictTerm (V : SubVocab L) :
    ∀ (t : L.Term α), (∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ termFunSyms t → V.funMem f) →
      V.toLanguage.Term α
  | Term.var x, _ => Term.var x
  | Term.func f ts, h =>
    Term.func (⟨f, h f (by rw [termFunSyms_func]; exact Set.mem_insert _ _)⟩ :
        V.toLanguage.Functions _)
      (fun i ↦ restrictTerm V (ts i)
        (fun g hg ↦ h g (by
          rw [termFunSyms_func]
          exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hg⟩))))

/-- Realizing a restricted term in `V.reduct S` equals realizing the original term in `S`. -/
theorem term_realize_restrictTerm (V : SubVocab L) {M : Type w} (S : L.Structure M)
    (t : L.Term α) {ht : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ termFunSyms t → V.funMem f}
    (v : α → M) :
    @Term.realize V.toLanguage M (V.reduct S) α v (restrictTerm V t ht) =
      @Term.realize L M S α v t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    change S.funMap f (fun i ↦ @Term.realize V.toLanguage M (V.reduct S) α v
        (restrictTerm V (ts i) (fun g hg ↦ ht g (by
          rw [termFunSyms_func]
          exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hg⟩))))) =
      S.funMap f (fun i ↦ @Term.realize L M S α v (ts i))
    congr 1
    funext i
    exact ih i

/-- Restrict a relational atom whose symbols belong to `V` to `V.toLanguage`. -/
def restrictRelAtom (V : SubVocab L) (a : RelAtom L α)
    (hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ a.funSyms → V.funMem f)
    (hr : V.relMem a.rel) : RelAtom V.toLanguage α where
  arity := a.arity
  rel := ⟨a.rel, hr⟩
  args i := restrictTerm V (a.args i) (fun g hg ↦ hf g (a.mem_funSyms_iff.mpr ⟨i, hg⟩))

/-- Realization of a restricted relational atom in `V.reduct S` matches `S`. -/
theorem relAtom_holds_restrictRelAtom (V : SubVocab L) {M : Type w} (S : L.Structure M)
    (a : RelAtom L α)
    {hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ a.funSyms → V.funMem f}
    {hr : V.relMem a.rel} (v : α → M) :
    (restrictRelAtom V a hf hr).Holds (V.reduct S) v ↔ a.Holds S v := by
  rw [RelAtom.holds_iff, RelAtom.holds_iff]
  change S.RelMap a.rel (fun i ↦ @Term.realize V.toLanguage M (V.reduct S) α v
    (restrictTerm V (a.args i) (fun g hg ↦ hf g (a.mem_funSyms_iff.mpr ⟨i, hg⟩)))) ↔
    S.RelMap a.rel (fun i ↦ @Term.realize L M S α v (a.args i))
  have hargs : (fun i ↦ @Term.realize V.toLanguage M (V.reduct S) α v
      (restrictTerm V (a.args i) (fun g hg ↦ hf g (a.mem_funSyms_iff.mpr ⟨i, hg⟩)))) =
      (fun i ↦ @Term.realize L M S α v (a.args i)) := by
    funext i
    exact term_realize_restrictTerm V S (a.args i) v
  rw [hargs]

/-- Restrict a body atom whose symbols belong to `V` to `V.toLanguage`. -/
def restrictBodyAtom (V : SubVocab L) :
    ∀ (b : BodyAtom L α),
      (∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ b.funSyms → V.funMem f) →
      (∀ {n} (r : L.Relations n), ⟨n, r⟩ ∈ b.predSyms → V.relMem r) →
      BodyAtom V.toLanguage α
  | .rel a, hf, hr =>
    .rel (restrictRelAtom V a (fun f h ↦ hf f (by rwa [BodyAtom.funSyms_rel]))
      (hr a.rel (by rw [BodyAtom.predSyms_rel]; exact rfl)))
  | .top, _, _ => .top
  | .bot, _, _ => .bot
  | .eq t₁ t₂, hf, _ =>
    .eq (restrictTerm V t₁ (fun f h ↦ hf f (by rw [BodyAtom.funSyms_eq]; exact Or.inl h)))
        (restrictTerm V t₂ (fun f h ↦ hf f (by rw [BodyAtom.funSyms_eq]; exact Or.inr h)))
  | .neq t₁ t₂, hf, _ =>
    .neq (restrictTerm V t₁ (fun f h ↦ hf f (by rw [BodyAtom.funSyms_neq]; exact Or.inl h)))
         (restrictTerm V t₂ (fun f h ↦ hf f (by rw [BodyAtom.funSyms_neq]; exact Or.inr h)))

/-- Satisfaction of a restricted body atom in `V.reduct S` matches `S`. -/
theorem bodyAtom_holds_restrictBodyAtom (V : SubVocab L) {M : Type w} (S : L.Structure M)
    (b : BodyAtom L α)
    {hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ b.funSyms → V.funMem f}
    {hr : ∀ {n} (r : L.Relations n), ⟨n, r⟩ ∈ b.predSyms → V.relMem r} (v : α → M) :
    (restrictBodyAtom V b hf hr).Holds (V.reduct S) v ↔ b.Holds S v := by
  cases b with
  | rel a =>
    rw [restrictBodyAtom, BodyAtom.holds_rel, BodyAtom.holds_rel]
    exact relAtom_holds_restrictRelAtom V S a
      (hf := fun f h ↦ hf f (by rwa [BodyAtom.funSyms_rel])) v
  | top =>
    simp [restrictBodyAtom]
  | bot =>
    simp [restrictBodyAtom]
  | eq t₁ t₂ =>
    rw [restrictBodyAtom, BodyAtom.holds_eq, BodyAtom.holds_eq]
    rw [term_realize_restrictTerm V S t₁
      (ht := fun f h ↦ hf f (by rw [BodyAtom.funSyms_eq]; exact Or.inl h)) v]
    rw [term_realize_restrictTerm V S t₂
      (ht := fun f h ↦ hf f (by rw [BodyAtom.funSyms_eq]; exact Or.inr h)) v]
  | neq t₁ t₂ =>
    rw [restrictBodyAtom, BodyAtom.holds_neq, BodyAtom.holds_neq]
    rw [term_realize_restrictTerm V S t₁
      (ht := fun f h ↦ hf f (by rw [BodyAtom.funSyms_neq]; exact Or.inl h)) v]
    rw [term_realize_restrictTerm V S t₂
      (ht := fun f h ↦ hf f (by rw [BodyAtom.funSyms_neq]; exact Or.inr h)) v]

/-- Restrict a list of body atoms whose symbols belong to `V` to `V.toLanguage`. -/
def restrictBodyList (V : SubVocab L) :
    ∀ (bs : List (BodyAtom L α)),
      (∀ b ∈ bs, ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ b.funSyms → V.funMem f) →
      (∀ b ∈ bs, ∀ {n} (r : L.Relations n), ⟨n, r⟩ ∈ b.predSyms → V.relMem r) →
      List (BodyAtom V.toLanguage α)
  | [], _, _ => []
  | b :: bs, hf, hr =>
    restrictBodyAtom V b (hf b List.mem_cons_self) (hr b List.mem_cons_self) ::
      restrictBodyList V bs
        (fun b' hb' ↦ hf b' (List.mem_cons_of_mem b hb'))
        (fun b' hb' ↦ hr b' (List.mem_cons_of_mem b hb'))

/-- Satisfaction of a restricted body list in `V.reduct S` matches `S`. -/
theorem bodyList_holds_restrictBodyList (V : SubVocab L) {M : Type w} (S : L.Structure M)
    (bs : List (BodyAtom L α))
    {hf : ∀ b ∈ bs, ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ b.funSyms → V.funMem f}
    {hr : ∀ b ∈ bs, ∀ {n} (r : L.Relations n), ⟨n, r⟩ ∈ b.predSyms → V.relMem r} (v : α → M) :
    (∀ b ∈ restrictBodyList V bs hf hr, b.Holds (V.reduct S) v) ↔
      (∀ b ∈ bs, b.Holds S v) := by
  induction bs with
  | nil => simp [restrictBodyList]
  | cons b bs ih =>
    simp only [restrictBodyList, List.mem_cons, forall_eq_or_imp]
    rw [bodyAtom_holds_restrictBodyAtom V S b
      (hf := hf b List.mem_cons_self) (hr := hr b List.mem_cons_self) v, ih]

/-- Restrict a definitional rule whose symbols belong to `V` to `V.toLanguage`. -/
def restrictRule (V : SubVocab L) (r : DefRule L α)
    (hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ r.funSyms → V.funMem f)
    (hr_head : V.relMem r.head.rel)
    (hr_body : ∀ {n} (p : L.Relations n), ⟨n, p⟩ ∈ r.bodyPreds → V.relMem p) :
    DefRule V.toLanguage α where
  head := restrictRelAtom V r.head
    (fun f h ↦ hf f (r.mem_funSyms_iff.mpr (Or.inl h))) hr_head
  body := restrictBodyList V r.body
    (fun b hb {_} f h ↦ hf f (r.mem_funSyms_iff.mpr (Or.inr ⟨b, hb, h⟩)))
    (fun b hb {_} p h ↦ hr_body p (r.mem_bodyPreds_iff.mpr ⟨b, hb, h⟩))

/-- Satisfaction of a restricted rule in `V.reduct S` matches `S`. -/
theorem rule_holds_restrictRule (V : SubVocab L) {M : Type w} (S : L.Structure M)
    (r : DefRule L α)
    {hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ r.funSyms → V.funMem f}
    {hr_head : V.relMem r.head.rel}
    {hr_body : ∀ {n} (p : L.Relations n), ⟨n, p⟩ ∈ r.bodyPreds → V.relMem p} :
    (restrictRule V r hf hr_head hr_body).Holds (V.reduct S) ↔ r.Holds S := by
  rw [DefRule.holds_iff, DefRule.holds_iff]
  refine forall_congr' fun v ↦ ?_
  have hbody := bodyList_holds_restrictBodyList V S r.body
    (hf := fun b hb {_} f h ↦ hf f (r.mem_funSyms_iff.mpr (Or.inr ⟨b, hb, h⟩)))
    (hr := fun b hb {_} p h ↦ hr_body p (r.mem_bodyPreds_iff.mpr ⟨b, hb, h⟩)) v
  have hhead := relAtom_holds_restrictRelAtom V S r.head
    (hf := fun f h ↦ hf f (r.mem_funSyms_iff.mpr (Or.inl h))) (hr := hr_head) v
  exact imp_congr hbody hhead

/-- Helper restricting a single rule `r ∈ D.rules` into `V.toLanguage` when `D.vocab ≤ V`. -/
def FormalDef.restrictRuleOfMem (D : FormalDef L α) (V : SubVocab L) (hV : D.vocab ≤ V)
    (r : DefRule L α) (hr : r ∈ D.rules) : DefRule V.toLanguage α :=
  restrictRule V r
    (fun f hfm ↦ hV.1 f (by rw [D.vocab_funMem, D.mem_paramFuns_iff]; exact ⟨r, hr, hfm⟩))
    (hV.2 r.head.rel (by
      rw [D.vocab_relMem]
      exact Or.inl (D.mem_defPreds_iff.mpr ⟨r, hr, rfl⟩)))
    (fun p hpm ↦ hV.2 p (D.bodyPred_mem_vocab hr hpm))

/-- Restrict a formal definition `D` with `D.vocab ≤ V` to a formal definition over
`V.toLanguage`. -/
def FormalDef.restrict (D : FormalDef L α) (V : SubVocab L) (hV : D.vocab ≤ V) :
    FormalDef V.toLanguage α where
  rules := { r' | ∃ (r : DefRule L α) (hr : r ∈ D.rules), r' = D.restrictRuleOfMem V hV r hr }
  nonempty := by
    obtain ⟨r, hr⟩ := D.nonempty
    exact ⟨D.restrictRuleOfMem V hV r hr, r, hr, rfl⟩

/-- `defPreds` of the restricted definition consists of the subtypes in `V` of `D.defPreds`. -/
theorem FormalDef.mem_defPreds_restrict (D : FormalDef L α) (V : SubVocab L) (hV : D.vocab ≤ V)
    {n : ℕ} (p : V.toLanguage.Relations n) :
    ⟨n, p⟩ ∈ (D.restrict V hV).defPreds ↔ ⟨n, p.1⟩ ∈ D.defPreds := by
  rw [FormalDef.mem_defPreds_iff, FormalDef.mem_defPreds_iff]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hpred⟩
    refine ⟨r, hr, ?_⟩
    rcases r with ⟨⟨k, rel, args⟩, body⟩
    have hk : k = n := congrArg Sigma.fst hpred
    subst hk
    have hrel : (⟨rel, _⟩ : V.toLanguage.Relations k) = p := eq_of_heq (Sigma.mk.inj hpred).2
    have hval : rel = p.1 := congrArg Subtype.val hrel
    subst hval
    rfl
  · rintro ⟨r, hr, hpred⟩
    refine ⟨D.restrictRuleOfMem V hV r hr, ⟨r, hr, rfl⟩, ?_⟩
    rcases r with ⟨⟨k, rel, args⟩, body⟩
    have hk : k = n := congrArg Sigma.fst hpred
    subst hk
    have hval : rel = p.1 := eq_of_heq (Sigma.mk.inj hpred).2
    rcases p with ⟨p_val, hp_mem⟩
    subst hval
    rfl

/-- `SatisfiesFO` of `D.restrict V hV` on `V.reduct S` matches `D.SatisfiesFO S`. -/
theorem FormalDef.satisfiesFO_restrict_iff (D : FormalDef L α) (V : SubVocab L) (hV : D.vocab ≤ V)
    {M : Type w} (S : L.Structure M) :
    (D.restrict V hV).SatisfiesFO (V.reduct S) ↔ D.SatisfiesFO S := by
  rw [FormalDef.satisfiesFO_iff, FormalDef.satisfiesFO_iff]
  constructor
  · intro h r hr
    have h1 := h (D.restrictRuleOfMem V hV r hr) ⟨r, hr, rfl⟩
    unfold FormalDef.restrictRuleOfMem at h1
    exact (rule_holds_restrictRule V S r
      (hf := fun f hfm ↦ hV.1 f (by rw [D.vocab_funMem, D.mem_paramFuns_iff]; exact ⟨r, hr, hfm⟩))
      (hr_head := hV.2 r.head.rel (by
        rw [D.vocab_relMem]
        exact Or.inl (D.mem_defPreds_iff.mpr ⟨r, hr, rfl⟩)))
      (hr_body := fun p hpm ↦ hV.2 p (D.bodyPred_mem_vocab hr hpm))).mp h1
  · rintro h _ ⟨r, hr, rfl⟩
    unfold FormalDef.restrictRuleOfMem
    exact (rule_holds_restrictRule V S r
      (hf := fun f hfm ↦ hV.1 f (by rw [D.vocab_funMem, D.mem_paramFuns_iff]; exact ⟨r, hr, hfm⟩))
      (hr_head := hV.2 r.head.rel (by
        rw [D.vocab_relMem]
        exact Or.inl (D.mem_defPreds_iff.mpr ⟨r, hr, rfl⟩)))
      (hr_body := fun p hpm ↦ hV.2 p (D.bodyPred_mem_vocab hr hpm))).mpr (h r hr)

/-- Lift a `V.toLanguage`-structure `Sv` on `M` back to an `L`-structure by keeping an ambient
structure `S` on all symbols outside `V`. -/
@[instance_reducible]
private noncomputable def patchSubVocab (V : SubVocab L) {M : Type w}
    (S : L.Structure M) (Sv : V.toLanguage.Structure M) : L.Structure M where
  funMap {n} f xs := by
    classical
    exact if hf : V.funMem f then Sv.funMap ⟨f, hf⟩ xs else S.funMap f xs
  RelMap {n} r xs := by
    classical
    exact if hr : V.relMem r then Sv.RelMap ⟨r, hr⟩ xs else S.RelMap r xs

private theorem patchSubVocab_reduct (V : SubVocab L) {M : Type w}
    (S : L.Structure M) (Sv : V.toLanguage.Structure M) :
    V.reduct (patchSubVocab V S Sv) = Sv := by
  classical
  cases Sv
  change (⟨_, _⟩ : V.toLanguage.Structure M) = ⟨_, _⟩
  congr 1
  · funext n f xs
    rcases f with ⟨f, hf⟩
    exact dite_eq_left hf
  · funext n r xs
    rcases r with ⟨r, hr⟩
    exact dite_eq_left hr

private theorem mem_termFunSyms_of_restrictTerm (V : SubVocab L) (t : L.Term α)
    {ht : ∀ {k} (g : L.Functions k), ⟨k, g⟩ ∈ termFunSyms t → V.funMem g}
    {m : ℕ} (f : V.toLanguage.Functions m)
    (htf : ⟨m, f⟩ ∈ termFunSyms (restrictTerm V t ht)) : ⟨m, f.1⟩ ∈ termFunSyms t := by
  induction t with
  | var _ =>
    rw [restrictTerm, termFunSyms_var] at htf
    exact htf.elim
  | @func l g ts ih =>
    let g' : V.toLanguage.Functions l :=
      ⟨g, ht g (by rw [termFunSyms_func]; exact Set.mem_insert _ _)⟩
    have htf' : ⟨m, f⟩ ∈ termFunSyms (Term.func g' (fun i ↦ restrictTerm V (ts i)
        (fun h hh ↦ ht h (by
          rw [termFunSyms_func]
          exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hh⟩))))) := htf
    rw [termFunSyms_func, Set.mem_insert_iff, Set.mem_iUnion] at htf'
    rw [termFunSyms_func, Set.mem_insert_iff, Set.mem_iUnion]
    rcases htf' with hEq | ⟨i, hi⟩
    · left
      rcases f with ⟨f_val, hf_mem⟩
      have hk : m = l := congrArg Sigma.fst hEq
      subst hk
      have hval : f_val = g := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hEq).2)
      subst hval
      rfl
    · right
      exact ⟨i, ih i hi⟩

private theorem mem_termFunSyms_restrictTerm (V : SubVocab L) (t : L.Term α)
    {ht : ∀ {k} (g : L.Functions k), ⟨k, g⟩ ∈ termFunSyms t → V.funMem g}
    {m : ℕ} {f : L.Functions m} (hfv : V.funMem f)
    (htf : ⟨m, f⟩ ∈ termFunSyms t) :
    ⟨m, (⟨f, hfv⟩ : V.toLanguage.Functions m)⟩ ∈ termFunSyms (restrictTerm V t ht) := by
  induction t with
  | var _ =>
    rw [termFunSyms_var] at htf
    exact htf.elim
  | @func l g ts ih =>
    rw [termFunSyms_func, Set.mem_insert_iff, Set.mem_iUnion] at htf
    let g' : V.toLanguage.Functions l :=
      ⟨g, ht g (by rw [termFunSyms_func]; exact Set.mem_insert _ _)⟩
    change ⟨m, (⟨f, hfv⟩ : V.toLanguage.Functions m)⟩ ∈
      termFunSyms (Term.func g' (fun i ↦ restrictTerm V (ts i)
        (fun h hh ↦ ht h (by
          rw [termFunSyms_func]
          exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hh⟩)))))
    rw [termFunSyms_func, Set.mem_insert_iff, Set.mem_iUnion]
    rcases htf with hEq | ⟨i, hi⟩
    · left
      have hk : m = l := congrArg Sigma.fst hEq
      subst hk
      have hval : f = g := eq_of_heq (Sigma.mk.inj hEq).2
      subst hval
      rfl
    · right
      exact ⟨i, ih i hi⟩

private theorem mem_bodyFunSyms_of_restrictBodyAtom (V : SubVocab L) (b : BodyAtom L α)
    {hbf hbr} {m : ℕ} (f : V.toLanguage.Functions m)
    (hbfm : ⟨m, f⟩ ∈ (restrictBodyAtom V b hbf hbr).funSyms) : ⟨m, f.1⟩ ∈ b.funSyms := by
  cases b with
  | rel a =>
    rw [restrictBodyAtom, BodyAtom.funSyms_rel, RelAtom.mem_funSyms_iff] at hbfm
    rw [BodyAtom.funSyms_rel, RelAtom.mem_funSyms_iff]
    obtain ⟨i, hi⟩ := hbfm
    exact ⟨i, mem_termFunSyms_of_restrictTerm V (a.args i)
      (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_rel]; exact a.mem_funSyms_iff.mpr ⟨i, hg⟩))
      f hi⟩
  | top =>
    rw [restrictBodyAtom, BodyAtom.funSyms_top] at hbfm
    exact hbfm.elim
  | bot =>
    rw [restrictBodyAtom, BodyAtom.funSyms_bot] at hbfm
    exact hbfm.elim
  | eq t₁ t₂ =>
    rw [restrictBodyAtom, BodyAtom.funSyms_eq] at hbfm
    rw [BodyAtom.funSyms_eq]
    rcases hbfm with h1 | h2
    · exact Or.inl (mem_termFunSyms_of_restrictTerm V t₁
        (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_eq]; exact Or.inl hg)) f h1)
    · exact Or.inr (mem_termFunSyms_of_restrictTerm V t₂
        (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_eq]; exact Or.inr hg)) f h2)
  | neq t₁ t₂ =>
    rw [restrictBodyAtom, BodyAtom.funSyms_neq] at hbfm
    rw [BodyAtom.funSyms_neq]
    rcases hbfm with h1 | h2
    · exact Or.inl (mem_termFunSyms_of_restrictTerm V t₁
        (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_neq]; exact Or.inl hg)) f h1)
    · exact Or.inr (mem_termFunSyms_of_restrictTerm V t₂
        (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_neq]; exact Or.inr hg)) f h2)

private theorem mem_bodyFunSyms_restrictBodyAtom (V : SubVocab L) (b : BodyAtom L α)
    {hbf hbr} {m : ℕ} {f : L.Functions m} (hfv : V.funMem f)
    (hbfm : ⟨m, f⟩ ∈ b.funSyms) :
    ⟨m, (⟨f, hfv⟩ : V.toLanguage.Functions m)⟩ ∈ (restrictBodyAtom V b hbf hbr).funSyms := by
  cases b with
  | rel a =>
    rw [BodyAtom.funSyms_rel, RelAtom.mem_funSyms_iff] at hbfm
    rw [restrictBodyAtom, BodyAtom.funSyms_rel, RelAtom.mem_funSyms_iff]
    obtain ⟨i, hi⟩ := hbfm
    exact ⟨i, mem_termFunSyms_restrictTerm V (a.args i)
      (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_rel]; exact a.mem_funSyms_iff.mpr ⟨i, hg⟩))
      hfv hi⟩
  | top =>
    rw [BodyAtom.funSyms_top] at hbfm
    exact hbfm.elim
  | bot =>
    rw [BodyAtom.funSyms_bot] at hbfm
    exact hbfm.elim
  | eq t₁ t₂ =>
    rw [BodyAtom.funSyms_eq] at hbfm
    rw [restrictBodyAtom, BodyAtom.funSyms_eq]
    rcases hbfm with h1 | h2
    · exact Or.inl (mem_termFunSyms_restrictTerm V t₁
        (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_eq]; exact Or.inl hg)) hfv h1)
    · exact Or.inr (mem_termFunSyms_restrictTerm V t₂
        (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_eq]; exact Or.inr hg)) hfv h2)
  | neq t₁ t₂ =>
    rw [BodyAtom.funSyms_neq] at hbfm
    rw [restrictBodyAtom, BodyAtom.funSyms_neq]
    rcases hbfm with h1 | h2
    · exact Or.inl (mem_termFunSyms_restrictTerm V t₁
        (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_neq]; exact Or.inl hg)) hfv h1)
    · exact Or.inr (mem_termFunSyms_restrictTerm V t₂
        (ht := fun g hg ↦ hbf g (by rw [BodyAtom.funSyms_neq]; exact Or.inr hg)) hfv h2)

private theorem mem_bodyList_funSyms_of_restrict (V : SubVocab L) (bs : List (BodyAtom L α))
    {hbf hbr} {m : ℕ} (f : V.toLanguage.Functions m) (b')
    (hb' : b' ∈ restrictBodyList V bs hbf hbr) (hfm' : ⟨m, f⟩ ∈ b'.funSyms) :
    ∃ b ∈ bs, ⟨m, f.1⟩ ∈ b.funSyms := by
  induction bs with
  | nil => cases hb'
  | cons b bs ih =>
    simp only [restrictBodyList, List.mem_cons] at hb'
    rcases hb' with rfl | hb''
    · exact ⟨b, List.mem_cons_self, mem_bodyFunSyms_of_restrictBodyAtom V b f hfm'⟩
    · obtain ⟨b0, hb0, hfm0⟩ := ih hb''
      exact ⟨b0, List.mem_cons_of_mem b hb0, hfm0⟩

private theorem mem_bodyList_funSyms_restrict (V : SubVocab L) (bs : List (BodyAtom L α))
    {hbf hbr} {m : ℕ} {f : L.Functions m} (hfv : V.funMem f) (b)
    (hb : b ∈ bs) (hbfm : ⟨m, f⟩ ∈ b.funSyms) :
    ∃ b' ∈ restrictBodyList V bs hbf hbr,
      ⟨m, (⟨f, hfv⟩ : V.toLanguage.Functions m)⟩ ∈ b'.funSyms := by
  induction bs with
  | nil => cases hb
  | cons b₀ bs ih =>
    simp only [restrictBodyList, List.mem_cons] at hb ⊢
    rcases hb with rfl | hb'
    · exact ⟨_, Or.inl rfl, mem_bodyFunSyms_restrictBodyAtom V b hfv hbfm⟩
    · obtain ⟨b', hb'', hfm'⟩ := ih hb'
      exact ⟨b', Or.inr hb'', hfm'⟩

private theorem mem_bodyList_predSyms_of_restrict (V : SubVocab L) (bs : List (BodyAtom L α))
    {hbf hbr} {m : ℕ} (r : V.toLanguage.Relations m) (b')
    (hb' : b' ∈ restrictBodyList V bs hbf hbr) (hpm' : ⟨m, r⟩ ∈ b'.predSyms) :
    ∃ b ∈ bs, ⟨m, r.1⟩ ∈ b.predSyms := by
  induction bs with
  | nil => cases hb'
  | cons b bs ih =>
    simp only [restrictBodyList, List.mem_cons] at hb'
    rcases hb' with rfl | hb''
    · refine ⟨b, List.mem_cons_self, ?_⟩
      cases b with
      | rel a =>
        rw [restrictBodyAtom, BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hpm'
        rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff]
        rcases r with ⟨r_val, hr_mem⟩
        have hk : m = a.arity := congrArg Sigma.fst hpm'
        subst hk
        have hval := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hpm').2)
        subst hval
        rfl
      | top => rw [restrictBodyAtom, BodyAtom.predSyms_top] at hpm'; exact hpm'.elim
      | bot => rw [restrictBodyAtom, BodyAtom.predSyms_bot] at hpm'; exact hpm'.elim
      | eq _ _ => rw [restrictBodyAtom, BodyAtom.predSyms_eq] at hpm'; exact hpm'.elim
      | neq _ _ => rw [restrictBodyAtom, BodyAtom.predSyms_neq] at hpm'; exact hpm'.elim
    · obtain ⟨b0, hb0, hpm0⟩ := ih hb''
      exact ⟨b0, List.mem_cons_of_mem b hb0, hpm0⟩

private theorem mem_bodyList_predSyms_restrict (V : SubVocab L) (bs : List (BodyAtom L α))
    {hbf hbr} {m : ℕ} {r : L.Relations m} (hrv : V.relMem r) (b)
    (hb : b ∈ bs) (hpm : ⟨m, r⟩ ∈ b.predSyms) :
    ∃ b' ∈ restrictBodyList V bs hbf hbr,
      ⟨m, (⟨r, hrv⟩ : V.toLanguage.Relations m)⟩ ∈ b'.predSyms := by
  induction bs with
  | nil => cases hb
  | cons b₀ bs ih =>
    simp only [restrictBodyList, List.mem_cons] at hb ⊢
    rcases hb with rfl | hb'
    · refine ⟨_, Or.inl rfl, ?_⟩
      cases b with
      | rel a =>
        rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hpm
        rw [restrictBodyAtom, BodyAtom.predSyms_rel, Set.mem_singleton_iff]
        have hk : m = a.arity := congrArg Sigma.fst hpm
        subst hk
        have hval : r = a.rel := eq_of_heq (Sigma.mk.inj hpm).2
        subst hval
        rfl
      | top => rw [BodyAtom.predSyms_top] at hpm; exact hpm.elim
      | bot => rw [BodyAtom.predSyms_bot] at hpm; exact hpm.elim
      | eq _ _ => rw [BodyAtom.predSyms_eq] at hpm; exact hpm.elim
      | neq _ _ => rw [BodyAtom.predSyms_neq] at hpm; exact hpm.elim
    · obtain ⟨b', hb'', hpm'⟩ := ih hb'
      exact ⟨b', Or.inr hb'', hpm'⟩

/-- `SatisfiesDef` of `D.restrict V hV` on `V.reduct S` is equivalent to `D.SatisfiesDef S`. -/
theorem FormalDef.satisfiesDef_restrict_iff (D : FormalDef L α) (V : SubVocab L) (hV : D.vocab ≤ V)
    {M : Type w} (S : L.Structure M) :
    (D.restrict V hV).SatisfiesDef (V.reduct S) ↔ D.SatisfiesDef S := by
  rw [FormalDef.satisfiesDef_iff, FormalDef.satisfiesDef_iff, D.satisfiesFO_restrict_iff V hV S]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hmin S' hparam hfo' n p hp xs hxs
    have hvp : V.relMem p := hV.2 p (by rw [D.vocab_relMem]; exact Or.inl hp)
    have hparam_r : (D.restrict V hV).paramVocab.AgreesOn (V.reduct S) (V.reduct S') := by
      rw [SubVocab.agreesOn_iff]
      refine ⟨fun {m} f hf ys ↦ ?_, fun {m} r hr ys ↦ ?_⟩
      · rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff] at hf
        obtain ⟨_, ⟨rule, hrule, rfl⟩, hfm⟩ := hf
        have hfv : D.paramVocab.funMem f.1 := by
          rw [D.paramVocab_funMem, D.mem_paramFuns_iff]
          refine ⟨rule, hrule, ?_⟩
          rw [DefRule.mem_funSyms_iff] at hfm ⊢
          rcases hfm with hhead | ⟨b', hb', hbm⟩
          · left
            rw [RelAtom.mem_funSyms_iff] at hhead ⊢
            obtain ⟨i, hi⟩ := hhead
            exact ⟨i, mem_termFunSyms_of_restrictTerm V (rule.head.args i)
              (ht := fun g hg ↦ hV.1 g (by
                rw [D.vocab_funMem, D.mem_paramFuns_iff]
                exact ⟨rule, hrule, rule.mem_funSyms_iff.mpr
                  (Or.inl (rule.head.mem_funSyms_iff.mpr ⟨i, hg⟩))⟩))
              f hi⟩
          · right
            exact mem_bodyList_funSyms_of_restrict V rule.body f b' hb' hbm
        exact hparam.funMap hfv ys
      · rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff] at hr
        obtain ⟨⟨_, ⟨rule, hrule, rfl⟩, hbp⟩, hnotdef⟩ := hr
        have hnotdef' : ⟨m, r.1⟩ ∉ D.defPreds := fun hd ↦
          hnotdef ((D.mem_defPreds_restrict V hV r).mpr hd)
        rw [DefRule.mem_bodyPreds_iff] at hbp
        obtain ⟨b', hb', hbm⟩ := hbp
        obtain ⟨b, hb, hbm'⟩ := mem_bodyList_predSyms_of_restrict V rule.body r b' hb' hbm
        have hrv : D.paramVocab.relMem r.1 := by
          rw [D.paramVocab_relMem, D.mem_paramRels_iff]
          exact ⟨⟨rule, hrule, rule.mem_bodyPreds_iff.mpr ⟨b, hb, hbm'⟩⟩, hnotdef'⟩
        exact hparam.relMap hrv ys
    have hfo_r : (D.restrict V hV).SatisfiesFO (V.reduct S') :=
      (D.satisfiesFO_restrict_iff V hV S').mpr hfo'
    exact hmin (V.reduct S') hparam_r hfo_r ⟨p, hvp⟩ ((D.mem_defPreds_restrict V hV _).mpr hp)
      xs hxs
  · intro hmin Sv hparam_r hfo_r n p hp xs hxs
    let S' : L.Structure M := patchSubVocab V S Sv
    have hred : V.reduct S' = Sv := patchSubVocab_reduct V S Sv
    have hfo' : D.SatisfiesFO S' := by
      rw [← D.satisfiesFO_restrict_iff V hV S', hred]
      exact hfo_r
    have hparam : D.paramVocab.AgreesOn S S' := by
      rw [SubVocab.agreesOn_iff]
      refine ⟨fun {m} f hf ys ↦ ?_, fun {m} r hr ys ↦ ?_⟩
      · have hfv : V.funMem f := hV.1 f (D.paramVocab_le_vocab.1 f hf)
        rw [D.paramVocab_funMem, D.mem_paramFuns_iff] at hf
        obtain ⟨rule, hrule, hfm⟩ := hf
        let f' : V.toLanguage.Functions m := ⟨f, hfv⟩
        have hfm_r : (D.restrict V hV).paramVocab.funMem f' := by
          rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff]
          refine ⟨D.restrictRuleOfMem V hV rule hrule, ⟨rule, hrule, rfl⟩, ?_⟩
          rw [DefRule.mem_funSyms_iff] at hfm ⊢
          rcases hfm with hhead | ⟨b, hb, hbm⟩
          · left
            rw [RelAtom.mem_funSyms_iff] at hhead ⊢
            obtain ⟨i, hi⟩ := hhead
            exact ⟨i, mem_termFunSyms_restrictTerm V (rule.head.args i)
              (ht := fun g hg ↦ hV.1 g (by
                rw [D.vocab_funMem, D.mem_paramFuns_iff]
                exact ⟨rule, hrule, rule.mem_funSyms_iff.mpr
                  (Or.inl (rule.head.mem_funSyms_iff.mpr ⟨i, hg⟩))⟩))
              hfv hi⟩
          · right
            exact mem_bodyList_funSyms_restrict V rule.body hfv b hb hbm
        have h1 := hparam_r.funMap hfm_r ys
        rw [← hred] at h1
        exact h1
      · have hrv : V.relMem r := hV.2 r (D.paramVocab_le_vocab.2 r hr)
        rw [D.paramVocab_relMem, D.mem_paramRels_iff] at hr
        obtain ⟨⟨rule, hrule, hbp⟩, hnotdef⟩ := hr
        rw [DefRule.mem_bodyPreds_iff] at hbp
        obtain ⟨b, hb, hbm⟩ := hbp
        let r' : V.toLanguage.Relations m := ⟨r, hrv⟩
        have hrm_r : (D.restrict V hV).paramVocab.relMem r' := by
          rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff]
          refine ⟨⟨D.restrictRuleOfMem V hV rule hrule, ⟨rule, hrule, rfl⟩, ?_⟩, fun hd ↦
            hnotdef ((D.mem_defPreds_restrict V hV r').mp hd)⟩
          rw [DefRule.mem_bodyPreds_iff]
          exact mem_bodyList_predSyms_restrict V rule.body hrv b hb hbm
        have h1 := hparam_r.relMap hrm_r ys
        rw [← hred] at h1
        exact h1
    have hp' : ⟨n, p.1⟩ ∈ D.defPreds := (D.mem_defPreds_restrict V hV p).mp hp
    have hres := hmin S' hparam hfo' p.1 hp' xs hxs
    rw [← hred]
    exact hres

end SubVocabRestrict

/-! ## Section 3: Full Logic Programs and Least Herbrand Model (`LHM^{CF}(Π)`) -/

/-- Section 3 (`main.tex:271–276`): A *logic program* `Π = {H(CF), D}` consists of a formal
definition `D` that defines every predicate occurring in `D` (`paramRels = ∅`) together with a
constructor vocabulary `CF` containing all constant and function symbols occurring in `D`. -/
structure LogicProgram (L : FirstOrder.Language.{u, v}) (α : Type uα) : Type (max u v uα) where
  /-- The set `CF` of constant and function symbols serving as constructors. -/
  cf : FunVocab L
  /-- The formal definition `D` of the program's predicates. -/
  definition : FormalDef L α
  /-- Every predicate occurring in `Π` is defined by `D` (`main.tex:271`). -/
  all_preds_defined : definition.paramRels = ∅
  /-- `CF` contains at least all constant and function symbols in `D` (`main.tex:275`). -/
  funs_subset_cf : ∀ {n : ℕ} (f : L.Functions n), ⟨n, f⟩ ∈ definition.paramFuns → cf.funMem f

namespace LogicProgram

variable {L : FirstOrder.Language.{u, v}} {α : Type uα}

/-- The vocabulary `Σ` of all symbols in `P` and `CF` (`main.tex:276`): functions in `CF` and
predicates in `Def(D)`. -/
@[expose]
def progVocab (P : LogicProgram L α) : SubVocab L where
  funMem := P.cf.funMem
  relMem {n} r := ⟨n, r⟩ ∈ P.definition.defPreds

/-- `D.vocab` is contained in `P.progVocab`. -/
theorem definition_vocab_le_progVocab (P : LogicProgram L α) :
    P.definition.vocab ≤ P.progVocab := by
  rw [SubVocab.le_iff]
  refine ⟨fun f hf ↦ ?_, fun r hr ↦ ?_⟩
  · rw [FormalDef.vocab_funMem] at hf
    exact P.funs_subset_cf f hf
  · rw [FormalDef.vocab_relMem] at hr
    rcases hr with hdef | hparam
    · exact hdef
    · rw [P.all_preds_defined] at hparam
      exact hparam.elim

/-- `CF` is contained in `P.progVocab`. -/
theorem cf_le_progVocab (P : LogicProgram L α) : P.cf.toSubVocab ≤ P.progVocab := by
  rw [SubVocab.le_iff]
  refine ⟨fun f hf ↦ ?_, fun r hr ↦ ?_⟩
  · rw [FunVocab.toSubVocab_funMem] at hf
    exact hf
  · rw [FunVocab.toSubVocab_relMem] at hr
    exact hr.elim

/-- The formal definition of `P` restricted to the program vocabulary `P.progVocab.toLanguage`. -/
def progDef (P : LogicProgram L α) : FormalDef P.progVocab.toLanguage α :=
  P.definition.restrict P.progVocab P.definition_vocab_le_progVocab

/-- Every predicate of `P.progVocab.toLanguage` is defined by `P.progDef`. -/
theorem mem_defPreds_progDef (P : LogicProgram L α) {n : ℕ}
    (p : P.progVocab.toLanguage.Relations n) :
    ⟨n, p⟩ ∈ P.progDef.defPreds :=
  (P.definition.mem_defPreds_restrict P.progVocab P.definition_vocab_le_progVocab p).mpr p.2

/-- The Herbrand universe of `P.progVocab.toLanguage`. -/
abbrev progUniverse (P : LogicProgram L α) : Type u :=
  HerbrandUniverse P.progVocab.toLanguage

/-- Map ground `CF`-terms into `P.progUniverse`. -/
def cfToProgTerm (P : LogicProgram L α) : P.cf.Universe → P.progUniverse
  | Term.var e => e.elim
  | Term.func f ts => Term.func f (fun i ↦ P.cfToProgTerm (ts i))

/-- Map ground `P.progVocab`-terms into `P.cf.Universe`. -/
def progToCfTerm (P : LogicProgram L α) : P.progUniverse → P.cf.Universe
  | Term.var e => e.elim
  | Term.func f ts => Term.func f (fun i ↦ P.progToCfTerm (ts i))

/-- Canonical bijection identifying `HU(CF)` with `HU(P.progVocab.toLanguage)`. -/
def cfUniverseEquiv (P : LogicProgram L α) : P.cf.Universe ≃ P.progUniverse where
  toFun := P.cfToProgTerm
  invFun := P.progToCfTerm
  left_inv t := by
    induction t with
    | var e => exact e.elim
    | func f ts ih =>
      simp only [cfToProgTerm, progToCfTerm]
      congr 1
      funext i
      exact ih i
  right_inv t := by
    induction t with
    | var e => exact e.elim
    | func f ts ih =>
      simp only [cfToProgTerm, progToCfTerm]
      congr 1
      funext i
      exact ih i

/-- Evaluation of ground terms of `P.progVocab.toLanguage` in `S`. -/
def evalProgTerm (P : LogicProgram L α) {M : Type w} (S : L.Structure M) : P.progUniverse → M :=
  @Term.realize P.progVocab.toLanguage M (P.progVocab.reduct S) Empty Empty.elim

/-- Evaluating `P.cfToProgTerm t` via `P.progVocab` agrees with `P.cf.evalTerm S t`. -/
theorem evalProgTerm_cfToProgTerm (P : LogicProgram L α) {M : Type w} (S : L.Structure M)
    (t : P.cf.Universe) :
    P.evalProgTerm S (P.cfToProgTerm t) = P.cf.evalTerm S t := by
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    change S.funMap f.1 (fun i ↦ P.evalProgTerm S (P.cfToProgTerm (ts i))) =
      S.funMap f.1 (fun i ↦ P.cf.evalTerm S (ts i))
    congr 1
    funext i
    exact ih i

/-- Base Herbrand structure on `HU(Σ)` interpreting all predicates as `False`. -/
@[instance_reducible]
def herbrandBase (P : LogicProgram L α) : P.progVocab.toLanguage.Structure P.progUniverse :=
  herbrandStructure P.progVocab.toLanguage (fun _ _ ↦ False)

/-- The Least Herbrand Model `LHM^{CF}(P)` (`main.tex:275`): the unique Herbrand structure on
`HU(CF)` for vocabulary `Σ = CF ∪ Def(D)` satisfying `D` (constructed via the least fixed point
of the immediate consequence operator `T_D`). -/
@[instance_reducible]
noncomputable def lhm (P : LogicProgram L α) : P.progVocab.toLanguage.Structure P.progUniverse :=
  P.progDef.leastExpansion P.herbrandBase

/-- `LHM^{CF}(P)` is a Herbrand structure for `P.progVocab.toLanguage`. -/
theorem lhm_isHerbrandStructure (P : LogicProgram L α) :
    IsHerbrandStructure P.progVocab.toLanguage P.lhm := by
  rw [isHerbrandStructure_iff]
  intro n f ts
  exact P.progDef.leastExpansion_funMap P.herbrandBase f ts

/-- `LHM^{CF}(P)` satisfies `P.progDef` in `L_D`. -/
theorem lhm_satisfiesDef (P : LogicProgram L α) : P.progDef.SatisfiesDef P.lhm :=
  P.progDef.satisfiesDef_leastExpansion P.herbrandBase

/-- `LHM^{CF}(P)` satisfies `FO(P.progDef)`. -/
theorem lhm_satisfiesFO (P : LogicProgram L α) : P.progDef.SatisfiesFO P.lhm :=
  P.lhm_satisfiesDef.satisfiesFO

/-- `LHM^{CF}(P)` is the least Herbrand model of `FO(P)` (`main.tex:275`, van Emden–Kowalski
1976): every Herbrand structure `H` on `HU(CF)` satisfying `FO(P.progDef)` contains all tuples
true in `LHM^{CF}(P)`. -/
theorem lhm_isLeast_herbrandModel (P : LogicProgram L α)
    (H : P.progVocab.toLanguage.Structure P.progUniverse)
    (hHerb : IsHerbrandStructure P.progVocab.toLanguage H)
    (hfo : P.progDef.SatisfiesFO H) {n : ℕ} (p : P.progVocab.toLanguage.Relations n)
    (xs : Fin n → P.progUniverse) (h : P.lhm.RelMap p xs) : H.RelMap p xs := by
  have hparam : P.progDef.paramVocab.AgreesOn P.lhm H := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun {m} f _ ts ↦ ?_, fun {m} r hr _ ↦ ?_⟩
    · exact ((isHerbrandStructure_iff _ _).mp P.lhm_isHerbrandStructure f ts).trans
        ((isHerbrandStructure_iff _ _).mp hHerb f ts).symm
    · rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff] at hr
      exact (hr.2 (P.mem_defPreds_progDef r)).elim
  exact P.lhm_satisfiesDef.minimal hparam hfo (P.mem_defPreds_progDef p) h

/-- Predicate stating `M ≅_Σ LHM^{CF}(P)`: the `Σ`-reduct of `S` on `M` is isomorphic to
`LHM^{CF}(P)` (`main.tex:278, 331`). -/
def IsoToLHM (P : LogicProgram L α) {M : Type w} (S : L.Structure M) : Prop :=
  Nonempty (@FirstOrder.Language.Equiv P.progVocab.toLanguage M P.progUniverse
    (P.progVocab.reduct S) P.lhm)

/-- Characterization of `IsoToLHM` via a bijection `b : M ≃ HU(Σ)` preserving `CF` and `Def(D)`. -/
theorem isoToLHM_iff_exists_equiv (P : LogicProgram L α) {M : Type w} {S : L.Structure M} :
    P.IsoToLHM S ↔
      ∃ b : M ≃ P.progUniverse,
        (∀ {n} (f : P.progVocab.toLanguage.Functions n) (xs : Fin n → M),
          b (S.funMap f.1 xs) = Term.func f (b ∘ xs)) ∧
        (∀ {n} (p : P.progVocab.toLanguage.Relations n) (xs : Fin n → M),
          P.lhm.RelMap p (b ∘ xs) ↔ S.RelMap p.1 xs) := by
  let _ := P.progVocab.reduct S
  let _ := P.lhm
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toEquiv, fun f xs ↦ ?_, fun p xs ↦ e.map_rel' p xs⟩
    have h1 := e.map_fun' f xs
    rw [(isHerbrandStructure_iff _ _).mp P.lhm_isHerbrandStructure f] at h1
    exact h1
  · rintro ⟨b, hf, hr⟩
    exact ⟨{
      toEquiv := b
      map_fun' := fun f xs ↦ by
        change b (S.funMap f.1 xs) = P.lhm.funMap f (b ∘ xs)
        rw [(isHerbrandStructure_iff _ _).mp P.lhm_isHerbrandStructure f]
        exact hf f xs
      map_rel' := hr
    }⟩

/-- **Theorem 3.1 (`main.tex:277–281`)**: Let `P = {H(CF), D}` be a logic program and let `Σ` be
the vocabulary of all symbols in `P` and `CF`. For every first-order structure `(M, S)` with
non-empty universe `M`, `M` satisfies `D` and `H(CF)` if and only if `M ≅_Σ LHM^{CF}(P)`. -/
theorem satisfies_program_iff_iso_lhm (P : LogicProgram L α) {M : Type w} [Nonempty M]
    (S : L.Structure M) :
    (P.definition.SatisfiesDef S ∧ P.cf.SatisfiesHerbrandAxiom S) ↔ P.IsoToLHM S := by
  constructor
  · rintro ⟨hsatD, hsatH⟩
    rw [FunVocab.satisfiesHerbrandAxiom_iff_bijective_eval] at hsatH
    obtain ⟨_, hbij⟩ := hsatH
    have hbij_prog : Function.Bijective (P.evalProgTerm S) := by
      have hEq : P.evalProgTerm S = P.cf.evalTerm S ∘ P.cfUniverseEquiv.symm := by
        funext t
        have h1 := P.evalProgTerm_cfToProgTerm S (P.cfUniverseEquiv.symm t)
        have h2 : P.cfToProgTerm (P.cfUniverseEquiv.symm t) = t :=
          P.cfUniverseEquiv.apply_symm_apply t
        rw [h2] at h1
        exact h1
      rw [hEq]
      exact hbij.comp P.cfUniverseEquiv.symm.bijective
    let b : P.progUniverse ≃ M := Equiv.ofBijective (P.evalProgTerm S) hbij_prog
    let H : P.progVocab.toLanguage.Structure P.progUniverse :=
      FormalDef.pullbackStructure b (P.progVocab.reduct S)
    have hH_herb : IsHerbrandStructure P.progVocab.toLanguage H := by
      rw [isHerbrandStructure_iff]
      intro n f ts
      rw [FormalDef.pullbackStructure_funMap]
      apply b.injective
      rw [b.apply_symm_apply]
      change S.funMap f.1 (P.evalProgTerm S ∘ ts) = P.evalProgTerm S (Term.func f ts)
      rfl
    let _ := H
    let _ := P.progVocab.reduct S
    let heq_b : @FirstOrder.Language.Equiv P.progVocab.toLanguage P.progUniverse M
        H (P.progVocab.reduct S) := {
      toEquiv := b
      map_fun' := fun f ts ↦ by
        change b (H.funMap f ts) = (P.progVocab.reduct S).funMap f (b ∘ ts)
        rw [FormalDef.pullbackStructure_funMap, b.apply_symm_apply]
      map_rel' := fun r ts ↦ by
        change (P.progVocab.reduct S).RelMap r (b ∘ ts) ↔ H.RelMap r ts
        rw [FormalDef.pullbackStructure_relMap]
    }
    have hsat_red : P.progDef.SatisfiesDef (P.progVocab.reduct S) :=
      (P.definition.satisfiesDef_restrict_iff P.progVocab
        P.definition_vocab_le_progVocab S).mpr hsatD
    have hsat_H : P.progDef.SatisfiesDef H :=
      (FormalDef.equiv_satisfiesDef_iff heq_b).mpr hsat_red
    have huniq := P.progDef.existsUnique_ambient_expansion_satisfiesDef P.herbrandBase
    have hH_eq : H = P.lhm := by
      have h1 : H = huniq.choose := huniq.choose_spec.2 H
        ⟨fun f ts ↦ (isHerbrandStructure_iff _ _).mp hH_herb f ts,
         fun r hr _ ↦ (hr (P.mem_defPreds_progDef r)).elim, hsat_H⟩
      have h2 : P.lhm = huniq.choose := huniq.choose_spec.2 P.lhm
        ⟨fun f ts ↦ (isHerbrandStructure_iff _ _).mp P.lhm_isHerbrandStructure f ts,
         fun r hr _ ↦ (hr (P.mem_defPreds_progDef r)).elim, P.lhm_satisfiesDef⟩
      exact h1.trans h2.symm
    have heq_symm : @FirstOrder.Language.Equiv P.progVocab.toLanguage M P.progUniverse
        (P.progVocab.reduct S) H := heq_b.symm
    rw [hH_eq] at heq_symm
    exact ⟨heq_symm⟩
  · intro hiso
    rw [isoToLHM_iff_exists_equiv] at hiso
    obtain ⟨b, hf, hr⟩ := hiso
    have hsat_red : P.progDef.SatisfiesDef (P.progVocab.reduct S) := by
      let _ := P.progVocab.reduct S
      let _ := P.lhm
      let e : @FirstOrder.Language.Equiv P.progVocab.toLanguage M P.progUniverse
          (P.progVocab.reduct S) P.lhm := {
        toEquiv := b
        map_fun' := fun f xs ↦ by
          change b (S.funMap f.1 xs) = P.lhm.funMap f (b ∘ xs)
          rw [(isHerbrandStructure_iff _ _).mp P.lhm_isHerbrandStructure f]
          exact hf f xs
        map_rel' := hr
      }
      exact (FormalDef.equiv_satisfiesDef_iff e).mpr P.lhm_satisfiesDef
    have hsatD : P.definition.SatisfiesDef S :=
      (P.definition.satisfiesDef_restrict_iff P.progVocab
        P.definition_vocab_le_progVocab S).mp hsat_red
    have hsatH : P.cf.SatisfiesHerbrandAxiom S := by
      rw [FunVocab.satisfiesHerbrandAxiom_iff_bijective_eval]
      refine ⟨inferInstance, ?_⟩
      let b_cf : P.cf.Universe ≃ M := P.cfUniverseEquiv.trans b.symm
      have hEq : (b_cf : P.cf.Universe → M) = P.cf.evalTerm S := by
        refine P.cf.eq_evalTerm_of_map_fun S b_cf (fun f hfm ts ↦ ?_)
        apply b.injective
        change b (b.symm (P.cfToProgTerm (Term.func (⟨f, hfm⟩ : P.cf.toLanguage.Functions _) ts))) =
          b (S.funMap f (b_cf ∘ ts))
        rw [b.apply_symm_apply]
        have h1 := hf ⟨f, hfm⟩ (b_cf ∘ ts)
        have hcomp : b ∘ (b_cf ∘ ts) = fun i ↦ P.cfToProgTerm (ts i) := by
          funext i
          exact b.apply_symm_apply (P.cfToProgTerm (ts i))
        rw [hcomp] at h1
        exact h1.symm
      rw [← hEq]
      exact b_cf.bijective
    exact ⟨hsatD, hsatH⟩

/-- Corollary of Theorem 3.1 (`main.tex:282`): symbols outside `Σ = CF ∪ Def(D)` are completely
unconstrained by `P`. Any two structures on `M` that agree on `P.progVocab` satisfy `P`
equivalently. -/
theorem satisfies_program_iff_of_agreesOn_progVocab (P : LogicProgram L α) {M : Type w}
    {S₁ S₂ : L.Structure M} (hag : P.progVocab.AgreesOn S₁ S₂) :
    (P.definition.SatisfiesDef S₁ ∧ P.cf.SatisfiesHerbrandAxiom S₁) ↔
      (P.definition.SatisfiesDef S₂ ∧ P.cf.SatisfiesHerbrandAxiom S₂) := by
  have hD : P.definition.SatisfiesDef S₁ ↔ P.definition.SatisfiesDef S₂ :=
    P.definition.satisfiesDef_iff_of_agrees (hag.mono P.definition_vocab_le_progVocab)
  have hiso : P.progVocab.IsoOn S₁ S₂ := by
    rw [SubVocab.isoOn_iff_exists_equiv]
    exact ⟨Equiv.refl M, fun f hf xs ↦ hag.funMap hf xs, fun r hr xs ↦ (hag.relMap hr xs).symm⟩
  have hH : P.cf.SatisfiesHerbrandAxiom S₁ ↔ P.cf.SatisfiesHerbrandAxiom S₂ :=
    FunVocab.satisfiesHerbrandAxiom_iso_iff P.cf_le_progVocab hiso
  exact and_congr hD hH

/-! ## Section 5: Classical Negation Entailment (`main.tex:367`) -/

/-- Exact evaluation of ground atoms in any model of a logic program `P`: every ground atom over
`Σ` holds in `(M, S)` if and only if it holds in `LHM^{CF}(P)`. -/
theorem groundAtom_iff_lhm (P : LogicProgram L α) {M : Type w} [Nonempty M]
    {S : L.Structure M} (hsatD : P.definition.SatisfiesDef S)
    (hsatH : P.cf.SatisfiesHerbrandAxiom S) {n : ℕ}
    (p : P.progVocab.toLanguage.Relations n) (ts : Fin n → P.cf.Universe) :
    S.RelMap p.1 (P.cf.evalTerm S ∘ ts) ↔ P.lhm.RelMap p (P.cfToProgTerm ∘ ts) := by
  have hiso : P.IsoToLHM S := (P.satisfies_program_iff_iso_lhm S).mp ⟨hsatD, hsatH⟩
  rw [isoToLHM_iff_exists_equiv] at hiso
  obtain ⟨b, hf, hr⟩ := hiso
  let b_cf : P.cf.Universe ≃ M := P.cfUniverseEquiv.trans b.symm
  have hb_eq : (b_cf : P.cf.Universe → M) = P.cf.evalTerm S := by
    refine P.cf.eq_evalTerm_of_map_fun S b_cf (fun f hfm us ↦ ?_)
    apply b.injective
    change b (b.symm (P.cfToProgTerm (Term.func (⟨f, hfm⟩ : P.cf.toLanguage.Functions _) us))) =
      b (S.funMap f (b_cf ∘ us))
    rw [b.apply_symm_apply]
    have h1 := hf ⟨f, hfm⟩ (b_cf ∘ us)
    have hcomp : b ∘ (b_cf ∘ us) = fun i ↦ P.cfToProgTerm (us i) := by
      funext i
      exact b.apply_symm_apply (P.cfToProgTerm (us i))
    rw [hcomp] at h1
    exact h1.symm
  have hcomp : b ∘ (P.cf.evalTerm S ∘ ts) = P.cfToProgTerm ∘ ts := by
    funext i
    change b (P.cf.evalTerm S (ts i)) = P.cfToProgTerm (ts i)
    rw [← hb_eq]
    exact b.apply_symm_apply (P.cfToProgTerm (ts i))
  have h1 := hr p (P.cf.evalTerm S ∘ ts)
  rw [hcomp] at h1
  exact h1.symm

/-- Section 5 (`main.tex:367`): Any ground atom `A` that is false in `LHM^{CF}(P)` is false in
every model of `P`, so `P` semantically entails the classical negation `¬ A`. -/
theorem groundAtom_false_in_all_models_of_not_lhm (P : LogicProgram L α) {n : ℕ}
    (p : P.progVocab.toLanguage.Relations n) (ts : Fin n → P.cf.Universe)
    (hfalse : ¬ P.lhm.RelMap p (P.cfToProgTerm ∘ ts)) {M : Type w} [Nonempty M]
    {S : L.Structure M} (hsatD : P.definition.SatisfiesDef S)
    (hsatH : P.cf.SatisfiesHerbrandAxiom S) :
    ¬ S.RelMap p.1 (P.cf.evalTerm S ∘ ts) := by
  rw [P.groundAtom_iff_lhm hsatD hsatH p ts]
  exact hfalse

/-- Dual entailment (`main.tex:367`): Any ground atom `A` that is true in `LHM^{CF}(P)` is true
in every model of `P`. -/
theorem groundAtom_true_in_all_models_of_lhm (P : LogicProgram L α) {n : ℕ}
    (p : P.progVocab.toLanguage.Relations n) (ts : Fin n → P.cf.Universe)
    (htrue : P.lhm.RelMap p (P.cfToProgTerm ∘ ts)) {M : Type w} [Nonempty M]
    {S : L.Structure M} (hsatD : P.definition.SatisfiesDef S)
    (hsatH : P.cf.SatisfiesHerbrandAxiom S) :
    S.RelMap p.1 (P.cf.evalTerm S ∘ ts) := by
  rw [P.groundAtom_iff_lhm hsatD hsatH p ts]
  exact htrue

end LogicProgram

end Papers.arxiv_2304_13430
