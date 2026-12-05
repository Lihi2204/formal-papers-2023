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

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2304_13430.Defs
import Mathlib.Tactic.Basic

/-!
# Core Semantics of `L_D`: Isomorphism Invariance, Unicity, and Inductive Construction

This file proves the core semantic theorems of Section 2 of
Marc Denecker and David S. Warren, *"The Logic of Logic Programming"* (`arXiv:2304.13430`):

- **Theorem 2.1 (`\label{theo-iso}`, `main.tex:258–259`)**: Isomorphism invariance of
  definitional satisfaction (`iso_satisfiesDef_iff`, `equiv_satisfiesDef_iff`).
- **Immediate consequence operator `T_D` (`immediateConsequence`)**: Monotone operator on the
  complete lattice of predicate interpretations whose pre-fixed points correspond to `FO(D)`-models
  and whose Knaster–Tarski least fixed point `leastDefInterp` uniquely characterizes `M ⊨_D D`.
- **Constructive induction process (`main.tex:179, 234`)**: Kleene `ω`-iteration
  `leastDefInterp_eq_iSup_iter`, proving that the bottom-up induction process starting from `⊥`
  reaches the least fixed point in at most `ω` steps.
- **Clark completion entailment (`main.tex:241`, Footnote `foot-completion`)**: Every model of
  `D` in `L_D` satisfies the Clark completion of `D` (`SatisfiesDef.satisfiesClarkCompletion`).
- **Theorem 2.2 (`\label{theo-unicity}`, `main.tex:261–262`)**: Every structure interpreting
  `Param(D)` has a unique expansion for the defined symbols `Def(D)` that satisfies `D`
  (`existsUnique_expansion_satisfiesDef` and ambient version
  `existsUnique_ambient_expansion_satisfiesDef`).
-/

public section

namespace Papers.arxiv_2304_13430

open FirstOrder FirstOrder.Language

universe u v w w' uα

namespace FormalDef

variable {L : FirstOrder.Language.{u, v}} {α : Type uα}

/-! ## Theorem 2.1: Isomorphism Invariance -/

/-- Pull back an `L`-structure `S₂` on `N` along a bijection `b : M ≃ N`. -/
@[instance_reducible]
def pullbackStructure {M : Type w} {N : Type w'} (b : M ≃ N) (S₂ : L.Structure N) :
    L.Structure M where
  funMap f xs := b.symm (S₂.funMap f (b ∘ xs))
  RelMap r xs := S₂.RelMap r (b ∘ xs)

@[simp]
theorem pullbackStructure_funMap {M : Type w} {N : Type w'} (b : M ≃ N) (S₂ : L.Structure N)
    {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    (pullbackStructure b S₂).funMap f xs = b.symm (S₂.funMap f (b ∘ xs)) := by
  rfl

@[simp]
theorem pullbackStructure_relMap {M : Type w} {N : Type w'} (b : M ≃ N) (S₂ : L.Structure N)
    {n : ℕ} (r : L.Relations n) (xs : Fin n → M) :
    (pullbackStructure b S₂).RelMap r xs = S₂.RelMap r (b ∘ xs) := by
  rfl

/-- `b` is a full `L`-isomorphism from `pullbackStructure b S₂` to `S₂`. -/
theorem pullbackStructure_iso {M : Type w} {N : Type w'} (b : M ≃ N) (S₂ : L.Structure N) :
    (SubVocab.univ L).IsoOn (pullbackStructure b S₂) S₂ := by
  rw [SubVocab.isoOn_iff_exists_equiv]
  refine ⟨b, fun f _ xs ↦ ?_, fun r _ xs ↦ Iff.rfl⟩
  change b (b.symm (S₂.funMap f (b ∘ xs))) = S₂.funMap f (b ∘ xs)
  exact b.apply_symm_apply _

private theorem satisfiesDef_imp_of_isoOn {D : FormalDef L α} {V : SubVocab L}
    (hV : D.vocab ≤ V) {M : Type w} {N : Type w'}
    {S₁ : L.Structure M} {S₂ : L.Structure N}
    (hiso : V.IsoOn S₁ S₂) (hsat₁ : D.SatisfiesDef S₁) : D.SatisfiesDef S₂ := by
  have hfo₂ : D.SatisfiesFO S₂ := (D.satisfiesFO_iso_iff hV hiso).mp hsat₁.satisfiesFO
  rw [SubVocab.isoOn_iff_exists_equiv] at hiso
  obtain ⟨b, hf, hr⟩ := hiso
  rw [satisfiesDef_iff]
  refine ⟨hfo₂, fun S₂' hparam₂ hfo₂' n p hp ys hys ↦ ?_⟩
  let S₁' : L.Structure M := pullbackStructure b S₂'
  have hle_univ : V ≤ SubVocab.univ L := SubVocab.le_iff.mpr
    ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hiso' : V.IsoOn S₁' S₂' := (pullbackStructure_iso b S₂').mono hle_univ
  have hfo₁' : D.SatisfiesFO S₁' := (D.satisfiesFO_iso_iff hV hiso').mpr hfo₂'
  have hparam₁ : D.paramVocab.AgreesOn S₁ S₁' := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun f hfm xs ↦ ?_, fun r hrm xs ↦ ?_⟩
    · have hfv : V.funMem f := hV.1 f (D.paramVocab_le_vocab.1 f hfm)
      change S₁.funMap f xs = b.symm (S₂'.funMap f (b ∘ xs))
      apply b.injective
      rw [b.apply_symm_apply, hf f hfv xs]
      exact hparam₂.funMap hfm (b ∘ xs)
    · have hrv : V.relMem r := hV.2 r (D.paramVocab_le_vocab.2 r hrm)
      change S₁.RelMap r xs ↔ S₂'.RelMap r (b ∘ xs)
      exact (hr r hrv xs).symm.trans (hparam₂.relMap hrm (b ∘ xs))
  have hrvp : V.relMem p := hV.2 p (by rw [vocab_relMem]; exact Or.inl hp)
  have hcomp : b ∘ (b.symm ∘ ys) = ys := by
    funext i
    exact b.apply_symm_apply (ys i)
  have hxs₁ : S₁.RelMap p (b.symm ∘ ys) := by
    rw [← hr p hrvp (b.symm ∘ ys), hcomp]
    exact hys
  have hxs₁' : S₁'.RelMap p (b.symm ∘ ys) := hsat₁.minimal hparam₁ hfo₁' hp hxs₁
  change S₂'.RelMap p (b ∘ (b.symm ∘ ys)) at hxs₁'
  rw [hcomp] at hxs₁'
  exact hxs₁'

/-- **Theorem 2.1 (`\label{theo-iso}`, `main.tex:258–259`)**: If `D` is a formal definition over
vocabulary `V` (`D.vocab ≤ V`) and two structures `S₁`, `S₂` are isomorphic relative to `V`
(`S₁ ≅_V S₂`), then `S₁ ⊨_D D ↔ S₂ ⊨_D D`. -/
theorem iso_satisfiesDef_iff {D : FormalDef L α} {V : SubVocab L} (hV : D.vocab ≤ V)
    {M : Type w} {N : Type w'} {S₁ : L.Structure M} {S₂ : L.Structure N}
    (hiso : V.IsoOn S₁ S₂) : D.SatisfiesDef S₁ ↔ D.SatisfiesDef S₂ :=
  ⟨satisfiesDef_imp_of_isoOn hV hiso, satisfiesDef_imp_of_isoOn hV hiso.symm⟩

/-- Full-language corollary of Theorem 2.1: any `L`-isomorphism `M ≃[L] N` preserves
`SatisfiesDef D`. -/
theorem equiv_satisfiesDef_iff {D : FormalDef L α} {M : Type w} {N : Type w'}
    {S₁ : L.Structure M} {S₂ : L.Structure N}
    (e : @FirstOrder.Language.Equiv L M N S₁ S₂) :
    D.SatisfiesDef S₁ ↔ D.SatisfiesDef S₂ :=
  iso_satisfiesDef_iff (SubVocab.le_refl D.vocab) (SubVocab.isoOn_of_equiv D.vocab e)

/-! ## Immediate Consequence Operator and Knaster–Tarski Fixed Point -/

/-- The complete lattice of predicate interpretations for language `L` on universe `M`. -/
abbrev RelInterp (L : FirstOrder.Language.{u, v}) (M : Type w) : Type (max v w) :=
  ∀ p : Σ n, L.Relations n, (Fin p.1 → M) → Prop

/-- Extract the predicate interpretation of an `L`-structure `S` as a `RelInterp L M`. -/
def relInterpOfStructure {M : Type w} (S : L.Structure M) : RelInterp L M :=
  fun p xs ↦ S.RelMap p.2 xs

@[simp]
theorem relInterpOfStructure_apply {M : Type w} (S : L.Structure M) (p : Σ n, L.Relations n)
    (xs : Fin p.1 → M) : relInterpOfStructure S p xs = S.RelMap p.2 xs := by
  rfl

/-- Override the interpretations of defined predicates `p ∈ Def(D)` in structure `S₀` with `I`,
leaving all function symbols and all non-defined predicates unchanged. -/
@[instance_reducible]
noncomputable def overrideDefPreds (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (I : RelInterp L M) : L.Structure M where
  funMap := S₀.funMap
  RelMap {n} r xs := by
    classical
    exact if ⟨n, r⟩ ∈ D.defPreds then I ⟨n, r⟩ xs else S₀.RelMap r xs

/-- `overrideDefPreds` leaves all function interpretations unchanged. -/
@[simp]
theorem overrideDefPreds_funMap (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (I : RelInterp L M) {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    (D.overrideDefPreds S₀ I).funMap f xs = S₀.funMap f xs := by
  rfl

/-- `overrideDefPreds` uses `I` on defined predicates `p ∈ Def(D)`. -/
theorem overrideDefPreds_relMap_of_mem (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (I : RelInterp L M) {n : ℕ} {p : L.Relations n}
    (hp : ⟨n, p⟩ ∈ D.defPreds) (xs : Fin n → M) :
    (D.overrideDefPreds S₀ I).RelMap p xs ↔ I ⟨n, p⟩ xs := by
  classical
  change (if ⟨n, p⟩ ∈ D.defPreds then I ⟨n, p⟩ xs else S₀.RelMap p xs) ↔ I ⟨n, p⟩ xs
  simp only [hp, ite_true]

/-- `overrideDefPreds` preserves `S₀` on all predicates outside `Def(D)`. -/
theorem overrideDefPreds_relMap_of_not_mem (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (I : RelInterp L M) {n : ℕ} {p : L.Relations n}
    (hp : ⟨n, p⟩ ∉ D.defPreds) (xs : Fin n → M) :
    (D.overrideDefPreds S₀ I).RelMap p xs ↔ S₀.RelMap p xs := by
  classical
  change (if ⟨n, p⟩ ∈ D.defPreds then I ⟨n, p⟩ xs else S₀.RelMap p xs) ↔ S₀.RelMap p xs
  rw [ite_eq_right]
  intro h
  exact (hp h).elim

/-- `overrideDefPreds` always agrees with `S₀` on `Param(D)`. -/
theorem overrideDefPreds_agreesOn_param (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (I : RelInterp L M) :
    D.paramVocab.AgreesOn S₀ (D.overrideDefPreds S₀ I) := by
  rw [SubVocab.agreesOn_iff]
  refine ⟨fun _ _ _ ↦ rfl, fun {n} r hr xs ↦ ?_⟩
  rw [paramVocab_relMem, mem_paramRels_iff] at hr
  exact (D.overrideDefPreds_relMap_of_not_mem S₀ I hr.2 xs).symm

/-- Term realization is unchanged by `overrideDefPreds`. -/
theorem term_realize_overrideDefPreds (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (I : RelInterp L M) (t : L.Term α) (v : α → M) :
    @Term.realize L M (D.overrideDefPreds S₀ I) α v t = @Term.realize L M S₀ α v t :=
  term_realize_eq_of_agrees t v (fun _ _ _ ↦ rfl)

/-- Enlarging `I` preserves satisfaction of every body atom under `overrideDefPreds`. -/
theorem bodyAtom_holds_overrideDefPreds_mono {D : FormalDef L α} {M : Type w}
    {S₀ : L.Structure M} {I₁ I₂ : RelInterp L M} (hI : I₁ ≤ I₂) {b : BodyAtom L α} {v : α → M}
    (hb : b.Holds (D.overrideDefPreds S₀ I₁) v) :
    b.Holds (D.overrideDefPreds S₀ I₂) v := by
  refine BodyAtom.Holds.mono_rel (S₁ := D.overrideDefPreds S₀ I₁) (S₂ := D.overrideDefPreds S₀ I₂)
    (fun _ _ _ ↦ rfl) (fun {n} r _ xs hr ↦ ?_) hb
  by_cases hdef : ⟨n, r⟩ ∈ D.defPreds
  · rw [D.overrideDefPreds_relMap_of_mem S₀ I₁ hdef] at hr
    rw [D.overrideDefPreds_relMap_of_mem S₀ I₂ hdef]
    exact hI ⟨n, r⟩ xs hr
  · rw [D.overrideDefPreds_relMap_of_not_mem S₀ I₁ hdef] at hr
    rw [D.overrideDefPreds_relMap_of_not_mem S₀ I₂ hdef]
    exact hr

/-- The immediate consequence operator `T_D` on `RelInterp L M` associated with a formal
definition `D` and parameter-providing structure `S₀` (`main.tex:179, 234`). -/
noncomputable def immediateConsequence (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) : RelInterp L M →o RelInterp L M where
  toFun I p xs :=
    ∃ r ∈ D.rules, ∃ (h : r.head.pred = p), ∃ v : α → M,
      (∀ b ∈ r.body, b.Holds (D.overrideDefPreds S₀ I) v) ∧
      (∀ i : Fin p.1,
        @Term.realize L M S₀ α v
          (r.head.args (Fin.cast (congrArg Sigma.fst h).symm i)) = xs i)
  monotone' := by
    intro I₁ I₂ hI p xs ⟨r, hr, h, v, hbody, hargs⟩
    exact ⟨r, hr, h, v,
      fun b hb ↦ bodyAtom_holds_overrideDefPreds_mono hI (hbody b hb), hargs⟩

/-- Characterization of `immediateConsequence`. -/
theorem immediateConsequence_iff (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (I : RelInterp L M) (p : Σ n, L.Relations n) (xs : Fin p.1 → M) :
    D.immediateConsequence S₀ I p xs ↔
      ∃ r ∈ D.rules, ∃ (h : r.head.pred = p), ∃ v : α → M,
        (∀ b ∈ r.body, b.Holds (D.overrideDefPreds S₀ I) v) ∧
        (∀ i : Fin p.1,
          @Term.realize L M S₀ α v
            (r.head.args (Fin.cast (congrArg Sigma.fst h).symm i)) = xs i) :=
  Iff.rfl

/-- `immediateConsequence` only derives tuples for defined predicates `p ∈ Def(D)`. -/
theorem mem_defPreds_of_immediateConsequence {D : FormalDef L α} {M : Type w}
    {S₀ : L.Structure M} {I : RelInterp L M} {p : Σ n, L.Relations n} {xs : Fin p.1 → M}
    (h : D.immediateConsequence S₀ I p xs) : p ∈ D.defPreds := by
  obtain ⟨r, hr, hp, _⟩ := h
  exact D.mem_defPreds_iff.mpr ⟨r, hr, hp⟩

/-- `immediateConsequence D S₀` depends on `S₀` only through `Param(D)`. -/
theorem immediateConsequence_eq_of_agreesOn_param {D : FormalDef L α} {M : Type w}
    {S₁ S₂ : L.Structure M} (hparam : D.paramVocab.AgreesOn S₁ S₂) :
    D.immediateConsequence S₁ = D.immediateConsequence S₂ := by
  ext I p xs
  have hov : D.vocab.AgreesOn (D.overrideDefPreds S₁ I) (D.overrideDefPreds S₂ I) := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun f hf xs ↦ hparam.funMap (by rwa [paramVocab_funMem, ← vocab_funMem]) xs,
      fun {n} r hr xs ↦ ?_⟩
    rw [vocab_relMem] at hr
    by_cases hdef : ⟨n, r⟩ ∈ D.defPreds
    · rw [D.overrideDefPreds_relMap_of_mem S₁ I hdef, D.overrideDefPreds_relMap_of_mem S₂ I hdef]
    · rcases hr with h1 | h2
      · exact (hdef h1).elim
      · rw [D.overrideDefPreds_relMap_of_not_mem S₁ I hdef,
          D.overrideDefPreds_relMap_of_not_mem S₂ I hdef]
        exact hparam.relMap (by rwa [paramVocab_relMem]) xs
  have hbody_iff : ∀ r ∈ D.rules, ∀ v : α → M,
      (∀ b ∈ r.body, b.Holds (D.overrideDefPreds S₁ I) v) ↔
        (∀ b ∈ r.body, b.Holds (D.overrideDefPreds S₂ I) v) := by
    intro r hr v
    refine forall₂_congr fun b hb ↦ b.holds_iff_of_agrees v
      (fun f hfm xs ↦ hov.funMap (by
        rw [vocab_funMem, mem_paramFuns_iff]
        exact ⟨r, hr, r.mem_funSyms_iff.mpr (Or.inr ⟨b, hb, hfm⟩)⟩) xs)
      (fun q hqm xs ↦ hov.relMap (D.bodyPred_mem_vocab hr
        (r.mem_bodyPreds_iff.mpr ⟨b, hb, hqm⟩)) xs)
  have hargs_eq : ∀ r ∈ D.rules, ∀ v : α → M, ∀ i : Fin r.head.arity,
      @Term.realize L M S₁ α v (r.head.args i) = @Term.realize L M S₂ α v (r.head.args i) := by
    intro r hr v i
    exact term_realize_eq_of_agrees (r.head.args i) v (fun f hfm xs ↦
      hparam.funMap (by
        rw [paramVocab_funMem, mem_paramFuns_iff]
        exact ⟨r, hr, r.mem_funSyms_iff.mpr
          (Or.inl (r.head.mem_funSyms_iff.mpr ⟨i, hfm⟩))⟩) xs)
  simp only [immediateConsequence_iff]
  refine exists_congr fun r ↦ and_congr_right fun hr ↦
    exists_congr fun h ↦ exists_congr fun v ↦ and_congr (hbody_iff r hr v) ?_
  refine forall_congr' fun i ↦ ?_
  rw [hargs_eq r hr v]

/-- Pre-fixed points of `immediateConsequence D S₀` correspond identically to `FO(D)`-models
of the form `D.overrideDefPreds S₀ I`. -/
theorem immediateConsequence_le_iff_satisfiesFO (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (I : RelInterp L M) :
    D.immediateConsequence S₀ I ≤ I ↔ D.SatisfiesFO (D.overrideDefPreds S₀ I) := by
  rw [satisfiesFO_iff]
  constructor
  · intro hle r hr
    rw [DefRule.holds_iff]
    intro v hbody
    have hdef : r.head.pred ∈ D.defPreds := D.mem_defPreds_iff.mpr ⟨r, hr, rfl⟩
    rw [RelAtom.holds_iff, D.overrideDefPreds_relMap_of_mem S₀ I hdef]
    refine hle r.head.pred
      (fun i ↦ @Term.realize L M (D.overrideDefPreds S₀ I) α v (r.head.args i))
      ⟨r, hr, rfl, v, hbody, fun i ↦ ?_⟩
    exact (D.term_realize_overrideDefPreds S₀ I (r.head.args i) v).symm
  · intro hfo p xs ⟨r, hr, h, v, hbody, hargs⟩
    rcases p with ⟨n, rel⟩
    rcases r with ⟨⟨k, rel', args⟩, body⟩
    have hp : (⟨k, rel'⟩ : Σ m, L.Relations m) = ⟨n, rel⟩ := h
    cases hp
    have hxs : (fun i ↦ @Term.realize L M (D.overrideDefPreds S₀ I) α v (args i)) = xs := by
      funext i
      rw [D.term_realize_overrideDefPreds]
      exact hargs i
    have hhead := (DefRule.holds_iff _ _).mp (hfo ⟨⟨n, rel, args⟩, body⟩ hr) v hbody
    rw [RelAtom.holds_iff, hxs,
      D.overrideDefPreds_relMap_of_mem S₀ I (D.mem_defPreds_iff.mpr ⟨_, hr, rfl⟩)] at hhead
    exact hhead

/-- Knaster–Tarski least fixed point of `immediateConsequence D S₀`. -/
noncomputable def leastDefInterp (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) : RelInterp L M :=
  (D.immediateConsequence S₀).lfp

/-- The canonical expansion of `S₀` interpreting `Def(D)` by `leastDefInterp D S₀`. -/
@[instance_reducible]
noncomputable def leastExpansion (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) : L.Structure M :=
  D.overrideDefPreds S₀ (D.leastDefInterp S₀)

/-- `leastExpansion` preserves all function interpretations of `S₀`. -/
theorem leastExpansion_funMap (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    (D.leastExpansion S₀).funMap f xs = S₀.funMap f xs := by
  rfl

/-- `leastExpansion` agrees with `S₀` on `Param(D)`. -/
theorem leastExpansion_agreesOn_param (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) : D.paramVocab.AgreesOn S₀ (D.leastExpansion S₀) :=
  D.overrideDefPreds_agreesOn_param S₀ (D.leastDefInterp S₀)

/-- `leastExpansion` interprets defined predicates `p ∈ Def(D)` by `leastDefInterp`. -/
theorem leastExpansion_relMap_of_mem (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) {n : ℕ} {p : L.Relations n} (hp : ⟨n, p⟩ ∈ D.defPreds)
    (xs : Fin n → M) :
    (D.leastExpansion S₀).RelMap p xs ↔ D.leastDefInterp S₀ ⟨n, p⟩ xs :=
  D.overrideDefPreds_relMap_of_mem S₀ (D.leastDefInterp S₀) hp xs

/-- `leastExpansion` preserves `S₀` on all predicates outside `Def(D)`. -/
theorem leastExpansion_relMap_of_not_mem (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) {n : ℕ} {p : L.Relations n} (hp : ⟨n, p⟩ ∉ D.defPreds)
    (xs : Fin n → M) :
    (D.leastExpansion S₀).RelMap p xs ↔ S₀.RelMap p xs :=
  D.overrideDefPreds_relMap_of_not_mem S₀ (D.leastDefInterp S₀) hp xs

/-- `leastDefInterp D S₀` is a fixed point of `immediateConsequence D S₀`. -/
theorem immediateConsequence_leastDefInterp (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) :
    D.immediateConsequence S₀ (D.leastDefInterp S₀) = D.leastDefInterp S₀ :=
  (D.immediateConsequence S₀).map_lfp

/-- `leastDefInterp D S₀` depends on `S₀` only through `Param(D)`. -/
theorem leastDefInterp_eq_of_agreesOn_param {D : FormalDef L α} {M : Type w}
    {S₁ S₂ : L.Structure M} (hparam : D.paramVocab.AgreesOn S₁ S₂) :
    D.leastDefInterp S₁ = D.leastDefInterp S₂ := by
  unfold leastDefInterp
  rw [D.immediateConsequence_eq_of_agreesOn_param hparam]

/-- `leastExpansion D S₀` always satisfies `D` in `L_D`. -/
theorem satisfiesDef_leastExpansion (D : FormalDef L α) {M : Type w} (S₀ : L.Structure M) :
    D.SatisfiesDef (D.leastExpansion S₀) := by
  have hfo : D.SatisfiesFO (D.leastExpansion S₀) :=
    (D.immediateConsequence_le_iff_satisfiesFO S₀ (D.leastDefInterp S₀)).mp
      (le_of_eq (D.immediateConsequence_leastDefInterp S₀))
  rw [satisfiesDef_iff]
  refine ⟨hfo, fun S' hparam hfo' n p hp xs hxs ↦ ?_⟩
  have hparam₀ : D.paramVocab.AgreesOn S₀ S' :=
    (D.overrideDefPreds_agreesOn_param S₀ (D.leastDefInterp S₀)).trans hparam
  have hov : D.vocab.AgreesOn (D.overrideDefPreds S₀ (relInterpOfStructure S')) S' := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun f hf ys ↦ hparam₀.funMap (by rwa [paramVocab_funMem, ← vocab_funMem]) ys,
      fun {m} r hr ys ↦ ?_⟩
    rw [vocab_relMem] at hr
    by_cases hdef : ⟨m, r⟩ ∈ D.defPreds
    · exact D.overrideDefPreds_relMap_of_mem S₀ (relInterpOfStructure S') hdef ys
    · rcases hr with h1 | h2
      · exact (hdef h1).elim
      · exact (D.overrideDefPreds_relMap_of_not_mem S₀ (relInterpOfStructure S') hdef ys).trans
          (hparam₀.relMap (by rwa [paramVocab_relMem]) ys)
  have hfo_ov : D.SatisfiesFO (D.overrideDefPreds S₀ (relInterpOfStructure S')) :=
    (D.satisfiesFO_iff_of_agrees hov).mpr hfo'
  have hle : D.leastDefInterp S₀ ≤ relInterpOfStructure S' :=
    OrderHom.lfp_le _ ((D.immediateConsequence_le_iff_satisfiesFO S₀ _).mpr hfo_ov)
  rw [leastExpansion, D.overrideDefPreds_relMap_of_mem S₀ (D.leastDefInterp S₀) hp] at hxs
  exact hle ⟨n, p⟩ xs hxs

/-- Fixed-point characterization of `SatisfiesDef`: `S` satisfies `D` iff every defined predicate
`p ∈ Def(D)` is interpreted by `D.leastDefInterp S`. -/
theorem satisfiesDef_iff_eq_leastDefInterp {D : FormalDef L α} {M : Type w}
    {S : L.Structure M} :
    D.SatisfiesDef S ↔
      ∀ {n : ℕ} (p : L.Relations n), ⟨n, p⟩ ∈ D.defPreds →
        ∀ xs : Fin n → M, S.RelMap p xs ↔ D.leastDefInterp S ⟨n, p⟩ xs := by
  constructor
  · intro hsat n p hp xs
    have hleast := D.satisfiesDef_leastExpansion S
    have hparam : D.paramVocab.AgreesOn S (D.leastExpansion S) :=
      D.overrideDefPreds_agreesOn_param S (D.leastDefInterp S)
    constructor
    · intro hxs
      have h1 := hsat.minimal hparam hleast.satisfiesFO hp hxs
      rwa [leastExpansion, D.overrideDefPreds_relMap_of_mem S (D.leastDefInterp S) hp] at h1
    · intro hxs
      have h1 : (D.leastExpansion S).RelMap p xs := by
        rwa [leastExpansion, D.overrideDefPreds_relMap_of_mem S (D.leastDefInterp S) hp]
      exact hleast.minimal hparam.symm hsat.satisfiesFO hp h1
  · intro heq
    have hag : D.vocab.AgreesOn S (D.leastExpansion S) := by
      rw [SubVocab.agreesOn_iff]
      refine ⟨fun _ _ _ ↦ rfl, fun {n} r hr xs ↦ ?_⟩
      by_cases hdef : ⟨n, r⟩ ∈ D.defPreds
      · exact (heq r hdef xs).trans
          (D.overrideDefPreds_relMap_of_mem S (D.leastDefInterp S) hdef xs).symm
      · exact (D.overrideDefPreds_relMap_of_not_mem S (D.leastDefInterp S) hdef xs).symm
    exact (D.satisfiesDef_iff_of_agrees hag).mpr (D.satisfiesDef_leastExpansion S)

/-! ## Constructive `ω`-Step Induction Process (`main.tex:179, 234`) -/

/-- The `k`-th stage of the bottom-up induction process starting from `⊥` (`main.tex:234`). -/
noncomputable def iterDefInterp (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (k : ℕ) : RelInterp L M :=
  (D.immediateConsequence S₀)^[k] ⊥

/-- The induction stages form an increasing chain `I₀ ≤ I₁ ≤ I₂ ≤ …`. -/
theorem iterDefInterp_mono (D : FormalDef L α) {M : Type w} (S₀ : L.Structure M) :
    Monotone (D.iterDefInterp S₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    unfold iterDefInterp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (D.immediateConsequence S₀).monotone ih

/-- Every stage `iterDefInterp D S₀ k` is bounded above by `leastDefInterp D S₀`. -/
theorem iterDefInterp_le_leastDefInterp (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) (k : ℕ) :
    D.iterDefInterp S₀ k ≤ D.leastDefInterp S₀ := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    calc D.iterDefInterp S₀ (k + 1)
        = D.immediateConsequence S₀ (D.iterDefInterp S₀ k) :=
          Function.iterate_succ_apply' _ k ⊥
      _ ≤ D.immediateConsequence S₀ (D.leastDefInterp S₀) :=
          (D.immediateConsequence S₀).monotone ih
      _ = D.leastDefInterp S₀ := D.immediateConsequence_leastDefInterp S₀

private theorem bodyAtom_holds_iSup_chain {D : FormalDef L α} {M : Type w}
    {S₀ : L.Structure M} {c : ℕ → RelInterp L M}
    {b : BodyAtom L α} {v : α → M}
    (hb : b.Holds (D.overrideDefPreds S₀ (⨆ k, c k)) v) :
    ∃ k : ℕ, b.Holds (D.overrideDefPreds S₀ (c k)) v := by
  cases b with
  | rel a =>
    rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb
    have hargs : ∀ I : RelInterp L M,
        (fun i ↦ @Term.realize L M (D.overrideDefPreds S₀ I) α v (a.args i)) =
          (fun i ↦ @Term.realize L M S₀ α v (a.args i)) :=
      fun I ↦ funext fun i ↦ D.term_realize_overrideDefPreds S₀ I (a.args i) v
    rw [hargs] at hb
    by_cases hdef : a.pred ∈ D.defPreds
    · rw [D.overrideDefPreds_relMap_of_mem S₀ _ hdef] at hb
      simp only [iSup_apply, iSup_Prop_eq] at hb
      obtain ⟨k, hk⟩ := hb
      refine ⟨k, ?_⟩
      rw [BodyAtom.holds_rel, RelAtom.holds_iff, hargs,
        D.overrideDefPreds_relMap_of_mem S₀ (c k) hdef]
      exact hk
    · rw [D.overrideDefPreds_relMap_of_not_mem S₀ _ hdef] at hb
      refine ⟨0, ?_⟩
      rw [BodyAtom.holds_rel, RelAtom.holds_iff, hargs,
        D.overrideDefPreds_relMap_of_not_mem S₀ (c 0) hdef]
      exact hb
  | top => exact ⟨0, by rw [BodyAtom.holds_top]; trivial⟩
  | bot =>
    rw [BodyAtom.holds_bot] at hb
    exact hb.elim
  | eq t₁ t₂ =>
    refine ⟨0, ?_⟩
    rw [BodyAtom.holds_eq, D.term_realize_overrideDefPreds, D.term_realize_overrideDefPreds] at hb ⊢
    exact hb
  | neq t₁ t₂ =>
    refine ⟨0, ?_⟩
    rw [BodyAtom.holds_neq, D.term_realize_overrideDefPreds,
      D.term_realize_overrideDefPreds] at hb ⊢
    exact hb

private theorem bodyList_holds_iSup_chain {D : FormalDef L α} {M : Type w}
    {S₀ : L.Structure M} {c : ℕ → RelInterp L M} (hc : Monotone c)
    (bs : List (BodyAtom L α)) {v : α → M}
    (hbs : ∀ b ∈ bs, b.Holds (D.overrideDefPreds S₀ (⨆ k, c k)) v) :
    ∃ k : ℕ, ∀ b ∈ bs, b.Holds (D.overrideDefPreds S₀ (c k)) v := by
  induction bs with
  | nil => exact ⟨0, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons b bs ih =>
    obtain ⟨k₁, hk₁⟩ := bodyAtom_holds_iSup_chain (hbs b List.mem_cons_self)
    obtain ⟨k₂, hk₂⟩ := ih (fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb'))
    refine ⟨max k₁ k₂, fun b' hb' ↦ ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb''
    · exact bodyAtom_holds_overrideDefPreds_mono (hc (le_max_left k₁ k₂)) hk₁
    · exact bodyAtom_holds_overrideDefPreds_mono (hc (le_max_right k₁ k₂)) (hk₂ b' hb'')

/-- Constructive-vs-non-constructive equivalence (`main.tex:179, 234`): because every rule body
is finite, `immediateConsequence D S₀` is `ω`-continuous and its Knaster–Tarski least fixed point
equals the countable union `⨆ k : ℕ, T_D^[k] ⊥` of the bottom-up induction process. -/
theorem leastDefInterp_eq_iSup_iter (D : FormalDef L α) {M : Type w} (S₀ : L.Structure M) :
    D.leastDefInterp S₀ = ⨆ k : ℕ, D.iterDefInterp S₀ k := by
  refine le_antisymm ?_ (iSup_le (D.iterDefInterp_le_leastDefInterp S₀))
  refine OrderHom.lfp_le _ ?_
  intro p xs ⟨r, hr, h, v, hbody, hargs⟩
  obtain ⟨k, hk⟩ := bodyList_holds_iSup_chain (D.iterDefInterp_mono S₀) r.body hbody
  have hstep : D.iterDefInterp S₀ (k + 1) p xs := by
    rw [iterDefInterp, Function.iterate_succ_apply']
    exact ⟨r, hr, h, v, hk, hargs⟩
  exact le_iSup (D.iterDefInterp S₀) (k + 1) p xs hstep

/-! ## Clark Completion Entailment (`main.tex:241`, Footnote `foot-completion`) -/

/-- Every model of `D` in `L_D` satisfies the Clark completion of `D` (the converse can fail for
inductive definitions; see `Examples.lean` for the reachability counterexample from
Footnote `foot-completion`, `main.tex:241`). -/
theorem SatisfiesDef.satisfiesClarkCompletion {D : FormalDef L α} {M : Type w}
    {S : L.Structure M} (hsat : D.SatisfiesDef S) : D.SatisfiesClarkCompletion S := by
  have heq : ∀ {n : ℕ} (p : L.Relations n), ⟨n, p⟩ ∈ D.defPreds →
      ∀ xs : Fin n → M, S.RelMap p xs ↔ D.leastDefInterp S ⟨n, p⟩ xs :=
    D.satisfiesDef_iff_eq_leastDefInterp.mp hsat
  have hag : D.vocab.AgreesOn (D.leastExpansion S) S := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun _ _ _ ↦ rfl, fun {n} r hr xs ↦ ?_⟩
    by_cases hdef : ⟨n, r⟩ ∈ D.defPreds
    · exact (D.overrideDefPreds_relMap_of_mem S (D.leastDefInterp S) hdef xs).trans
        (heq r hdef xs).symm
    · exact D.overrideDefPreds_relMap_of_not_mem S (D.leastDefInterp S) hdef xs
  rw [satisfiesClarkCompletion_iff]
  intro n p hp xs
  rw [heq p hp xs, ← D.immediateConsequence_leastDefInterp S, immediateConsequence_iff]
  refine exists_congr fun r ↦ and_congr_right fun hr ↦
    exists_congr fun h ↦ exists_congr fun v ↦ and_congr_left fun _ ↦ ?_
  refine forall₂_congr fun b hb ↦ b.holds_iff_of_agrees v
    (fun f hfm ys ↦ hag.funMap (by
      rw [vocab_funMem, mem_paramFuns_iff]
      exact ⟨r, hr, r.mem_funSyms_iff.mpr (Or.inr ⟨b, hb, hfm⟩)⟩) ys)
    (fun q hqm ys ↦ hag.relMap (D.bodyPred_mem_vocab hr
      (r.mem_bodyPreds_iff.mpr ⟨b, hb, hqm⟩)) ys)

/-! ## Theorem 2.2: Unique Expansion of Parameter Structures -/

/-- Ambient-language version of Theorem 2.2: fixing an `L`-structure `S₀` on `M`, there is a
unique `L`-structure `S` agreeing with `S₀` on all functions and all non-defined predicates such
that `S ⊨_D D`. -/
theorem existsUnique_ambient_expansion_satisfiesDef (D : FormalDef L α) {M : Type w}
    (S₀ : L.Structure M) :
    ∃! S : L.Structure M,
      (∀ {n} (f : L.Functions n) (xs : Fin n → M), S.funMap f xs = S₀.funMap f xs) ∧
      (∀ {n} (r : L.Relations n), ⟨n, r⟩ ∉ D.defPreds →
        ∀ xs : Fin n → M, S.RelMap r xs ↔ S₀.RelMap r xs) ∧
      D.SatisfiesDef S := by
  refine ⟨D.leastExpansion S₀,
    ⟨fun _ _ ↦ rfl,
     fun r hr xs ↦ D.overrideDefPreds_relMap_of_not_mem S₀ (D.leastDefInterp S₀) hr xs,
     D.satisfiesDef_leastExpansion S₀⟩, ?_⟩
  rintro S ⟨hfun, hnondef, hsat⟩
  have hparam : D.paramVocab.AgreesOn S₀ S := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun f _ xs ↦ (hfun f xs).symm, fun {n} r hr xs ↦ ?_⟩
    rw [paramVocab_relMem, mem_paramRels_iff] at hr
    exact (hnondef r hr.2 xs).symm
  have hleast : D.leastDefInterp S = D.leastDefInterp S₀ :=
    D.leastDefInterp_eq_of_agreesOn_param hparam.symm
  have hdef_eq : ∀ {n : ℕ} (p : L.Relations n), ⟨n, p⟩ ∈ D.defPreds →
      ∀ xs : Fin n → M, S.RelMap p xs ↔ D.leastDefInterp S ⟨n, p⟩ xs :=
    D.satisfiesDef_iff_eq_leastDefInterp.mp hsat
  have hfun_eq : ∀ {n} (f : L.Functions n) (xs : Fin n → M),
      S.funMap f xs = (D.leastExpansion S₀).funMap f xs := fun f xs ↦ hfun f xs
  have hrel_eq : ∀ {n} (r : L.Relations n) (xs : Fin n → M),
      S.RelMap r xs ↔ (D.leastExpansion S₀).RelMap r xs := by
    intro n r xs
    by_cases hr : ⟨n, r⟩ ∈ D.defPreds
    · rw [hdef_eq r hr xs, hleast]
      exact (D.overrideDefPreds_relMap_of_mem S₀ (D.leastDefInterp S₀) hr xs).symm
    · rw [hnondef r hr xs]
      exact (D.overrideDefPreds_relMap_of_not_mem S₀ (D.leastDefInterp S₀) hr xs).symm
  generalize D.leastExpansion S₀ = E at hfun_eq hrel_eq ⊢
  cases S
  cases E
  congr 1
  · funext n f xs
    exact hfun_eq f xs
  · funext n r xs
    exact propext (hrel_eq r xs)

/-- Canonical injective language map embedding `Param(D)` into `Param(D) ∪ Def(D)`. -/
@[expose]
def paramToVocabLHom (D : FormalDef L α) :
    D.paramVocab.toLanguage →ᴸ D.vocab.toLanguage where
  onFunction _ f := ⟨f.1, D.paramVocab_le_vocab.1 f.1 f.2⟩
  onRelation _ r := ⟨r.1, D.paramVocab_le_vocab.2 r.1 r.2⟩

/-- Satisfaction of `D` by a structure `Sv` interpreting exactly `D.vocab = Param(D) ∪ Def(D)`
(well-defined independently of how symbols outside `D.vocab` are interpreted). -/
def SatisfiesDefOnVocab (D : FormalDef L α) {M : Type w}
    (Sv : D.vocab.toLanguage.Structure M) : Prop :=
  ∃ S : L.Structure M, D.vocab.reduct S = Sv ∧ D.SatisfiesDef S

/-- Any ambient `L`-structure `S` whose `D.vocab`-reduct is `Sv` satisfies `D` iff
`D.SatisfiesDefOnVocab Sv`. -/
theorem satisfiesDefOnVocab_iff_of_reduct {D : FormalDef L α} {M : Type w}
    {S : L.Structure M} {Sv : D.vocab.toLanguage.Structure M} (hred : D.vocab.reduct S = Sv) :
    D.SatisfiesDefOnVocab Sv ↔ D.SatisfiesDef S := by
  constructor
  · rintro ⟨S', hred', hsat'⟩
    have hag : D.vocab.AgreesOn S' S :=
      SubVocab.agreesOn_iff_reduct_eq.mpr (hred'.trans hred.symm)
    exact (D.satisfiesDef_iff_of_agrees hag).mp hsat'
  · intro hsat
    exact ⟨S, hred, hsat⟩

/-- Extend a `Param(D)`-structure `Sp` on a non-empty universe `M` arbitrarily to an ambient
`L`-structure agreeing with `Sp` on `Param(D)`. -/
@[instance_reducible]
private noncomputable def extendParamStructure (D : FormalDef L α) {M : Type w} [Nonempty M]
    (Sp : D.paramVocab.toLanguage.Structure M) : L.Structure M where
  funMap {n} f xs := by
    classical
    exact if hf : D.paramVocab.funMem f then Sp.funMap ⟨f, hf⟩ xs else Classical.arbitrary M
  RelMap {n} r xs := by
    classical
    exact if hr : D.paramVocab.relMem r then Sp.RelMap ⟨r, hr⟩ xs else False

private theorem extendParamStructure_reduct (D : FormalDef L α) {M : Type w} [Nonempty M]
    (Sp : D.paramVocab.toLanguage.Structure M) :
    D.paramVocab.reduct (D.extendParamStructure Sp) = Sp := by
  classical
  cases Sp
  change (⟨_, _⟩ : D.paramVocab.toLanguage.Structure M) = ⟨_, _⟩
  congr 1
  · funext n f xs
    rcases f with ⟨f, hf⟩
    exact dite_eq_left hf
  · funext n r xs
    rcases r with ⟨r, hr⟩
    exact dite_eq_left hr

/-- **Theorem 2.2 (`\label{theo-unicity}`, `main.tex:261–262`)**: Every first-order structure
`Sp` on a non-empty universe `M` interpreting `Param(D)` has a unique expansion `Sv` to
`Param(D) ∪ Def(D)` that satisfies `D` in `L_D`. -/
theorem existsUnique_expansion_satisfiesDef (D : FormalDef L α) {M : Type w} [Nonempty M]
    (Sp : D.paramVocab.toLanguage.Structure M) :
    ∃! Sv : D.vocab.toLanguage.Structure M,
      (@LHom.IsExpansionOn _ _ D.paramToVocabLHom M Sp Sv) ∧ D.SatisfiesDefOnVocab Sv := by
  let S₀ : L.Structure M := D.extendParamStructure Sp
  let S_star : L.Structure M := D.leastExpansion S₀
  let Sv_star : D.vocab.toLanguage.Structure M := D.vocab.reduct S_star
  have hS₀_red : D.paramVocab.reduct S₀ = Sp := D.extendParamStructure_reduct Sp
  have hstar_param : D.paramVocab.AgreesOn S₀ S_star :=
    D.overrideDefPreds_agreesOn_param S₀ (D.leastDefInterp S₀)
  have hexp_star : @LHom.IsExpansionOn _ _ D.paramToVocabLHom M Sp Sv_star := by
    refine ⟨fun {n} f xs ↦ ?_, fun {n} r xs ↦ ?_⟩
    · rcases f with ⟨f, hf⟩
      change S_star.funMap f xs = Sp.funMap ⟨f, hf⟩ xs
      rw [← hstar_param.funMap hf xs, ← hS₀_red]
      rfl
    · rcases r with ⟨r, hr⟩
      change S_star.RelMap r xs = Sp.RelMap ⟨r, hr⟩ xs
      rw [propext (hstar_param.relMap hr xs).symm, ← hS₀_red]
      rfl
  refine ⟨Sv_star, ⟨hexp_star, ⟨S_star, rfl, D.satisfiesDef_leastExpansion S₀⟩⟩, ?_⟩
  rintro Sv ⟨hexp, S, hred, hsat⟩
  have hparam_S : D.paramVocab.AgreesOn S₀ S := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun {n} f hf xs ↦ ?_, fun {n} r hr xs ↦ ?_⟩
    · have h1 : S₀.funMap f xs = Sp.funMap ⟨f, hf⟩ xs := by
        rw [← hS₀_red]
        rfl
      have h2 : S.funMap f xs = Sv.funMap (D.paramToVocabLHom.onFunction ⟨f, hf⟩) xs := by
        rw [← hred]
        rfl
      rw [h1, h2]
      exact (hexp.map_onFunction ⟨f, hf⟩ xs).symm
    · have h1 : S₀.RelMap r xs = Sp.RelMap ⟨r, hr⟩ xs := by
        rw [← hS₀_red]
        rfl
      have h2 : S.RelMap r xs = Sv.RelMap (D.paramToVocabLHom.onRelation ⟨r, hr⟩) xs := by
        rw [← hred]
        rfl
      rw [h1, h2]
      exact iff_of_eq (hexp.map_onRelation ⟨r, hr⟩ xs).symm
  have hleast : D.leastDefInterp S = D.leastDefInterp S₀ :=
    D.leastDefInterp_eq_of_agreesOn_param hparam_S.symm
  have hdef_S : ∀ {n : ℕ} (p : L.Relations n), ⟨n, p⟩ ∈ D.defPreds →
      ∀ xs : Fin n → M, S.RelMap p xs ↔ D.leastDefInterp S ⟨n, p⟩ xs :=
    D.satisfiesDef_iff_eq_leastDefInterp.mp hsat
  have hag : D.vocab.AgreesOn S S_star := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun {n} f hf xs ↦ ?_, fun {n} r hr xs ↦ ?_⟩
    · have hf' : D.paramVocab.funMem f := by rwa [paramVocab_funMem, ← vocab_funMem]
      exact (hparam_S.funMap hf' xs).symm.trans (hstar_param.funMap hf' xs)
    · rw [vocab_relMem] at hr
      by_cases hdef : ⟨n, r⟩ ∈ D.defPreds
      · rw [hdef_S r hdef xs, hleast]
        exact (D.overrideDefPreds_relMap_of_mem S₀ (D.leastDefInterp S₀) hdef xs).symm
      · rcases hr with h1 | h2
        · exact (hdef h1).elim
        · have hr' : D.paramVocab.relMem r := by rwa [paramVocab_relMem]
          exact (hparam_S.relMap hr' xs).symm.trans (hstar_param.relMap hr' xs)
  rw [← hred]
  exact SubVocab.agreesOn_iff_reduct_eq.mp hag

end FormalDef

end Papers.arxiv_2304_13430
