module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dafa Li, "Simplifying the axiomatization
   for the ordered affine geometry via a theorem prover", arXiv:2301.11206,
   https://arxiv.org/abs/2301.11206v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Predicate.Kripke
public import Papers.arxiv_2301_11206.IntuitionisticLogic

/-!
# Single-World and Multi-World Kripke Semantics for Directed-Line Axioms

Single-world semantic equivalence bridges, a two-world constant-domain Kripke countermodel
refuting intuitionistic provability of direction excluded middle
`∀ l m, Undir(l, m) ∨ ¬ Undir(l, m)`, and syntactic consistency proofs for the directed-line
axiom systems of Jan von Plato and Dafa Li (`arXiv:2301.11206v1`), built on
`PaperLib.Logic.Intuitionistic.Predicate.Kripke` under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2301.11206v1`)

- Section 2, eqs. (1)–(9): `validInKripke_singleWorld_sentenceI5_iff`–`sentenceW4_iff`,
  `validInKripke_singleWorld_sentenceConv_iff`,
  `forall_mem_vonPlatoSentenceSet_validInKripke_singleWorld_iff`
- Section 3, eq. (10), lines 148–150, Theorem 3: `validInKripke_singleWorld_sentenceSym_iff`,
  `forall_mem_simplifiedSentenceSet_validInKripke_singleWorld_iff`, `undirEMCounterCarrier`,
  `not_provable_simplified_sentenceUndirExcludedMiddle`,
  `not_provable_vonPlato_sentenceUndirExcludedMiddle`,
  `not_provable_simplified_bot`, `not_provable_vonPlato_bot`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11206

open FirstOrder FirstOrder.Language PaperLib.OrderedAffineGeometry

/-! ### 1. Single-World Kripke Semantic Bridges -/

section SingleWorldBridge

/-- Single-world `IntKripkeCarrier` over `Unit` interpreting `directedLineLang` on `(L, Undir,
rev)`. -/
@[expose] def singleWorldKripke {L : Type*} (Undir : L → L → Prop) (rev : L → L) :
    IntKripkeCarrier directedLineLang Unit where
  domain _ := L
  struct _ :=
    { funMap := fun {n} f xs ↦ match n, f with
        | 1, _ => rev (xs 0) | 0, f | _ + 2, f => PEmpty.elim f
      RelMap := fun {n} R xs ↦ match n, R with
        | 2, _ => Undir (xs 0) (xs 1) | 0, R | 1, R | _ + 3, R => PEmpty.elim R }
  trans _ := id
theorem singleWorldKripke_def {L : Type*} (Undir : L → L → Prop) (rev : L → L) :
    singleWorldKripke Undir rev =
      { domain := fun _ ↦ L
        struct := fun _ ↦
          { funMap := fun {n} f xs ↦ match n, f with
              | 1, _ => rev (xs 0) | 0, f | _ + 2, f => PEmpty.elim f
            RelMap := fun {n} R xs ↦ match n, R with
              | 2, _ => Undir (xs 0) (xs 1) | 0, R | 1, R | _ + 3, R => PEmpty.elim R }
        trans := fun _ ↦ id } := (rfl)

/-- `singleWorldKripke Undir rev` satisfies `IsIntKripke` whenever `L` is nonempty. -/
instance instIsIntKripkeSingleWorldKripke {L : Type*} [Nonempty L]
    (Undir : L → L → Prop) (rev : L → L) :
    IsIntKripke (singleWorldKripke Undir rev) where
  nonempty_domain _ := ‹Nonempty L›
  trans_refl _ := rfl
  trans_comp _ _ _ := rfl
  trans_funMap {w u} hwu {l} f xs := by
    rcases l with _ | _ | l <;> [exact PEmpty.elim f; rfl; exact PEmpty.elim f]
  trans_relMap {w u} hwu {l} R xs h := by
    rcases l with _ | _ | _ | l <;>
      [exact PEmpty.elim R; exact PEmpty.elim R; exact h; exact PEmpty.elim R]

/-- `singleWorldKripke Undir rev` has constant domains. -/
instance instIsConstantDomainSingleWorldKripke {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    IsConstantDomain (singleWorldKripke Undir rev) where
  trans_surjective _ _ _ := Function.surjective_id

private lemma realizeTerm_singleWorld_rev {L : Type*} (Undir : L → L → Prop) (rev : L → L)
    (w : Unit) {n : ℕ} (v : Empty → (singleWorldKripke Undir rev).domain w)
    (σ : Fin n → (singleWorldKripke Undir rev).domain w)
    (t : directedLineLang.Term (Empty ⊕ Fin n)) :
    (singleWorldKripke Undir rev).realizeTerm w v σ (revTerm t) =
      rev ((singleWorldKripke Undir rev).realizeTerm w v σ t) := by
  rw [revTerm_def, IntKripkeCarrier.realizeTerm_func]
  rfl

private lemma forces_singleWorld_undir {L : Type*} (Undir : L → L → Prop) (rev : L → L)
    (w : Unit) {n : ℕ} (v : Empty → (singleWorldKripke Undir rev).domain w)
    (σ : Fin n → (singleWorldKripke Undir rev).domain w)
    (t u : directedLineLang.Term (Empty ⊕ Fin n)) :
    (singleWorldKripke Undir rev).Forces w v σ (undirFormula t u) ↔
      Undir ((singleWorldKripke Undir rev).realizeTerm w v σ t)
        ((singleWorldKripke Undir rev).realizeTerm w v σ u) := by
  rw [undirFormula_def, IntKripkeCarrier.forces_rel]
  rfl

private lemma sw_all₂_iff {L : Type*} (Undir : L → L → Prop) (rev : L → L)
    (φ : directedLineLang.IntBoundedFormula Empty 2) :
    (singleWorldKripke Undir rev).ValidInKripke φ.all.all ↔
      ∀ x y : L, (singleWorldKripke Undir rev).Forces () Empty.elim
        (Fin.snoc (Fin.snoc Fin.elim0 x) y) φ := by
  rw [IntKripkeCarrier.validInKripke_iff]
  simp only [IntKripkeCarrier.forces_all]
  refine ⟨fun h x y ↦ h () Empty.elim Fin.elim0 (le_refl _) x (le_refl _) y,
    fun h w v σ u _ x u' _ y ↦ ?_⟩
  cases w; cases u; cases u'
  rw [Subsingleton.elim v Empty.elim, Subsingleton.elim σ Fin.elim0]; exact h x y

private lemma sw_all₃_iff {L : Type*} (Undir : L → L → Prop) (rev : L → L)
    (φ : directedLineLang.IntBoundedFormula Empty 3) :
    (singleWorldKripke Undir rev).ValidInKripke φ.all.all.all ↔
      ∀ x y z : L, (singleWorldKripke Undir rev).Forces () Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 x) y) z) φ := by
  rw [IntKripkeCarrier.validInKripke_iff]
  simp only [IntKripkeCarrier.forces_all]
  refine ⟨fun h x y z ↦ h () Empty.elim Fin.elim0 (le_refl _) x (le_refl _) y (le_refl _) z,
    fun h w v σ u _ x u' _ y u'' _ z ↦ ?_⟩
  cases w; cases u; cases u'; cases u''
  rw [Subsingleton.elim v Empty.elim, Subsingleton.elim σ Fin.elim0]; exact h x y z

/-- Semantic bridge for `sentenceI5` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceI5_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceI5 ↔ AxiomI5 Undir := by
  rw [sentenceI5_def, axiomI5_iff, IntKripkeCarrier.validInKripke_iff]
  simp only [IntKripkeCarrier.forces_all, IntKripkeCarrier.forces_neg,
    forces_singleWorld_undir]
  exact ⟨fun h x ↦ h () Empty.elim Fin.elim0 (le_refl _) x (le_refl _),
    fun h _ _ _ _ _ x _ _ ↦ h x⟩

/-- Semantic bridge for `sentenceI6` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceI6_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceI6 ↔ AxiomI6 Undir := by
  rw [sentenceI6_def, axiomI6_iff, sw_all₃_iff]
  simp only [IntKripkeCarrier.forces_imp, IntKripkeCarrier.forces_or,
    forces_singleWorld_undir, IntKripkeCarrier.realizeTerm_var_inr]
  exact ⟨fun h x y hxy z ↦ h x y z (le_refl _) hxy,
    fun h x y z u _ hxy ↦ by cases u; exact h x y hxy z⟩

/-- Semantic bridge for `sentenceI7` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceI7_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceI7 ↔ AxiomI7 Undir rev := by
  rw [sentenceI7_def, axiomI7_iff, sw_all₃_iff]
  simp only [IntKripkeCarrier.forces_imp, IntKripkeCarrier.forces_or,
    IntKripkeCarrier.forces_and, forces_singleWorld_undir, realizeTerm_singleWorld_rev,
    IntKripkeCarrier.realizeTerm_var_inr]
  exact ⟨fun h x y z hxy ↦ h x y z (le_refl _) hxy,
    fun h x y z u _ hxy ↦ by cases u; exact h x y z hxy⟩

/-- Semantic bridge for `sentenceI8` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceI8_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceI8 ↔ AxiomI8 Undir rev := by
  rw [sentenceI8_def, axiomI8_iff, sw_all₂_iff]
  simp only [IntKripkeCarrier.forces_or, forces_singleWorld_undir, realizeTerm_singleWorld_rev,
    IntKripkeCarrier.realizeTerm_var_inr]
  rfl

/-- Semantic bridge for `sentenceConv` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceConv_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceConv ↔
      ∀ l m n, Con Undir rev l m → Con Undir rev l n ∨ Con Undir rev m n := by
  rw [sentenceConv_eq_sentenceI7, validInKripke_singleWorld_sentenceI7_iff, axiomI7_iff_con]

/-- Semantic bridge for `sentenceW1` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceW1_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceW1 ↔ FormulaW1 Undir rev := by
  rw [sentenceW1_def, formulaW1_iff, sw_all₃_iff]
  simp only [IntKripkeCarrier.forces_imp, IntKripkeCarrier.forces_or,
    IntKripkeCarrier.forces_and, forces_singleWorld_undir, realizeTerm_singleWorld_rev,
    IntKripkeCarrier.realizeTerm_var_inr]
  exact ⟨fun h x y z hxy ↦ h x y z (le_refl _) hxy,
    fun h x y z u _ hxy ↦ by cases u; exact h x y z hxy⟩

/-- Semantic bridge for `sentenceW2` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceW2_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceW2 ↔ FormulaW2 Undir rev := by
  rw [sentenceW2_def, formulaW2_iff, sw_all₃_iff]
  simp only [IntKripkeCarrier.forces_imp, IntKripkeCarrier.forces_or,
    IntKripkeCarrier.forces_and, forces_singleWorld_undir, realizeTerm_singleWorld_rev,
    IntKripkeCarrier.realizeTerm_var_inr]
  exact ⟨fun h x y z hxy ↦ h x y z (le_refl _) hxy,
    fun h x y z u _ hxy ↦ by cases u; exact h x y z hxy⟩

/-- Semantic bridge for `sentenceW3` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceW3_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceW3 ↔ FormulaW3 Undir rev := by
  rw [sentenceW3_def, formulaW3_iff, sw_all₃_iff]
  simp only [IntKripkeCarrier.forces_imp, IntKripkeCarrier.forces_or,
    IntKripkeCarrier.forces_and, forces_singleWorld_undir, realizeTerm_singleWorld_rev,
    IntKripkeCarrier.realizeTerm_var_inr]
  exact ⟨fun h x y z hxy ↦ h x y z (le_refl _) hxy,
    fun h x y z u _ hxy ↦ by cases u; exact h x y z hxy⟩

/-- Semantic bridge for `sentenceW4` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceW4_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceW4 ↔ FormulaW4 Undir rev := by
  rw [sentenceW4_def, formulaW4_iff, sw_all₃_iff]
  simp only [IntKripkeCarrier.forces_imp, IntKripkeCarrier.forces_or,
    IntKripkeCarrier.forces_and, forces_singleWorld_undir, realizeTerm_singleWorld_rev,
    IntKripkeCarrier.realizeTerm_var_inr]
  exact ⟨fun h x y z hxy ↦ h x y z (le_refl _) hxy,
    fun h x y z u _ hxy ↦ by cases u; exact h x y z hxy⟩

/-- Semantic bridge for `sentenceSym` in `singleWorldKripke`. -/
theorem validInKripke_singleWorld_sentenceSym_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (singleWorldKripke Undir rev).ValidInKripke sentenceSym ↔ AxiomSym Undir rev := by
  rw [sentenceSym_def, axiomSym_iff, sw_all₂_iff]
  simp only [IntKripkeCarrier.forces_imp, forces_singleWorld_undir, realizeTerm_singleWorld_rev,
    IntKripkeCarrier.realizeTerm_var_inr]
  exact ⟨fun h x y hxy ↦ h x y (le_refl _) hxy,
    fun h x y u _ hxy ↦ by cases u; exact h x y hxy⟩

/-- Single-world validity of `vonPlatoSentenceSet` is equivalent to `IsVonPlatoDirected`. -/
theorem forall_mem_vonPlatoSentenceSet_validInKripke_singleWorld_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (∀ ψ ∈ vonPlatoSentenceSet, (singleWorldKripke Undir rev).ValidInKripke ψ) ↔
      IsVonPlatoDirected Undir rev := by
  simp only [mem_vonPlatoSentenceSet_iff, or_imp, forall_and, forall_eq, isVonPlatoDirected_iff,
    validInKripke_singleWorld_sentenceI5_iff, validInKripke_singleWorld_sentenceI6_iff,
    validInKripke_singleWorld_sentenceI7_iff, validInKripke_singleWorld_sentenceI8_iff]

/-- Single-world validity of `simplifiedSentenceSet` is equivalent to
`IsSimplifiedDirectedAxioms`. -/
theorem forall_mem_simplifiedSentenceSet_validInKripke_singleWorld_iff {L : Type*}
    (Undir : L → L → Prop) (rev : L → L) :
    (∀ ψ ∈ simplifiedSentenceSet, (singleWorldKripke Undir rev).ValidInKripke ψ) ↔
      IsSimplifiedDirectedAxioms Undir rev := by
  simp only [mem_simplifiedSentenceSet_iff, or_imp, forall_and, forall_eq,
    isSimplifiedDirectedAxioms_iff, validInKripke_singleWorld_sentenceI5_iff,
    validInKripke_singleWorld_sentenceI6_iff, validInKripke_singleWorld_sentenceI8_iff,
    validInKripke_singleWorld_sentenceSym_iff]

end SingleWorldBridge

/-! ### 2. Two-World Constant-Domain Kripke Countermodel and Consistency -/

section NonClassicalityCountermodel

/-- Two-world constant-domain Kripke carrier over `Bool` with constant domain `Bool × Bool`:
line reversal flips the second coordinate, `Undir` at `false` compares second coordinates, and
`Undir` at `true` compares full pairs. -/
@[expose] def undirEMCounterCarrier : IntKripkeCarrier directedLineLang Bool where
  domain _ := Bool × Bool
  struct w :=
    { funMap := fun {n} f xs ↦ match n, f with
        | 1, _ => ((xs 0).1, !(xs 0).2) | 0, f | _ + 2, f => PEmpty.elim f
      RelMap := fun {n} R xs ↦ match n, R with
        | 2, _ => match w with
          | false => (xs 0).2 ≠ (xs 1).2 | true => xs 0 ≠ xs 1
        | 0, R | 1, R | _ + 3, R => PEmpty.elim R }
  trans _ := id
theorem undirEMCounterCarrier_def : undirEMCounterCarrier =
    { domain := fun _ ↦ Bool × Bool
      struct := fun w ↦
        { funMap := fun {n} f xs ↦ match n, f with
            | 1, _ => ((xs 0).1, !(xs 0).2) | 0, f | _ + 2, f => PEmpty.elim f
          RelMap := fun {n} R xs ↦ match n, R with
            | 2, _ => match w with
              | false => (xs 0).2 ≠ (xs 1).2 | true => xs 0 ≠ xs 1
            | 0, R | 1, R | _ + 3, R => PEmpty.elim R }
      trans := fun _ ↦ id } := (rfl)

/-- `undirEMCounterCarrier` is a valid intuitionistic first-order Kripke model. -/
instance instIsIntKripkeUndirEMCounterCarrier : IsIntKripke undirEMCounterCarrier where
  nonempty_domain _ := ⟨(false, false)⟩
  trans_refl _ := rfl
  trans_comp _ _ _ := rfl
  trans_funMap {w u} hwu {l} f xs := by
    rcases l with _ | _ | l <;> [exact PEmpty.elim f; rfl; exact PEmpty.elim f]
  trans_relMap {w u} hwu {l} R xs h := by
    rcases l with _ | _ | _ | l
    · exact PEmpty.elim R
    · exact PEmpty.elim R
    · cases w <;> cases u
      · exact h
      · exact fun heq ↦ h (congrArg Prod.snd heq)
      · exact absurd hwu (by decide)
      · exact h
    · exact PEmpty.elim R

/-- `undirEMCounterCarrier` is a constant-domain Kripke model. -/
instance instIsConstantDomainUndirEMCounterCarrier :
    IsConstantDomain undirEMCounterCarrier where
  trans_surjective _ _ _ := Function.surjective_id

private lemma realizeTerm_counter_rev (w : Bool) {n : ℕ}
    (v : Empty → undirEMCounterCarrier.domain w)
    (σ : Fin n → undirEMCounterCarrier.domain w)
    (t : directedLineLang.Term (Empty ⊕ Fin n)) :
    undirEMCounterCarrier.realizeTerm w v σ (revTerm t) =
      ((undirEMCounterCarrier.realizeTerm w v σ t).1,
        !(undirEMCounterCarrier.realizeTerm w v σ t).2) := by
  rw [revTerm_def, IntKripkeCarrier.realizeTerm_func]
  rfl

private lemma forces_counter_undir (w : Bool) {n : ℕ}
    (v : Empty → undirEMCounterCarrier.domain w)
    (σ : Fin n → undirEMCounterCarrier.domain w)
    (t u : directedLineLang.Term (Empty ⊕ Fin n)) :
    undirEMCounterCarrier.Forces w v σ (undirFormula t u) ↔
      if w then
        undirEMCounterCarrier.realizeTerm w v σ t ≠
          undirEMCounterCarrier.realizeTerm w v σ u
      else
        (undirEMCounterCarrier.realizeTerm w v σ t).2 ≠
          (undirEMCounterCarrier.realizeTerm w v σ u).2 := by
  rw [undirFormula_def, IntKripkeCarrier.forces_rel]
  cases w <;> rfl

/-- Every sentence in `simplifiedSentenceSet` is globally valid in `undirEMCounterCarrier`. -/
theorem forall_mem_simplifiedSentenceSet_validInKripke_counter :
    ∀ ψ ∈ simplifiedSentenceSet, undirEMCounterCarrier.ValidInKripke ψ := by
  rintro ψ hψ
  rcases mem_simplifiedSentenceSet_iff.mp hψ with rfl | rfl | rfl | rfl
  · rw [sentenceI5_def, IntKripkeCarrier.validInKripke_iff]
    simp only [IntKripkeCarrier.forces_all, IntKripkeCarrier.forces_neg,
      forces_counter_undir]
    intro _ _ _ _ _ _ u' _ h; cases u' <;> exact h rfl
  · rw [sentenceI6_def, IntKripkeCarrier.validInKripke_iff]
    simp only [IntKripkeCarrier.forces_all, IntKripkeCarrier.forces_imp,
      IntKripkeCarrier.forces_or, forces_counter_undir, IntKripkeCarrier.realizeTerm_var_inr]
    intro _ _ _ _ _ l _ _ m _ _ n u' _ hlm
    cases u'
    · by_cases hln : l.2 = n.2
      · exact Or.inr fun hmn ↦ hlm (hln.trans hmn.symm)
      · exact Or.inl hln
    · by_cases hln : l = n
      · exact Or.inr fun hmn ↦ hlm (hln.trans hmn.symm)
      · exact Or.inl hln
  · rw [sentenceI8_def, IntKripkeCarrier.validInKripke_iff]
    simp only [IntKripkeCarrier.forces_all, IntKripkeCarrier.forces_or,
      forces_counter_undir, realizeTerm_counter_rev, IntKripkeCarrier.realizeTerm_var_inr]
    intro _ _ _ _ _ ⟨l₁, l₂⟩ u' _ ⟨m₁, m₂⟩
    cases u'
    · cases l₂ <;> cases m₂ <;> [exact Or.inr Bool.false_ne_true;
        exact Or.inl Bool.false_ne_true; exact Or.inl Bool.false_ne_true.symm;
        exact Or.inr Bool.false_ne_true.symm]
    · by_cases hlm : (l₁, l₂) = (m₁, m₂)
      · exact Or.inr fun heq ↦ by
          have := congrArg Prod.snd (hlm.symm.trans heq); cases m₂ <;> exact nomatch this
      · exact Or.inl hlm
  · rw [sentenceSym_def, IntKripkeCarrier.validInKripke_iff]
    simp only [IntKripkeCarrier.forces_all, IntKripkeCarrier.forces_imp,
      forces_counter_undir, realizeTerm_counter_rev, IntKripkeCarrier.realizeTerm_var_inr]
    intro _ _ _ _ _ ⟨l₁, l₂⟩ _ _ ⟨m₁, m₂⟩ u' _ h
    cases u'
    · change l₂ ≠ !m₂ at h; change m₂ ≠ !l₂
      intro heq; apply h; cases l₂ <;> cases m₂ <;> first | rfl | exact nomatch heq
    · change (l₁, l₂) ≠ (m₁, !m₂) at h; change (m₁, m₂) ≠ (l₁, !l₂)
      intro heq; apply h
      exact Prod.ext (congrArg Prod.fst heq).symm (by
        have hsnd : m₂ = !l₂ := congrArg Prod.snd heq
        cases l₂ <;> cases m₂ <;> first | rfl | exact nomatch hsnd)

/-- Every sentence in `vonPlatoSentenceSet` is globally valid in `undirEMCounterCarrier`. -/
theorem forall_mem_vonPlatoSentenceSet_validInKripke_counter :
    ∀ ψ ∈ vonPlatoSentenceSet, undirEMCounterCarrier.ValidInKripke ψ :=
  fun ψ hψ ↦ (intFOEquivTheory_iff.mp equivTheory_simplified_vonPlato).2 ψ hψ
    |>.validInKripke forall_mem_simplifiedSentenceSet_validInKripke_counter

/-- `sentenceUndirExcludedMiddle` fails in `undirEMCounterCarrier` at world `false` on
`(false, false)` and `(true, false)`. -/
theorem not_validInKripke_counter_sentenceUndirExcludedMiddle :
    ¬ undirEMCounterCarrier.ValidInKripke sentenceUndirExcludedMiddle := by
  intro hvalid
  rw [sentenceUndirExcludedMiddle_def, IntKripkeCarrier.validInKripke_iff] at hvalid
  have hspec := hvalid false Empty.elim Fin.elim0 (le_refl _) (false, false)
    (le_refl _) (true, false)
  simp only [IntKripkeCarrier.forces_or, IntKripkeCarrier.forces_neg,
    forces_counter_undir, IntKripkeCarrier.realizeTerm_var_inr] at hspec
  rcases hspec with hfalse | hnot
  · exact hfalse rfl
  · exact hnot (Bool.false_le true) fun heq ↦ Bool.false_ne_true (congrArg Prod.fst heq)

/-- Direction excluded middle `∀ l m, Undir(l, m) ∨ ¬ Undir(l, m)` is not intuitionistically
provable from `simplifiedSentenceSet`. -/
theorem not_provable_simplified_sentenceUndirExcludedMiddle :
    ¬ IntBoundedFormula.Provable simplifiedSentenceSet sentenceUndirExcludedMiddle :=
  fun h ↦ not_validInKripke_counter_sentenceUndirExcludedMiddle
    (h.validInKripke forall_mem_simplifiedSentenceSet_validInKripke_counter)

/-- Direction excluded middle `∀ l m, Undir(l, m) ∨ ¬ Undir(l, m)` is not intuitionistically
provable from `vonPlatoSentenceSet`. -/
theorem not_provable_vonPlato_sentenceUndirExcludedMiddle :
    ¬ IntBoundedFormula.Provable vonPlatoSentenceSet sentenceUndirExcludedMiddle :=
  fun h ↦ not_validInKripke_counter_sentenceUndirExcludedMiddle
    (h.validInKripke forall_mem_vonPlatoSentenceSet_validInKripke_counter)

/-- Syntactic consistency of `simplifiedSentenceSet` in `IntBoundedFormula.Provable`. -/
theorem not_provable_simplified_bot :
    ¬ IntBoundedFormula.Provable simplifiedSentenceSet (⊥ : directedLineLang.IntSentence) :=
  fun h ↦ not_provable_simplified_sentenceUndirExcludedMiddle (.mp (.propEFQ _) h)

/-- Syntactic consistency of `vonPlatoSentenceSet` in `IntBoundedFormula.Provable`. -/
theorem not_provable_vonPlato_bot :
    ¬ IntBoundedFormula.Provable vonPlatoSentenceSet (⊥ : directedLineLang.IntSentence) :=
  fun h ↦ not_provable_vonPlato_sentenceUndirExcludedMiddle (.mp (.propEFQ _) h)

end NonClassicalityCountermodel

end Papers.arxiv_2301_11206
