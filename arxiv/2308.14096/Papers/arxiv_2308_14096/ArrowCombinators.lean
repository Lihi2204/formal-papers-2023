module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14096.ArrowAlgebraDefs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Heyting.Basic

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Tactic.FinCases

/-!
# Combinators, Implicative Tautologies, Nuclei, and Subalgebras in Arrow Algebras

Combinatorial properties of separators, implicative intuitionistic tautologies, examples and
properties of nuclei, nucleus-induced subalgebras, and the four-element diamond counterexample
(`M₂`) for uniform separators on pointwise powers in Benno van den Berg and Marcus Briet,
*"Arrow algebras"* (`arXiv:2308.14096v5`), verified under standard Lean axioms.

## Main declarations

- `sep_closed_under_limited_mp`, `sep_closed_under_limited_mp_of_himp`: closure of separators
  under limited modus ponens (`{sepclosedunderlimitedMP}`).
- `piUniformSep_mem_of_sep`, `piUniformSep_mp_himp`, `piUniformSep_mp_part`,
  `piUniformSep_mp_iInf_himp`: sharp limited-MP repair on the uniform subset `piUniformSep` (`S^I`)
  of a pointwise power `A^I`.
- `evalImpFormula`, `iInf_evalImpFormula_mem_sep`, `iInf_evalImpFormula_mem_sep_of_heytingEntails`,
  `iInf_evalImpFormula_mem_sep_of_kripkeEntails`: interpretation of purely implicative formulas
  and separator membership for all intuitionistic implicative tautologies (`{inttautinsep}`).
- `ArrowStructure.iComb`, `ArrowAlgebra.iComb_mem`, `ArrowStructure.bComb`,
  `ArrowAlgebra.bComb_mem`, `ArrowAlgebra.self_himp_mem`, `ArrowAlgebra.himp_mem_of_le`,
  `ArrowAlgebra.bComb_mp`: derived combinators `i` and `b` and order-separator bridge
  (`{othercombinators}`).
- `isNucleus_const_himp`, `isNucleus_double_neg`, `isNucleus_pierce`: standard nuclei
  (`{examofnuclei}`).
- `ArrowAlgebra.IsNucleus.idem_sep`, `ArrowAlgebra.IsNucleus.map_himp_himp_sep`,
  `ArrowAlgebra.IsNucleus.j_himp_le_sep`: derived separator laws for nuclei (`{nuclproperties}`).
- `ArrowStructure.nucleusArrowStructure`, `ArrowAlgebra.nucleusSep`,
  `ArrowAlgebra.isSeparator_nucleusSep`, `ArrowAlgebra.subalgebra`,
  `ArrowAlgebra.subalgebra_isCompatibleWithJoins`: subalgebras induced by nuclei
  (`{subarrowalgebras}`).
- `Diamond4`, `diamondArrowStructure`, `diamondArrowAlgebra`,
  `not_isSeparator_piUniformSep_diamond`, `exists_isNucleus_nontrivial`: four-element diamond
  counterexample showing `piUniformSep` fails full modus ponens on `A^(Fin 2)` for general arrow
  algebras, and a nontrivial nucleus subalgebra witness.

## Source correspondence

Corresponds to `arrow_algebra_revised.tex`
(`arXiv:2308.14096v5`): `{inttautinsep}` (lines 371–393), `{sepclosedunderlimitedMP}`
(lines 376–383), `{othercombinators}` (lines 395–401), `{examofnuclei}` (lines 477–485),
`{nuclproperties}` (lines 487–505), `{subarrowalgebras}` (lines 512–555), and the uniform `S^I`
prose in Section 5.2 (lines 880–885, valid for strong arrow algebras) and Section 6
(`{subtriposfromnucleus}`, line 1093, unproved for general arrow algebras). On general arrow
algebras, `S^I` fails full modus ponens as refuted by `not_isSeparator_piUniformSep_diamond`,
while satisfying the limited-MP closure lemmas above.
-/

public section

section ImplicativeFragment

universe u₁ v₁

/-- Purely implicative propositional formulas over atomic variables `P`. -/
inductive ImpFormula (P : Type u₁) : Type u₁ where
  | var : P → ImpFormula P
  | imp : ImpFormula P → ImpFormula P → ImpFormula P

namespace ImpFormula

/-- Evaluation of an implicative formula in a Heyting algebra `H` under valuation `v`. -/
@[expose] def eval {P : Type u₁} {H : Type v₁} [HeytingAlgebra H] (v : P → H) :
    ImpFormula P → H
  | .var p => v p
  | .imp φ ψ => φ.eval v ⇨ ψ.eval v

/-- Evaluating an atomic variable `var p` returns `v p`. -/
@[simp] theorem eval_var {P : Type u₁} {H : Type v₁} [HeytingAlgebra H] (v : P → H) (p : P) :
    (ImpFormula.var p).eval v = v p := rfl

/-- Evaluating an implication `φ.imp ψ` returns `φ.eval v ⇨ ψ.eval v`. -/
@[simp] theorem eval_imp {P : Type u₁} {H : Type v₁} [HeytingAlgebra H] (v : P → H)
    (φ ψ : ImpFormula P) :
    (φ.imp ψ).eval v = φ.eval v ⇨ ψ.eval v := rfl

end ImpFormula

/-- Hilbert-style `{K, S, MP}` derivability in the implicative fragment of intuitionistic logic. -/
inductive ImpDerives {P : Type u₁} (Γ : Set (ImpFormula P)) : ImpFormula P → Prop where
  | hyp {φ : ImpFormula P} : φ ∈ Γ → ImpDerives Γ φ
  | k (α β : ImpFormula P) : ImpDerives Γ (α.imp (β.imp α))
  | s (α β γ : ImpFormula P) :
      ImpDerives Γ ((α.imp (β.imp γ)).imp ((α.imp β).imp (α.imp γ)))
  | mp {φ ψ : ImpFormula P} : ImpDerives Γ (φ.imp ψ) → ImpDerives Γ φ → ImpDerives Γ ψ

namespace ImpDerives

/-- The identity law `Γ ⊢ φ → φ`. -/
theorem id {P : Type u₁} {Γ : Set (ImpFormula P)} (φ : ImpFormula P) :
    ImpDerives Γ (φ.imp φ) :=
  mp (mp (s φ (φ.imp φ) φ) (k φ (φ.imp φ))) (k φ φ)

private theorem deduction {P : Type u₁} {Γ : Set (ImpFormula P)} {φ ψ : ImpFormula P}
    (h : ImpDerives (insert φ Γ) ψ) : ImpDerives Γ (φ.imp ψ) := by
  induction h with
  | @hyp χ hmem =>
    rcases Set.mem_insert_iff.mp hmem with hEq | hΓ
    · rw [hEq]; exact id φ
    · exact mp (k χ φ) (hyp hΓ)
  | k α β => exact mp (k _ φ) (k α β)
  | s α β γ => exact mp (k _ φ) (s α β γ)
  | mp _ _ ih1 ih2 => exact mp (mp (s φ _ _) ih1) ih2

private theorem cut {P : Type u₁} {Γ Δ : Set (ImpFormula P)} {φ : ImpFormula P}
    (h : ImpDerives Γ φ) (hΓ : ∀ γ ∈ Γ, ImpDerives Δ γ) : ImpDerives Δ φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | k α β => exact k α β
  | s α β γ => exact s α β γ
  | mp _ _ ih1 ih2 => exact mp ih1 ih2

end ImpDerives

namespace ImpFormula

/-- Heyting-algebra semantic entailment in the implicative fragment. -/
def HeytingEntails {P : Type u₁} (Γ : Set (ImpFormula P)) (φ : ImpFormula P) : Prop :=
  ∀ (H : Type u₁) [HeytingAlgebra H] (v : P → H),
    (∀ γ ∈ Γ, γ.eval v = ⊤) → φ.eval v = ⊤

/-- Characterization of `ImpFormula.HeytingEntails`. -/
theorem heytingEntails_iff {P : Type u₁} {Γ : Set (ImpFormula P)} {φ : ImpFormula P} :
    HeytingEntails Γ φ ↔
      ∀ (H : Type u₁) [HeytingAlgebra H] (v : P → H),
        (∀ γ ∈ Γ, γ.eval v = ⊤) → φ.eval v = ⊤ :=
  Iff.rfl

private def KripkeForces {P : Type u₁} {W : Type u₁} [Preorder W] (val : W → P → Prop) :
    W → ImpFormula P → Prop
  | w, .var p => val w p
  | w, .imp φ ψ => ∀ ⦃w' : W⦄, w ≤ w' → KripkeForces val w' φ → KripkeForces val w' ψ

private theorem kripkeForces_mono {P : Type u₁} {W : Type u₁} [Preorder W]
    {val : W → P → Prop} (hval : ∀ ⦃u v : W⦄ {p : P}, u ≤ v → val u p → val v p) :
    ∀ {φ : ImpFormula P} ⦃u v : W⦄, u ≤ v → KripkeForces val u φ → KripkeForces val v φ
  | .var _, _, _, huv, hu => hval huv hu
  | .imp _ _, _, _, huv, hu => fun _ hvw hφ ↦ hu (le_trans huv hvw) hφ

/-- Local Kripke semantic entailment in the implicative fragment. -/
def KripkeEntails {P : Type u₁} (Γ : Set (ImpFormula P)) (φ : ImpFormula P) : Prop :=
  ∀ (W : Type u₁) [Preorder W] (val : W → P → Prop),
    (∀ ⦃u v : W⦄ {p : P}, u ≤ v → val u p → val v p) →
    ∀ w : W, (∀ γ ∈ Γ, KripkeForces val w γ) → KripkeForces val w φ

end ImpFormula

private theorem impDerives_sound_heyting {P : Type u₁} {Γ : Set (ImpFormula P)}
    {φ : ImpFormula P} (h : ImpDerives Γ φ) :
    ∀ (H : Type v₁) [HeytingAlgebra H] (v : P → H),
      (∀ γ ∈ Γ, γ.eval v = ⊤) → φ.eval v = ⊤ := by
  intro H _ v hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | k α β =>
    simp only [ImpFormula.eval_imp, himp_eq_top_iff, le_himp_iff]; exact inf_le_left
  | s α β γ =>
    simp only [ImpFormula.eval_imp, himp_eq_top_iff, le_himp_iff]
    have h1 : (α.eval v ⇨ β.eval v ⇨ γ.eval v) ⊓ (α.eval v ⇨ β.eval v) ⊓ α.eval v ≤ β.eval v :=
      le_trans (le_inf inf_le_right (le_trans inf_le_left inf_le_right)) inf_himp_le
    have h2 : (α.eval v ⇨ β.eval v ⇨ γ.eval v) ⊓ (α.eval v ⇨ β.eval v) ⊓ α.eval v ≤
        β.eval v ⇨ γ.eval v :=
      le_trans (le_inf inf_le_right (le_trans inf_le_left inf_le_left)) inf_himp_le
    exact le_trans (le_inf h1 h2) inf_himp_le
  | mp _ _ ih1 ih2 =>
    simp only [ImpFormula.eval_imp] at ih1; rw [ih2, top_himp] at ih1; exact ih1

/-- Every theorem derivable from the empty context is an implication. -/
theorem ImpDerives.exists_imp_of_empty {P : Type u₁} {φ : ImpFormula P}
    (h : ImpDerives ∅ φ) : ∃ α β : ImpFormula P, φ = α.imp β := by
  cases φ with
  | imp α β => exact ⟨α, β, rfl⟩
  | var p =>
    have htop := impDerives_sound_heyting h Prop (fun _ ↦ False) (fun _ hmem ↦ hmem.elim)
    have hfalse : False :=
      of_eq_true (by simpa only [ImpFormula.eval_var, Prop.top_eq_true] using htop)
    exact hfalse.elim

private theorem impDerives_sound_kripke {P : Type u₁} {Γ : Set (ImpFormula P)}
    {φ : ImpFormula P} (h : ImpDerives Γ φ) : ImpFormula.KripkeEntails Γ φ := by
  intro W _ val hval w hΓ
  induction h generalizing w with
  | hyp hmem => exact hΓ _ hmem
  | k α β => intro w₁ _ hα w₂ hw₂ _; exact ImpFormula.kripkeForces_mono hval hw₂ hα
  | s α β γ =>
    intro w₁ _ h1 w₂ hw₂ h2 w₃ hw₃ h3; exact h1 (le_trans hw₂ hw₃) h3 le_rfl (h2 hw₃ h3)
  | mp _ _ ih1 ih2 => exact ih1 w hΓ le_rfl (ih2 w hΓ)

private abbrev DedTheory (P : Type u₁) (Γ : Set (ImpFormula P)) : Type u₁ :=
  { Δ : Set (ImpFormula P) // Γ ⊆ Δ ∧ ∀ φ, ImpDerives Δ φ → φ ∈ Δ }

private instance {P : Type u₁} {Γ : Set (ImpFormula P)} : Preorder (DedTheory P Γ) :=
  Preorder.lift Subtype.val

private def dedClosure {P : Type u₁} {Γ : Set (ImpFormula P)}
    (Δ : Set (ImpFormula P)) (hΓ : Γ ⊆ Δ) : DedTheory P Γ :=
  ⟨{ ψ | ImpDerives Δ ψ }, fun _ h ↦ ImpDerives.hyp (hΓ h),
    fun _ h ↦ ImpDerives.cut h (fun _ hmem ↦ hmem)⟩

private theorem canonical_truth {P : Type u₁} {Γ : Set (ImpFormula P)} :
    ∀ (φ : ImpFormula P) (Δ : DedTheory P Γ),
      ImpFormula.KripkeForces (W := DedTheory P Γ) (fun T p ↦ ImpFormula.var p ∈ T.1) Δ φ ↔
        φ ∈ Δ.1
  | .var p, _ => Iff.rfl
  | .imp α β, Δ => by
    constructor
    · intro h
      let Δ' : DedTheory P Γ := dedClosure (insert α Δ.1) (Δ.2.1.trans (Set.subset_insert α Δ.1))
      have hle : Δ ≤ Δ' := fun ψ hψ ↦ ImpDerives.hyp (Set.mem_insert_of_mem α hψ)
      have hα : ImpFormula.KripkeForces (W := DedTheory P Γ)
          (fun T p ↦ ImpFormula.var p ∈ T.1) Δ' α :=
        (canonical_truth α Δ').mpr (ImpDerives.hyp (Set.mem_insert α Δ.1))
      have hβ : β ∈ Δ'.1 := (canonical_truth β Δ').mp (h hle hα)
      exact Δ.2.2 (α.imp β) (ImpDerives.deduction hβ)
    · intro h Δ' hle hα
      have hα' : α ∈ Δ'.1 := (canonical_truth α Δ').mp hα
      have hβ' : β ∈ Δ'.1 :=
        Δ'.2.2 β (ImpDerives.mp (ImpDerives.hyp (hle h)) (ImpDerives.hyp hα'))
      exact (canonical_truth β Δ').mpr hβ'

private theorem impDerives_complete_kripke {P : Type u₁} {Γ : Set (ImpFormula P)}
    {φ : ImpFormula P} (h : ImpFormula.KripkeEntails Γ φ) : ImpDerives Γ φ := by
  let Δ₀ : DedTheory P Γ := dedClosure Γ Set.Subset.rfl
  have hval : ∀ ⦃u v : DedTheory P Γ⦄ {p : P}, u ≤ v →
      ImpFormula.var p ∈ u.1 → ImpFormula.var p ∈ v.1 := fun _ _ _ huv hp ↦ huv hp
  have hΓ : ∀ γ ∈ Γ, ImpFormula.KripkeForces (W := DedTheory P Γ)
      (fun T p ↦ ImpFormula.var p ∈ T.1) Δ₀ γ := fun γ hγ ↦
    (canonical_truth γ Δ₀).mpr (ImpDerives.hyp hγ)
  exact (canonical_truth φ Δ₀).mp (h (DedTheory P Γ) (fun T p ↦ ImpFormula.var p ∈ T.1) hval Δ₀ hΓ)

private abbrev UpSet (W : Type u₁) [Preorder W] : Type u₁ :=
  { s : Set W // ∀ ⦃a b : W⦄, a ≤ b → a ∈ s → b ∈ s }

private noncomputable instance instHeytingAlgebraUpSet (W : Type u₁) [Preorder W] :
    HeytingAlgebra (UpSet W) where
  le s t := s.1 ⊆ t.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := Subtype.ext (Set.Subset.antisymm h1 h2)
  sup s t := ⟨s.1 ∪ t.1, fun _ _ hab h ↦ h.imp (s.2 hab) (t.2 hab)⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf s t := ⟨s.1 ∩ t.1, fun _ _ hab h ↦ ⟨s.2 hab h.1, t.2 hab h.2⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  top := ⟨Set.univ, fun _ _ _ _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, fun _ _ _ h ↦ h.elim⟩
  bot_le _ _ h := h.elim
  himp s t := ⟨{ w | ∀ ⦃w' : W⦄, w ≤ w' → w' ∈ s.1 → w' ∈ t.1 },
    fun _ _ hab h _ hbc hc ↦ h (le_trans hab hbc) hc⟩
  le_himp_iff a b c :=
    ⟨fun h _ ⟨ha, hb⟩ ↦ h ha le_rfl hb, fun h _ ha _ hww' hb ↦ h ⟨a.2 hww' ha, hb⟩⟩
  compl s := ⟨{ w | ∀ ⦃w' : W⦄, w ≤ w' → w' ∉ s.1 },
    fun _ _ hab h _ hbc hc ↦ h (le_trans hab hbc) hc⟩
  himp_bot s := Subtype.ext (Set.ext fun _ ↦ Iff.rfl)

private theorem eval_upSet_iff {P : Type u₁} {W : Type u₁} [Preorder W]
    {val : W → P → Prop} (hval : ∀ ⦃u v : W⦄ {p : P}, u ≤ v → val u p → val v p) :
    ∀ (φ : ImpFormula P) (w : W),
      w ∈ (φ.eval (H := UpSet W) fun p ↦ ⟨{ u | val u p }, fun _ _ huv h ↦ hval huv h⟩).1 ↔
        ImpFormula.KripkeForces val w φ
  | .var _, _ => Iff.rfl
  | .imp α β, w => by
    change (∀ ⦃w' : W⦄, w ≤ w' →
        w' ∈ (α.eval (H := UpSet W) fun p ↦ ⟨{ u | val u p }, fun _ _ huv h ↦ hval huv h⟩).1 →
        w' ∈ (β.eval (H := UpSet W) fun p ↦ ⟨{ u | val u p }, fun _ _ huv h ↦ hval huv h⟩).1) ↔
      (∀ ⦃w' : W⦄, w ≤ w' → ImpFormula.KripkeForces val w' α → ImpFormula.KripkeForces val w' β)
    exact ⟨fun h w' hww' hα ↦
        (eval_upSet_iff hval β w').mp (h hww' ((eval_upSet_iff hval α w').mpr hα)),
      fun h w' hww' hα ↦
        (eval_upSet_iff hval β w').mpr (h hww' ((eval_upSet_iff hval α w').mp hα))⟩

private theorem impDerives_complete_heyting {P : Type u₁} {Γ : Set (ImpFormula P)}
    {φ : ImpFormula P} (h : ImpFormula.HeytingEntails Γ φ) : ImpDerives Γ φ := by
  let W := DedTheory P Γ
  have hval : ∀ ⦃u v : W⦄ {p : P}, u ≤ v → ImpFormula.var p ∈ u.1 → ImpFormula.var p ∈ v.1 :=
    fun _ _ _ huv hp ↦ huv hp
  let v : P → UpSet W := fun p ↦ ⟨{ T | ImpFormula.var p ∈ T.1 }, fun _ _ huv hp ↦ hval huv hp⟩
  have hΓ : ∀ γ ∈ Γ, γ.eval v = ⊤ := fun γ hγ ↦ Subtype.ext (Set.ext fun T ↦
    iff_true_intro ((eval_upSet_iff hval γ T).mpr ((canonical_truth γ T).mpr (T.2.1 hγ))))
  have hφ : φ.eval v = ⊤ := h (UpSet W) v hΓ
  let Δ₀ : W := dedClosure Γ Set.Subset.rfl
  have hmem : Δ₀ ∈ (φ.eval v).1 := by rw [hφ]; trivial
  exact (canonical_truth φ Δ₀).mp ((eval_upSet_iff hval φ Δ₀).mp hmem)

/-- Soundness and completeness of `{K, S, MP}` derivability with respect to Heyting algebras. -/
theorem ImpDerives.iff_heytingEntails {P : Type u₁} {Γ : Set (ImpFormula P)}
    {φ : ImpFormula P} : ImpDerives Γ φ ↔ ImpFormula.HeytingEntails Γ φ :=
  ⟨fun h ↦ impDerives_sound_heyting h, impDerives_complete_heyting⟩

/-- Soundness and completeness of `{K, S, MP}` derivability with respect to Kripke models. -/
theorem ImpDerives.iff_kripkeEntails {P : Type u₁} {Γ : Set (ImpFormula P)}
    {φ : ImpFormula P} : ImpDerives Γ φ ↔ ImpFormula.KripkeEntails Γ φ :=
  ⟨impDerives_sound_kripke, impDerives_complete_kripke⟩

end ImplicativeFragment

namespace Papers.arxiv_2308_14096

universe u v w

/-! ### Limited Modus Ponens and Pointwise Uniform Separator Repair -/

section LimitedMP

/-- Separators are closed under limited modus ponens when the consequents are implications
`y i → z i`. -/
theorem sep_closed_under_limited_mp {ι : Sort*} (A : ArrowAlgebra.{u})
    (x y z : ι → A.carrier)
    (h1 : (A.iInf fun i ↦ A.himp (x i) (A.himp (y i) (z i))) ∈ A.sep)
    (h2 : A.iInf x ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (y i) (z i)) ∈ A.sep := by
  have h1' : (A.iInf fun i ↦ A.himp (A.iInf x) (A.himp (y i) (z i))) ∈ A.sep := by
    refine A.mem_sep_of_le h1 (A.iInf_mono fun i ↦ ?_)
    exact A.himp_anti_left (A.iInf_le x i)
  have ha : A.himp (A.iInf fun i ↦ A.himp (A.iInf x) (A.himp (y i) (z i)))
      (A.himp (A.iInf x) (A.iInf fun i ↦ A.himp (y i) (z i))) ∈ A.sep :=
    A.mem_sep_of_le A.aComb_mem (A.aComb_le_iInf (A.iInf x) y z)
  exact A.mp_mem (A.mp_mem ha h1') h2

/-- General limited modus ponens for any family `f` whose values lie in the image of `A.himp`. -/
theorem sep_closed_under_limited_mp_of_himp {ι : Sort*} (A : ArrowAlgebra.{u})
    (x f : ι → A.carrier) (hf : ∀ i, ∃ y z : A.carrier, A.himp y z = f i)
    (h1 : (A.iInf fun i ↦ A.himp (x i) (f i)) ∈ A.sep) (h2 : A.iInf x ∈ A.sep) :
    A.iInf f ∈ A.sep := by
  let y : ι → A.carrier := fun i ↦ (hf i).choose
  let z : ι → A.carrier := fun i ↦ (hf i).choose_spec.choose
  have hyz : (fun i ↦ A.himp (y i) (z i)) = f :=
    funext fun i ↦ (hf i).choose_spec.choose_spec
  rw [← hyz]
  rw [← hyz] at h1
  exact sep_closed_under_limited_mp A x y z h1 h2

/-- Constant functions with values in `A.sep` belong to `A.piUniformSep I`. -/
theorem piUniformSep_mem_of_sep {I : Type w} (A : ArrowAlgebra.{u}) {a : A.carrier}
    (ha : a ∈ A.sep) : (fun _ : I ↦ a) ∈ A.piUniformSep I := by
  rw [ArrowAlgebra.mem_piUniformSep_iff]
  exact A.mem_sep_of_le ha (A.le_iInf fun _ ↦ A.le_refl a)

/-- Limited modus ponens in `A.piUniformSep I` when the consequent is pointwise an implication
`y i → z i`. -/
theorem piUniformSep_mp_himp {I : Type w} (A : ArrowAlgebra.{u})
    {φ : (A.toArrowStructure.pi I).carrier} (y z : I → A.carrier)
    (h1 : (A.toArrowStructure.pi I).himp φ (fun i ↦ A.himp (y i) (z i)) ∈ A.piUniformSep I)
    (h2 : φ ∈ A.piUniformSep I) :
    (fun i ↦ A.himp (y i) (z i)) ∈ A.piUniformSep I := by
  have h1' : (A.iInf fun i ↦ A.himp (φ i) (A.himp (y i) (z i))) ∈ A.sep :=
    (ArrowAlgebra.mem_piUniformSep_iff A).mp h1
  have h2' : A.iInf φ ∈ A.sep := (ArrowAlgebra.mem_piUniformSep_iff A).mp h2
  exact (ArrowAlgebra.mem_piUniformSep_iff A).mpr (sep_closed_under_limited_mp A φ y z h1' h2')

/-- Limited modus ponens in `A.piUniformSep I` when the consequent has the form `i ↦ A.part (ψ i)`.
-/
theorem piUniformSep_mp_part {I : Type w} (A : ArrowAlgebra.{u})
    {φ ψ : (A.toArrowStructure.pi I).carrier}
    (h1 : (A.toArrowStructure.pi I).himp φ (fun i ↦ A.part (ψ i)) ∈ A.piUniformSep I)
    (h2 : φ ∈ A.piUniformSep I) :
    (fun i ↦ A.part (ψ i)) ∈ A.piUniformSep I := by
  have h1' : (A.iInf fun i ↦ A.himp (φ i) (A.part (ψ i))) ∈ A.sep :=
    (ArrowAlgebra.mem_piUniformSep_iff A).mp h1
  have h2' : A.iInf φ ∈ A.sep := (ArrowAlgebra.mem_piUniformSep_iff A).mp h2
  simp_rw [ArrowStructure.part_def] at h1' ⊢
  exact (ArrowAlgebra.mem_piUniformSep_iff A).mpr
    (sep_closed_under_limited_mp A φ (fun _ ↦ A.top) ψ h1' h2')

/-- Limited modus ponens in `A.piUniformSep I` when the consequent is a pointwise infimum of
implications `⨅ k : κ i, y i k → z i k`. -/
theorem piUniformSep_mp_iInf_himp {I : Type w} {κ : I → Sort*} (A : ArrowAlgebra.{u})
    {φ : (A.toArrowStructure.pi I).carrier} (y z : ∀ i : I, κ i → A.carrier)
    (h1 : (A.toArrowStructure.pi I).himp φ
      (fun i ↦ A.iInf fun k ↦ A.himp (y i k) (z i k)) ∈ A.piUniformSep I)
    (h2 : φ ∈ A.piUniformSep I) :
    (fun i ↦ A.iInf fun k ↦ A.himp (y i k) (z i k)) ∈ A.piUniformSep I := by
  have h1s : (A.iInf fun i ↦ A.himp (φ i) (A.iInf fun k ↦ A.himp (y i k) (z i k))) ∈ A.sep :=
    (ArrowAlgebra.mem_piUniformSep_iff A).mp h1
  have h2s : A.iInf φ ∈ A.sep := (ArrowAlgebra.mem_piUniformSep_iff A).mp h2
  let x' : PSigma κ → A.carrier := fun p ↦ φ p.1
  let y' : PSigma κ → A.carrier := fun p ↦ y p.1 p.2
  let z' : PSigma κ → A.carrier := fun p ↦ z p.1 p.2
  have hx' : A.iInf x' ∈ A.sep :=
    A.mem_sep_of_le h2s (A.le_iInf fun p ↦ A.iInf_le φ p.1)
  have h1' : (A.iInf fun p : PSigma κ ↦ A.himp (x' p) (A.himp (y' p) (z' p))) ∈ A.sep := by
    refine A.mem_sep_of_le h1s (A.le_iInf fun p ↦ ?_)
    refine A.le_trans (A.iInf_le _ p.1) (A.himp_mono_right ?_)
    exact A.iInf_le (fun k ↦ A.himp (y p.1 k) (z p.1 k)) p.2
  have hres := sep_closed_under_limited_mp A x' y' z' h1' hx'
  refine (ArrowAlgebra.mem_piUniformSep_iff A).mpr
    (A.mem_sep_of_le hres (A.le_iInf fun i ↦ A.le_iInf fun k ↦ ?_))
  exact A.iInf_le (fun p : PSigma κ ↦ A.himp (y' p) (z' p)) ⟨i, k⟩

end LimitedMP

/-! ### Implicative Intuitionistic Tautologies in Separators -/

section ImplicativeTautologies

/-- Evaluate a purely implicative propositional formula `φ : ImpFormula P` in an arrow structure
`A` under variable valuation `v : P → A.carrier`. -/
def evalImpFormula (A : ArrowStructure.{u}) {P : Type*} (v : P → A.carrier) :
    ImpFormula P → A.carrier
  | .var p => v p
  | .imp φ ψ => A.himp (evalImpFormula A v φ) (evalImpFormula A v ψ)

/-- Evaluation of an atomic propositional variable `ImpFormula.var p` returns `v p`. -/
@[simp] theorem evalImpFormula_var (A : ArrowStructure.{u}) {P : Type*} (v : P → A.carrier)
    (p : P) : evalImpFormula A v (.var p) = v p := by rfl

/-- Evaluation of an implication `φ.imp ψ` in `A` is `A.himp` of the evaluated components. -/
@[simp] theorem evalImpFormula_imp (A : ArrowStructure.{u}) {P : Type*} (v : P → A.carrier)
    (φ ψ : ImpFormula P) :
    evalImpFormula A v (φ.imp ψ) = A.himp (evalImpFormula A v φ) (evalImpFormula A v ψ) := by
  rfl

/-- The infimum over all valuations of any `{K, S, MP}`-derivable implicative formula belongs to
every separator. -/
theorem iInf_evalImpFormula_mem_sep (A : ArrowAlgebra.{u}) {P : Type*} (φ : ImpFormula P)
    (hφ : ImpDerives ∅ φ) :
    (A.iInf fun v : P → A.carrier ↦ evalImpFormula A.toArrowStructure v φ) ∈ A.sep := by
  induction hφ with
  | hyp hmem => exact hmem.elim
  | k α β =>
    refine A.mem_sep_of_le A.kComb_mem (A.le_iInf fun v ↦ ?_)
    exact A.kComb_le (evalImpFormula A.toArrowStructure v α)
      (evalImpFormula A.toArrowStructure v β)
  | s α β γ =>
    refine A.mem_sep_of_le A.sComb_mem (A.le_iInf fun v ↦ ?_)
    exact A.sComb_le (evalImpFormula A.toArrowStructure v α)
      (evalImpFormula A.toArrowStructure v β) (evalImpFormula A.toArrowStructure v γ)
  | @mp ψ χ h1 h2 ih1 ih2 =>
    obtain ⟨α, β, rfl⟩ := (ImpDerives.mp h1 h2).exists_imp_of_empty
    simp only [evalImpFormula_imp] at ih1 ⊢
    exact sep_closed_under_limited_mp A
      (fun v ↦ evalImpFormula A.toArrowStructure v ψ)
      (fun v ↦ evalImpFormula A.toArrowStructure v α)
      (fun v ↦ evalImpFormula A.toArrowStructure v β) ih1 ih2

/-- Semantic Heyting completeness form: any implicative formula valid in all Heyting algebras has
its universal evaluation infimum in `A.sep`. -/
theorem iInf_evalImpFormula_mem_sep_of_heytingEntails (A : ArrowAlgebra.{u}) {P : Type v}
    (φ : ImpFormula P) (hφ : ImpFormula.HeytingEntails ∅ φ) :
    (A.iInf fun v : P → A.carrier ↦ evalImpFormula A.toArrowStructure v φ) ∈ A.sep :=
  iInf_evalImpFormula_mem_sep A φ (ImpDerives.iff_heytingEntails.mpr hφ)

/-- Semantic Kripke completeness form: any implicative formula locally valid in all Kripke models
has its universal evaluation infimum in `A.sep`. -/
theorem iInf_evalImpFormula_mem_sep_of_kripkeEntails (A : ArrowAlgebra.{u}) {P : Type v}
    (φ : ImpFormula P) (hφ : ImpFormula.KripkeEntails ∅ φ) :
    (A.iInf fun v : P → A.carrier ↦ evalImpFormula A.toArrowStructure v φ) ∈ A.sep :=
  iInf_evalImpFormula_mem_sep A φ (ImpDerives.iff_kripkeEntails.mpr hφ)

/-- Individual valuation instance: every valuation evaluates a derivable implicative tautology
inside `A.sep`. -/
theorem evalImpFormula_mem_sep (A : ArrowAlgebra.{u}) {P : Type*} (φ : ImpFormula P)
    (hφ : ImpDerives ∅ φ) (v : P → A.carrier) :
    evalImpFormula A.toArrowStructure v φ ∈ A.sep :=
  A.mem_sep_of_le (iInf_evalImpFormula_mem_sep A φ hφ) (A.iInf_le _ v)

/-- Unary universal specialization of derivable implicative tautology membership over `Fin 1`. -/
theorem iInf_evalImpFormula_fin1_mem_sep (A : ArrowAlgebra.{u}) (φ : ImpFormula (Fin 1))
    (hφ : ImpDerives ∅ φ) :
    (A.iInf fun a : A.carrier ↦ evalImpFormula A.toArrowStructure ![a] φ) ∈ A.sep :=
  A.mem_sep_of_le (iInf_evalImpFormula_mem_sep A φ hφ) (A.le_iInf fun a ↦ A.iInf_le _ ![a])

/-- Binary universal specialization of derivable implicative tautology membership over `Fin 2`. -/
theorem iInf_evalImpFormula_fin2_mem_sep (A : ArrowAlgebra.{u}) (φ : ImpFormula (Fin 2))
    (hφ : ImpDerives ∅ φ) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      evalImpFormula A.toArrowStructure ![a, b] φ) ∈ A.sep :=
  A.mem_sep_of_le (iInf_evalImpFormula_mem_sep A φ hφ)
    (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ ![a, b])

/-- Ternary universal specialization of derivable implicative tautology membership over `Fin 3`. -/
theorem iInf_evalImpFormula_fin3_mem_sep (A : ArrowAlgebra.{u}) (φ : ImpFormula (Fin 3))
    (hφ : ImpDerives ∅ φ) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.iInf fun c : A.carrier ↦
      evalImpFormula A.toArrowStructure ![a, b, c] φ) ∈ A.sep :=
  A.mem_sep_of_le (iInf_evalImpFormula_mem_sep A φ hφ)
    (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.le_iInf fun c ↦ A.iInf_le _ ![a, b, c])

private theorem fin2_heyting_mem_sep (A : ArrowAlgebra.{u}) (φ : ImpFormula (Fin 2))
    (hφ : ∀ (H : Type) [HeytingAlgebra H] (v : Fin 2 → H), φ.eval v = ⊤) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      evalImpFormula A.toArrowStructure ![a, b] φ) ∈ A.sep :=
  iInf_evalImpFormula_fin2_mem_sep A φ
    (ImpDerives.iff_heytingEntails.mpr
      (ImpFormula.heytingEntails_iff.mpr fun H _ v _ ↦ hφ H v))

private theorem fin3_heyting_mem_sep (A : ArrowAlgebra.{u}) (φ : ImpFormula (Fin 3))
    (hφ : ∀ (H : Type) [HeytingAlgebra H] (v : Fin 3 → H), φ.eval v = ⊤) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.iInf fun c : A.carrier ↦
      evalImpFormula A.toArrowStructure ![a, b, c] φ) ∈ A.sep :=
  iInf_evalImpFormula_fin3_mem_sep A φ
    (ImpDerives.iff_heytingEntails.mpr
      (ImpFormula.heytingEntails_iff.mpr fun H _ v _ ↦ hφ H v))

end ImplicativeTautologies

/-! ### Combinators `i` and `b` and Order-Separator Bridge -/

section OtherCombinators

/-- The identity combinator `i := ⨅ a, a → a` in an arrow structure. -/
def ArrowStructure.iComb (A : ArrowStructure.{u}) : A.carrier :=
  A.iInf fun a ↦ A.himp a a

/-- Definitional characterization of `ArrowStructure.iComb`. -/
theorem ArrowStructure.iComb_def (A : ArrowStructure.{u}) :
    A.iComb = A.iInf fun a ↦ A.himp a a := by rfl

/-- Lower-bound projection `iComb ≤ a → a`. -/
theorem ArrowStructure.iComb_le (A : ArrowStructure.{u}) (a : A.carrier) :
    A.le A.iComb (A.himp a a) :=
  A.iInf_le _ a

/-- The identity combinator `iComb` belongs to every separator. -/
theorem ArrowAlgebra.iComb_mem (A : ArrowAlgebra.{u}) : A.iComb ∈ A.sep := by
  rw [A.toArrowStructure.iComb_def]
  exact iInf_evalImpFormula_fin1_mem_sep A ((ImpFormula.var 0).imp (.var 0))
    (ImpDerives.id (.var 0))

/-- The composition combinator `b := ⨅ a b c, (b → c) → (a → b) → (a → c)` in an arrow
structure. -/
def ArrowStructure.bComb (A : ArrowStructure.{u}) : A.carrier :=
  A.iInf fun a ↦ A.iInf fun b ↦ A.iInf fun c ↦
    A.himp (A.himp b c) (A.himp (A.himp a b) (A.himp a c))

/-- Definitional characterization of `ArrowStructure.bComb`. -/
theorem ArrowStructure.bComb_def (A : ArrowStructure.{u}) :
    A.bComb = A.iInf fun a ↦ A.iInf fun b ↦ A.iInf fun c ↦
      A.himp (A.himp b c) (A.himp (A.himp a b) (A.himp a c)) := by rfl

/-- Lower-bound projection `bComb ≤ (b → c) → (a → b) → (a → c)`. -/
theorem ArrowStructure.bComb_le (A : ArrowStructure.{u}) (a b c : A.carrier) :
    A.le A.bComb (A.himp (A.himp b c) (A.himp (A.himp a b) (A.himp a c))) :=
  A.le_trans (A.iInf_le _ a) (A.le_trans (A.iInf_le _ b) (A.iInf_le _ c))

/-- The composition combinator `bComb` belongs to every separator. -/
theorem ArrowAlgebra.bComb_mem (A : ArrowAlgebra.{u}) : A.bComb ∈ A.sep := by
  rw [A.toArrowStructure.bComb_def]
  refine fin3_heyting_mem_sep A
    (((ImpFormula.var 1).imp (ImpFormula.var 2)).imp
      (((ImpFormula.var 0).imp (ImpFormula.var 1)).imp
        ((ImpFormula.var 0).imp (ImpFormula.var 2))))
    fun H _ v ↦ ?_
  simp only [ImpFormula.eval_imp, ImpFormula.eval_var]
  rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
  have h01 : (v 1 ⇨ v 2) ⊓ (v 0 ⇨ v 1) ⊓ v 0 ≤ v 1 :=
    le_trans (le_inf inf_le_right (le_trans inf_le_left inf_le_right)) inf_himp_le
  exact le_trans (le_inf h01 (le_trans inf_le_left inf_le_left)) inf_himp_le

/-- Reflexive implication `a → a` lies in `A.sep`. -/
theorem ArrowAlgebra.self_himp_mem (A : ArrowAlgebra.{u}) (a : A.carrier) :
    A.himp a a ∈ A.sep :=
  A.mem_sep_of_le A.iComb_mem (A.toArrowStructure.iComb_le a)

/-- Order-separator bridge: `A.le a b` implies `A.himp a b ∈ A.sep`. -/
theorem ArrowAlgebra.himp_mem_of_le (A : ArrowAlgebra.{u}) {a b : A.carrier}
    (h : A.le a b) : A.himp a b ∈ A.sep :=
  A.mem_sep_of_le (A.self_himp_mem a) (A.himp_mono_right h)

/-- Indexed transitivity (limited composition) in a separator via `bComb`. -/
theorem ArrowAlgebra.bComb_mp {ι : Sort*} (A : ArrowAlgebra.{u}) (a b c : ι → A.carrier)
    (hbc : (A.iInf fun i ↦ A.himp (b i) (c i)) ∈ A.sep)
    (hab : (A.iInf fun i ↦ A.himp (a i) (b i)) ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (a i) (c i)) ∈ A.sep := by
  have hb : (A.iInf fun i ↦
      A.himp (A.himp (b i) (c i)) (A.himp (A.himp (a i) (b i)) (A.himp (a i) (c i)))) ∈
      A.sep :=
    A.mem_sep_of_le A.bComb_mem (A.le_iInf fun i ↦ A.bComb_le (a i) (b i) (c i))
  have hstep := sep_closed_under_limited_mp A
    (fun i ↦ A.himp (b i) (c i)) (fun i ↦ A.himp (a i) (b i)) (fun i ↦ A.himp (a i) (c i))
    hb hbc
  exact sep_closed_under_limited_mp A (fun i ↦ A.himp (a i) (b i)) a c hstep hab

private theorem sep_himp_post {ι : Sort*} (A : ArrowAlgebra.{u}) (x y z : ι → A.carrier)
    (hyz : (A.iInf fun i ↦ A.himp (y i) (z i)) ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (A.himp (x i) (y i)) (A.himp (x i) (z i))) ∈ A.sep := by
  have hb : (A.iInf fun i ↦
      A.himp (A.himp (y i) (z i)) (A.himp (A.himp (x i) (y i)) (A.himp (x i) (z i)))) ∈
      A.sep :=
    A.mem_sep_of_le A.bComb_mem (A.le_iInf fun i ↦ A.bComb_le (x i) (y i) (z i))
  exact sep_closed_under_limited_mp A
    (fun i ↦ A.himp (y i) (z i)) (fun i ↦ A.himp (x i) (y i)) (fun i ↦ A.himp (x i) (z i))
    hb hyz

private theorem sep_swap_himp {ι : Sort*} (A : ArrowAlgebra.{u}) (x y z : ι → A.carrier)
    (h : (A.iInf fun i ↦ A.himp (x i) (A.himp (y i) (z i))) ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (y i) (A.himp (x i) (z i))) ∈ A.sep := by
  have hswap_all := fin3_heyting_mem_sep A
    (((ImpFormula.var 0).imp ((ImpFormula.var 1).imp (ImpFormula.var 2))).imp
      ((ImpFormula.var 1).imp ((ImpFormula.var 0).imp (ImpFormula.var 2))))
    fun H _ v ↦ by
      simp only [ImpFormula.eval_imp, ImpFormula.eval_var]
      rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
      have h12 : (v 0 ⇨ v 1 ⇨ v 2) ⊓ v 1 ⊓ v 0 ≤ v 1 ⇨ v 2 :=
        le_trans (le_inf inf_le_right (le_trans inf_le_left inf_le_left)) inf_himp_le
      exact le_trans (le_inf (le_trans inf_le_left inf_le_right) h12) inf_himp_le
  simp only [evalImpFormula_imp, evalImpFormula_var] at hswap_all
  have hswap : (A.iInf fun i ↦
      A.himp (A.himp (x i) (A.himp (y i) (z i)))
        (A.himp (y i) (A.himp (x i) (z i)))) ∈ A.sep :=
    A.mem_sep_of_le hswap_all (A.le_iInf fun i ↦
      A.le_trans (A.iInf_le _ (x i)) (A.le_trans (A.iInf_le _ (y i)) (A.iInf_le _ (z i))))
  exact sep_closed_under_limited_mp A
    (fun i ↦ A.himp (x i) (A.himp (y i) (z i))) y (fun i ↦ A.himp (x i) (z i)) hswap h

end OtherCombinators

/-! ### Examples of Nuclei -/

section NucleusExamples

/-- For any `c : A.carrier`, `x ↦ c → x` is a nucleus on `A`. -/
theorem isNucleus_const_himp (A : ArrowAlgebra.{u}) (c : A.carrier) :
    A.IsNucleus (fun x ↦ A.himp c x) where
  mono {_ _} hab := A.himp_mono_right hab
  id_le_sep := A.mem_sep_of_le A.kComb_mem (A.le_iInf fun a ↦ A.kComb_le a c)
  map_himp_sep := by
    have h := fin3_heyting_mem_sep A
      (((ImpFormula.var 0).imp ((ImpFormula.var 2).imp (ImpFormula.var 1))).imp
        (((ImpFormula.var 2).imp (ImpFormula.var 0)).imp
          ((ImpFormula.var 2).imp (ImpFormula.var 1))))
      fun H _ v ↦ by
        simp only [ImpFormula.eval_imp, ImpFormula.eval_var]
        rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
        have h0 : (v 0 ⇨ v 2 ⇨ v 1) ⊓ (v 2 ⇨ v 0) ⊓ v 2 ≤ v 0 :=
          le_trans (le_inf inf_le_right (le_trans inf_le_left inf_le_right)) inf_himp_le
        have h21 : (v 0 ⇨ v 2 ⇨ v 1) ⊓ (v 2 ⇨ v 0) ⊓ v 2 ≤ v 2 ⇨ v 1 :=
          le_trans (le_inf h0 (le_trans inf_le_left inf_le_left)) inf_himp_le
        exact le_trans (le_inf inf_le_right h21) inf_himp_le
    simp only [evalImpFormula_imp, evalImpFormula_var] at h
    exact A.mem_sep_of_le h (A.iInf_mono fun a ↦ A.iInf_mono fun b ↦ A.iInf_le _ c)

/-- For any `c : A.carrier`, `x ↦ (x → c) → c` is a nucleus on `A`. -/
theorem isNucleus_double_neg (A : ArrowAlgebra.{u}) (c : A.carrier) :
    A.IsNucleus (fun x ↦ A.himp (A.himp x c) c) where
  mono {_ _} hab := A.himp_anti_left (A.himp_anti_left hab)
  id_le_sep := by
    have h := fin2_heyting_mem_sep A
      ((ImpFormula.var 0).imp (((ImpFormula.var 0).imp (ImpFormula.var 1)).imp
        (ImpFormula.var 1)))
      fun H _ v ↦ by
        simp only [ImpFormula.eval_imp, ImpFormula.eval_var]
        rw [himp_eq_top_iff, le_himp_iff]
        exact inf_himp_le
    simp only [evalImpFormula_imp, evalImpFormula_var] at h
    exact A.mem_sep_of_le h (A.iInf_mono fun a ↦ A.iInf_le _ c)
  map_himp_sep := by
    have h := fin3_heyting_mem_sep A
      (((ImpFormula.var 0).imp (((ImpFormula.var 1).imp (ImpFormula.var 2)).imp
          (ImpFormula.var 2))).imp
        ((((ImpFormula.var 0).imp (ImpFormula.var 2)).imp (ImpFormula.var 2)).imp
          (((ImpFormula.var 1).imp (ImpFormula.var 2)).imp (ImpFormula.var 2))))
      fun H _ v ↦ by
        simp only [ImpFormula.eval_imp, ImpFormula.eval_var]
        rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
        set lhs := (v 0 ⇨ (v 1 ⇨ v 2) ⇨ v 2) ⊓ ((v 0 ⇨ v 2) ⇨ v 2) ⊓ (v 1 ⇨ v 2)
        have h02 : lhs ≤ v 0 ⇨ v 2 := by
          rw [le_himp_iff]
          have h122 : lhs ⊓ v 0 ≤ (v 1 ⇨ v 2) ⇨ v 2 :=
            le_trans (le_inf inf_le_right
              (le_trans inf_le_left (le_trans inf_le_left inf_le_left))) inf_himp_le
          exact le_trans (le_inf (le_trans inf_le_left inf_le_right) h122) inf_himp_le
        have h022 : lhs ≤ (v 0 ⇨ v 2) ⇨ v 2 :=
          le_trans inf_le_left inf_le_right
        exact le_trans (le_inf h02 h022) inf_himp_le
    simp only [evalImpFormula_imp, evalImpFormula_var] at h
    exact A.mem_sep_of_le h (A.iInf_mono fun a ↦ A.iInf_mono fun b ↦ A.iInf_le _ c)

/-- For any `c : A.carrier`, `x ↦ (x → c) → x` is a nucleus on `A`. -/
theorem isNucleus_pierce (A : ArrowAlgebra.{u}) (c : A.carrier) :
    A.IsNucleus (fun x ↦ A.himp (A.himp x c) x) where
  mono {_ _} hab := A.himp_mono (A.himp_anti_left hab) hab
  id_le_sep := A.mem_sep_of_le A.kComb_mem (A.le_iInf fun a ↦ A.kComb_le a (A.himp a c))
  map_himp_sep := by
    have h := fin3_heyting_mem_sep A
      (((ImpFormula.var 0).imp (((ImpFormula.var 1).imp (ImpFormula.var 2)).imp
          (ImpFormula.var 1))).imp
        ((((ImpFormula.var 0).imp (ImpFormula.var 2)).imp (ImpFormula.var 0)).imp
          (((ImpFormula.var 1).imp (ImpFormula.var 2)).imp (ImpFormula.var 1))))
      fun H _ v ↦ by
        simp only [ImpFormula.eval_imp, ImpFormula.eval_var]
        rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
        set lhs := (v 0 ⇨ (v 1 ⇨ v 2) ⇨ v 1) ⊓ ((v 0 ⇨ v 2) ⇨ v 0) ⊓ (v 1 ⇨ v 2)
        have h1 : lhs ⊓ v 0 ≤ v 1 := by
          have h121 : lhs ⊓ v 0 ≤ (v 1 ⇨ v 2) ⇨ v 1 :=
            le_trans (le_inf inf_le_right
              (le_trans inf_le_left (le_trans inf_le_left inf_le_left))) inf_himp_le
          exact le_trans (le_inf (le_trans inf_le_left inf_le_right) h121) inf_himp_le
        have h02 : lhs ≤ v 0 ⇨ v 2 := by
          rw [le_himp_iff]
          exact le_trans (le_inf h1 (le_trans inf_le_left inf_le_right)) inf_himp_le
        have h0 : lhs ≤ v 0 :=
          le_trans (le_inf h02 (le_trans inf_le_left inf_le_right)) inf_himp_le
        exact le_trans (le_inf le_rfl h0) h1
    simp only [evalImpFormula_imp, evalImpFormula_var] at h
    exact A.mem_sep_of_le h (A.iInf_mono fun a ↦ A.iInf_mono fun b ↦ A.iInf_le _ c)

end NucleusExamples

/-! ### Properties of Nuclei -/

section NucleusProperties

/-- Every nucleus is idempotent modulo `A.sep`, i.e., `(⨅ a, j (j a) → j a) ∈ A.sep`. -/
theorem ArrowAlgebra.IsNucleus.idem_sep {A : ArrowAlgebra.{u}} {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) : (A.iInf fun a ↦ A.himp (j (j a)) (j a)) ∈ A.sep := by
  have hid : (A.iInf fun a ↦ A.himp (j a) (j a)) ∈ A.sep :=
    A.mem_sep_of_le A.iComb_mem (A.le_iInf fun a ↦ A.toArrowStructure.iComb_le (j a))
  have hmap : (A.iInf fun a ↦ A.himp (A.himp (j a) (j a)) (A.himp (j (j a)) (j a))) ∈ A.sep :=
    A.mem_sep_of_le hj.map_himp_sep
      (A.le_iInf fun a ↦ A.le_trans (A.iInf_le _ (j a)) (A.iInf_le _ a))
  exact sep_closed_under_limited_mp A (fun a ↦ A.himp (j a) (j a)) (fun a ↦ j (j a)) j hmap hid

/-- Every nucleus preserves implication in the separator:
`(⨅ a b, (a → b) → (j a → j b)) ∈ A.sep`. -/
theorem ArrowAlgebra.IsNucleus.map_himp_himp_sep {A : ArrowAlgebra.{u}}
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) :
    (A.iInf fun a ↦ A.iInf fun b ↦ A.himp (A.himp a b) (A.himp (j a) (j b))) ∈ A.sep := by
  have hid : (A.iInf fun p : A.carrier × A.carrier ↦ A.himp p.2 (j p.2)) ∈ A.sep :=
    A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun p ↦ A.iInf_le _ p.2)
  have h1 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.himp p.1 p.2) (A.himp p.1 (j p.2))) ∈ A.sep :=
    sep_himp_post A (fun p : A.carrier × A.carrier ↦ p.1) (fun p ↦ p.2) (fun p ↦ j p.2) hid
  have h2 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.himp p.1 (j p.2)) (A.himp (j p.1) (j p.2))) ∈ A.sep :=
    A.mem_sep_of_le hj.map_himp_sep
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ p.2))
  have h3 := A.bComb_mp (fun p : A.carrier × A.carrier ↦ A.himp p.1 p.2)
    (fun p ↦ A.himp p.1 (j p.2)) (fun p ↦ A.himp (j p.1) (j p.2)) h2 h1
  exact A.mem_sep_of_le h3 (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- Every nucleus satisfies `(⨅ a b, j (a → b) → (j a → j b)) ∈ A.sep`. -/
theorem ArrowAlgebra.IsNucleus.j_himp_le_sep {A : ArrowAlgebra.{u}}
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) :
    (A.iInf fun a ↦ A.iInf fun b ↦ A.himp (j (A.himp a b)) (A.himp (j a) (j b))) ∈ A.sep := by
  have h1 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.himp p.1 p.2) (A.himp (j p.1) (j p.2))) ∈ A.sep :=
    A.mem_sep_of_le hj.map_himp_himp_sep
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ p.2))
  have h2 := sep_swap_himp A (fun p : A.carrier × A.carrier ↦ A.himp p.1 p.2)
    (fun p ↦ j p.1) (fun p ↦ j p.2) h1
  have h3 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.himp (A.himp p.1 p.2) (j p.2)) (A.himp (j (A.himp p.1 p.2)) (j p.2))) ∈ A.sep :=
    A.mem_sep_of_le hj.map_himp_sep
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ (A.himp p.1 p.2)) (A.iInf_le _ p.2))
  have h4 := A.bComb_mp (fun p : A.carrier × A.carrier ↦ j p.1)
    (fun p ↦ A.himp (A.himp p.1 p.2) (j p.2))
    (fun p ↦ A.himp (j (A.himp p.1 p.2)) (j p.2)) h3 h2
  have h5 := sep_swap_himp A (fun p : A.carrier × A.carrier ↦ j p.1)
    (fun p ↦ j (A.himp p.1 p.2)) (fun p ↦ j p.2) h4
  exact A.mem_sep_of_le h5 (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

end NucleusProperties

/-! ### Subalgebras Induced by Nuclei -/

section Subalgebras

/-- Arrow structure `A_j` induced by a monotone map `j`, with implication `a →_j b := a → j b`.
-/
@[expose] def ArrowStructure.nucleusArrowStructure (A : ArrowStructure.{u})
    (j : A.carrier → A.carrier)
    (hmono : ∀ ⦃a b : A.carrier⦄, A.le a b → A.le (j a) (j b)) : ArrowStructure.{u} where
  carrier := A.carrier
  completeLattice := A.completeLattice
  himp a b := A.himp a (j b)
  himp_anti_left' {_ _ _} h := A.himp_anti_left' h
  himp_mono_right' {_ b b'} h :=
    A.himp_mono_right' ((ArrowStructure.le_def A (j b) (j b')) ▸
      (hmono ((ArrowStructure.le_def A b b').symm ▸ h)))

/-- Ordering in `A.nucleusArrowStructure j hmono` coincides with `A.le`. -/
@[simp] theorem ArrowStructure.nucleusArrowStructure_le_iff (A : ArrowStructure.{u})
    (j : A.carrier → A.carrier)
    (hmono : ∀ ⦃a b : A.carrier⦄, A.le a b → A.le (j a) (j b)) {a b : A.carrier} :
    (A.nucleusArrowStructure j hmono).le a b ↔ A.le a b :=
  iff_of_eq
    ((ArrowStructure.le_def (A.nucleusArrowStructure j hmono) a b).trans
      (ArrowStructure.le_def A a b).symm)

/-- Implication in `A.nucleusArrowStructure j hmono` is `a ↦ b ↦ A.himp a (j b)`. -/
@[simp] theorem ArrowStructure.nucleusArrowStructure_himp (A : ArrowStructure.{u})
    (j : A.carrier → A.carrier)
    (hmono : ∀ ⦃a b : A.carrier⦄, A.le a b → A.le (j a) (j b)) (a b : A.carrier) :
    (A.nucleusArrowStructure j hmono).himp a b = A.himp a (j b) := by rfl

/-- Arbitrary infima in `A.nucleusArrowStructure j hmono` coincide with `A.sInf`. -/
@[simp] theorem ArrowStructure.nucleusArrowStructure_sInf (A : ArrowStructure.{u})
    (j : A.carrier → A.carrier)
    (hmono : ∀ ⦃a b : A.carrier⦄, A.le a b → A.le (j a) (j b)) (B : Set A.carrier) :
    (A.nucleusArrowStructure j hmono).sInf B = A.sInf B :=
  (ArrowStructure.sInf_def (A.nucleusArrowStructure j hmono) B).trans
    (ArrowStructure.sInf_def A B).symm

/-- Indexed infima in `A.nucleusArrowStructure j hmono` coincide with `A.iInf`. -/
@[simp] theorem ArrowStructure.nucleusArrowStructure_iInf (A : ArrowStructure.{u})
    (j : A.carrier → A.carrier)
    (hmono : ∀ ⦃a b : A.carrier⦄, A.le a b → A.le (j a) (j b)) {ι : Sort*}
    (f : ι → A.carrier) :
    (A.nucleusArrowStructure j hmono).iInf f = A.iInf f :=
  (ArrowStructure.iInf_eq_sInf (A.nucleusArrowStructure j hmono) f).trans
    ((ArrowStructure.nucleusArrowStructure_sInf A j hmono (Set.range f)).trans
      (ArrowStructure.iInf_eq_sInf A f).symm)

/-- Arbitrary suprema in `A.nucleusArrowStructure j hmono` coincide with `A.sSup`. -/
@[simp] theorem ArrowStructure.nucleusArrowStructure_sSup (A : ArrowStructure.{u})
    (j : A.carrier → A.carrier)
    (hmono : ∀ ⦃a b : A.carrier⦄, A.le a b → A.le (j a) (j b)) (B : Set A.carrier) :
    (A.nucleusArrowStructure j hmono).sSup B = A.sSup B :=
  (ArrowStructure.sSup_def (A.nucleusArrowStructure j hmono) B).trans
    (ArrowStructure.sSup_def A B).symm

/-- Nucleus-induced separator `S_j := {a ∈ A | j a ∈ S}`. -/
def ArrowAlgebra.nucleusSep (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) :
    Set A.carrier :=
  { a | j a ∈ A.sep }

/-- Definitional unfolding of `ArrowAlgebra.nucleusSep`. -/
theorem ArrowAlgebra.nucleusSep_def (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) :
    A.nucleusSep j = { a | j a ∈ A.sep } := by rfl

/-- Membership characterization for `ArrowAlgebra.nucleusSep`. -/
@[simp] theorem ArrowAlgebra.mem_nucleusSep_iff {A : ArrowAlgebra.{u}}
    {j : A.carrier → A.carrier} {a : A.carrier} :
    a ∈ A.nucleusSep j ↔ j a ∈ A.sep := by rfl

/-- Any nucleus satisfies `A.sep ⊆ A.nucleusSep j`. -/
theorem ArrowAlgebra.sep_subset_nucleusSep (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) : A.sep ⊆ A.nucleusSep j := fun a ha ↦
  A.mem_nucleusSep_iff.mpr (A.mp_mem (A.mem_sep_of_le hj.id_le_sep (A.iInf_le _ a)) ha)

private theorem nucleus_kComb_mem_sep (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) :
    (A.toArrowStructure.nucleusArrowStructure j hj.mono).kComb ∈ A.sep := by
  let Aj := A.toArrowStructure.nucleusArrowStructure j hj.mono
  have h1 : (A.iInf fun p : A.carrier × A.carrier ↦ A.himp p.1 (j p.1)) ∈ A.sep :=
    A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun p ↦ A.iInf_le _ p.1)
  have h2 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (j p.1) (A.himp p.2 (j p.1))) ∈ A.sep :=
    A.mem_sep_of_le A.kComb_mem (A.le_iInf fun p ↦ A.kComb_le (j p.1) p.2)
  have h12 := A.bComb_mp (fun p : A.carrier × A.carrier ↦ p.1)
    (fun p ↦ j p.1) (fun p ↦ A.himp p.2 (j p.1)) h2 h1
  have h3 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.himp p.2 (j p.1)) (j (A.himp p.2 (j p.1)))) ∈ A.sep :=
    A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun p ↦ A.iInf_le _ (A.himp p.2 (j p.1)))
  have h123 := A.bComb_mp (fun p : A.carrier × A.carrier ↦ p.1)
    (fun p ↦ A.himp p.2 (j p.1)) (fun p ↦ j (A.himp p.2 (j p.1))) h3 h12
  have hle : Aj.le (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp p.1 (j (A.himp p.2 (j p.1)))) Aj.kComb := by
    rw [ArrowStructure.kComb_def]
    refine Aj.le_iInf fun a ↦ Aj.le_iInf fun b ↦ ?_
    exact (ArrowStructure.nucleusArrowStructure_le_iff _ _ _).mpr (A.iInf_le _ (a, b))
  exact A.mem_sep_of_le h123 ((ArrowStructure.nucleusArrowStructure_le_iff _ _ _).mp hle)

private theorem nucleus_sComb_mem_sep (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) :
    (A.toArrowStructure.nucleusArrowStructure j hj.mono).sComb ∈ A.sep := by
  let Aj := A.toArrowStructure.nucleusArrowStructure j hj.mono
  let T := A.carrier × A.carrier × A.carrier
  let a : T → A.carrier := fun p ↦ p.1
  let b : T → A.carrier := fun p ↦ p.2.1
  let c : T → A.carrier := fun p ↦ p.2.2
  have hjjc : (A.iInf fun p : T ↦ A.himp (j (j (c p))) (j (c p))) ∈ A.sep :=
    A.mem_sep_of_le hj.idem_sep (A.le_iInf fun p ↦ A.iInf_le _ (c p))
  have hjb_jjc := sep_himp_post A (fun p : T ↦ j (b p))
    (fun p ↦ j (j (c p))) (fun p ↦ j (c p)) hjjc
  have hj_bc : (A.iInf fun p : T ↦
      A.himp (j (A.himp (b p) (j (c p)))) (A.himp (j (b p)) (j (j (c p))))) ∈ A.sep :=
    A.mem_sep_of_le hj.j_himp_le_sep
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ (b p)) (A.iInf_le _ (j (c p))))
  have hj_bc' := A.bComb_mp (fun p : T ↦ j (A.himp (b p) (j (c p))))
    (fun p ↦ A.himp (j (b p)) (j (j (c p))))
    (fun p ↦ A.himp (j (b p)) (j (c p))) hjb_jjc hj_bc
  have h_lift := sep_himp_post A a (fun p : T ↦ j (A.himp (b p) (j (c p))))
    (fun p ↦ A.himp (j (b p)) (j (c p))) hj_bc'
  have hs : (A.iInf fun p : T ↦
      A.himp (A.himp (a p) (A.himp (j (b p)) (j (c p))))
        (A.himp (A.himp (a p) (j (b p))) (A.himp (a p) (j (c p))))) ∈ A.sep :=
    A.mem_sep_of_le A.sComb_mem (A.le_iInf fun p ↦ A.sComb_le (a p) (j (b p)) (j (c p)))
  have hs1 := A.bComb_mp (fun p : T ↦ A.himp (a p) (j (A.himp (b p) (j (c p)))))
    (fun p ↦ A.himp (a p) (A.himp (j (b p)) (j (c p))))
    (fun p ↦ A.himp (A.himp (a p) (j (b p))) (A.himp (a p) (j (c p)))) hs h_lift
  have hid_ac : (A.iInf fun p : T ↦ A.himp (A.himp (a p) (j (c p)))
      (j (A.himp (a p) (j (c p))))) ∈ A.sep :=
    A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun p ↦ A.iInf_le _ (A.himp (a p) (j (c p))))
  have h_lift2 := sep_himp_post A (fun p : T ↦ A.himp (a p) (j (b p)))
    (fun p ↦ A.himp (a p) (j (c p))) (fun p ↦ j (A.himp (a p) (j (c p)))) hid_ac
  have hid_wrap : (A.iInf fun p : T ↦
      A.himp (A.himp (A.himp (a p) (j (b p))) (j (A.himp (a p) (j (c p)))))
        (j (A.himp (A.himp (a p) (j (b p))) (j (A.himp (a p) (j (c p))))))) ∈ A.sep :=
    A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun p ↦ A.iInf_le _ _)
  have hwrap := A.bComb_mp
    (fun p : T ↦ A.himp (A.himp (a p) (j (b p))) (A.himp (a p) (j (c p))))
    (fun p ↦ A.himp (A.himp (a p) (j (b p))) (j (A.himp (a p) (j (c p)))))
    (fun p ↦ j (A.himp (A.himp (a p) (j (b p))) (j (A.himp (a p) (j (c p))))))
    hid_wrap h_lift2
  have hres := A.bComb_mp
    (fun p : T ↦ A.himp (a p) (j (A.himp (b p) (j (c p)))))
    (fun p ↦ A.himp (A.himp (a p) (j (b p))) (A.himp (a p) (j (c p))))
    (fun p ↦ j (A.himp (A.himp (a p) (j (b p))) (j (A.himp (a p) (j (c p))))))
    hwrap hs1
  have hle : Aj.le (A.iInf fun p : T ↦
      A.himp (A.himp (a p) (j (A.himp (b p) (j (c p)))))
        (j (A.himp (A.himp (a p) (j (b p))) (j (A.himp (a p) (j (c p))))))) Aj.sComb := by
    rw [ArrowStructure.sComb_def]
    refine Aj.le_iInf fun x ↦ Aj.le_iInf fun y ↦ Aj.le_iInf fun z ↦ ?_
    exact (ArrowStructure.nucleusArrowStructure_le_iff _ _ _).mpr (A.iInf_le _ (x, y, z))
  exact A.mem_sep_of_le hres ((ArrowStructure.nucleusArrowStructure_le_iff _ _ _).mp hle)

private theorem nucleus_aComb_mem_sep (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) :
    (A.toArrowStructure.nucleusArrowStructure j hj.mono).aComb ∈ A.sep := by
  let Aj := A.toArrowStructure.nucleusArrowStructure j hj.mono
  let ImgJ := { B : Set A.carrier // ∀ b ∈ B, ∃ y z : A.carrier, A.himp y (j z) = b }
  let Idx := A.carrier × ImgJ
  let P2 := Σ p : Idx, p.2.1
  let y : ∀ p : Idx, p.2.1 → A.carrier := fun p b ↦ (p.2.2 b.1 b.2).choose
  let z : ∀ p : Idx, p.2.1 → A.carrier := fun p b ↦ (p.2.2 b.1 b.2).choose_spec.choose
  have hyz : ∀ (p : Idx) (b : p.2.1), A.himp (y p b) (j (z p b)) = b.1 :=
    fun p b ↦ (p.2.2 b.1 b.2).choose_spec.choose_spec
  let U : Idx → A.carrier := fun p ↦ A.sInf ((fun b ↦ A.himp p.1 (j b)) '' p.2.1)
  let V : Idx → A.carrier := fun p ↦
    A.iInf fun b : p.2.1 ↦ A.himp p.1 (A.himp (j (y p b)) (j (z p b)))
  let W : Idx → A.carrier := fun p ↦
    A.iInf fun b : p.2.1 ↦ A.himp (j (y p b)) (j (z p b))
  have h_jjz : (A.iInf fun q : P2 ↦ A.himp (j (j (z q.1 q.2))) (j (z q.1 q.2))) ∈ A.sep :=
    A.mem_sep_of_le hj.idem_sep (A.le_iInf fun q ↦ A.iInf_le _ (z q.1 q.2))
  have h_post1 := sep_himp_post A (fun q : P2 ↦ j (y q.1 q.2))
    (fun q : P2 ↦ j (j (z q.1 q.2))) (fun q : P2 ↦ j (z q.1 q.2)) h_jjz
  have hj_yz : (A.iInf fun q : P2 ↦
      A.himp (j q.2.1) (A.himp (j (y q.1 q.2)) (j (j (z q.1 q.2))))) ∈ A.sep := by
    refine A.mem_sep_of_le hj.j_himp_le_sep (A.le_iInf fun q ↦ ?_)
    rw [← hyz q.1 q.2]
    exact A.le_trans (A.iInf_le _ (y q.1 q.2)) (A.iInf_le _ (j (z q.1 q.2)))
  have hj_yz' := A.bComb_mp (fun q : P2 ↦ j q.2.1)
    (fun q ↦ A.himp (j (y q.1 q.2)) (j (j (z q.1 q.2))))
    (fun q ↦ A.himp (j (y q.1 q.2)) (j (z q.1 q.2))) h_post1 hj_yz
  have h_lift := sep_himp_post A (fun q : P2 ↦ q.1.1) (fun q : P2 ↦ j q.2.1)
    (fun q : P2 ↦ A.himp (j (y q.1 q.2)) (j (z q.1 q.2))) hj_yz'
  have h_U_V : (A.iInf fun p : Idx ↦ A.himp (U p) (V p)) ∈ A.sep := by
    have h_inner : (A.iInf fun p : Idx ↦ A.iInf fun b : p.2.1 ↦
        A.himp (U p) (A.himp p.1 (A.himp (j (y p b)) (j (z p b))))) ∈ A.sep := by
      refine A.mem_sep_of_le h_lift (A.le_iInf fun p ↦ A.le_iInf fun b ↦ ?_)
      refine A.le_trans (A.iInf_le _ ⟨p, b⟩) (A.himp_anti_left ?_)
      exact A.sInf_le ⟨b.1, b.2, rfl⟩
    have ha : (A.iInf fun p : Idx ↦
        A.himp (A.iInf fun b : p.2.1 ↦
            A.himp (U p) (A.himp p.1 (A.himp (j (y p b)) (j (z p b)))))
          (A.himp (U p) (V p))) ∈ A.sep :=
      A.mem_sep_of_le A.aComb_mem
        (A.le_iInf fun p ↦ A.aComb_le_iInf (U p) (fun _ ↦ p.1)
          (fun b ↦ A.himp (j (y p b)) (j (z p b))))
    exact sep_closed_under_limited_mp A _ U V ha h_inner
  have h_V_W : (A.iInf fun p : Idx ↦ A.himp (V p) (A.himp p.1 (W p))) ∈ A.sep :=
    A.mem_sep_of_le A.aComb_mem
      (A.le_iInf fun p ↦ A.aComb_le_iInf p.1 (fun b ↦ j (y p b)) (fun b ↦ j (z p b)))
  have h_W_sInf : (A.iInf fun p : Idx ↦ A.himp (W p) (A.sInf p.2.1)) ∈ A.sep := by
    have hid_y : (A.iInf fun q : P2 ↦ A.himp (y q.1 q.2) (j (y q.1 q.2))) ∈ A.sep :=
      A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun q ↦ A.iInf_le _ (y q.1 q.2))
    have hb_raw : (A.iInf fun q : P2 ↦
        A.himp (A.himp (j (y q.1 q.2)) (j (z q.1 q.2)))
          (A.himp (A.himp (y q.1 q.2) (j (y q.1 q.2)))
            (A.himp (y q.1 q.2) (j (z q.1 q.2))))) ∈ A.sep :=
      A.mem_sep_of_le A.bComb_mem
        (A.le_iInf fun q ↦ A.bComb_le (y q.1 q.2) (j (y q.1 q.2)) (j (z q.1 q.2)))
    have hb_y := sep_swap_himp A
      (fun q : P2 ↦ A.himp (j (y q.1 q.2)) (j (z q.1 q.2)))
      (fun q ↦ A.himp (y q.1 q.2) (j (y q.1 q.2)))
      (fun q ↦ A.himp (y q.1 q.2) (j (z q.1 q.2))) hb_raw
    have h_step := sep_closed_under_limited_mp A
      (fun q : P2 ↦ A.himp (y q.1 q.2) (j (y q.1 q.2)))
      (fun q : P2 ↦ A.himp (j (y q.1 q.2)) (j (z q.1 q.2)))
      (fun q : P2 ↦ A.himp (y q.1 q.2) (j (z q.1 q.2))) hb_y hid_y
    have h_inner : (A.iInf fun p : Idx ↦ A.iInf fun b : p.2.1 ↦
        A.himp (W p) (A.himp (y p b) (j (z p b)))) ∈ A.sep := by
      refine A.mem_sep_of_le h_step (A.le_iInf fun p ↦ A.le_iInf fun b ↦ ?_)
      exact A.le_trans
        (A.iInf_le (fun q : P2 ↦ A.himp (A.himp (j (y q.1 q.2)) (j (z q.1 q.2)))
          (A.himp (y q.1 q.2) (j (z q.1 q.2)))) ⟨p, b⟩)
        (A.himp_anti_left (A.iInf_le (fun c : p.2.1 ↦ A.himp (j (y p c)) (j (z p c))) b))
    have ha : (A.iInf fun p : Idx ↦
        A.himp (A.iInf fun b : p.2.1 ↦ A.himp (W p) (A.himp (y p b) (j (z p b))))
          (A.himp (W p) (A.iInf fun b : p.2.1 ↦ A.himp (y p b) (j (z p b))))) ∈ A.sep :=
      A.mem_sep_of_le A.aComb_mem
        (A.le_iInf fun p ↦ A.aComb_le_iInf (W p) (y p) (fun b ↦ j (z p b)))
    have h_W_iInf := sep_closed_under_limited_mp A _ W
      (fun p ↦ A.iInf fun b : p.2.1 ↦ A.himp (y p b) (j (z p b))) ha h_inner
    refine A.mem_sep_of_le h_W_iInf (A.iInf_mono fun p ↦ A.himp_mono_right (A.le_sInf ?_))
    intro c hc
    have hc_eq : A.himp (y p ⟨c, hc⟩) (j (z p ⟨c, hc⟩)) = c := hyz p ⟨c, hc⟩
    rw [← hc_eq]
    exact A.iInf_le (fun b : p.2.1 ↦ A.himp (y p b) (j (z p b))) ⟨c, hc⟩
  have hid_sInf : (A.iInf fun p : Idx ↦
      A.himp (A.sInf p.2.1) (j (A.sInf p.2.1))) ∈ A.sep :=
    A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun p ↦ A.iInf_le _ (A.sInf p.2.1))
  have h_W_jsInf := A.bComb_mp W (fun p ↦ A.sInf p.2.1) (fun p ↦ j (A.sInf p.2.1))
    hid_sInf h_W_sInf
  have h_pW_pjsInf := sep_himp_post A (fun p : Idx ↦ p.1) W (fun p ↦ j (A.sInf p.2.1)) h_W_jsInf
  have hid_outer : (A.iInf fun p : Idx ↦
      A.himp (A.himp p.1 (j (A.sInf p.2.1)))
        (j (A.himp p.1 (j (A.sInf p.2.1))))) ∈ A.sep :=
    A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun p ↦ A.iInf_le _ _)
  have h_pW_jpjsInf := A.bComb_mp (fun p : Idx ↦ A.himp p.1 (W p))
    (fun p ↦ A.himp p.1 (j (A.sInf p.2.1)))
    (fun p ↦ j (A.himp p.1 (j (A.sInf p.2.1)))) hid_outer h_pW_pjsInf
  have h_V_jpjsInf := A.bComb_mp V (fun p : Idx ↦ A.himp p.1 (W p))
    (fun p ↦ j (A.himp p.1 (j (A.sInf p.2.1)))) h_pW_jpjsInf h_V_W
  have h_U_jpjsInf := A.bComb_mp U V
    (fun p ↦ j (A.himp p.1 (j (A.sInf p.2.1)))) h_V_jpjsInf h_U_V
  have hle : Aj.le (A.iInf fun p : Idx ↦
      A.himp (U p) (j (A.himp p.1 (j (A.sInf p.2.1))))) Aj.aComb := by
    rw [ArrowStructure.aComb_def]
    refine Aj.le_iInf fun x ↦ Aj.le_iInf fun ⟨B, hB⟩ ↦ ?_
    have hB' : ∀ b ∈ B, ∃ y z : A.carrier, A.himp y (j z) = b := hB
    have hs1 : Aj.sInf ((Aj.himp x) '' B) = U (x, ⟨B, hB'⟩) :=
      ArrowStructure.nucleusArrowStructure_sInf A.toArrowStructure j hj.mono _
    have hs2 : Aj.sInf B = A.sInf B :=
      ArrowStructure.nucleusArrowStructure_sInf A.toArrowStructure j hj.mono B
    refine (ArrowStructure.nucleusArrowStructure_le_iff _ _ _).mpr ?_
    change A.le _ (A.himp (Aj.sInf ((Aj.himp x) '' B)) (j (A.himp x (j (Aj.sInf B)))))
    rw [hs1, hs2]
    exact A.iInf_le
      (fun p : Idx ↦ A.himp (U p) (j (A.himp p.1 (j (A.sInf p.2.1))))) (x, ⟨B, hB'⟩)
  exact A.mem_sep_of_le h_U_jpjsInf ((ArrowStructure.nucleusArrowStructure_le_iff _ _ _).mp hle)

/-- For any nucleus `j` on `A`, `A.nucleusSep j` is a separator on
`A.toArrowStructure.nucleusArrowStructure j hj.mono`. -/
theorem ArrowAlgebra.isSeparator_nucleusSep (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) :
    (A.toArrowStructure.nucleusArrowStructure j hj.mono).IsSeparator (A.nucleusSep j) := by
  refine (ArrowStructure.isSeparator_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hle
    have hle' : A.le a b := (ArrowStructure.nucleusArrowStructure_le_iff _ _ _).mp hle
    have ha' : j a ∈ A.sep := A.mem_nucleusSep_iff.mp ha
    exact A.mem_nucleusSep_iff.mpr (A.mem_sep_of_le ha' (hj.mono hle'))
  · intro a b hab ha
    have hab' : j (A.himp a (j b)) ∈ A.sep := A.mem_nucleusSep_iff.mp hab
    have ha' : j a ∈ A.sep := A.mem_nucleusSep_iff.mp ha
    have hmap : A.himp (j (A.himp a (j b))) (A.himp (j a) (j (j b))) ∈ A.sep :=
      A.mem_sep_of_le hj.j_himp_le_sep
        (A.le_trans (A.iInf_le _ a) (A.iInf_le _ (j b)))
    have hjj : j (j b) ∈ A.sep := A.mp_mem (A.mp_mem hmap hab') ha'
    have hidem : A.himp (j (j b)) (j b) ∈ A.sep :=
      A.mem_sep_of_le hj.idem_sep (A.iInf_le _ b)
    exact A.mem_nucleusSep_iff.mpr (A.mp_mem hidem hjj)
  · exact A.sep_subset_nucleusSep hj (nucleus_kComb_mem_sep A hj)
  · exact A.sep_subset_nucleusSep hj (nucleus_sComb_mem_sep A hj)
  · exact A.sep_subset_nucleusSep hj (nucleus_aComb_mem_sep A hj)

/-- The nucleus-induced subalgebra `A_j`. -/
@[expose] def ArrowAlgebra.subalgebra (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier)
    (hj : A.IsNucleus j) : ArrowAlgebra.{u} where
  toArrowStructure := A.toArrowStructure.nucleusArrowStructure j hj.mono
  sep := A.nucleusSep j
  isSeparator' := A.isSeparator_nucleusSep hj

/-- Carrier of `A.subalgebra j hj` coincides with `A.carrier`. -/
@[simp] theorem ArrowAlgebra.subalgebra_carrier (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (hj : A.IsNucleus j) :
    (A.subalgebra j hj).carrier = A.carrier := by rfl

/-- Separator of `A.subalgebra j hj` is `A.nucleusSep j`. -/
@[simp] theorem ArrowAlgebra.subalgebra_sep (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (hj : A.IsNucleus j) :
    (A.subalgebra j hj).sep = A.nucleusSep j := by rfl

/-- If `A` is compatible with joins, then so is `A.subalgebra j hj`. -/
theorem ArrowAlgebra.subalgebra_isCompatibleWithJoins (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j)
    (hc : A.toArrowStructure.IsCompatibleWithJoins) :
    (A.subalgebra j hj).toArrowStructure.IsCompatibleWithJoins := by
  rw [ArrowStructure.isCompatibleWithJoins_iff] at hc
  refine (ArrowStructure.isCompatibleWithJoins_iff _).mpr fun a B ↦ ?_
  have hs1 : (A.subalgebra j hj).toArrowStructure.sSup B = A.sSup B :=
    ArrowStructure.nucleusArrowStructure_sSup A.toArrowStructure j hj.mono B
  have hs2 : (A.subalgebra j hj).toArrowStructure.sInf
      ((fun b ↦ (A.subalgebra j hj).toArrowStructure.himp b a) '' B) =
      A.sInf ((fun b ↦ A.himp b (j a)) '' B) :=
    ArrowStructure.nucleusArrowStructure_sInf A.toArrowStructure j hj.mono _
  change A.himp ((A.subalgebra j hj).toArrowStructure.sSup B) (j a) = _
  rw [hs1, hs2]
  exact hc (j a) B

end Subalgebras

/-! ### Four-Element Diamond `M₂`, Failure of Full MP on `S^I`, and Non-Vacuity -/

section DiamondCounterexample

/-- Four-element diamond lattice `M₂ = {0, a, b, 1}` with `bot < left, right < top`. -/
inductive Diamond4 : Type where
  | bot
  | left
  | right
  | top
  deriving DecidableEq

namespace Diamond4

/-- Explicit decidable partial order relation on `Diamond4`. -/
@[expose] def leRel : Diamond4 → Diamond4 → Bool
  | .bot, _ => true
  | _, .top => true
  | .left, .left => true
  | .right, .right => true
  | _, _ => false

instance : LE Diamond4 where
  le x y := leRel x y = true

instance : DecidableRel (· ≤ · : Diamond4 → Diamond4 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leRel x y = true))

instance : LT Diamond4 where
  lt x y := x ≤ y ∧ ¬ y ≤ x

instance : Top Diamond4 := ⟨.top⟩

instance : Bot Diamond4 := ⟨.bot⟩

instance : Min Diamond4 where
  min
    | .top, y => y
    | x, .top => x
    | .left, .left => .left
    | .right, .right => .right
    | _, _ => .bot

instance : Max Diamond4 where
  max
    | .bot, y => y
    | x, .bot => x
    | .left, .left => .left
    | .right, .right => .right
    | _, _ => .top

/-- Infimum function on `Set Diamond4`. -/
@[expose] noncomputable def sInfFun (B : Set Diamond4) : Diamond4 := by
  classical
  exact
    if .bot ∈ B then .bot
    else if .left ∈ B then if .right ∈ B then .bot else .left
    else if .right ∈ B then .right
    else .top

/-- Supremum function on `Set Diamond4`. -/
@[expose] noncomputable def sSupFun (B : Set Diamond4) : Diamond4 := by
  classical
  exact
    if .top ∈ B then .top
    else if .left ∈ B then if .right ∈ B then .top else .left
    else if .right ∈ B then .right
    else .bot

noncomputable instance : InfSet Diamond4 := ⟨sInfFun⟩

noncomputable instance : SupSet Diamond4 := ⟨sSupFun⟩

noncomputable instance : CompleteLattice Diamond4 where
  inf := min
  sup := max
  le_refl x := by cases x <;> decide
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> revert hxy hyz <;> decide
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> revert hxy hyx <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> revert hxy hxz <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> revert hxz hyz <;> decide
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide
  isLUB_sSup B := by
    refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
    · change leRel x (sSupFun B) = true
      dsimp only [sSupFun]
      split_ifs with ht hl hr1 hr2 <;> cases x <;>
        first | rfl | exact absurd hx ht | exact absurd hx hl | exact absurd hx hr1 |
          exact absurd hx hr2
    · change leRel (sSupFun B) u = true
      dsimp only [sSupFun]
      split_ifs with ht hl hr1 hr2
      · exact hu ht
      · have h1 : leRel .left u = true := hu hl
        have h2 : leRel .right u = true := hu hr1
        cases u <;> revert h1 h2 <;> decide
      · exact hu hl
      · exact hu hr2
      · cases u <;> rfl
  isGLB_sInf B := by
    refine ⟨fun x hx ↦ ?_, fun l hl ↦ ?_⟩
    · change leRel (sInfFun B) x = true
      dsimp only [sInfFun]
      split_ifs with hb hl hr1 hr2 <;> cases x <;>
        first | rfl | exact absurd hx hb | exact absurd hx hl | exact absurd hx hr1 |
          exact absurd hx hr2
    · change leRel l (sInfFun B) = true
      dsimp only [sInfFun]
      split_ifs with hb hl' hr1 hr2
      · exact hl hb
      · have h1 : leRel l .left = true := hl hl'
        have h2 : leRel l .right = true := hl hr1
        cases l <;> revert h1 h2 <;> decide
      · exact hl hl'
      · exact hl hr2
      · cases l <;> rfl

instance : Nontrivial Diamond4 := ⟨⟨.bot, .top, nofun⟩⟩

end Diamond4

/-- Arrow structure on `Diamond4` with `0 → y = left`, `x → 0 = 0`, and `x → y = left` for
`x, y ≠ 0`. -/
@[expose] noncomputable def diamondArrowStructure : ArrowStructure.{0} where
  carrier := Diamond4
  completeLattice := inferInstance
  himp x y := match x with
    | .bot => .left
    | _ => match y with
      | .bot => .bot
      | _ => .left
  himp_anti_left' {a a' b} h := by
    cases a <;> cases a' <;> cases b <;> revert h <;> decide
  himp_mono_right' {a b b'} h := by
    cases a <;> cases b <;> cases b' <;> revert h <;> decide

private def diamondHimp (x y : Diamond4) : Diamond4 :=
  match x with
  | .bot => .left
  | _ => match y with
    | .bot => .bot
    | _ => .left

private theorem diamond_le_iff {a b : Diamond4} :
    diamondArrowStructure.le a b ↔ Diamond4.leRel a b = true :=
  iff_of_eq (ArrowStructure.le_def diamondArrowStructure a b)

private theorem diamond_sInf_eq (B : Set Diamond4) :
    diamondArrowStructure.sInf B = sInf B :=
  ArrowStructure.sInf_def diamondArrowStructure B

private theorem diamond_himp_cases (y z : Diamond4) :
    diamondHimp y z = .bot ∨ diamondHimp y z = .left := by
  cases y <;> cases z <;> simp [diamondHimp]

private theorem diamond_kComb_eq_left :
    diamondArrowStructure.kComb = Diamond4.left := by
  rw [ArrowStructure.kComb_def]
  refine diamondArrowStructure.le_antisymm ?_ ?_
  · refine diamondArrowStructure.le_trans (diamondArrowStructure.iInf_le _ .bot)
      (diamondArrowStructure.iInf_le _ .bot)
  · refine diamondArrowStructure.le_iInf fun a ↦ diamondArrowStructure.le_iInf fun b ↦ ?_
    refine diamond_le_iff.mpr ?_
    cases a <;> cases b <;> decide

private theorem diamond_sComb_eq_left :
    diamondArrowStructure.sComb = Diamond4.left := by
  rw [ArrowStructure.sComb_def]
  refine diamondArrowStructure.le_antisymm ?_ ?_
  · refine diamondArrowStructure.le_trans (diamondArrowStructure.iInf_le _ .bot)
      (diamondArrowStructure.le_trans (diamondArrowStructure.iInf_le _ .bot)
        (diamondArrowStructure.iInf_le _ .bot))
  · refine diamondArrowStructure.le_iInf fun a ↦ diamondArrowStructure.le_iInf fun b ↦
      diamondArrowStructure.le_iInf fun c ↦ ?_
    refine diamond_le_iff.mpr ?_
    cases a <;> cases b <;> cases c <;> decide

private theorem diamond_left_le_aComb_aux (x : Diamond4) (B : Set Diamond4)
    (hB : ∀ b ∈ B, ∃ y z : Diamond4, diamondHimp y z = b) :
    Diamond4.leRel .left
      (diamondHimp (sInf ((diamondHimp x) '' B)) (diamondHimp x (sInf B))) = true := by
  have hB_sub : ∀ b ∈ B, b = Diamond4.bot ∨ b = Diamond4.left := by
    intro b hb
    obtain ⟨y, z, rfl⟩ := hB b hb
    exact diamond_himp_cases y z
  change Diamond4.left ≤
    diamondHimp (sInf ((diamondHimp x) '' B)) (diamondHimp x (sInf B))
  by_cases hbot : Diamond4.bot ∈ B
  · have hsB : sInf B = Diamond4.bot := le_antisymm (sInf_le hbot) bot_le
    have himg : ∀ x0 : Diamond4, x0 ≠ .bot → sInf ((diamondHimp x0) '' B) = Diamond4.bot := by
      intro x0 hx0
      refine le_antisymm (sInf_le ⟨.bot, hbot, ?_⟩) bot_le
      cases x0
      · exact (hx0 rfl).elim
      all_goals rfl
    cases x
    · have himg0 : sInf ((diamondHimp .bot) '' B) = Diamond4.left := by
        refine le_antisymm (sInf_le ⟨.bot, hbot, rfl⟩) (le_sInf ?_)
        rintro _ ⟨b, _, rfl⟩
        exact le_rfl
      rw [hsB, himg0]
      decide
    · rw [hsB, himg .left nofun]; decide
    · rw [hsB, himg .right nofun]; decide
    · rw [hsB, himg .top nofun]; decide
  · by_cases hleft : Diamond4.left ∈ B
    · have hB_eq : ∀ b ∈ B, b = Diamond4.left :=
        fun b hb ↦ (hB_sub b hb).resolve_left (fun h ↦ hbot (h ▸ hb))
      have hsB : sInf B = Diamond4.left := by
        refine le_antisymm (sInf_le hleft) (le_sInf fun b hb ↦ ?_)
        rw [hB_eq b hb]
      have himg : sInf ((diamondHimp x) '' B) = Diamond4.left := by
        refine le_antisymm (sInf_le ⟨.left, hleft, ?_⟩) (le_sInf ?_)
        · cases x <;> rfl
        · rintro _ ⟨b, hb, rfl⟩
          rw [hB_eq b hb]
          cases x <;> decide
      rw [hsB, himg]
      cases x <;> decide
    · have hB_empty : B = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦
          (hB_sub b hb).elim (fun h ↦ hbot (h ▸ hb)) (fun h ↦ hleft (h ▸ hb))
      rw [hB_empty, Set.image_empty, sInf_empty]
      cases x <;> decide

private theorem diamond_left_le_aComb :
    diamondArrowStructure.le Diamond4.left diamondArrowStructure.aComb := by
  rw [ArrowStructure.aComb_def]
  refine diamondArrowStructure.le_iInf fun x ↦ diamondArrowStructure.le_iInf fun ⟨B, hB⟩ ↦ ?_
  let x0 : Diamond4 := x
  let B0 : Set Diamond4 := B
  have hs1 : diamondArrowStructure.sInf ((diamondArrowStructure.himp x) '' B) =
      sInf ((diamondHimp x0) '' B0) :=
    diamond_sInf_eq _
  have hs2 : diamondArrowStructure.sInf B = sInf B0 :=
    diamond_sInf_eq B
  have hval :
      diamondArrowStructure.himp
        (diamondArrowStructure.sInf ((diamondArrowStructure.himp x) '' B))
        (diamondArrowStructure.himp x (diamondArrowStructure.sInf B)) =
      diamondHimp (sInf ((diamondHimp x0) '' B0)) (diamondHimp x0 (sInf B0)) :=
    congrArg₂ diamondHimp hs1 (congrArg (diamondHimp x0) hs2)
  refine diamond_le_iff.mpr ?_
  exact Eq.mp (congrArg (fun t ↦ Diamond4.leRel .left t = true) hval.symm)
    (diamond_left_le_aComb_aux x0 B0 hB)

private theorem diamond_ne_bot_of_left_le {x : Diamond4}
    (h : diamondArrowStructure.le .left x) : x ≠ .bot := by
  intro heq
  have h' : Diamond4.leRel .left x = true := diamond_le_iff.mp h
  rw [heq] at h'
  exact absurd h' (by decide)

/-- Arrow algebra on `Diamond4` with separator `{left, right, top} = {x | x ≠ bot}`. -/
@[expose] noncomputable def diamondArrowAlgebra : ArrowAlgebra.{0} where
  toArrowStructure := diamondArrowStructure
  sep := { x : Diamond4 | x ≠ .bot }
  isSeparator' := by
    refine (ArrowStructure.isSeparator_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hle hb
      have ha' : (a : Diamond4) ≠ .bot := ha
      have hb' : (b : Diamond4) = .bot := hb
      have hle' : Diamond4.leRel a b = true := diamond_le_iff.mp hle
      cases a <;> cases b <;>
        first | exact ha' rfl | exact absurd hle' (by decide) | exact absurd hb' nofun
    · intro a b hab ha
      have ha' : (a : Diamond4) ≠ .bot := ha
      have hab' : diamondArrowStructure.himp a b ≠ .bot := hab
      change (b : Diamond4) ≠ .bot
      cases a
      · exact (ha' rfl).elim
      all_goals
        cases b
        · exact (hab' rfl).elim
        all_goals exact nofun
    · change diamondArrowStructure.kComb ≠ .bot
      rw [diamond_kComb_eq_left]
      exact nofun
    · change diamondArrowStructure.sComb ≠ .bot
      rw [diamond_sComb_eq_left]
      exact nofun
    · exact diamond_ne_bot_of_left_le diamond_left_le_aComb

/-- Counterexample showing that for a general arrow algebra, `piUniformSep (Fin 2)` need not be a
separator on the pointwise power `A^(Fin 2)`: on `diamondArrowAlgebra`, `piUniformSep (Fin 2)`
fails modus ponens. -/
theorem not_isSeparator_piUniformSep_diamond :
    ¬ (diamondArrowAlgebra.toArrowStructure.pi (Fin 2)).IsSeparator
      (diamondArrowAlgebra.piUniformSep (Fin 2)) := by
  intro hsep
  obtain ⟨_, hmp, _, _, _⟩ := (ArrowStructure.isSeparator_iff _).mp hsep
  let φ : Fin 2 → Diamond4 := ![.left, .left]
  let ψ : Fin 2 → Diamond4 := ![.left, .right]
  have hφ : φ ∈ diamondArrowAlgebra.piUniformSep (Fin 2) := by
    refine (ArrowAlgebra.mem_piUniformSep_iff diamondArrowAlgebra).mpr ?_
    refine diamond_ne_bot_of_left_le (diamondArrowStructure.le_iInf fun i ↦ ?_)
    exact diamond_le_iff.mpr (by fin_cases i <;> decide)
  have hφψ : (diamondArrowAlgebra.toArrowStructure.pi (Fin 2)).himp φ ψ ∈
      diamondArrowAlgebra.piUniformSep (Fin 2) := by
    refine (ArrowAlgebra.mem_piUniformSep_iff diamondArrowAlgebra).mpr ?_
    refine diamond_ne_bot_of_left_le (diamondArrowStructure.le_iInf fun i ↦ ?_)
    exact diamond_le_iff.mpr (by fin_cases i <;> decide)
  have hψ : ψ ∈ diamondArrowAlgebra.piUniformSep (Fin 2) := hmp hφψ hφ
  have hψ' : diamondArrowAlgebra.iInf ψ ∈ diamondArrowAlgebra.sep :=
    (ArrowAlgebra.mem_piUniformSep_iff diamondArrowAlgebra).mp hψ
  let w : Diamond4 := diamondArrowAlgebra.iInf ψ
  have hle0 : Diamond4.leRel w .left = true :=
    diamond_le_iff.mp (diamondArrowStructure.iInf_le ψ 0)
  have hle1 : Diamond4.leRel w .right = true :=
    diamond_le_iff.mp (diamondArrowStructure.iInf_le ψ 1)
  cases hw : w
  · exact hψ' hw
  · rw [hw] at hle1; exact absurd hle1 (by decide)
  · rw [hw] at hle0; exact absurd hle0 (by decide)
  · rw [hw] at hle0; exact absurd hle0 (by decide)

/-- Non-vacuity witness for nucleus-induced subalgebras: `diamondArrowAlgebra` carries a
nontrivial nucleus `j x = bot → x` whose induced subalgebra has a strictly larger separator than
`A.sep`. -/
theorem exists_isNucleus_nontrivial :
    ∃ (A : ArrowAlgebra.{0}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j),
      Nontrivial (A.subalgebra j hj).carrier ∧ (∃ a : A.carrier, j a ≠ a) ∧
        ∃ x ∈ (A.subalgebra j hj).sep, x ∉ A.sep := by
  let j : diamondArrowAlgebra.carrier → diamondArrowAlgebra.carrier :=
    fun x ↦ diamondArrowStructure.himp .bot x
  have hj : diamondArrowAlgebra.IsNucleus j := isNucleus_const_himp diamondArrowAlgebra .bot
  refine ⟨diamondArrowAlgebra, j, hj, show Nontrivial Diamond4 from inferInstance,
    ⟨.bot, fun h ↦ by cases h⟩, .bot, ?_, ?_⟩
  · refine ArrowAlgebra.mem_nucleusSep_iff.mpr ?_
    change j .bot ≠ .bot
    exact fun h ↦ by cases h
  · change ¬ (Diamond4.bot ≠ .bot)
    exact not_not.mpr rfl

end DiamondCounterexample

end Papers.arxiv_2308_14096
