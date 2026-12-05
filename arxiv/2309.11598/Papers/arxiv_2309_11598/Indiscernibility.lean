module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, James Walsh, "A theory
   satisfying a strong version of Tennenbaum's theorem", arXiv:2309.11598v1,
   https://arxiv.org/abs/2309.11598v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.ExistentialDomination
public import Mathlib.Data.Option.Defs
public import Papers.arxiv_2309_11598.LanguageAndTheory

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# The Indiscernibility Principle, Quantifier Elimination, and Mutual Algebraicity

This module formalizes the indiscernibility principle (`main.tex` lines 463--545), quantifier
elimination for models of `counterexampleTheory`, and mutual algebraicity of `unprimeStructure`
and `M` from Patrick Lutz and James Walsh, *"A theory satisfying a strong version of Tennenbaum's
theorem"* (`arXiv:2309.11598v1`).

## Main declarations

- Syntactic radius and unpriming: `succPredCountTerm`, `succPredCountFormula`, `prenexRadiusL`,
  `unprimeFormulaRaw`, `unprimeStructure`, `unprimeStructure_models`,
  `realize_unprimeFormulaRaw_iff`, `prenexRadiusL'`, `stripExRadius`.
- $r$-distance tables and $r$-types: `anchorVal`, `rDistTable`, `rNhdType`, `rType`, `SameRType`,
  `exists_sameHalfType_witness`, `exists_sameHalfType_snoc`.
- Indiscernibility, quantifier elimination, and mutual algebraicity: `normTerm`,
  `indiscernibility_L`, `indiscernibility_L'`, `NormRType`, `normRDist`, `normRType`,
  `rTypeFormula`, `hasQuantifierElimination_counterexample`, `hasQuantifierElimination_unprime`,
  `isMutuallyAlgebraic_counterexample`, `isMutuallyAlgebraic_unprime`, `isMutuallyAlgebraic_model`.
-/

public section

namespace Papers.arxiv_2309_11598

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language
open scoped FirstOrder

universe u₁ v₁ u₂ v₂

/-! ### 1. Syntactic Radius of Formulas -/

/-- Total occurrences of `S` (`SuccPredFunc.succ`) and `P` (`SuccPredFunc.pred`) in a
`counterexampleLang`-term. -/
@[expose] def succPredCountTerm {α : Type*} : counterexampleLang.Term α → ℕ
  | .var _ | .func .zero _ => 0
  | .func .succ ts | .func .pred ts => 1 + succPredCountTerm (ts 0)

theorem succPredCountTerm_def {α : Type*} (t : counterexampleLang.Term α) :
    succPredCountTerm t = match t with
      | .var _ | .func .zero _ => 0
      | .func .succ ts | .func .pred ts => 1 + succPredCountTerm (ts 0) := by
  cases t with | var _ => rfl | func f _ => cases f <;> rfl
@[simp] theorem succPredCountTerm_var {α : Type*} (a : α) :
    succPredCountTerm (Term.var a : counterexampleLang.Term α) = 0 := by rfl
@[simp] theorem succPredCountTerm_zeroTerm {α : Type*} :
    succPredCountTerm (zeroTerm : counterexampleLang.Term α) = 0 := by rw [zeroTerm_def]; rfl
@[simp] theorem succPredCountTerm_succTerm {α : Type*} (t : counterexampleLang.Term α) :
    succPredCountTerm (succTerm t) = succPredCountTerm t + 1 := by
  rw [succTerm_def]; change 1 + succPredCountTerm t = _; omega
@[simp] theorem succPredCountTerm_predTerm {α : Type*} (t : counterexampleLang.Term α) :
    succPredCountTerm (predTerm t) = succPredCountTerm t + 1 := by
  rw [predTerm_def]; change 1 + succPredCountTerm t = _; omega
@[simp] theorem succPredCountTerm_shiftTerm {α : Type*} (t : counterexampleLang.Term α) (k : ℤ) :
    succPredCountTerm (shiftTerm t k) = succPredCountTerm t + k.natAbs := by
  have hiter (op : counterexampleLang.Term α → counterexampleLang.Term α)
      (hop : ∀ u, succPredCountTerm (op u) = succPredCountTerm u + 1) (n : ℕ) :
      succPredCountTerm ((op^[n]) t) = succPredCountTerm t + n := by
    induction n with | zero => simp | succ n ih => rw [Function.iterate_succ_apply', hop, ih]; omega
  cases k with
  | ofNat _ =>
    rw [Int.ofNat_eq_natCast, shiftTerm_natCast, hiter _ succPredCountTerm_succTerm,
      Int.natAbs_natCast]
  | negSucc _ => rw [shiftTerm_negSucc, hiter _ succPredCountTerm_predTerm, Int.natAbs_negSucc]
@[simp] theorem succPredCountTerm_relabel {α β : Type*} (g : α → β)
    (t : counterexampleLang.Term α) : succPredCountTerm (t.relabel g) = succPredCountTerm t := by
  induction t with | var _ => rfl | func f ts ih => cases f <;> simp [succPredCountTerm, ih]
@[simp] theorem succPredCountTerm_liftAt {α : Type*} {n n' m : ℕ}
    (t : counterexampleLang.Term (α ⊕ Fin n)) :
    succPredCountTerm (t.liftAt n' m) = succPredCountTerm t := succPredCountTerm_relabel _ t

/-- Total occurrences of `S` and `P` across all terms in a `counterexampleLang`-bounded formula. -/
@[expose] def succPredCountFormula {α : Type*} :
    ∀ {k : ℕ}, counterexampleLang.BoundedFormula α k → ℕ
  | _, .falsum => 0 | _, .equal t₁ t₂ => succPredCountTerm t₁ + succPredCountTerm t₂
  | _, .rel .predA ts => succPredCountTerm (ts 0)
  | _, .imp φ₁ φ₂ => succPredCountFormula φ₁ + succPredCountFormula φ₂
  | _, .all ψ => succPredCountFormula ψ
theorem succPredCountFormula_def {α : Type*} {k : ℕ} (φ : counterexampleLang.BoundedFormula α k) :
    succPredCountFormula φ = match k, φ with
      | _, .falsum => 0 | _, .equal t₁ t₂ => succPredCountTerm t₁ + succPredCountTerm t₂
      | _, .rel .predA ts => succPredCountTerm (ts 0)
      | _, .imp φ₁ φ₂ => succPredCountFormula φ₁ + succPredCountFormula φ₂
      | _, .all ψ => succPredCountFormula ψ := by
  cases φ with | falsum | equal _ _ | imp _ _ | all _ => rfl | rel R _ => cases R; rfl
@[simp] theorem succPredCountFormula_falsum {α : Type*} {k : ℕ} :
    succPredCountFormula (.falsum : counterexampleLang.BoundedFormula α k) = 0 := by rfl
@[simp] theorem succPredCountFormula_bot {α : Type*} {k : ℕ} :
    succPredCountFormula (⊥ : counterexampleLang.BoundedFormula α k) = 0 := by rfl
@[simp] theorem succPredCountFormula_top {α : Type*} {k : ℕ} :
    succPredCountFormula (⊤ : counterexampleLang.BoundedFormula α k) = 0 := by rfl
@[simp] theorem succPredCountFormula_equal {α : Type*} {k : ℕ}
    (t₁ t₂ : counterexampleLang.Term (α ⊕ Fin k)) :
    succPredCountFormula (.equal t₁ t₂) = succPredCountTerm t₁ + succPredCountTerm t₂ := by rfl
@[simp] theorem succPredCountFormula_bdEqual {α : Type*} {k : ℕ}
    (t₁ t₂ : counterexampleLang.Term (α ⊕ Fin k)) :
    succPredCountFormula (t₁ =' t₂) = succPredCountTerm t₁ + succPredCountTerm t₂ := by rfl
@[simp] theorem succPredCountFormula_rel {α : Type*} {k : ℕ}
    (ts : Fin 1 → counterexampleLang.Term (α ⊕ Fin k)) :
    succPredCountFormula (.rel CounterexampleRel.predA ts) = succPredCountTerm (ts 0) := by rfl
@[simp] theorem succPredCountFormula_atomA {α : Type*} {k : ℕ}
    (t : counterexampleLang.Term (α ⊕ Fin k)) :
    succPredCountFormula (atomA t) = succPredCountTerm t := by rw [atomA_def]; rfl
@[simp] theorem succPredCountFormula_imp {α : Type*} {k : ℕ}
    (φ₁ φ₂ : counterexampleLang.BoundedFormula α k) :
    succPredCountFormula (φ₁ ⟹ φ₂) = succPredCountFormula φ₁ + succPredCountFormula φ₂ := by rfl
@[simp] theorem succPredCountFormula_not {α : Type*} {k : ℕ}
    (φ : counterexampleLang.BoundedFormula α k) :
    succPredCountFormula (∼φ) = succPredCountFormula φ := by
  change succPredCountFormula (φ.imp ⊥) = _; simp
@[simp] theorem succPredCountFormula_all {α : Type*} {k : ℕ}
    (ψ : counterexampleLang.BoundedFormula α (k + 1)) :
    succPredCountFormula ψ.all = succPredCountFormula ψ := by rfl

private lemma succPredCountFormula_mapTermRel {α β : Type*} {g : ℕ → ℕ}
    (ft : ∀ n, counterexampleLang.Term (α ⊕ Fin n) → counterexampleLang.Term (β ⊕ Fin (g n)))
    (hft : ∀ n t, succPredCountTerm (ft n t) = succPredCountTerm t)
    (h : ∀ n, counterexampleLang.BoundedFormula β (g (n + 1)) →
      counterexampleLang.BoundedFormula β (g n + 1))
    (hh : ∀ n ψ, succPredCountFormula (h n ψ) = succPredCountFormula ψ) :
    ∀ {k : ℕ} (φ : counterexampleLang.BoundedFormula α k),
      succPredCountFormula (φ.mapTermRel ft (fun _ ↦ id) h) = succPredCountFormula φ
  | _, .falsum => rfl | _, .equal _ _ => by simp [BoundedFormula.mapTermRel, hft]
  | _, .rel R ts => by cases R; exact hft _ (ts 0)
  | _, .imp φ₁ φ₂ => by simp [BoundedFormula.mapTermRel,
      succPredCountFormula_mapTermRel ft hft h hh φ₁,
      succPredCountFormula_mapTermRel ft hft h hh φ₂]
  | _, .all ψ => by
    simp [BoundedFormula.mapTermRel, hh, succPredCountFormula_mapTermRel ft hft h hh ψ]
@[simp] theorem succPredCountFormula_castLE {α : Type*} {m n : ℕ} (h : m ≤ n)
    (φ : counterexampleLang.BoundedFormula α m) :
    succPredCountFormula (φ.castLE h) = succPredCountFormula φ := by
  induction φ generalizing n with
  | falsum => rfl | equal => simp | rel R _ => cases R; simp
  | imp _ _ ih₁ ih₂ => simp [ih₁ h, ih₂ h] | all _ ih => simp [ih (Nat.succ_le_succ h)]
@[simp] theorem succPredCountFormula_relabel {α β : Type*} {n k : ℕ} (g : α → β ⊕ Fin n)
    (φ : counterexampleLang.BoundedFormula α k) :
    succPredCountFormula (φ.relabel g) = succPredCountFormula φ :=
  succPredCountFormula_mapTermRel _ (fun _ _ ↦ succPredCountTerm_relabel _ _) _
    (fun _ _ ↦ succPredCountFormula_castLE _ _) φ
@[simp] theorem succPredCountFormula_liftAt {α : Type*} {n n' m : ℕ}
    (φ : counterexampleLang.BoundedFormula α n) :
    succPredCountFormula (φ.liftAt n' m) = succPredCountFormula φ :=
  succPredCountFormula_mapTermRel _ (fun _ _ ↦ succPredCountTerm_liftAt _) _
    (fun _ _ ↦ succPredCountFormula_castLE _ _) φ

/-- Prenex radius $\mathrm{rad}(\phi)$ of a `counterexampleLang`-bounded formula:
$2 \cdot \mathrm{rad}(\psi)$ under $\forall$ or $\exists$, and `succPredCountFormula φ`
otherwise. -/
@[expose] def prenexRadiusL {α : Type*} : ∀ {k : ℕ}, counterexampleLang.BoundedFormula α k → ℕ
  | _, .all ψ | _, .imp (.all (.imp ψ .falsum)) .falsum => 2 * prenexRadiusL ψ
  | _, φ => succPredCountFormula φ
theorem prenexRadiusL_def {α : Type*} {k : ℕ} (φ : counterexampleLang.BoundedFormula α k) :
    prenexRadiusL φ = match k, φ with
      | _, .all ψ | _, .imp (.all (.imp ψ .falsum)) .falsum => 2 * prenexRadiusL ψ
      | _, φ => succPredCountFormula φ := by
  cases φ with
  | falsum | equal _ _ | rel _ _ | all _ => rfl
  | imp φ₁ φ₂ => cases φ₁ with
    | all θ => cases θ with | imp _ θ₂ => cases θ₂ <;> cases φ₂ <;> rfl | _ => rfl
    | _ => rfl
@[simp] theorem prenexRadiusL_all {α : Type*} {k : ℕ}
    (ψ : counterexampleLang.BoundedFormula α (k + 1)) :
    prenexRadiusL ψ.all = 2 * prenexRadiusL ψ := by rfl
@[simp] theorem prenexRadiusL_ex {α : Type*} {k : ℕ}
    (ψ : counterexampleLang.BoundedFormula α (k + 1)) :
    prenexRadiusL ψ.ex = 2 * prenexRadiusL ψ := by rfl

/-- On any quantifier-free `counterexampleLang`-formula, `prenexRadiusL` equals
`succPredCountFormula`. -/
theorem prenexRadiusL_of_isQF {α : Type*} {k : ℕ}
    {φ : counterexampleLang.BoundedFormula α k} (hφ : φ.IsQF) :
    prenexRadiusL φ = succPredCountFormula φ := by
  cases φ with
  | falsum | equal _ _ | rel _ _ => rfl
  | all ψ => exact (BoundedFormula.not_all_isQF ψ hφ).elim
  | imp φ₁ _ => cases φ₁ with
    | all θ => exfalso; cases hφ with
      | of_isAtomic hA => cases hA | imp hφ₁ _ => exact BoundedFormula.not_all_isQF θ hφ₁
    | _ => rfl

/-- Existential prefix stripping multiplies `prenexRadiusL` by `2 ^ m`. -/
theorem prenexRadiusL_exs {α : Type*} : ∀ {m : ℕ} (θ : counterexampleLang.BoundedFormula α m),
    prenexRadiusL θ.exs = 2 ^ m * prenexRadiusL θ
  | 0, θ => by simp [BoundedFormula.exs]
  | _ + 1, θ => by rw [BoundedFormula.exs, prenexRadiusL_exs θ.ex, prenexRadiusL_ex]; ring

section UnprimedSyntax
variable {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
variable {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''} {T' : L'.Theory} {T'' : L''.Theory}
variable (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
variable (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'')

/-- Translation $\phi^{\mathcal{L}' \to \mathcal{L}}$ of an `L'`-bounded formula into
`counterexampleLang` along a common definitional extension with `counterexampleTheory`. -/
noncomputable def unprimeFormulaRaw {α : Type*} {k : ℕ} (φ : L'.BoundedFormula α k) :
    counterexampleLang.BoundedFormula α k := Theory.translatedFormula h₂ h₁ φ
theorem unprimeFormulaRaw_def {α : Type*} {k : ℕ} (φ : L'.BoundedFormula α k) :
    unprimeFormulaRaw h₁ h₂ φ = Theory.translatedFormula h₂ h₁ φ := by rfl

/-- The unprimed `counterexampleLang`-structure $M^{\mathcal{L}' \to \mathcal{L}}$ on a
nonempty model `M ⊨ T'`. -/
@[instance_reducible] noncomputable def unprimeStructure (M : Type*) [L'.Structure M] [M ⊨ T']
    [Nonempty M] : counterexampleLang.Structure M := Theory.translatedStructure h₁ h₂ M
theorem unprimeStructure_def (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] :
    unprimeStructure h₁ h₂ M = Theory.translatedStructure h₁ h₂ M := by rfl

/-- For any nonempty model `M ⊨ T'`, `unprimeStructure h₁ h₂ M` models `counterexampleTheory`. -/
theorem unprimeStructure_models (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] :
    @Theory.Model counterexampleLang M (unprimeStructure h₁ h₂ M) counterexampleTheory :=
  Theory.translatedStructure_models h₁ h₂ M

/-- Realization of `unprimeFormulaRaw h₁ h₂ φ` in `unprimeStructure h₁ h₂ M` agrees with
realization of `φ` in `M`. -/
theorem realize_unprimeFormulaRaw_iff (M : Type*) [instM : L'.Structure M] [M ⊨ T'] [Nonempty M]
    {α : Type*} {k : ℕ} (φ : L'.BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    @BoundedFormula.Realize counterexampleLang M (unprimeStructure h₁ h₂ M) _ _
      (unprimeFormulaRaw h₁ h₂ φ) v xs ↔ φ.Realize v xs := by
  let S₁ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have hMT₁ := unprimeStructure_models h₁ h₂ M
  have hrt : @Theory.translatedStructure L' counterexampleLang L'' ι₂ ι₁ T'
      counterexampleTheory T'' h₂ h₁ M S₁ hMT₁ _ = instM :=
    Theory.translatedStructure_roundTrip h₁ h₂ M
  have htr := @Theory.realize_translatedFormula_iff L' counterexampleLang L'' ι₂ ι₁ T'
    counterexampleTheory T'' h₂ h₁ M S₁ hMT₁ _ α k φ v xs
  rwa [hrt] at htr

/-- Prenex radius $\mathrm{rad}(\phi)$ of an `L'`-bounded formula relative to a definitional
equivalence `(h₁, h₂)` with `counterexampleTheory`. -/
@[expose] noncomputable def prenexRadiusL' {α : Type*} : ∀ {k : ℕ}, L'.BoundedFormula α k → ℕ
  | _, .all ψ | _, .imp (.all (.imp ψ .falsum)) .falsum => 2 * prenexRadiusL' ψ
  | _, φ => prenexRadiusL (unprimeFormulaRaw h₁ h₂ φ).toPrenex
theorem prenexRadiusL'_def {α : Type*} {k : ℕ} (φ : L'.BoundedFormula α k) :
    prenexRadiusL' h₁ h₂ φ = match k, φ with
      | _, .all ψ | _, .imp (.all (.imp ψ .falsum)) .falsum => 2 * prenexRadiusL' h₁ h₂ ψ
      | _, φ => prenexRadiusL (unprimeFormulaRaw h₁ h₂ φ).toPrenex := by
  cases φ with
  | falsum | equal _ _ | rel _ _ | all _ => rfl
  | imp φ₁ φ₂ => cases φ₁ with
    | all θ => cases θ with | imp _ θ₂ => cases θ₂ <;> cases φ₂ <;> rfl | _ => rfl
    | _ => rfl
@[simp] theorem prenexRadiusL'_all {α : Type*} {k : ℕ} (ψ : L'.BoundedFormula α (k + 1)) :
    prenexRadiusL' h₁ h₂ ψ.all = 2 * prenexRadiusL' h₁ h₂ ψ := by rfl
@[simp] theorem prenexRadiusL'_ex {α : Type*} {k : ℕ} (ψ : L'.BoundedFormula α (k + 1)) :
    prenexRadiusL' h₁ h₂ ψ.ex = 2 * prenexRadiusL' h₁ h₂ ψ := by rfl

/-- On any quantifier-free `L'`-formula, `prenexRadiusL'` equals the `counterexampleLang`-radius
of `(unprimeFormulaRaw h₁ h₂ φ).toPrenex`. -/
theorem prenexRadiusL'_of_isQF {α : Type*} {k : ℕ} {φ : L'.BoundedFormula α k} (hφ : φ.IsQF) :
    prenexRadiusL' h₁ h₂ φ = prenexRadiusL (unprimeFormulaRaw h₁ h₂ φ).toPrenex := by
  cases φ with
  | falsum | equal _ _ | rel _ _ => rfl
  | all ψ => exact (BoundedFormula.not_all_isQF ψ hφ).elim
  | imp φ₁ _ => cases φ₁ with
    | all θ => exfalso; cases hφ with
      | of_isAtomic hA => cases hA | imp hφ₁ _ => exact BoundedFormula.not_all_isQF θ hφ₁
    | _ => rfl

/-- Stripping `m` existential quantifiers via `.exs` scales `prenexRadiusL'` by `2 ^ m`. -/
theorem stripExRadius {α : Type*} : ∀ {m : ℕ} (θ : L'.BoundedFormula α m),
    prenexRadiusL' h₁ h₂ θ.exs = 2 ^ m * prenexRadiusL' h₁ h₂ θ
  | 0, θ => by simp [BoundedFormula.exs]
  | _ + 1, θ => by rw [BoundedFormula.exs, stripExRadius θ.ex, prenexRadiusL'_ex]; ring
end UnprimedSyntax

/-- Existential closure `.exs` preserves prenex normal form. -/
theorem isPrenex_exs {L : Language.{u₁, v₁}} {α : Type*} :
    ∀ {m : ℕ} {φ : L.BoundedFormula α m}, φ.IsPrenex → φ.exs.IsPrenex
  | 0, _, hφ => hφ | _ + 1, _, hφ => by rw [BoundedFormula.exs]; exact isPrenex_exs hφ.ex

/-- The existential closure `φ.exs` of any quantifier-free formula `φ` is in prenex normal form. -/
theorem isPrenex_exs_of_isQF {L : Language.{u₁, v₁}} {α : Type*} {m : ℕ}
    {φ : L.BoundedFormula α m} (hφ : φ.IsQF) : φ.exs.IsPrenex := isPrenex_exs hφ.isPrenex

/-- Relabeling `ψ : L.Formula (α ⊕ Fin m)` by `_root_.id` to `L.BoundedFormula α m` preserves
quantifier-freeness. -/
theorem isQF_relabel_id {L : Language.{u₁, v₁}} {α : Type*} {m : ℕ}
    {ψ : L.Formula (α ⊕ Fin m)} (hψ : ψ.IsQF) :
    (BoundedFormula.relabel (_root_.id : α ⊕ Fin m → α ⊕ Fin m) ψ :
      L.BoundedFormula α m).IsQF := hψ.relabel _

/-- Realization of `(BoundedFormula.relabel _root_.id ψ).exs` agrees with
`∃ xs : Fin m → M, ψ.Realize (Sum.elim v xs)`. -/
theorem realize_relabel_id_exs {L : Language.{u₁, v₁}} {M : Type*} [L.Structure M]
    {α : Type*} {m : ℕ} (ψ : L.Formula (α ⊕ Fin m)) (v : α → M) :
    ((BoundedFormula.relabel (_root_.id : α ⊕ Fin m → α ⊕ Fin m) ψ :
      L.BoundedFormula α m).exs).Realize v ↔ ∃ xs : Fin m → M, ψ.Realize (Sum.elim v xs) := by
  rw [BoundedFormula.realize_exs]; refine exists_congr fun xs ↦ ?_
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  have h1 : Sum.elim v (xs ∘ Fin.castAdd 0) ∘ _root_.id = Sum.elim v xs := by
    ext x; rcases x with _ | _ <;> rfl
  rw [h1, Subsingleton.elim (xs ∘ Fin.natAdd m) (default : Fin 0 → M)]

/-! ### 2. `r`-Distance Tables, `r`-Neighborhood Types, and `r`-Types -/

/-- Anchor valuation extending a tuple `a : ι → M` by sending `none` to `zeroElem M`. -/
def anchorVal (M : Type*) [counterexampleLang.Structure M] {ι : Type*} (a : ι → M) :
    Option ι → M | none => zeroElem M | some i => a i
theorem anchorVal_def (M : Type*) [counterexampleLang.Structure M] {ι : Type*} (a : ι → M)
    (o : Option ι) : anchorVal M a o = match o with | none => zeroElem M | some i => a i := by rfl
@[simp] theorem anchorVal_none (M : Type*) [counterexampleLang.Structure M] {ι : Type*}
    (a : ι → M) : anchorVal M a none = zeroElem M := by rfl
@[simp] theorem anchorVal_some (M : Type*) [counterexampleLang.Structure M] {ι : Type*}
    (a : ι → M) (i : ι) : anchorVal M a (some i) = a i := by rfl
theorem anchorVal_comp (M : Type*) [counterexampleLang.Structure M] {ι ι' : Type*}
    (a : ι → M) (f : ι' → ι) (o : Option ι') :
    anchorVal M (a ∘ f) o = anchorVal M a (o.map f) := by cases o <;> rfl

/-- The $r$-distance table of `a : ι → M`: signed distance from `anchorVal M a i` to
`anchorVal M a j` when their chain distance is at most `r`, and `⊤` otherwise. -/
noncomputable def rDistTable (M : Type*) [counterexampleLang.Structure M] (r : ℕ)
    {ι : Type*} (a : ι → M) (i j : Option ι) : WithTop ℤ :=
  @ite (WithTop ℤ) (chainDist M (anchorVal M a i) (anchorVal M a j) ≤ (r : ℕ∞))
    (Classical.propDecidable _) (chainSignedDist M (anchorVal M a i) (anchorVal M a j)) ⊤
theorem rDistTable_def (M : Type*) [counterexampleLang.Structure M] (r : ℕ)
    {ι : Type*} (a : ι → M) (i j : Option ι) :
    rDistTable M r a i j =
      @ite (WithTop ℤ) (chainDist M (anchorVal M a i) (anchorVal M a j) ≤ (r : ℕ∞))
        (Classical.propDecidable _) (chainSignedDist M (anchorVal M a i) (anchorVal M a j)) ⊤ := by
          rfl
theorem rDistTable_eq_coe_iff {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r : ℕ} {ι : Type*} {a : ι → M} {i j : Option ι} {k : ℤ} :
    rDistTable M r a i j = (k : WithTop ℤ) ↔
      k.natAbs ≤ r ∧ intShift M k (anchorVal M a i) = anchorVal M a j := by
  rw [rDistTable_def]; refine ⟨fun h ↦ ?_, fun ⟨hkr, hsh⟩ ↦ ?_⟩
  · split_ifs at h with hle
    · rw [chainSignedDist_eq_coe_iff] at h
      rw [← h, chainDist_intShift_right, Nat.cast_le] at hle; exact ⟨hle, h⟩
    · exact False.elim (WithTop.top_ne_coe h)
  · rw [ite_eq_left (chainDist_le_coe_iff.mpr ⟨k, hkr, hsh⟩), chainSignedDist_eq_coe_iff]; exact hsh
theorem rDistTable_eq_top_iff {M : Type*} [counterexampleLang.Structure M]
    {r : ℕ} {ι : Type*} {a : ι → M} {i j : Option ι} :
    rDistTable M r a i j = ⊤ ↔ (r : ℕ∞) < chainDist M (anchorVal M a i) (anchorVal M a j) := by
  rw [rDistTable_def]; split_ifs with hle
  · exact ⟨fun htop ↦ absurd (top_le_iff.mp (chainDist_eq_top_iff.mpr htop ▸ hle))
      (ENat.natCast_ne_top r), fun hlt ↦ absurd hle (not_le_of_gt hlt)⟩
  · exact ⟨fun _ ↦ lt_of_not_ge hle, fun _ ↦ rfl⟩
theorem rDistTable_eq_top_iff_forall {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r : ℕ} {ι : Type*} {a : ι → M} {i j : Option ι} :
    rDistTable M r a i j = ⊤ ↔
      ∀ k : ℤ, k.natAbs ≤ r → intShift M k (anchorVal M a i) ≠ anchorVal M a j := by
  rw [rDistTable_eq_top_iff, not_le.symm, chainDist_le_coe_iff]; push Not; exact Iff.rfl
@[simp] theorem rDistTable_self {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (r : ℕ) {ι : Type*} (a : ι → M) (i : Option ι) :
    rDistTable M r a i i = ((0 : ℤ) : WithTop ℤ) :=
  rDistTable_eq_coe_iff.mpr ⟨Nat.zero_le r, intShift_zero M _⟩
theorem rDistTable_mono {M : Type*} [counterexampleLang.Structure M] {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) {ι : Type*} {a b : ι → M} (h : rDistTable M r₂ a = rDistTable M r₂ b) :
    rDistTable M r₁ a = rDistTable M r₁ b := by
  funext i j; have hij := congrArg (fun t ↦ t i j) h; rw [rDistTable_def, rDistTable_def] at hij ⊢
  have hle : (r₁ : ℕ∞) ≤ (r₂ : ℕ∞) := Nat.cast_le.mpr hr
  split_ifs at hij
  · have hcd : chainDist M (anchorVal M a i) (anchorVal M a j) =
        chainDist M (anchorVal M b i) (anchorVal M b j) := by rw [chainDist_def, chainDist_def, hij]
    simp only [hcd, hij]; convert rfl
  · rename_i ha₂ _
    exact absurd (top_le_iff.mp (chainDist_eq_top_iff.mpr hij ▸ ha₂)) (ENat.natCast_ne_top r₂)
  · rename_i _ hb₂
    exact absurd (top_le_iff.mp (chainDist_eq_top_iff.mpr hij.symm ▸ hb₂)) (ENat.natCast_ne_top r₂)
  · rename_i ha₂ hb₂
    have ha₁ : ¬ chainDist M (anchorVal M a i) (anchorVal M a j) ≤ ↑r₁ :=
      fun hx ↦ ha₂ (hx.trans hle)
    have hb₁ : ¬ chainDist M (anchorVal M b i) (anchorVal M b j) ≤ ↑r₁ :=
      fun hx ↦ hb₂ (hx.trans hle)
    simp only [ha₁, hb₁, ↓reduceIte]
theorem rDistTable_comp {M : Type*} [counterexampleLang.Structure M] (r : ℕ)
    {ι ι' : Type*} (a : ι → M) (f : ι' → ι) (i j : Option ι') :
    rDistTable M r (a ∘ f) i j = rDistTable M r a (i.map f) (j.map f) := by
  rw [rDistTable_def, rDistTable_def]; simp_rw [anchorVal_comp]; convert rfl

/-- The $r$-neighborhood type of $a \in M$: the Boolean vector recording `relA M (intShift M k a)`
for $k = -r, \ldots, r$, indexed by `Fin (2 * r + 1)`. -/
noncomputable def rNhdType (M : Type*) [counterexampleLang.Structure M] (r : ℕ) (a : M)
    (j : Fin (2 * r + 1)) : Bool :=
  @decide (relA M (intShift M ((j : ℤ) - (r : ℤ)) a)) (Classical.propDecidable _)
theorem rNhdType_def (M : Type*) [counterexampleLang.Structure M] (r : ℕ) (a : M)
    (j : Fin (2 * r + 1)) : rNhdType M r a j =
      @decide (relA M (intShift M ((j : ℤ) - (r : ℤ)) a)) (Classical.propDecidable _) := by rfl
@[simp] theorem rNhdType_eq_true_iff {M : Type*} [counterexampleLang.Structure M] {r : ℕ}
    {a : M} {j : Fin (2 * r + 1)} :
    rNhdType M r a j = true ↔ relA M (intShift M ((j : ℤ) - (r : ℤ)) a) :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Characterization of equality of `rNhdType` across all shifts `k : ℤ` with `k.natAbs ≤ r`. -/
theorem rNhdType_eq_iff {M : Type*} [counterexampleLang.Structure M] {r : ℕ} {a b : M} :
    rNhdType M r a = rNhdType M r b ↔
      ∀ k : ℤ, k.natAbs ≤ r → (relA M (intShift M k a) ↔ relA M (intShift M k b)) := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
  · let j : Fin (2 * r + 1) := ⟨(k + (r : ℤ)).toNat, by omega⟩
    have hj : (j : ℤ) - (r : ℤ) = k := by simp [j]; omega
    have hj_eq := congrArg (fun f ↦ f j = true) h
    simp only [rNhdType_eq_true_iff, hj] at hj_eq; exact eq_iff_iff.mp hj_eq
  · rw [Bool.eq_iff_iff, rNhdType_eq_true_iff, rNhdType_eq_true_iff]
    exact h ((j : ℤ) - (r : ℤ)) (by omega)
theorem rNhdType_mono {M : Type*} [counterexampleLang.Structure M] {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) {a b : M} (h : rNhdType M r₂ a = rNhdType M r₂ b) :
    rNhdType M r₁ a = rNhdType M r₁ b :=
  rNhdType_eq_iff.mpr fun k hk ↦ (rNhdType_eq_iff.mp h) k (hk.trans hr)

/-- Shifting by `k` with `k.natAbs ≤ r₁` preserves `r₂`-neighborhood agreement when the original
elements agree on `(r₁ + r₂)`-neighborhoods. -/
theorem rNhdType_intShift_eq_of_eq {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r₁ r₂ : ℕ} {a b : M}
    (h : rNhdType M (r₁ + r₂) a = rNhdType M (r₁ + r₂) b) {k : ℤ} (hk : k.natAbs ≤ r₁) :
    rNhdType M r₂ (intShift M k a) = rNhdType M r₂ (intShift M k b) := by
  rw [rNhdType_eq_iff] at h ⊢; intro k' hk'
  rw [← intShift_add, ← intShift_add]; exact h (k' + k) (by omega)

/-- The bundled $r$-type of `a : ι → M`, pairing its $r$-distance table and coordinate
$r$-neighborhood types. -/
noncomputable def rType (M : Type*) [counterexampleLang.Structure M] (r : ℕ) {ι : Type*}
    (a : ι → M) : (Option ι → Option ι → WithTop ℤ) × (ι → Fin (2 * r + 1) → Bool) :=
  (rDistTable M r a, fun i ↦ rNhdType M r (a i))
theorem rType_def (M : Type*) [counterexampleLang.Structure M] (r : ℕ) {ι : Type*}
    (a : ι → M) : rType M r a = (rDistTable M r a, fun i ↦ rNhdType M r (a i)) := by rfl

/-- Equality of $r$-types of two tuples `a b : ι → M` in `M`. -/
def SameRType (M : Type*) [counterexampleLang.Structure M] (r : ℕ) {ι : Type*}
    (a b : ι → M) : Prop :=
  rDistTable M r a = rDistTable M r b ∧ ∀ i : ι, rNhdType M r (a i) = rNhdType M r (b i)
theorem sameRType_def (M : Type*) [counterexampleLang.Structure M] (r : ℕ) {ι : Type*}
    (a b : ι → M) : SameRType M r a b =
      (rDistTable M r a = rDistTable M r b ∧ ∀ i : ι, rNhdType M r (a i) = rNhdType M r (b i)) := by
  rfl
@[simp] theorem sameRType_iff {M : Type*} [counterexampleLang.Structure M] {r : ℕ}
    {ι : Type*} {a b : ι → M} : SameRType M r a b ↔
      rDistTable M r a = rDistTable M r b ∧ ∀ i : ι, rNhdType M r (a i) = rNhdType M r (b i) :=
  Iff.rfl
theorem sameRType_iff_rType_eq {M : Type*} [counterexampleLang.Structure M] {r : ℕ}
    {ι : Type*} {a b : ι → M} : SameRType M r a b ↔ rType M r a = rType M r b := by
  rw [sameRType_iff, rType_def, rType_def, Prod.mk.injEq, and_congr_right fun _ ↦ funext_iff]

namespace SameRType
theorem refl {M : Type*} [counterexampleLang.Structure M] (r : ℕ) {ι : Type*} (a : ι → M) :
    SameRType M r a a := ⟨rfl, fun _ ↦ rfl⟩
theorem symm {M : Type*} [counterexampleLang.Structure M] {r : ℕ} {ι : Type*} {a b : ι → M}
    (h : SameRType M r a b) : SameRType M r b a := ⟨h.1.symm, fun i ↦ (h.2 i).symm⟩
theorem trans {M : Type*} [counterexampleLang.Structure M] {r : ℕ} {ι : Type*} {a b c : ι → M}
    (hab : SameRType M r a b) (hbc : SameRType M r b c) : SameRType M r a c :=
  ⟨hab.1.trans hbc.1, fun i ↦ (hab.2 i).trans (hbc.2 i)⟩
theorem mono {M : Type*} [counterexampleLang.Structure M] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {ι : Type*} {a b : ι → M} (h : SameRType M r₂ a b) : SameRType M r₁ a b :=
  ⟨rDistTable_mono hr h.1, fun i ↦ rNhdType_mono hr (h.2 i)⟩
theorem comp {M : Type*} [counterexampleLang.Structure M] {r : ℕ} {ι ι' : Type*} (f : ι' → ι)
    {a b : ι → M} (h : SameRType M r a b) : SameRType M r (a ∘ f) (b ∘ f) :=
  ⟨funext fun _ ↦ funext fun _ ↦ by rw [rDistTable_comp, rDistTable_comp, h.1], fun i ↦ h.2 (f i)⟩
theorem rNhdType_anchorVal {M : Type*} [counterexampleLang.Structure M] {r : ℕ} {ι : Type*}
    {a b : ι → M} (h : SameRType M r a b) :
    ∀ o : Option ι, rNhdType M r (anchorVal M a o) = rNhdType M r (anchorVal M b o)
  | none => by rw [anchorVal_none, anchorVal_none] | some i => h.2 i
end SameRType

private def optLift {ι : Type*} : Option ι → Option (Option ι)
  | none => none | some i => some (some i)
@[simp] private lemma anchorVal_optLift {M : Type*} [counterexampleLang.Structure M] {ι : Type*}
    (c : M) (a : ι → M) (u : Option ι) :
    anchorVal M (Option.elim' c a) (optLift u) = anchorVal M a u := by cases u <;> rfl
@[simp] private lemma anchorVal_some_none {M : Type*} [counterexampleLang.Structure M] {ι : Type*}
    (c : M) (a : ι → M) : anchorVal M (Option.elim' c a) (some none) = c := rfl
private lemma rDistTable_optLift {M : Type*} [counterexampleLang.Structure M] (r : ℕ)
    {ι : Type*} (c : M) (a : ι → M) (p₀ q₀ : Option ι) :
    rDistTable M r (Option.elim' c a) (optLift p₀) (optLift q₀) = rDistTable M r a p₀ q₀ := by
  rw [rDistTable_def, rDistTable_def, anchorVal_optLift, anchorVal_optLift]
private lemma option_optLift_cases {ι : Type*} : ∀ p : Option (Option ι),
    p = some none ∨ ∃ p₀ : Option ι, p = optLift p₀
  | none => Or.inr ⟨none, rfl⟩ | some none => Or.inl rfl | some (some i) => Or.inr ⟨some i, rfl⟩

/-- If `a` and `b` have the same `r`-type, while `c` and `d` lie at distance `> r` from `0` and
all coordinates of `a` and `b` respectively and have the same `r`-neighborhood type, then
`Option.elim' c a` and `Option.elim' d b` have the same `r`-type. -/
theorem sameRType_optionElim_of_far {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r : ℕ} {ι : Type*} {a b : ι → M} (hab : SameRType M r a b)
    {c d : M} (hc : ∀ u₀ : Option ι, (r : ℕ∞) < chainDist M (anchorVal M a u₀) c)
    (hd : ∀ u₀ : Option ι, (r : ℕ∞) < chainDist M (anchorVal M b u₀) d)
    (hnhd : rNhdType M r c = rNhdType M r d) :
    SameRType M r (Option.elim' c a) (Option.elim' d b) := by
  refine ⟨funext fun p ↦ funext fun q ↦ ?_, fun o ↦ ?_⟩
  · rcases option_optLift_cases p with rfl | ⟨p₀, rfl⟩ <;>
      rcases option_optLift_cases q with rfl | ⟨q₀, rfl⟩
    · simp only [rDistTable_self]
    · rw [rDistTable_eq_top_iff.mpr (by simpa [chainDist_comm c] using hc q₀),
        rDistTable_eq_top_iff.mpr (by simpa [chainDist_comm d] using hd q₀)]
    · rw [rDistTable_eq_top_iff.mpr (by simpa using hc p₀),
        rDistTable_eq_top_iff.mpr (by simpa using hd p₀)]
    · rw [rDistTable_optLift, rDistTable_optLift, hab.1]
  · cases o with | none => exact hnhd | some i => exact hab.2 i

private lemma shift_sub_iff {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {k₁ k₂ : ℤ} {x₁ x₂ : M} :
    intShift M k₁ x₁ = intShift M k₂ x₂ ↔ intShift M (k₁ - k₂) x₁ = x₂ :=
  ⟨fun h ↦ by rw [sub_eq_add_neg, add_comm, intShift_add, h, intShift_neg_cancel],
   fun h ↦ by rw [← h, ← intShift_add, show k₂ + (k₁ - k₂) = k₁ by omega]⟩
private lemma sumElim_default_eq {α β : Type*} (u : α → β) :
    Sum.elim u (default : Fin 0 → β) = u ∘ Sum.elim _root_.id Fin.elim0 := by
  ext x; rcases x with _ | j <;> [rfl; exact j.elim0]

/-- Core witness-extension lemma: if `a, b : ι → M` (`[Finite ι]`) have the same `(2 * r)`-type
and `c : M`, there exists `d : M` such that `Option.elim' c a` and `Option.elim' d b` have the
same `r`-type. -/
theorem exists_sameHalfType_witness {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r : ℕ} {ι : Type*} [Finite ι] {a b : ι → M}
    (h : SameRType M (2 * r) a b) (c : M) :
    ∃ d : M, SameRType M r (Option.elim' c a) (Option.elim' d b) := by
  classical
  by_cases hnear : ∃ u₀ : Option ι, chainDist M (anchorVal M a u₀) c ≤ (r : ℕ∞)
  · obtain ⟨u₀, hu₀⟩ := hnear; obtain ⟨k, hkr, hk_eq⟩ := chainDist_le_coe_iff.mp hu₀
    let d : M := intShift M k (anchorVal M b u₀)
    refine ⟨d, funext fun p ↦ funext fun q ↦ ?_, fun o ↦ ?_⟩
    · have hpair (p₀ : Option ι) (m : ℤ) (hmr : m.natAbs ≤ r) :
          intShift M m (anchorVal M a p₀) = c ↔ intShift M m (anchorVal M b p₀) = d := by
        have hiff (g : ι → M) : intShift M m (anchorVal M g p₀) = intShift M k (anchorVal M g u₀) ↔
            rDistTable M (2 * r) g p₀ u₀ = (((m - k : ℤ) : WithTop ℤ)) := by
          rw [shift_sub_iff, rDistTable_eq_coe_iff, and_iff_right (by omega)]
        change intShift M m (anchorVal M a p₀) = c ↔
          intShift M m (anchorVal M b p₀) = intShift M k (anchorVal M b u₀)
        rw [← hk_eq, hiff a, hiff b, h.1]
      have hdist_eq (u v : Option (Option ι))
          (heqv : ∀ m : ℤ, m.natAbs ≤ r →
            (intShift M m (anchorVal M (Option.elim' c a) u) = anchorVal M (Option.elim' c a) v ↔
            intShift M m (anchorVal M (Option.elim' d b) u) = anchorVal M (Option.elim' d b) v)) :
          rDistTable M r (Option.elim' c a) u v = rDistTable M r (Option.elim' d b) u v := by
        cases hta : rDistTable M r (Option.elim' c a) u v with
        | top => exact (rDistTable_eq_top_iff_forall.mpr fun m hmr hbm ↦
            rDistTable_eq_top_iff_forall.mp hta m hmr ((heqv m hmr).mpr hbm)).symm
        | coe m => exact (rDistTable_eq_coe_iff.mpr ⟨(rDistTable_eq_coe_iff.mp hta).1,
            (heqv m (rDistTable_eq_coe_iff.mp hta).1).mp (rDistTable_eq_coe_iff.mp hta).2⟩).symm
      rcases option_optLift_cases p with rfl | ⟨p₀, rfl⟩ <;>
        rcases option_optLift_cases q with rfl | ⟨q₀, rfl⟩
      · simp only [rDistTable_self]
      · refine hdist_eq _ _ fun m hmr ↦ ?_; simp only [anchorVal_some_none, anchorVal_optLift]
        have hneg (x y : M) : intShift M m x = y ↔ intShift M (-m) y = x :=
          ⟨fun hx ↦ by rw [← hx, intShift_neg_cancel], fun hy ↦ by rw [← hy, intShift_cancel_neg]⟩
        rw [hneg c _, hneg d _]; exact hpair q₀ (-m) (by simpa using hmr)
      · exact hdist_eq _ _ fun m hmr ↦ by
          simp only [anchorVal_some_none, anchorVal_optLift]; exact hpair p₀ m hmr
      · rw [rDistTable_optLift, rDistTable_optLift, rDistTable_mono (by omega : r ≤ 2 * r) h.1]
    · cases o with
      | none => change rNhdType M r c = rNhdType M r d; rw [← hk_eq]
                exact rNhdType_intShift_eq_of_eq
                  (by rw [show r + r = 2 * r by omega]; exact h.rNhdType_anchorVal u₀) hkr
      | some i => exact rNhdType_mono (by omega : r ≤ 2 * r) (h.2 i)
  · push Not at hnear; let _ := Fintype.ofFinite (Option ι)
    let f (g : ι → M) (p : Option ι × Fin (2 * r + 1)) : M :=
      intShift M ((p.2 : ℤ) - (r : ℤ)) (anchorVal M g p.1)
    let NA := Finset.univ.image (f a); let NB := Finset.univ.image (f b)
    have hmem_ball (g : ι → M) (x : M) : x ∈ Finset.univ.image (f g) ↔
        ∃ u₀ : Option ι, chainDist M (anchorVal M g u₀) x ≤ (r : ℕ∞) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, chainDist_le_coe_iff, f]
      exact ⟨fun ⟨u₀, j, hj⟩ ↦ ⟨u₀, (j : ℤ) - (r : ℤ), by omega, hj⟩, fun ⟨u₀, k, hk, hkx⟩ ↦
        ⟨u₀, ⟨(k + (r : ℤ)).toNat, by omega⟩, by simp [← hkx]; congr 1; omega⟩⟩
    have hAB_eq : ∀ p₁ p₂, f a p₁ = f a p₂ ↔ f b p₁ = f b p₂ := fun ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ ↦ by
      have hiff (g : ι → M) : f g (u₁, j₁) = f g (u₂, j₂) ↔ rDistTable M (2 * r) g u₁ u₂ =
          ((((j₁ : ℤ) - (r : ℤ)) - ((j₂ : ℤ) - (r : ℤ)) : ℤ) : WithTop ℤ) := by
        dsimp only [f]; rw [shift_sub_iff, rDistTable_eq_coe_iff, and_iff_right (by omega)]
      rw [hiff a, hiff b, h.1]
    have hAB_nhd (p : Option ι × Fin (2 * r + 1)) : rNhdType M r (f a p) = rNhdType M r (f b p) :=
      rNhdType_intShift_eq_of_eq
        (by rw [show r + r = 2 * r by omega]; exact h.rNhdType_anchorVal p.1) (by omega)
    let PA := NA.filter fun x ↦ rNhdType M r x = rNhdType M r c
    let PB := NB.filter fun y ↦ rNhdType M r y = rNhdType M r c
    have hex_far : ∃ d : M, d ∉ NB ∧ rNhdType M r d = rNhdType M r c := by
      by_contra hnone; push Not at hnone
      have hsub : PA ⊆ PB := fun x hx ↦ Finset.mem_filter.mpr
        ⟨by_contra fun hxNB ↦ hnone x hxNB (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hx).2⟩
      have hpre : ∀ y ∈ PB, ∃ p, f b p = y ∧ rNhdType M r (f a p) = rNhdType M r c := fun y hy ↦
        let ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
        ⟨p, hp, (hAB_nhd p).trans (hp ▸ (Finset.mem_filter.mp hy).2)⟩
      choose pWit hpWit_eq hpWit_nhd using hpre
      have hcard_le : PB.card ≤ PA.card :=
        Finset.card_le_card_of_injOn (fun y ↦ if hy : y ∈ PB then f a (pWit y hy) else c)
          (fun y hy ↦ by rw [Finset.mem_coe] at hy; dsimp only; rw [dite_eq_left hy]; exact
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hpWit_nhd y hy⟩)
          (fun y₁ hy₁ y₂ hy₂ heq ↦ by
            rw [Finset.mem_coe] at hy₁ hy₂; dsimp only at heq
            rw [dite_eq_left hy₁, dite_eq_left hy₂, hAB_eq] at heq
            rw [← hpWit_eq y₁ hy₁, ← hpWit_eq y₂ hy₂, heq])
      have hc_PA : c ∈ PA := Finset.eq_of_subset_of_card_le hsub hcard_le ▸
        Finset.mem_filter.mpr ⟨by_contra fun hcNB ↦ hnone c hcNB rfl, rfl⟩
      obtain ⟨u₀, hu₀⟩ := (hmem_ball a c).mp (Finset.mem_filter.mp hc_PA).1
      exact absurd hu₀ (not_le_of_gt (hnear u₀))
    obtain ⟨d, hdNB, hd_nhd⟩ := hex_far
    exact ⟨d, sameRType_optionElim_of_far (h.mono (by omega)) hnear
      (fun u₀ ↦ by_contra fun hle ↦ hdNB ((hmem_ball b d).mpr ⟨u₀, not_lt.mp hle⟩)) hd_nhd.symm⟩

/-- Specialization of `exists_sameHalfType_witness` to `Fin.snoc` over `Sum.elim v xs`. -/
theorem exists_sameHalfType_snoc {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r : ℕ} {α : Type*} [Finite α] {k : ℕ}
    {v₁ v₂ : α → M} {xs₁ xs₂ : Fin k → M}
    (h : SameRType M (2 * r) (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂)) (c : M) :
    ∃ d : M, SameRType M r (Sum.elim v₁ (Fin.snoc xs₁ c)) (Sum.elim v₂ (Fin.snoc xs₂ d)) := by
  obtain ⟨d, hd⟩ := exists_sameHalfType_witness h c
  let f : α ⊕ Fin (k + 1) → Option (α ⊕ Fin k) :=
    Sum.elim (fun x ↦ some (Sum.inl x)) (Fin.lastCases none fun i ↦ some (Sum.inr i))
  have hf (v : α → M) (xs : Fin k → M) (z : M) :
      Option.elim' z (Sum.elim v xs) ∘ f = Sum.elim v (Fin.snoc xs z) := by
    ext u; rcases u with _ | j <;> [rfl; exact Fin.lastCases (by simp [f]) (fun i ↦ by simp [f]) j]
  refine ⟨d, ?_⟩; rw [← hf v₁ xs₁ c, ← hf v₂ xs₂ d]; exact hd.comp f

/-! ### 3. The Indiscernibility Principle -/

/-- Normal form of a `counterexampleLang`-term as `(base, shift)` where `base : Option β`
represents `0` (`none`) or variable `some x`, and `shift : ℤ` is the net shift. -/
@[expose] def normTerm {β : Type*} : counterexampleLang.Term β → Option β × ℤ
  | .var x => (some x, 0) | .func .zero _ => (none, 0)
  | .func .succ ts => let p := normTerm (ts 0); (p.1, p.2 + 1)
  | .func .pred ts => let p := normTerm (ts 0); (p.1, p.2 - 1)
theorem normTerm_def {β : Type*} (t : counterexampleLang.Term β) :
    normTerm t = match t with
      | .var x => (some x, 0) | .func .zero _ => (none, 0)
      | .func .succ ts => let p := normTerm (ts 0); (p.1, p.2 + 1)
      | .func .pred ts => let p := normTerm (ts 0); (p.1, p.2 - 1) := by
  cases t with | var _ => rfl | func f _ => cases f <;> rfl

theorem normTerm_natAbs_le {β : Type*} (t : counterexampleLang.Term β) :
    (normTerm t).2.natAbs ≤ succPredCountTerm t := by
  induction t with
  | var _ => simp [normTerm, succPredCountTerm]
  | func f _ ih => cases f with
    | zero => simp [normTerm, succPredCountTerm]
    | succ | pred => have h0 := ih 0; simp only [normTerm, succPredCountTerm] at h0 ⊢; omega

theorem realize_normTerm {M : Type*} [counterexampleLang.Structure M] [M ⊨ counterexampleTheory]
    {β : Type*} (a : β → M) (t : counterexampleLang.Term β) :
    t.realize a = intShift M (normTerm t).2 (anchorVal M a (normTerm t).1) := by
  induction t with
  | var _ => simp [normTerm]
  | func f _ ih => cases f with
    | zero => rw [normTerm_def, intShift_zero, anchorVal_none]; exact funMap_zero_eq _
    | succ => rw [normTerm_def]; exact (funMap_succ_eq _).trans (by rw [ih 0, succFn_intShift])
    | pred => rw [normTerm_def]; exact (funMap_pred_eq _).trans (by rw [ih 0, predFn_intShift])

private lemma indiscernibility_L_of_isQF {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {α : Type*} {k : ℕ}
    {φ : counterexampleLang.BoundedFormula α k} (hφ : φ.IsQF) :
    ∀ {r : ℕ}, succPredCountFormula φ ≤ r → ∀ {v₁ v₂ : α → M} {xs₁ xs₂ : Fin k → M},
      SameRType M r (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂) →
      (φ.Realize v₁ xs₁ ↔ φ.Realize v₂ xs₂) := by
  induction hφ with
  | falsum => intro _ _ _ _ _ _ _; exact Iff.rfl
  | imp _ _ ih₁ ih₂ =>
    intro r hr _ _ _ _ hSame; rw [succPredCountFormula_imp] at hr
    exact imp_congr (ih₁ (by omega) hSame) (ih₂ (by omega) hSame)
  | of_isAtomic hA =>
    intro r hr v₁ v₂ xs₁ xs₂ hSame; cases hA with
    | equal t₁ t₂ =>
      rw [BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual, realize_normTerm _ t₁,
        realize_normTerm _ t₂, realize_normTerm _ t₁, realize_normTerm _ t₂]
      have hn₁ := normTerm_natAbs_le t₁; have hn₂ := normTerm_natAbs_le t₂
      rw [succPredCountFormula_bdEqual] at hr
      have htab (a : α ⊕ Fin k → M) :
          intShift M (normTerm t₁).2 (anchorVal M a (normTerm t₁).1) =
            intShift M (normTerm t₂).2 (anchorVal M a (normTerm t₂).1) ↔
          rDistTable M r a (normTerm t₁).1 (normTerm t₂).1 =
            (((normTerm t₁).2 - (normTerm t₂).2 : ℤ) : WithTop ℤ) := by
        rw [shift_sub_iff, rDistTable_eq_coe_iff, and_iff_right (by omega)]
      rw [htab _, htab _, hSame.1]
    | rel R ts =>
      cases R; change Structure.RelMap (L := counterexampleLang) CounterexampleRel.predA _ ↔
        Structure.RelMap (L := counterexampleLang) CounterexampleRel.predA _
      rw [relMap_predA_iff, relMap_predA_iff, realize_normTerm _ (ts 0), realize_normTerm _ (ts 0)]
      have hn0 := normTerm_natAbs_le (ts 0); change succPredCountTerm (ts 0) ≤ r at hr
      exact (rNhdType_eq_iff.mp (hSame.rNhdType_anchorVal (normTerm (ts 0)).1))
        (normTerm (ts 0)).2 (hn0.trans hr)

private lemma indiscernibility_step {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {α : Type*} [Finite α] {k r : ℕ}
    (P : (α → M) → (Fin (k + 1) → M) → Prop) {v₁ v₂ : α → M} {xs₁ xs₂ : Fin k → M}
    (hSame : SameRType M (2 * r) (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂))
    (hstep : ∀ {xs₁' xs₂' : Fin (k + 1) → M},
      SameRType M r (Sum.elim v₁ xs₁') (Sum.elim v₂ xs₂') → (P v₁ xs₁' ↔ P v₂ xs₂')) :
    ((∀ x, P v₁ (Fin.snoc xs₁ x)) ↔ (∀ x, P v₂ (Fin.snoc xs₂ x))) ∧
    ((∃ x, P v₁ (Fin.snoc xs₁ x)) ↔ (∃ x, P v₂ (Fin.snoc xs₂ x))) :=
  ⟨⟨fun h d ↦ let ⟨c, hc⟩ := exists_sameHalfType_snoc hSame.symm d; (hstep hc.symm).mp (h c),
    fun h c ↦ let ⟨d, hd⟩ := exists_sameHalfType_snoc hSame c; (hstep hd).mpr (h d)⟩,
   ⟨fun ⟨c, hc⟩ ↦ let ⟨d, hd⟩ := exists_sameHalfType_snoc hSame c; ⟨d, (hstep hd).mp hc⟩,
    fun ⟨d, hd⟩ ↦ let ⟨c, hc⟩ := exists_sameHalfType_snoc hSame.symm d
      ⟨c, (hstep hc.symm).mpr hd⟩⟩⟩
/-- Indiscernibility principle in `counterexampleLang`: for any model `M ⊨ counterexampleTheory`
and prenex `counterexampleLang`-formula `φ` of radius `r := prenexRadiusL φ`, tuples with the
same `r`-type realize `φ` identically. -/
theorem indiscernibility_L {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {α : Type*} [Finite α] {k : ℕ}
    {φ : counterexampleLang.BoundedFormula α k} (hφ : φ.IsPrenex)
    {v₁ v₂ : α → M} {xs₁ xs₂ : Fin k → M}
    (hSame : SameRType M (prenexRadiusL φ) (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂)) :
    φ.Realize v₁ xs₁ ↔ φ.Realize v₂ xs₂ := by
  induction hφ with
  | of_isQF hqf => exact indiscernibility_L_of_isQF hqf (prenexRadiusL_of_isQF hqf).ge hSame
  | @all _ ψ _ ih =>
    rw [prenexRadiusL_all] at hSame; exact (indiscernibility_step ψ.Realize hSame ih).1
  | @ex _ ψ _ ih =>
    rw [prenexRadiusL_ex] at hSame; rw [BoundedFormula.realize_ex, BoundedFormula.realize_ex]
    exact (indiscernibility_step ψ.Realize hSame ih).2
/-- Specialization of `indiscernibility_L` to `counterexampleLang.Formula α`. -/
theorem indiscernibility_L_formula {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {α : Type*} [Finite α]
    {φ : counterexampleLang.Formula α} (hφ : φ.IsPrenex) {a b : α → M}
    (hSame : SameRType M (prenexRadiusL φ) a b) : φ.Realize a ↔ φ.Realize b :=
  indiscernibility_L hφ (by rw [sumElim_default_eq, sumElim_default_eq]; exact hSame.comp _)
/-- Indiscernibility principle in `L'`: for any nonempty model `M ⊨ T'` of a theory
definitionally equivalent to `counterexampleTheory` via `(h₁, h₂)`, any prenex `L'`-formula `φ`
agrees on tuples with the same `prenexRadiusL' h₁ h₂ φ`-type in `unprimeStructure h₁ h₂ M`. -/
theorem indiscernibility_L' {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
    {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''} {T' : L'.Theory} {T'' : L''.Theory}
    (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
    (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'') {M : Type*} [L'.Structure M] [M ⊨ T']
    [Nonempty M] {α : Type*} [Finite α] {k : ℕ} {φ : L'.BoundedFormula α k} (hφ : φ.IsPrenex)
    {v₁ v₂ : α → M} {xs₁ xs₂ : Fin k → M}
    (hSame : @SameRType M (unprimeStructure h₁ h₂ M) (prenexRadiusL' h₁ h₂ φ) (α ⊕ Fin k)
      (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂)) :
    φ.Realize v₁ xs₁ ↔ φ.Realize v₂ xs₂ := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  induction hφ with
  | of_isQF hqf =>
    rw [prenexRadiusL'_of_isQF h₁ h₂ hqf] at hSame
    rw [← realize_unprimeFormulaRaw_iff h₁ h₂ M _ v₁ xs₁,
      ← realize_unprimeFormulaRaw_iff h₁ h₂ M _ v₂ xs₂,
      ← BoundedFormula.realize_toPrenex (unprimeFormulaRaw h₁ h₂ _),
      ← BoundedFormula.realize_toPrenex (unprimeFormulaRaw h₁ h₂ _)]
    exact indiscernibility_L (BoundedFormula.toPrenex_isPrenex _) hSame
  | @all _ ψ _ ih =>
    rw [prenexRadiusL'_all] at hSame; exact (indiscernibility_step ψ.Realize hSame ih).1
  | @ex _ ψ _ ih =>
    rw [prenexRadiusL'_ex] at hSame; rw [BoundedFormula.realize_ex, BoundedFormula.realize_ex]
    exact (indiscernibility_step ψ.Realize hSame ih).2
/-- Specialization of `indiscernibility_L'` to `L'.Formula α`. -/
theorem indiscernibility_L'_formula {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
    {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''} {T' : L'.Theory} {T'' : L''.Theory}
    (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
    (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'') {M : Type*} [L'.Structure M] [M ⊨ T']
    [Nonempty M] {α : Type*} [Finite α] {φ : L'.Formula α} (hφ : φ.IsPrenex) {a b : α → M}
    (hSame : @SameRType M (unprimeStructure h₁ h₂ M) (prenexRadiusL' h₁ h₂ φ) α a b) :
    φ.Realize a ↔ φ.Realize b := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  exact indiscernibility_L' h₁ h₂ hφ
    (by rw [sumElim_default_eq, sumElim_default_eq]; exact SameRType.comp _ hSame)

/-! ### 4. Quantifier Elimination and Mutual Algebraicity -/

/-- Canonical finite representation of normalized $r$-types over `α`: signed distances in
`[-r, r]` are coded by `Option (Fin (2 * r + 1))` via `j ↦ (j : ℤ) - r`, and neighborhoods by
`α → Fin (2 * r + 1) → Bool`. -/
abbrev NormRType (α : Type*) (r : ℕ) : Type _ :=
  (Option α → Option α → Option (Fin (2 * r + 1))) × (α → Fin (2 * r + 1) → Bool)
/-- Normalized $r$-distance table entry for `anchorVal M a u` and `anchorVal M a v`. -/
noncomputable def normRDist (M : Type*) [counterexampleLang.Structure M] (r : ℕ)
    {α : Type*} (a : α → M) (u v : Option α) : Option (Fin (2 * r + 1)) :=
  (List.finRange (2 * r + 1)).find? fun j : Fin (2 * r + 1) ↦
    @decide (intShift M ((j : ℤ) - (r : ℤ)) (anchorVal M a u) = anchorVal M a v)
      (Classical.propDecidable _)

theorem normRDist_eq_none_iff {M : Type*} [counterexampleLang.Structure M]
    {r : ℕ} {α : Type*} {a : α → M} {u v : Option α} :
    normRDist M r a u v = none ↔
      ∀ j : Fin (2 * r + 1),
        intShift M ((j : ℤ) - (r : ℤ)) (anchorVal M a u) ≠ anchorVal M a v := by
  classical
  rw [normRDist, List.find?_eq_none]
  exact ⟨fun h j ↦ by simpa using h j (List.mem_finRange j), fun h j _ ↦ by simpa using h j⟩

theorem normRDist_eq_some_iff {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r : ℕ} {α : Type*} {a : α → M} {u v : Option α}
    {j : Fin (2 * r + 1)} :
    normRDist M r a u v = some j ↔
      intShift M ((j : ℤ) - (r : ℤ)) (anchorVal M a u) = anchorVal M a v := by
  classical
  have hmem {j' : Fin (2 * r + 1)} (h : normRDist M r a u v = some j') :
      intShift M ((j' : ℤ) - (r : ℤ)) (anchorVal M a u) = anchorVal M a v :=
    (@decide_eq_true_iff _ (Classical.propDecidable _)).mp (List.find?_eq_some_iff_append.mp h).1
  refine ⟨hmem, fun hj ↦ ?_⟩; cases hfind : normRDist M r a u v with
  | none => exact absurd hj (normRDist_eq_none_iff.mp hfind j)
  | some _ => exact congrArg some (Fin.ext (by
      have := intShift_injective_left (anchorVal M a u) ((hmem hfind).trans hj.symm); omega))

/-- Normalized $r$-type of a tuple `a : α → M`. -/
noncomputable def normRType (M : Type*) [counterexampleLang.Structure M] (r : ℕ)
    {α : Type*} (a : α → M) : NormRType α r := (normRDist M r a, fun i ↦ rNhdType M r (a i))

theorem normRType_eq_iff_sameRType {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r : ℕ} {α : Type*} {a b : α → M} :
    normRType M r a = normRType M r b ↔ SameRType M r a b := by
  rw [normRType, normRType, Prod.mk.injEq, sameRType_iff, and_congr_right fun _ ↦ funext_iff]
  refine and_congr ?_ Iff.rfl
  have htop_of_none {x : α → M} {u v : Option α} (hx : normRDist M r x u v = none) :
      rDistTable M r x u v = ⊤ := rDistTable_eq_top_iff_forall.mpr fun k hk ↦ by
    have h0 := normRDist_eq_none_iff.mp hx ⟨(k + (r : ℤ)).toNat, by omega⟩
    have hj : (↑(⟨(k + (r : ℤ)).toNat, by omega⟩ : Fin (2 * r + 1)) : ℤ) - (r : ℤ) = k := by
      rw [Fin.val_mk]; omega
    rwa [hj] at h0
  refine ⟨fun h ↦ funext fun u ↦ funext fun v ↦ ?_, fun h ↦ funext fun u ↦ funext fun v ↦ ?_⟩ <;>
    have huv := congrArg (fun t ↦ t u v) h <;> cases ha : normRDist M r a u v
  · rw [ha] at huv; rw [htop_of_none ha, htop_of_none huv.symm]
  · rw [ha] at huv; rw [rDistTable_eq_coe_iff.mpr ⟨by omega, normRDist_eq_some_iff.mp ha⟩,
      rDistTable_eq_coe_iff.mpr ⟨by omega, normRDist_eq_some_iff.mp huv.symm⟩]
  · rw [htop_of_none ha] at huv; exact (normRDist_eq_none_iff.mpr fun _ ↦
      (rDistTable_eq_top_iff_forall.mp huv.symm) _ (by omega)).symm
  · rw [rDistTable_eq_coe_iff.mpr ⟨by omega, normRDist_eq_some_iff.mp ha⟩] at huv
    exact (normRDist_eq_some_iff.mpr (rDistTable_eq_coe_iff.mp huv.symm).2).symm

private def anchorTerm {α : Type*} : Option α → counterexampleLang.Term α
  | none => zeroTerm | some i => Term.var i
@[simp] private lemma realize_anchorTerm {M : Type*} [counterexampleLang.Structure M]
    {α : Type*} (a : α → M) (u : Option α) :
    (anchorTerm u).realize a = anchorVal M a u := by cases u <;> simp [anchorTerm]
private def distPairFormula {α : Type*} (r : ℕ) (p : NormRType α r) (u v : Option α) :
    counterexampleLang.Formula α :=
  match p.1 u v with
  | some j => (shiftTerm (anchorTerm u) ((j : ℤ) - (r : ℤ))).equal (anchorTerm v)
  | none => BoundedFormula.listInf ((List.finRange (2 * r + 1)).map fun j : Fin (2 * r + 1) ↦
      ∼((shiftTerm (anchorTerm u) ((j : ℤ) - (r : ℤ))).equal (anchorTerm v)))
private lemma distPairFormula_isQF {α : Type*} (r : ℕ) (p : NormRType α r) (u v : Option α) :
    (distPairFormula r p u v).IsQF := by
  dsimp only [distPairFormula]; cases p.1 u v with
  | some _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
  | none => exact BoundedFormula.IsQF.listInf fun _ hmem ↦
      let ⟨_, _, h⟩ := List.mem_map.mp hmem; h ▸ (BoundedFormula.IsAtomic.equal _ _).isQF.not
private lemma realize_distPairFormula_iff {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r : ℕ} {α : Type*} (p : NormRType α r) (u v : Option α)
    (a : α → M) : (distPairFormula r p u v).Realize a ↔ normRDist M r a u v = p.1 u v := by
  dsimp only [distPairFormula]; cases hp : p.1 u v with
  | some _ => dsimp only; rw [Formula.realize_equal, realize_shiftTerm, realize_anchorTerm,
      realize_anchorTerm, ← normRDist_eq_some_iff]
  | none =>
    have hcell (j : Fin (2 * r + 1)) :
        BoundedFormula.Realize (∼((shiftTerm (anchorTerm u) ((j : ℤ) - (r : ℤ))).equal
          (anchorTerm v))) a default ↔
          intShift M ((j : ℤ) - (r : ℤ)) (anchorVal M a u) ≠ anchorVal M a v := by
      rw [BoundedFormula.realize_not]; change ¬ Formula.Realize _ a ↔ _
      rw [Formula.realize_equal, realize_shiftTerm, realize_anchorTerm, realize_anchorTerm]
    dsimp only; rw [Formula.Realize, BoundedFormula.realize_listInf]
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, hcell, normRDist_eq_none_iff]
private def nhdCellFormula {α : Type*} (r : ℕ) (p : NormRType α r) (i : α)
    (j : Fin (2 * r + 1)) : counterexampleLang.Formula α :=
  if p.2 i j then atomA (shiftTerm (Term.var (Sum.inl i)) ((j : ℤ) - (r : ℤ)))
  else ∼(atomA (shiftTerm (Term.var (Sum.inl i)) ((j : ℤ) - (r : ℤ))))
private lemma nhdCellFormula_isQF {α : Type*} (r : ℕ) (p : NormRType α r) (i : α)
    (j : Fin (2 * r + 1)) : (nhdCellFormula r p i j).IsQF := by
  dsimp only [nhdCellFormula]; rw [atomA_def]; split_ifs
  exacts [(BoundedFormula.IsAtomic.rel _ _).isQF, (BoundedFormula.IsAtomic.rel _ _).isQF.not]
private lemma realize_nhdCellFormula_iff {M : Type*} [counterexampleLang.Structure M]
    {r : ℕ} {α : Type*} (p : NormRType α r) (i : α) (j : Fin (2 * r + 1)) (a : α → M) :
    (nhdCellFormula r p i j).Realize a ↔ rNhdType M r (a i) j = p.2 i j := by
  dsimp only [nhdCellFormula]
  cases p.2 i j <;> simp [Formula.Realize, BoundedFormula.realize_not, realize_atomA, rNhdType_def]

/-- Explicit quantifier-free `counterexampleLang`-formula asserting that a tuple has normalized
$r$-type `p`. -/
noncomputable def rTypeFormula {α : Type*} [Fintype α] (r : ℕ) (p : NormRType α r) :
    counterexampleLang.Formula α :=
  let optList : List (Option α) := (Finset.univ : Finset (Option α)).toList
  BoundedFormula.listInf
    ((optList.flatMap fun u ↦ optList.map fun v ↦ distPairFormula r p u v) ++
     ((Finset.univ : Finset α).toList.flatMap fun i ↦
       (List.finRange (2 * r + 1)).map fun j ↦ nhdCellFormula r p i j))
theorem rTypeFormula_isQF {α : Type*} [Fintype α] (r : ℕ) (p : NormRType α r) :
    (rTypeFormula r p).IsQF := by
  refine BoundedFormula.IsQF.listInf fun _ hmem ↦ ?_; rw [List.mem_append] at hmem
  rcases hmem with h | h <;> simp only [List.mem_flatMap, List.mem_map] at h
  · obtain ⟨u, _, v, _, rfl⟩ := h; exact distPairFormula_isQF r p u v
  · obtain ⟨i, _, j, _, rfl⟩ := h; exact nhdCellFormula_isQF r p i j
theorem realize_rTypeFormula_iff {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {α : Type*} [Fintype α] {r : ℕ} (p : NormRType α r)
    (a : α → M) : (rTypeFormula r p).Realize a ↔ normRType M r a = p := by
  simp only [rTypeFormula, Formula.Realize, BoundedFormula.realize_listInf, List.mem_append,
    List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map, List.mem_finRange]
  refine ⟨fun h ↦ Prod.ext
      (funext fun u ↦ funext fun v ↦ (realize_distPairFormula_iff p u v a).mp
        (h _ (Or.inl ⟨u, v, rfl⟩)))
      (funext fun i ↦ funext fun j ↦ (realize_nhdCellFormula_iff p i j a).mp
        (h _ (Or.inr ⟨i, j, rfl⟩))), ?_⟩
  rintro rfl _ (⟨u, v, rfl⟩ | ⟨i, j, rfl⟩)
  · exact (realize_distPairFormula_iff _ u v a).mpr rfl
  · exact (realize_nhdCellFormula_iff _ i j a).mpr rfl

/-- Structure-level quantifier elimination in `counterexampleLang` for every model
`M ⊨ counterexampleTheory`. -/
theorem hasQuantifierElimination_counterexample (M : Type*) [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] : Structure.HasQuantifierElimination counterexampleLang M := by
  classical
  rw [Structure.hasQuantifierElimination_iff_fin]; intro k n φ
  let α := Fin k ⊕ Fin n; let φ₀ : counterexampleLang.Formula α := φ.toFormula.toPrenex
  let r : ℕ := prenexRadiusL φ₀; let _ : Nonempty M := ⟨zeroElem M⟩
  let goodTypes := (Finset.univ : Finset (NormRType α r)).toList.filter fun p ↦
    @decide (∃ a : α → M, normRType M r a = p ∧ φ₀.Realize a) (Classical.propDecidable _)
  let ψ₀ : counterexampleLang.Formula α := BoundedFormula.listSup (goodTypes.map (rTypeFormula r))
  have hψ₀_eq (a : α → M) : φ₀.Realize a ↔ ψ₀.Realize a := by
    change φ₀.Realize a ↔ BoundedFormula.Realize ψ₀ a default
    rw [BoundedFormula.realize_listSup]
    simp only [List.mem_map, goodTypes, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
      true_and]
    refine ⟨fun ha ↦ ⟨rTypeFormula r (normRType M r a), ⟨normRType M r a,
      (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨a, rfl, ha⟩, rfl⟩,
      (realize_rTypeFormula_iff _ a).mpr rfl⟩, fun ⟨_, ⟨_, hdec, rfl⟩, ha⟩ ↦ ?_⟩
    obtain ⟨b, rfl, hb⟩ := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hdec
    exact (indiscernibility_L_formula (BoundedFormula.toPrenex_isPrenex _)
      (normRType_eq_iff_sameRType.mp ((realize_rTypeFormula_iff _ a).mp ha))).mpr hb
  let ψ : counterexampleLang.BoundedFormula (Fin k) n :=
    BoundedFormula.relabel (_root_.id : α → α) ψ₀
  refine ⟨ψ, (BoundedFormula.IsQF.listSup fun _ hmem ↦
    let ⟨p, _, hp⟩ := List.mem_map.mp hmem; hp ▸ rTypeFormula_isQF r p).relabel _, fun v xs ↦ ?_⟩
  have hrel : ψ.Realize v xs ↔ ψ₀.Realize (Sum.elim v xs) := by
    dsimp only [ψ]; rw [BoundedFormula.realize_relabel, Formula.Realize]
    have hv : Sum.elim v (xs ∘ Fin.castAdd 0) ∘ _root_.id = Sum.elim v xs := by
      ext x; rcases x with _ | _ <;> rfl
    rw [hv, Subsingleton.elim (xs ∘ Fin.natAdd n) (default : Fin 0 → M)]
  have hto : φ.Realize v xs ↔ φ₀.Realize (Sum.elim v xs) := by
    have htf := BoundedFormula.realize_toFormula φ (Sum.elim v xs)
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at htf
    exact htf.symm.trans (BoundedFormula.realize_toPrenex φ.toFormula).symm
  exact hto.trans ((hψ₀_eq _).trans hrel.symm)

/-- Structure-level quantifier elimination in `counterexampleLang` for `unprimeStructure h₁ h₂ M`
for every nonempty `M ⊨ T'`. -/
theorem hasQuantifierElimination_unprime {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
    {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''} {T' : L'.Theory} {T'' : L''.Theory}
    (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
    (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'') (M : Type*) [L'.Structure M] [M ⊨ T']
    [Nonempty M] :
    @Structure.HasQuantifierElimination counterexampleLang M (unprimeStructure h₁ h₂ M) := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  exact hasQuantifierElimination_counterexample M

private def dropFin0C {M α : Type*} (t : counterexampleLang[[M]].Term (α ⊕ Fin 0)) :
    counterexampleLang[[M]].Term α := t.relabel (Sum.elim _root_.id Fin.elim0)
private lemma realize_dropFin0C {M : Type*} [counterexampleLang.Structure M] {α : Type*}
    (t : counterexampleLang[[M]].Term (α ⊕ Fin 0)) (a : α → M) :
    (dropFin0C t).realize a = t.realize (Sum.elim a default) := by
  simp only [dropFin0C, Term.realize_relabel, sumElim_default_eq]
private lemma isQF_constantsVarsEquiv_symm {L : Language.{u₁, v₁}} {M α : Type*} {n : ℕ}
    {φ : L.BoundedFormula (M ⊕ α) n} (hφ : φ.IsQF) :
    (BoundedFormula.constantsVarsEquiv.symm φ : L[[M]].BoundedFormula α n).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA => cases hA <;>
    [exact (BoundedFormula.IsAtomic.equal _ _).isQF; exact (BoundedFormula.IsAtomic.rel _ _).isQF]
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
private lemma counterexampleWithConsts_term_cases {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {α : Type*} (t : counterexampleLang[[M]].Term α) :
    (∃ (i : α) (k : ℤ), ∀ a : α → M, t.realize a = intShift M k (a i)) ∨
      (∃ c : M, ∀ a : α → M, t.realize a = c) := by
  induction t with
  | var i => exact Or.inl ⟨i, 0, fun _ ↦ (intShift_zero M _).symm⟩
  | @func l f _ ih =>
    rcases f with fL | fM
    · cases fL with
      | zero => exact Or.inr ⟨zeroElem M, fun _ ↦ funMap_zero_eq _⟩
      | succ =>
        rcases ih 0 with ⟨i, k, hk⟩ | ⟨c, hc⟩
        · exact Or.inl ⟨i, k + 1, fun a ↦ (funMap_succ_eq _).trans (by rw [hk a, succFn_intShift])⟩
        · exact Or.inr ⟨succFn M c, fun a ↦ (funMap_succ_eq _).trans (by rw [hc a])⟩
      | pred =>
        rcases ih 0 with ⟨i, k, hk⟩ | ⟨c, hc⟩
        · exact Or.inl ⟨i, k - 1, fun a ↦ (funMap_pred_eq _).trans (by rw [hk a, predFn_intShift])⟩
        · exact Or.inr ⟨predFn M c, fun a ↦ (funMap_pred_eq _).trans (by rw [hc a])⟩
    · cases l with | zero => exact Or.inr ⟨fM, fun _ ↦ rfl⟩ | succ _ => exact PEmpty.elim fM
private lemma atomic_isBC_counterexample {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (n : ℕ) (φ : counterexampleLang[[M]].Formula (Fin n))
    (hφ : φ.IsAtomic) : ∃ ψ : counterexampleLang[[M]].Formula (Fin n),
      (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ := by
  let emb1 (idx : Fin n) : Fin 1 ↪ Fin n := ⟨fun _ ↦ idx, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let toWC := counterexampleLang.lhomWithConstants M
  let mkConstEq (idx : Fin n) (k : ℤ) (c : M) : counterexampleLang[[M]].Formula (Fin n) :=
    ((toWC.onTerm (shiftTerm (Term.var 0) k)).equal (counterexampleLang.con c).term).relabel
      (emb1 idx)
  have mkConstEq_ok (idx : Fin n) (k : ℤ) (c : M) :
      Formula.IsBooleanCombinationOfMutuallyAlgebraic M (mkConstEq idx k c) ∧
        ∀ a : Fin n → M, (mkConstEq idx k c).Realize a ↔ intShift M k (a idx) = c :=
    ⟨.of_relabel (Formula.isMutuallyAlgebraic_of_subsingleton _) (emb1 idx), fun _ ↦ by
      dsimp only [mkConstEq]; rw [Formula.realize_relabel, Formula.realize_equal,
        LHom.realize_onTerm, realize_shiftTerm, Term.realize_var, Term.realize_constants]; rfl⟩
  let mkBool (P : Prop) [Decidable P] : counterexampleLang[[M]].Formula (Fin n) :=
    if P then ⊤ else ⊥
  have mkBool_ok (P : Prop) [Decidable P] :
      Formula.IsBooleanCombinationOfMutuallyAlgebraic M (mkBool P) ∧
        ∀ a : Fin n → M, (mkBool P).Realize a ↔ P :=
    ⟨by dsimp only [mkBool]; split_ifs; exacts [.top, .bot],
     fun _ ↦ by dsimp only [mkBool]; split_ifs with hP <;> simp [Formula.Realize, hP]⟩
  cases hφ with
  | equal t₁ t₂ =>
    have heq_real (a : Fin n → M) :
        (t₁ =' t₂).Realize a default ↔ (dropFin0C t₁).realize a = (dropFin0C t₂).realize a := by
      rw [BoundedFormula.realize_bdEqual, realize_dropFin0C, realize_dropFin0C]
    rcases counterexampleWithConsts_term_cases (dropFin0C t₁) with ⟨i, k₁, hi⟩ | ⟨c₁, hc₁⟩ <;>
      rcases counterexampleWithConsts_term_cases (dropFin0C t₂) with ⟨j, k₂, hj⟩ | ⟨c₂, hc₂⟩
    · by_cases hij : i = j
      · classical
        exact ⟨mkBool (k₁ = k₂), fun a ↦ by
          rw [(mkBool_ok _).2, Formula.Realize, heq_real, hi, hj, hij]
          exact ⟨fun h ↦ intShift_injective_left (a j) h, fun h ↦ by rw [h]⟩, (mkBool_ok _).1⟩
      · let ι : Fin 2 ↪ Fin n :=
          ⟨![i, j], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
        let ψ₀ : counterexampleLang[[M]].Formula (Fin 2) :=
          toWC.onFormula ((shiftTerm (Term.var 0) k₁).equal (shiftTerm (Term.var 1) k₂))
        have hψ₀_real (x : Fin 2 → M) :
            ψ₀.Realize x ↔ intShift M k₁ (x 0) = intShift M k₂ (x 1) := by
          simp [ψ₀, toWC, LHom.realize_onFormula]
        have hψ₀_MA : Formula.IsMutuallyAlgebraic M ψ₀ :=
          ⟨1, Formula.fin2_unique_isMutuallyAlgebraicWithBound
            (intShift M (k₁ - k₂)) (intShift M (k₂ - k₁))
            (fun x hx ↦ (shift_sub_iff.mp ((hψ₀_real x).mp hx)).symm)
            (fun x hx ↦ (shift_sub_iff.mp ((hψ₀_real x).mp hx).symm).symm)⟩
        exact ⟨ψ₀.relabel ι, fun _ ↦ by
          rw [Formula.realize_relabel, hψ₀_real, Formula.Realize, heq_real, hi, hj]; rfl,
          .of_relabel hψ₀_MA ι⟩
    · exact ⟨mkConstEq i k₁ c₂, fun _ ↦ by
        rw [(mkConstEq_ok i k₁ c₂).2, Formula.Realize, heq_real, hi, hc₂], (mkConstEq_ok _ _ _).1⟩
    · exact ⟨mkConstEq j k₂ c₁, fun _ ↦ by
        rw [(mkConstEq_ok j k₂ c₁).2, Formula.Realize, heq_real, hc₁, hj, eq_comm],
        (mkConstEq_ok _ _ _).1⟩
    · classical exact ⟨mkBool (c₁ = c₂), fun _ ↦ by
        rw [(mkBool_ok _).2, Formula.Realize, heq_real, hc₁, hc₂], (mkBool_ok _).1⟩
  | rel R ts =>
    rcases R with RL | RM
    · cases RL
      have hev (a : Fin n → M) :
          (Relations.boundedFormula (L := counterexampleLang[[M]])
            (Sum.inl CounterexampleRel.predA) ts).Realize a default ↔
            relA M ((dropFin0C (ts 0)).realize a) :=
        BoundedFormula.realize_rel.trans ((relMap_predA_iff _).trans (by rw [realize_dropFin0C]))
      rcases counterexampleWithConsts_term_cases (dropFin0C (ts 0)) with ⟨i, k, hk⟩ | ⟨c, hc⟩
      · let ψ₀ : counterexampleLang[[M]].Formula (Fin 1) :=
          toWC.onFormula (atomA (shiftTerm (Term.var (Sum.inl (0 : Fin 1))) k))
        exact ⟨ψ₀.relabel (emb1 i), fun _ ↦ by
          rw [Formula.Realize, hev, hk, Formula.realize_relabel, LHom.realize_onFormula,
            Formula.Realize, realize_atomA, realize_shiftTerm, Term.realize_var]; rfl,
          .of_relabel (Formula.isMutuallyAlgebraic_of_subsingleton ψ₀) (emb1 i)⟩
      · classical exact ⟨mkBool (relA M c), fun _ ↦ by
          rw [(mkBool_ok _).2, Formula.Realize, hev, hc], (mkBool_ok _).1⟩
    · exact Empty.elim RM

/-- Every model `M ⊨ counterexampleTheory` is mutually algebraic as a
`counterexampleLang`-structure. -/
theorem isMutuallyAlgebraic_counterexample (M : Type*) [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] : Structure.IsMutuallyAlgebraic counterexampleLang M := by
  refine Structure.isMutuallyAlgebraic_of_qf_of_atomic (L := counterexampleLang) (M := M)
    (fun n φ ↦ ?_) (fun n φ hφ ↦ atomic_isBC_counterexample n φ hφ)
  obtain ⟨ψ₀, hψ₀_qf, hψ₀_eq⟩ :=
    (hasQuantifierElimination_counterexample M).exists_isQF (BoundedFormula.constantsVarsEquiv φ)
  let ψ : counterexampleLang[[M]].Formula (Fin n) := BoundedFormula.constantsVarsEquiv.symm ψ₀
  refine ⟨ψ, isQF_constantsVarsEquiv_symm hψ₀_qf, fun a ↦ ?_⟩
  let cVal := Sum.elim (fun m : M ↦ (↑(counterexampleLang.con m) : M)) a
  have hL : ψ.Realize a ↔ Formula.Realize ψ₀ cVal := by
    simpa only [ψ, Equiv.apply_symm_apply, Formula.Realize] using
      (BoundedFormula.realize_constantsVarsEquiv (L := counterexampleLang)
        (M := M) (φ := ψ) (v := a) (xs := default)).symm
  have hR : Formula.Realize (BoundedFormula.constantsVarsEquiv φ) cVal ↔ φ.Realize a := by
    simpa only [Formula.Realize] using BoundedFormula.realize_constantsVarsEquiv
      (L := counterexampleLang) (M := M) (φ := φ) (v := a) (xs := default)
  exact hR.symm.trans ((hψ₀_eq cVal default).trans hL.symm)

/-- For any nonempty model `M ⊨ T'` of a theory definitionally equivalent to
`counterexampleTheory` via `(h₁, h₂)`, `unprimeStructure h₁ h₂ M` is mutually algebraic. -/
theorem isMutuallyAlgebraic_unprime {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
    {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''} {T' : L'.Theory} {T'' : L''.Theory}
    (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
    (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'') (M : Type*) [L'.Structure M] [M ⊨ T']
    [Nonempty M] :
    @Structure.IsMutuallyAlgebraic counterexampleLang M (unprimeStructure h₁ h₂ M) := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  exact isMutuallyAlgebraic_counterexample M

/-- Every nonempty model `M ⊨ T'` of a theory definitionally equivalent to `counterexampleTheory`
is mutually algebraic as an `L'`-structure. -/
theorem isMutuallyAlgebraic_model {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
    {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''} {T' : L'.Theory} {T'' : L''.Theory}
    (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
    (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'') (M : Type*) [L'.Structure M] [M ⊨ T']
    [Nonempty M] : Structure.IsMutuallyAlgebraic L' M := by
  refine (Structure.isMutuallyAlgebraic_translatedStructure_iff h₁ h₂ M).mp ?_
  rw [← unprimeStructure_def]; exact isMutuallyAlgebraic_unprime h₁ h₂ M

end Papers.arxiv_2309_11598
