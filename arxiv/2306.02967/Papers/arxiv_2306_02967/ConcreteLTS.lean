module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis, "Synthesis
   of Distributed Protocols by Enumeration Modulo Isomorphisms", arXiv:2306.02967,
   https://arxiv.org/abs/2306.02967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02967.GCGIso

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset

/-!
# Concrete LTS Generalizers and Syntactic Permuter

Formalization of Section 3.2 (concrete generalizers `γ_safe`, `γ_live`, `γ_LTS`) and
Section 4.4 (syntactic state-permutation action on variables and propositional formulas,
equivariant generalizers, concrete permuter `π_LTS`, and end-to-end instantiation) of
Egolf & Tripakis, *Synthesis of Distributed Protocols by Enumeration Modulo Isomorphisms*
(`arXiv:2306.02967`).

## Main definitions

- `Papers.arxiv_2306_02967.permuteVar`, `permuteAsgn`, `permuteFormula`: action of
  `Equiv.Perm Q` on transition variables, Boolean assignments, and propositional formulas
  (`main.tex:767-775`).
- `Papers.arxiv_2306_02967.IsEquivariantGeneralizer`: state-permutation equivariance of an
  LTS generalizer.
- `Papers.arxiv_2306_02967.IsTraceMonotoneSpec`: specifications closed under removing
  transitions (including all trace-inclusion safety and universal liveness properties).
- `Papers.arxiv_2306_02967.gammaSafe`: concrete safety generalizer
  `γ_safe(σ) := ⋀_{σ(x)=1} x` (`main.tex:489`).
- `Papers.arxiv_2306_02967.subLTS`, `IsBadLasso`, `NoBadLasso`, `gammaLive`, `gammaLTS`:
  reachable bad-cycle liveness specification and combined concrete generalizer
  `γ_LTS(σ) := γ_safe(σ) ∨ γ_live(σ)` (`main.tex:485-494`).
- `Papers.arxiv_2306_02967.permLTS`, `permClosureLTS`: concrete syntactic LTS permuter
  `π_LTS` and incremental permutation-based closure (`main.tex:715-720, 773-777`).

## Main results

- `Papers.arxiv_2306_02967.eval_permuteFormula`, `models_permuteFormula_eq_image`
  (`main.tex:777`): applying `f` syntactically to a formula is equivalent to applying `f` to all
  satisfying assignments.
- `Papers.arxiv_2306_02967.IsEquivariantGeneralizer.isInvertible` (`main.tex:673-675`):
  every state-permutation equivariant generalizer is invertible.
- `Papers.arxiv_2306_02967.noBadLasso_iff_no_infOcc_run`: on finite LTSs, absence of a
  reachable bad lasso is equivalent to having no infinite run visiting `B` infinitely often.
- `Papers.arxiv_2306_02967.gammaSafe_isProper`, `gammaSafe_isEquivariant`,
  `gammaLTS_isProper`, `gammaLTS_isEquivariant`, `gammaLTS_isInvertible` (`main.tex:493, 673`).
- `Papers.arxiv_2306_02967.permLTS_isStrongPermuter`, `permClosureLTS_equiv_equivClosure`,
  `concrete_lts_permuter_full_correctness` (`main.tex:807-811`): `π_LTS` is a strong permuter
  and the concrete instance `gcg_≃[Φ, ψ, γ_π]` satisfies Theorems `thm_correctness`,
  `thm_properties123`, `thm_property4`, and `thm_permuter`.
-/

public section

namespace Papers.arxiv_2306_02967

open Cslib
open Cslib.Automata
open Cslib.Logic.PL

universe u v

section SyntacticPermutation

variable {Q : Type u} {L : Type v}

/-- State permutation extended to transition variables: `f(p ↪^a q) := f(p) ↪^a f(q)`
(Section 4.4, `main.tex:770-771`). -/
def permuteVar (f : Equiv.Perm Q) (v : TransVar Q L) : TransVar Q L :=
  ⟨f v.src, v.label, f v.dst⟩

/-- Left action of `Equiv.Perm Q` on assignments over `TransVar Q L`:
`(f • σ)(p ↪^a q) := σ(f⁻¹(p) ↪^a f⁻¹(q))`, so `M_{f • σ}` has transitions `(f p, a, f q)`
iff `M_σ` has `(p, a, q)`. -/
def permuteAsgn (f : Equiv.Perm Q) (σ : Asgn (TransVar Q L)) : Asgn (TransVar Q L) :=
  fun v ↦ σ (permuteVar f⁻¹ v)

/-- Syntactic action of `f : Equiv.Perm Q` on propositional formulas over `TransVar Q L`
(Section 4.4, `main.tex:772`). -/
def permuteFormula (f : Equiv.Perm Q) (φ : Proposition (TransVar Q L)) :
    Proposition (TransVar Q L) :=
  renameVars (permuteVar f) φ

/-- `permuteFormula` on an atomic variable. -/
@[simp]
theorem permuteFormula_atom (f : Equiv.Perm Q) (v : TransVar Q L) :
    permuteFormula f (Proposition.atom v) = Proposition.atom (permuteVar f v) :=
  renameVars_atom (permuteVar f) v

/-- `permuteFormula` on a conjunction. -/
@[simp]
theorem permuteFormula_and (f : Equiv.Perm Q) (A B : Proposition (TransVar Q L)) :
    permuteFormula f (Proposition.and A B) =
      Proposition.and (permuteFormula f A) (permuteFormula f B) :=
  renameVars_and (permuteVar f) A B

/-- `permuteFormula` on a disjunction. -/
@[simp]
theorem permuteFormula_or (f : Equiv.Perm Q) (A B : Proposition (TransVar Q L)) :
    permuteFormula f (Proposition.or A B) =
      Proposition.or (permuteFormula f A) (permuteFormula f B) :=
  renameVars_or (permuteVar f) A B

/-- `permuteFormula` on an implication. -/
@[simp]
theorem permuteFormula_imp (f : Equiv.Perm Q) (A B : Proposition (TransVar Q L)) :
    permuteFormula f (Proposition.imp A B) =
      Proposition.imp (permuteFormula f A) (permuteFormula f B) :=
  renameVars_imp (permuteVar f) A B

/-- `permuteFormula` on `falsum`. -/
@[simp]
theorem permuteFormula_falsum (f : Equiv.Perm Q) :
    permuteFormula f (Proposition.falsum : Proposition (TransVar Q L)) =
      Proposition.falsum :=
  renameVars_falsum (permuteVar f)

/-- `permuteVar` projection formulas. -/
@[simp]
theorem permuteVar_mk (f : Equiv.Perm Q) (p : Q) (a : L) (q : Q) :
    permuteVar f ⟨p, a, q⟩ = ⟨f p, a, f q⟩ := by rfl

/-- `permuteVar` preserves the identity permutation. -/
@[simp]
theorem permuteVar_one (v : TransVar Q L) : permuteVar (1 : Equiv.Perm Q) v = v := by
  cases v; rfl

/-- `permuteVar` respects permutation composition. -/
theorem permuteVar_mul (g f : Equiv.Perm Q) (v : TransVar Q L) :
    permuteVar (g * f) v = permuteVar g (permuteVar f v) := by
  cases v; rfl

/-- Left inverse cancellation for `permuteVar`. -/
@[simp]
theorem permuteVar_inv_apply (f : Equiv.Perm Q) (v : TransVar Q L) :
    permuteVar f⁻¹ (permuteVar f v) = v := by
  cases v
  simp [permuteVar]

/-- Right inverse cancellation for `permuteVar`. -/
@[simp]
theorem permuteVar_apply_inv (f : Equiv.Perm Q) (v : TransVar Q L) :
    permuteVar f (permuteVar f⁻¹ v) = v := by
  cases v
  simp [permuteVar]

/-- `permuteVar f` is injective. -/
theorem permuteVar_injective (f : Equiv.Perm Q) : Function.Injective (permuteVar (L := L) f) := by
  intro v₁ v₂ h
  have h' := congrArg (permuteVar f⁻¹) h
  simpa using h'

/-- Evaluation of `permuteAsgn` on a variable. -/
@[simp]
theorem permuteAsgn_apply (f : Equiv.Perm Q) (σ : Asgn (TransVar Q L)) (v : TransVar Q L) :
    permuteAsgn f σ v = σ (permuteVar f⁻¹ v) := by rfl

/-- `permuteAsgn` preserves the identity permutation. -/
@[simp]
theorem permuteAsgn_one (σ : Asgn (TransVar Q L)) :
    permuteAsgn (1 : Equiv.Perm Q) σ = σ := by
  funext v
  simp [permuteAsgn]

/-- `permuteAsgn` is a left group action. -/
theorem permuteAsgn_mul (g f : Equiv.Perm Q) (σ : Asgn (TransVar Q L)) :
    permuteAsgn (g * f) σ = permuteAsgn g (permuteAsgn f σ) := by
  funext v
  simp [permuteAsgn, permuteVar_mul]

/-- Left inverse cancellation for `permuteAsgn`. -/
@[simp]
theorem permuteAsgn_inv_apply (f : Equiv.Perm Q) (σ : Asgn (TransVar Q L)) :
    permuteAsgn f⁻¹ (permuteAsgn f σ) = σ := by
  funext v
  simp [permuteAsgn]

/-- Right inverse cancellation for `permuteAsgn`. -/
@[simp]
theorem permuteAsgn_apply_inv (f : Equiv.Perm Q) (σ : Asgn (TransVar Q L)) :
    permuteAsgn f (permuteAsgn f⁻¹ σ) = σ := by
  funext v
  simp [permuteAsgn]

/-- `permuteFormula` preserves the identity permutation. -/
@[simp]
theorem permuteFormula_one (φ : Proposition (TransVar Q L)) :
    permuteFormula (1 : Equiv.Perm Q) φ = φ := by
  unfold permuteFormula
  have hid : permuteVar (L := L) (1 : Equiv.Perm Q) = id := by
    funext v; exact permuteVar_one v
  rw [hid, renameVars_id]

/-- `permuteFormula` respects permutation composition. -/
theorem permuteFormula_mul (g f : Equiv.Perm Q) (φ : Proposition (TransVar Q L)) :
    permuteFormula (g * f) φ = permuteFormula g (permuteFormula f φ) := by
  unfold permuteFormula
  have hcomp : permuteVar (L := L) (g * f) = permuteVar g ∘ permuteVar f := by
    funext v; exact permuteVar_mul g f v
  rw [hcomp, renameVars_comp]

/-- `AsgnIso A σ ρ` holds iff some permutation supported on `A` maps `σ` to `ρ` via
`permuteAsgn`. -/
theorem asgnIso_iff_exists_permuteAsgn (A : Set Q) (σ ρ : Asgn (TransVar Q L)) :
    AsgnIso A σ ρ ↔ ∃ f : Equiv.Perm Q, IsPermOn A f ∧ permuteAsgn f σ = ρ := by
  rw [asgnIso_iff]
  constructor
  · rintro ⟨f, hf, heq⟩
    refine ⟨f, hf, ?_⟩
    funext ⟨p, a, q⟩
    have h := heq (f⁻¹ p) a (f⁻¹ q)
    simpa [permuteAsgn, permuteVar] using h
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f, hf, fun p a q ↦ ?_⟩
    simp [permuteAsgn, permuteVar]

/-- **Syntactic permutation semantics (`main.tex:777`)**: evaluating `f(φ)` under `f(σ)` equals
evaluating `φ` under `σ`. -/
theorem eval_permuteFormula (f : Equiv.Perm Q) (φ : Proposition (TransVar Q L))
    (σ : Asgn (TransVar Q L)) :
    (permuteFormula f φ).eval (permuteAsgn f σ) = φ.eval σ := by
  unfold permuteFormula
  rw [eval_renameVars]
  have hfun : (fun v ↦ permuteAsgn f σ (permuteVar f v)) = σ := by
    funext v
    simp [permuteAsgn]
  rw [hfun]

/-- Satisfaction of a permuted formula: `ρ ⊨ f(φ) ↔ f⁻¹(ρ) ⊨ φ`. -/
theorem satisfies_permuteFormula_iff (f : Equiv.Perm Q) (φ : Proposition (TransVar Q L))
    (ρ : Asgn (TransVar Q L)) :
    Satisfies (permuteFormula f φ) ρ ↔ Satisfies φ (permuteAsgn f⁻¹ ρ) := by
  rw [satisfies_iff_eval_eq_true, satisfies_iff_eval_eq_true]
  have h := eval_permuteFormula f φ (permuteAsgn f⁻¹ ρ)
  rw [permuteAsgn_apply_inv] at h
  rw [h]

/-- **Model-set image identity (`main.tex:777`)**: "Applying `f` to `γ(σ₁)` is equivalent to
applying `f` to all assignments that satisfy `γ(σ₁)`." -/
theorem models_permuteFormula_eq_image (f : Equiv.Perm Q) (φ : Proposition (TransVar Q L)) :
    models (permuteFormula f φ) = permuteAsgn f '' models φ := by
  ext ρ
  rw [mem_models_iff, satisfies_permuteFormula_iff]
  constructor
  · intro h
    exact ⟨permuteAsgn f⁻¹ ρ, (mem_models_iff φ _).mpr h, permuteAsgn_apply_inv f ρ⟩
  · rintro ⟨σ, hσ, rfl⟩
    simpa only [permuteAsgn_inv_apply] using (mem_models_iff φ σ).mp hσ

/-- An LTS generalizer `γ` is *`A`-equivariant* if syntactic state permutation commutes with
`γ` up to semantic equivalence: `f(γ(σ)) ≡ γ(f(σ))` for every `f ∈ Perm_A(Q)`. -/
def IsEquivariantGeneralizer (A : Set Q)
    (γ : Asgn (TransVar Q L) → Proposition (TransVar Q L)) : Prop :=
  ∀ f : Equiv.Perm Q, IsPermOn A f → ∀ σ : Asgn (TransVar Q L),
    FormulaEquiv (permuteFormula f (γ σ)) (γ (permuteAsgn f σ))

/-- Characterization of `IsEquivariantGeneralizer`. -/
theorem isEquivariantGeneralizer_iff (A : Set Q)
    (γ : Asgn (TransVar Q L) → Proposition (TransVar Q L)) :
    IsEquivariantGeneralizer A γ ↔
      ∀ f : Equiv.Perm Q, IsPermOn A f → ∀ σ : Asgn (TransVar Q L),
        FormulaEquiv (permuteFormula f (γ σ)) (γ (permuteAsgn f σ)) := by rfl

/-- Every `A`-equivariant generalizer is invertible (`main.tex:673-675`): state-name
independence implies invertibility. -/
theorem IsEquivariantGeneralizer.isInvertible [Fintype Q] [Fintype L] {A : Set Q}
    {γ : Asgn (TransVar Q L) → Proposition (TransVar Q L)}
    (heq : IsEquivariantGeneralizer A γ) (Φ₀ : Proposition (TransVar Q L)) :
    IsInvertible Φ₀ (AsgnIso A) γ := by
  rw [isInvertible_iff (asgnIso_equivalence A)]
  intro τ τ' _ _ hiso σ hsat
  obtain ⟨f, hf, rfl⟩ := (asgnIso_iff_exists_permuteAsgn A τ τ').mp hiso
  refine ⟨permuteAsgn f σ, ?_, ?_⟩
  · have hequiv := heq f hf σ
    rw [← hequiv.satisfies_iff (permuteAsgn f τ), satisfies_permuteFormula_iff]
    simpa only [permuteAsgn_inv_apply] using hsat
  · exact (asgnIso_iff_exists_permuteAsgn A _ _).mpr ⟨f⁻¹, isPermOn_inv hf, by simp⟩

end SyntacticPermutation

section ConcreteGeneralizers

variable {Q : Type u} {L : Type v}

/-- A specification `ψ` is *trace-monotone* (antitone under adding transitions) if whenever
a completion `M₂` of `M₁` satisfies `ψ`, `M₁` also satisfies `ψ`. Every safety or universal
trace-inclusion property `⟦M⟧ ⊆ Safe` has this property. -/
def IsTraceMonotoneSpec (ψ : LabeledTransitionSystem Q L → Prop) : Prop :=
  ∀ M₁ M₂, IsCompletion M₁ M₂ → ψ M₂ → ψ M₁

/-- Every trace-inclusion specification `M ↦ ⟦M⟧ ⊆ S` is trace-monotone. -/
theorem traceInclusion_isTraceMonotoneSpec (S : Set (ωSequence L)) :
    IsTraceMonotoneSpec (fun M : LabeledTransitionSystem Q L ↦ traceLanguage M ⊆ S) := by
  intro M₁ M₂ hcomp hM₂
  exact (isCompletion_traceLanguage_subset hcomp).trans hM₂

/-- The concrete safety generalizer `γ_safe(σ) := ⋀_{x ∈ V, σ(x) = 1} x`
(Section 3.2, `main.tex:489`). -/
noncomputable def gammaSafe [Fintype Q] [Fintype L]
    (σ : Asgn (TransVar Q L)) : Proposition (TransVar Q L) := by
  classical
  exact bigAnd (Finset.univ.filter fun v : TransVar Q L ↦ σ v = true) Proposition.atom

/-- `ρ ⊨ γ_safe(σ)` iff every transition present in `σ` is present in `ρ` (i.e., `M_ρ` is a
completion of `M_σ`). -/
theorem satisfies_gammaSafe_iff [Fintype Q] [Fintype L]
    (σ ρ : Asgn (TransVar Q L)) :
    Satisfies (gammaSafe σ) ρ ↔ ∀ v, σ v = true → ρ v = true := by
  classical
  unfold gammaSafe
  rw [satisfies_bigAnd_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, satisfies_atom_iff]

/-- `gammaSafe` is proper for any trace-monotone specification `ψ`. -/
theorem gammaSafe_isProper [Fintype Q] [Fintype L] (Q₀ : Set Q)
    (Φ₀ : Proposition (TransVar Q L)) {ψ : LabeledTransitionSystem Q L → Prop}
    (hmono : IsTraceMonotoneSpec ψ) :
    IsProper Φ₀ ψ (ltsOfAsgn Q₀) gammaSafe := by
  rw [isProper_iff]
  intro σ _ hnotψσ
  refine ⟨(satisfies_gammaSafe_iff σ σ).mpr (fun _ h ↦ h), ?_⟩
  intro ρ _ hψρ hsat
  have hcomp : IsCompletion (ltsOfAsgn Q₀ σ) (ltsOfAsgn Q₀ ρ) := by
    rw [isCompletion_iff]
    refine ⟨by simp only [ltsOfAsgn_start], fun p a q htr ↦ ?_⟩
    rw [ltsOfAsgn_tr_iff] at htr ⊢
    exact (satisfies_gammaSafe_iff σ ρ).mp hsat ⟨p, a, q⟩ htr
  exact hnotψσ (hmono _ _ hcomp hψρ)

/-- `gammaSafe` is equivariant under any set `A` of permutable states. -/
theorem gammaSafe_isEquivariant [Fintype Q] [Fintype L] (A : Set Q) :
    IsEquivariantGeneralizer (L := L) A gammaSafe := by
  rw [isEquivariantGeneralizer_iff]
  intro f _ σ
  rw [formulaEquiv_iff]
  intro ρ
  rw [satisfies_permuteFormula_iff, satisfies_gammaSafe_iff, satisfies_gammaSafe_iff]
  constructor
  · intro h v hv
    have h1 := h (permuteVar f⁻¹ v) hv
    simpa only [permuteAsgn_apply, inv_inv, permuteVar_apply_inv] using h1
  · intro h v hv
    have h1 := h (permuteVar f v) (by simpa only [permuteAsgn_apply, permuteVar_inv_apply] using hv)
    simpa only [permuteAsgn_apply, inv_inv] using h1

/-- `gammaSafe` is invertible for any `Φ₀` and any permutable set `A`. -/
theorem gammaSafe_isInvertible [Fintype Q] [Fintype L] (A : Set Q)
    (Φ₀ : Proposition (TransVar Q L)) :
    IsInvertible Φ₀ (AsgnIso A) gammaSafe :=
  (gammaSafe_isEquivariant A).isInvertible Φ₀

/-! ### Reachable Bad Cycles, Büchi Lasso Equivalence, and `γ_live` / `γ_LTS` -/

/-- The sub-LTS determined by a finite set of transitions `S : Finset (TransVar Q L)` and
initial state set `Q₀`. -/
def subLTS (Q₀ : Set Q) (S : Finset (TransVar Q L)) : LabeledTransitionSystem Q L where
  Tr p a q := (⟨p, a, q⟩ : TransVar Q L) ∈ S
  start := Q₀

/-- Transitions of `subLTS Q₀ S` are membership in `S`. -/
@[simp]
theorem subLTS_tr_iff (Q₀ : Set Q) (S : Finset (TransVar Q L)) (p : Q) (a : L) (q : Q) :
    (subLTS Q₀ S).Tr p a q ↔ (⟨p, a, q⟩ : TransVar Q L) ∈ S := by rfl

/-- A finite set of transitions `S` forms a *reachable bad lasso* for bad state set `B`
(`main.tex:491`) if `subLTS Q₀ S` reaches some `q ∈ B` from `Q₀` and admits a nonempty cycle
from `q` back to `q`. -/
def IsBadLasso (Q₀ B : Set Q) (S : Finset (TransVar Q L)) : Prop :=
  ∃ q₀ ∈ Q₀, ∃ q ∈ B, ∃ stem cyc : List L,
    cyc ≠ [] ∧ (subLTS Q₀ S).MTr q₀ stem q ∧ (subLTS Q₀ S).MTr q cyc q

/-- Liveness condition (`main.tex:491`): `M` has no reachable bad cycle hitting `B`. -/
def NoBadLasso (B : Set Q) (M : LabeledTransitionSystem Q L) : Prop :=
  ∀ q₀ ∈ M.start, ∀ q ∈ B, ∀ stem cyc : List L,
    cyc ≠ [] → M.MTr q₀ stem q → ¬ M.MTr q cyc q

/-- `NoBadLasso B` is antitone under adding transitions (`IsTraceMonotoneSpec`). -/
theorem noBadLasso_isTraceMonotoneSpec (B : Set Q) :
    IsTraceMonotoneSpec (L := L) (NoBadLasso B) := by
  have mtr_mono : ∀ {M₁ M₂ : LabeledTransitionSystem Q L},
      (∀ p a q, M₁.Tr p a q → M₂.Tr p a q) →
      ∀ {p μs q}, M₁.MTr p μs q → M₂.MTr p μs q := by
    intro M₁ M₂ hsub p μs q hmtr
    induction hmtr with
    | refl => exact LTS.MTr.refl
    | stepL htr _ ih => exact LTS.MTr.stepL (hsub _ _ _ htr) ih
  intro M₁ M₂ hcomp hno q₀ hq₀ q hq stem cyc hne hstem hcyc
  have ⟨hstart, hsub⟩ := (isCompletion_iff M₁ M₂).mp hcomp
  exact hno q₀ (hstart.symm ▸ hq₀) q hq stem cyc hne
    (mtr_mono hsub hstem) (mtr_mono hsub hcyc)

/-- Helper transferring `MTr` along a state permutation `f`. -/
private theorem mtr_map_perm {M₁ M₂ : LabeledTransitionSystem Q L} {f : Equiv.Perm Q}
    (htr : ∀ p a q, M₁.Tr p a q → M₂.Tr (f p) a (f q))
    {p q : Q} {μs : List L} (hm : M₁.MTr p μs q) :
    M₂.MTr (f p) μs (f q) := by
  induction hm with
  | refl => exact LTS.MTr.refl
  | stepL h _ ih => exact LTS.MTr.stepL (htr _ _ _ h) ih

/-- `NoBadLasso B` is isomorphism-invariant whenever `B` is fixed by permutations on `A`
(e.g., `Disjoint A B`). -/
theorem noBadLasso_isoInvariant {A B : Set Q} (hAB : Disjoint A B) :
    IsoInvariantSpec (L := L) A (NoBadLasso B) := by
  have forward : ∀ {M₁ M₂ : LabeledTransitionSystem Q L},
      Disjoint A M₁.start → IsomorphicUpTo A M₁ M₂ → NoBadLasso B M₁ → NoBadLasso B M₂ := by
    intro M₁ M₂ hA hiso hno q₀ hq₀ q hq stem cyc hne hstem hcyc
    rcases (isomorphicUpTo_iff A M₂ M₁).mp (isomorphicUpTo_symm hiso) with
      ⟨hstart, f, hf, htr⟩
    have hq₀' : f q₀ = q₀ := (isPermOn_iff A f).mp hf q₀
      (Set.disjoint_right.mp (((isomorphicUpTo_iff A M₁ M₂).mp hiso).1 ▸ hA) hq₀)
    have hq' : f q = q := (isPermOn_iff A f).mp hf q (Set.disjoint_right.mp hAB hq)
    have hstem₁ : M₁.MTr q₀ stem q := by
      simpa only [hq₀', hq'] using mtr_map_perm (fun p a r h ↦ (htr p a r).mp h) hstem
    have hcyc₁ : M₁.MTr q cyc q := by
      simpa only [hq'] using mtr_map_perm (fun p a r h ↦ (htr p a r).mp h) hcyc
    exact hno q₀ (hstart ▸ hq₀) q hq stem cyc hne hstem₁ hcyc₁
  rw [isoInvariantSpec_iff]
  intro M₁ M₂ hA hiso
  exact ⟨forward hA hiso,
    forward (((isomorphicUpTo_iff A M₁ M₂).mp hiso).1 ▸ hA) (isomorphicUpTo_symm hiso)⟩

/-- **Finite-state Büchi lasso characterization**: on a finite-state LTS `M`, absence of a
reachable bad cycle hitting `B` (`NoBadLasso B M`) is equivalent to having no infinite run
visiting `B` infinitely often. -/
theorem noBadLasso_iff_no_infOcc_run [Finite Q] (B : Set Q) (M : LabeledTransitionSystem Q L) :
    NoBadLasso B M ↔ ¬ ∃ xs ss, M.Run xs ss ∧ ∀ N, ∃ n ≥ N, ss n ∈ B := by
  constructor
  · rintro hno ⟨xs, ss, hrun, hinf⟩
    have hstep : ∀ n : ℕ, ∃ m, n < m ∧ ss m ∈ B := by
      intro n
      obtain ⟨m, hm, hB⟩ := hinf (n + 1)
      exact ⟨m, by omega, hB⟩
    choose next hnext_gt hnext_B using hstep
    let idx : ℕ → ℕ := Nat.rec (next 0) (fun _ acc ↦ next acc)
    have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ (fun k ↦ hnext_gt (idx k))
    have hidx_B : ∀ k, ss (idx k) ∈ B := by
      intro k
      cases k with
      | zero => exact hnext_B 0
      | succ k => exact hnext_B (idx k)
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k ↦ ss (idx k))
    wlog hij : i < j generalizing i j
    · exact this j i hne.symm heq.symm (by omega)
    have hlt : idx i < idx j := hidx_strict hij
    have hstem : M.MTr (ss 0) (xs.extract 0 (idx i)) (ss (idx i)) :=
      hrun.trans.extract_mTr (Nat.zero_le _)
    have hcyc : M.MTr (ss (idx i)) (xs.extract (idx i) (idx j)) (ss (idx j)) :=
      hrun.trans.extract_mTr (le_of_lt hlt)
    rw [← heq] at hcyc
    have hcyc_ne : xs.extract (idx i) (idx j) ≠ [] := by
      intro hemp
      have hlen : (xs.extract (idx i) (idx j)).length = 0 := by rw [hemp]; rfl
      rw [ωSequence.length_extract] at hlen
      omega
    exact hno (ss 0) hrun.start (ss (idx i)) (hidx_B i) _ _ hcyc_ne hstem hcyc
  · intro hnoInf q₀ hq₀ q hq stem cyc hne hstem hcyc
    have hpos : 0 < cyc.length := List.length_pos_of_ne_nil hne
    have : Inhabited L := ⟨cyc.head hne⟩
    let ts : ωSequence Q := ωSequence.mk (fun _ ↦ q)
    let μls : ωSequence (List L) := ωSequence.mk (fun _ ↦ cyc)
    obtain ⟨ssCyc, hωCyc, hcum⟩ :=
      LTS.OmegaExecution.flatten_mTr (ts := ts) (μls := μls) (fun _ ↦ hcyc) (fun _ ↦ hpos)
    have h0 : ssCyc 0 = q := by
      have hc0 := hcum 0
      simpa [μls, ts, ωSequence.cumLen_zero] using hc0
    obtain ⟨ss, hω, hs0, _, hdrop⟩ :=
      LTS.OmegaExecution.append hstem hωCyc h0
    apply hnoInf
    refine ⟨stem ++ω μls.flatten, ss, ⟨hs0.symm ▸ hq₀, hω⟩, fun N ↦ ?_⟩
    have hcum_ge : ∀ k, k ≤ μls.cumLen k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [ωSequence.cumLen_succ]
        change k + 1 ≤ μls.cumLen k + cyc.length
        omega
    refine ⟨μls.cumLen N + stem.length, by have := hcum_ge N; omega, ?_⟩
    have hdrop_at := congrArg (fun s : ωSequence Q ↦ s (μls.cumLen N)) hdrop
    change ss (μls.cumLen N + stem.length) = ssCyc (μls.cumLen N) at hdrop_at
    rw [hdrop_at, hcum N]
    exact hq

/-- Lifting multistep transitions from `subLTS Q₀ S` to `ltsOfAsgn Q₀ ρ` whenever `ρ` enables
every transition in `S`. -/
private theorem mtr_ltsOfAsgn_of_subLTS {Q₀ : Set Q} {S : Finset (TransVar Q L)}
    {ρ : Asgn (TransVar Q L)} (hρ : ∀ v ∈ S, ρ v = true) {x y : Q} {μl : List L}
    (h : (subLTS Q₀ S).MTr x μl y) : (ltsOfAsgn Q₀ ρ).MTr x μl y := by
  induction h with
  | refl => exact LTS.MTr.refl
  | stepL ht _ ih => exact LTS.MTr.stepL ((ltsOfAsgn_tr_iff Q₀ ρ _ _ _).mpr (hρ _ ht)) ih

/-- Extracting a finite transition subset witnessing a multistep transition in `ltsOfAsgn`. -/
private theorem exists_finset_mtr_of_ltsOfAsgn {Q₀ : Set Q} {σ : Asgn (TransVar Q L)}
    {p q : Q} {μs : List L} (hm : (ltsOfAsgn Q₀ σ).MTr p μs q) :
    ∃ S : Finset (TransVar Q L), (∀ v ∈ S, σ v = true) ∧ (subLTS Q₀ S).MTr p μs q := by
  classical
  induction hm with
  | refl => exact ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), LTS.MTr.refl⟩
  | @stepL s₁ μ s₂ μs s₃ htr _ ih =>
    rcases ih with ⟨S, hS, hmS⟩
    have mtr_sub : ∀ {S₁ S₂ : Finset (TransVar Q L)}, S₁ ⊆ S₂ →
        ∀ {x μl y}, (subLTS Q₀ S₁).MTr x μl y → (subLTS Q₀ S₂).MTr x μl y := by
      intro S₁ S₂ hsub x μl y h
      induction h with
      | refl => exact LTS.MTr.refl
      | stepL ht _ ih' => exact LTS.MTr.stepL (hsub ht) ih'
    refine ⟨insert ⟨s₁, μ, s₂⟩ S, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · exact (ltsOfAsgn_tr_iff Q₀ σ s₁ μ s₂).mp htr
      · exact hS v hmem
    · exact LTS.MTr.stepL (Finset.mem_insert_self _ _)
        (mtr_sub (Finset.subset_insert _ _) hmS)

/-- Concrete bad-cycle liveness generalizer `γ_live(σ)` (`main.tex:491`): disjunction over all
reachable bad lassos present in `M_σ` of the conjunction of their transitions. -/
noncomputable def gammaLive [Fintype Q] [Fintype L] (Q₀ B : Set Q)
    (σ : Asgn (TransVar Q L)) : Proposition (TransVar Q L) := by
  classical
  exact bigOr
    (Finset.univ.filter fun S : Finset (TransVar Q L) ↦
      (∀ v ∈ S, σ v = true) ∧ IsBadLasso Q₀ B S)
    (fun S ↦ bigAnd S Proposition.atom)

/-- Satisfaction characterization of `gammaLive`. -/
theorem satisfies_gammaLive_iff [Fintype Q] [Fintype L] (Q₀ B : Set Q)
    (σ ρ : Asgn (TransVar Q L)) :
    Satisfies (gammaLive Q₀ B σ) ρ ↔
      ∃ S : Finset (TransVar Q L),
        (∀ v ∈ S, σ v = true) ∧ IsBadLasso Q₀ B S ∧ (∀ v ∈ S, ρ v = true) := by
  classical
  unfold gammaLive
  rw [satisfies_bigOr_iff]
  constructor
  · rintro ⟨S, hS, hsat⟩
    obtain ⟨hσ, hlasso⟩ := (Finset.mem_filter.mp hS).2
    refine ⟨S, hσ, hlasso, fun v hv ↦ ?_⟩
    exact (satisfies_atom_iff v ρ).mp ((satisfies_bigAnd_iff S Proposition.atom ρ).mp hsat v hv)
  · rintro ⟨S, hσ, hlasso, hρ⟩
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hσ, hlasso⟩, ?_⟩
    rw [satisfies_bigAnd_iff]
    intro v hv
    exact (satisfies_atom_iff v ρ).mpr (hρ v hv)

/-- `gammaLive` is proper for `NoBadLasso B`. -/
theorem gammaLive_isProper [Fintype Q] [Fintype L] (Q₀ B : Set Q)
    (Φ₀ : Proposition (TransVar Q L)) :
    IsProper Φ₀ (NoBadLasso B) (ltsOfAsgn Q₀) (gammaLive Q₀ B) := by
  classical
  have mtr_sub : ∀ {S₁ S₂ : Finset (TransVar Q L)}, S₁ ⊆ S₂ →
      ∀ {x μl y}, (subLTS Q₀ S₁).MTr x μl y → (subLTS Q₀ S₂).MTr x μl y := by
    intro S₁ S₂ hsub x μl y h
    induction h with
    | refl => exact LTS.MTr.refl
    | stepL ht _ ih' => exact LTS.MTr.stepL (hsub ht) ih'
  rw [isProper_iff]
  intro σ _ hnotLive
  refine ⟨?_, ?_⟩
  · rw [satisfies_gammaLive_iff]
    have hex : ∃ q₀ ∈ Q₀, ∃ q ∈ B, ∃ stem cyc : List L,
        cyc ≠ [] ∧ (ltsOfAsgn Q₀ σ).MTr q₀ stem q ∧ (ltsOfAsgn Q₀ σ).MTr q cyc q := by
      by_contra h
      push Not at h
      exact hnotLive (fun q₀ hq₀ ↦ h q₀ ((ltsOfAsgn_start Q₀ σ) ▸ hq₀))
    rcases hex with ⟨q₀, hq₀, q, hq, stem, cyc, hne, hstem, hcyc⟩
    obtain ⟨S₁, hS₁σ, hS₁m⟩ := exists_finset_mtr_of_ltsOfAsgn hstem
    obtain ⟨S₂, hS₂σ, hS₂m⟩ := exists_finset_mtr_of_ltsOfAsgn hcyc
    refine ⟨S₁ ∪ S₂, ?_, ⟨q₀, hq₀, q, hq, stem, cyc, hne,
      mtr_sub Finset.subset_union_left hS₁m,
      mtr_sub Finset.subset_union_right hS₂m⟩, ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact hS₁σ v h1
      · exact hS₂σ v h2
    · intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact hS₁σ v h1
      · exact hS₂σ v h2
  · intro ρ _ hliveρ hsat
    obtain ⟨S, _, ⟨q₀, hq₀, q, hq, stem, cyc, hne, hstem, hcyc⟩, hρ⟩ :=
      (satisfies_gammaLive_iff Q₀ B σ ρ).mp hsat
    exact hliveρ q₀ ((ltsOfAsgn_start Q₀ ρ).symm ▸ hq₀) q hq stem cyc hne
      (mtr_ltsOfAsgn_of_subLTS hρ hstem) (mtr_ltsOfAsgn_of_subLTS hρ hcyc)

/-- Permuting a transition set `S` by `f ∈ Perm_A(Q)` preserves `IsBadLasso Q₀ B` whenever `A`
is disjoint from `Q₀` and `B`. -/
private theorem isBadLasso_image_permuteVar [DecidableEq Q] [DecidableEq L]
    {A Q₀ B : Set Q} (hAQ₀ : Disjoint A Q₀) (hAB : Disjoint A B)
    {f : Equiv.Perm Q} (hf : IsPermOn A f) {S : Finset (TransVar Q L)}
    (h : IsBadLasso Q₀ B S) :
    IsBadLasso Q₀ B (S.image (permuteVar f)) := by
  rcases h with ⟨q₀, hq₀, q, hq, stem, cyc, hne, hstem, hcyc⟩
  have htr : ∀ p a r, (subLTS Q₀ S).Tr p a r →
      (subLTS Q₀ (S.image (permuteVar f))).Tr (f p) a (f r) := by
    intro p a r ht
    exact Finset.mem_image.mpr ⟨⟨p, a, r⟩, ht, rfl⟩
  have hq₀f : f q₀ = q₀ := (isPermOn_iff A f).mp hf q₀ (Set.disjoint_right.mp hAQ₀ hq₀)
  have hqf : f q = q := (isPermOn_iff A f).mp hf q (Set.disjoint_right.mp hAB hq)
  refine ⟨q₀, hq₀, q, hq, stem, cyc, hne, ?_, ?_⟩
  · simpa only [hq₀f, hqf] using mtr_map_perm htr hstem
  · simpa only [hqf] using mtr_map_perm htr hcyc

/-- `gammaLive` is equivariant under `A`-permutations whenever `A` is disjoint from `Q₀` and `B`. -/
theorem gammaLive_isEquivariant [Fintype Q] [Fintype L] {A Q₀ B : Set Q}
    (hAQ₀ : Disjoint A Q₀) (hAB : Disjoint A B) :
    IsEquivariantGeneralizer (L := L) A (gammaLive Q₀ B) := by
  classical
  rw [isEquivariantGeneralizer_iff]
  intro f hf σ
  rw [formulaEquiv_iff]
  intro ρ
  rw [satisfies_permuteFormula_iff, satisfies_gammaLive_iff, satisfies_gammaLive_iff]
  constructor
  · rintro ⟨S, hσ, hlasso, hρ⟩
    refine ⟨S.image (permuteVar f), ?_, isBadLasso_image_permuteVar hAQ₀ hAB hf hlasso, ?_⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      simpa only [permuteAsgn_apply, permuteVar_inv_apply] using hσ u hu
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      have h1 := hρ u hu
      simpa only [permuteAsgn_apply, inv_inv] using h1
  · rintro ⟨S, hσ, hlasso, hρ⟩
    refine ⟨S.image (permuteVar f⁻¹), ?_,
      isBadLasso_image_permuteVar hAQ₀ hAB (isPermOn_inv hf) hlasso, ?_⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact hσ u hu
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      simpa only [permuteAsgn_apply, inv_inv, permuteVar_apply_inv] using hρ u hu

/-- The combined concrete LTS generalizer `γ_LTS(σ) := γ_safe(σ) ∨ γ_live(σ)`
(Section 3.2, `main.tex:485-486`). -/
noncomputable def gammaLTS [Fintype Q] [Fintype L] (Q₀ B : Set Q)
    (σ : Asgn (TransVar Q L)) : Proposition (TransVar Q L) :=
  Proposition.or (gammaSafe σ) (gammaLive Q₀ B σ)

/-- `gammaLTS` is proper (`main.tex:493`) for any combined safety-and-liveness specification
`ψ(M) := ψ_safe(M) ∧ NoBadLasso B M` with trace-monotone `ψ_safe`. -/
theorem gammaLTS_isProper [Fintype Q] [Fintype L] (Q₀ B : Set Q)
    (Φ₀ : Proposition (TransVar Q L)) {ψSafe : LabeledTransitionSystem Q L → Prop}
    (hmono : IsTraceMonotoneSpec ψSafe) :
    IsProper Φ₀ (fun M ↦ ψSafe M ∧ NoBadLasso B M) (ltsOfAsgn Q₀) (gammaLTS Q₀ B) := by
  have hmonoBoth : IsTraceMonotoneSpec (fun M : LabeledTransitionSystem Q L ↦
      ψSafe M ∧ NoBadLasso B M) := by
    intro M₁ M₂ hcomp ⟨hs, hl⟩
    exact ⟨hmono M₁ M₂ hcomp hs, noBadLasso_isTraceMonotoneSpec B M₁ M₂ hcomp hl⟩
  have hsProper := gammaSafe_isProper Q₀ Φ₀ hmonoBoth
  have hlProper := gammaLive_isProper Q₀ B Φ₀
  rw [isProper_iff]
  intro σ hΦσ hnotψσ
  refine ⟨?_, ?_⟩
  · exact (satisfies_or_iff _ _ σ).mpr (Or.inl (hsProper.self_inclusion hΦσ hnotψσ))
  · intro ρ hΦρ ⟨hψsρ, hψlρ⟩ hsat
    rcases (satisfies_or_iff _ _ ρ).mp hsat with hsafe | hlive
    · exact hsProper.correct_exclusion hΦσ hnotψσ hΦρ ⟨hψsρ, hψlρ⟩ hsafe
    · obtain ⟨S, _, ⟨q₀, hq₀, q, hq, stem, cyc, hne, hstem, hcyc⟩, hρ⟩ :=
        (satisfies_gammaLive_iff Q₀ B σ ρ).mp hlive
      exact hψlρ q₀ ((ltsOfAsgn_start Q₀ ρ).symm ▸ hq₀) q hq stem cyc hne
        (mtr_ltsOfAsgn_of_subLTS hρ hstem) (mtr_ltsOfAsgn_of_subLTS hρ hcyc)

/-- `gammaLTS` is equivariant under `A`-permutations when `A` is disjoint from `Q₀` and `B`. -/
theorem gammaLTS_isEquivariant [Fintype Q] [Fintype L] {A Q₀ B : Set Q}
    (hAQ₀ : Disjoint A Q₀) (hAB : Disjoint A B) :
    IsEquivariantGeneralizer (L := L) A (gammaLTS Q₀ B) := by
  have hs := gammaSafe_isEquivariant (L := L) A
  have hl := gammaLive_isEquivariant (L := L) hAQ₀ hAB
  rw [isEquivariantGeneralizer_iff]
  intro f hf σ
  rw [formulaEquiv_iff]
  intro ρ
  rw [satisfies_permuteFormula_iff]
  unfold gammaLTS
  rw [satisfies_or_iff, satisfies_or_iff]
  have hs' := ((hs f hf σ).satisfies_iff ρ)
  have hl' := ((hl f hf σ).satisfies_iff ρ)
  rw [satisfies_permuteFormula_iff] at hs' hl'
  exact or_congr hs' hl'

/-- `gammaLTS` is invertible (`main.tex:673`) whenever `A` is disjoint from `Q₀` and `B`. -/
theorem gammaLTS_isInvertible [Fintype Q] [Fintype L] {A Q₀ B : Set Q}
    (hAQ₀ : Disjoint A Q₀) (hAB : Disjoint A B) (Φ₀ : Proposition (TransVar Q L)) :
    IsInvertible Φ₀ (AsgnIso A) (gammaLTS Q₀ B) :=
  (gammaLTS_isEquivariant hAQ₀ hAB).isInvertible Φ₀

end ConcreteGeneralizers

section ConcretePermuter

variable {Q : Type u} {L : Type v}

/-- Concrete syntactic LTS permuter `π_LTS(σ₂, φ)` (Section 4.4, `main.tex:773-777`): identifies
a state permutation `f ∈ Perm_A(Q)` witnessing `σ₁ ≃[A] σ₂` with `γ(σ₁) = φ` and applies
`f` syntactically to `φ`. -/
noncomputable def permLTS (A : Set Q)
    (γ : Asgn (TransVar Q L) → Proposition (TransVar Q L))
    (σ₂ : Asgn (TransVar Q L)) (φ : Proposition (TransVar Q L)) :
    Proposition (TransVar Q L) := by
  classical
  exact if h : ∃ σ₁ : Asgn (TransVar Q L), ∃ f : Equiv.Perm Q,
      IsPermOn A f ∧ permuteAsgn f σ₁ = σ₂ ∧ γ σ₁ = φ
    then permuteFormula h.choose_spec.choose φ
    else φ

/-- **Concrete LTS permuter soundness (`main.tex:807`)**: for every `A`-equivariant generalizer
`γ` (in particular `gammaSafe` and `gammaLTS`), `permLTS A γ` is a strong permuter (and hence
also satisfies `IsPermuter`). -/
theorem permLTS_isStrongPermuter (A : Set Q)
    {γ : Asgn (TransVar Q L) → Proposition (TransVar Q L)}
    (heq : IsEquivariantGeneralizer A γ) :
    IsStrongPermuter (AsgnIso A) γ (permLTS A γ) := by
  classical
  rw [isStrongPermuter_iff]
  intro ρ σ hiso
  obtain ⟨f₀, hf₀, rfl⟩ := (asgnIso_iff_exists_permuteAsgn A σ ρ).mp hiso
  have hex : ∃ σ₁ : Asgn (TransVar Q L), ∃ f : Equiv.Perm Q,
      IsPermOn A f ∧ permuteAsgn f σ₁ = permuteAsgn f₀ σ ∧ γ σ₁ = γ σ :=
    ⟨σ, f₀, hf₀, rfl, rfl⟩
  unfold permLTS
  split_ifs
  obtain ⟨hf, hpermEq, hγEq⟩ := hex.choose_spec.choose_spec
  generalize hex.choose_spec.choose = f at hf hpermEq ⊢
  generalize hex.choose = σ₁ at hpermEq hγEq
  rw [← hγEq, ← hpermEq]
  exact heq f hf σ₁

/-- Incremental single-`γ` syntactic permutation closure (Section 4.4, `main.tex:715-720, 760-777`):
evaluates `γ(ρ)` once and takes the disjunction of `permuteFormula f (γ ρ)` over all
`f ∈ Perm_A(Q)`. -/
noncomputable def permClosureLTS [Fintype Q] [DecidableEq Q] (A : Set Q)
    (γ : Asgn (TransVar Q L) → Proposition (TransVar Q L))
    (ρ : Asgn (TransVar Q L)) : Proposition (TransVar Q L) := by
  classical
  exact bigOr (Finset.univ.filter fun f : Equiv.Perm Q ↦ IsPermOn A f)
    (fun f ↦ permuteFormula f (γ ρ))

/-- For every `A`-equivariant generalizer `γ`, the incremental syntactic closure
`permClosureLTS A γ ρ` is logically equivalent to `equivClosure (AsgnIso A) γ ρ` for all `ρ`. -/
theorem permClosureLTS_equiv_equivClosure [Fintype Q] [DecidableEq Q] [Fintype L] (A : Set Q)
    {γ : Asgn (TransVar Q L) → Proposition (TransVar Q L)}
    (heq : IsEquivariantGeneralizer A γ) (ρ : Asgn (TransVar Q L)) :
    FormulaEquiv (permClosureLTS A γ ρ) (equivClosure (AsgnIso A) γ ρ) := by
  classical
  rw [formulaEquiv_iff]
  intro τ
  unfold permClosureLTS
  rw [satisfies_bigOr_iff, satisfies_equivClosure_iff]
  constructor
  · rintro ⟨f, hfmem, hsat⟩
    have hf : IsPermOn A f := (Finset.mem_filter.mp hfmem).2
    refine ⟨permuteAsgn f ρ, ?_, ((heq f hf ρ).satisfies_iff τ).mp hsat⟩
    exact (asgnIso_iff_exists_permuteAsgn A _ _).mpr ⟨f⁻¹, isPermOn_inv hf, by simp⟩
  · rintro ⟨σ, hiso, hsat⟩
    obtain ⟨f, hf, hEq⟩ := (asgnIso_iff_exists_permuteAsgn A ρ σ).mp
      ((asgnIso_equivalence A).symm hiso)
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩, ?_⟩
    rw [← hEq] at hsat
    exact ((heq f hf ρ).satisfies_iff τ).mpr hsat

/-- **Concrete end-to-end instantiation (`main.tex:807-811`)**:
Instantiating `gcg_≃[Φ₀, ψ, γ_π]` with `γ := gammaLTS M₀.start B` and `π := permLTS A γ`
(for `A = defaultPermutableStates M₀`, `Disjoint A B`, `Φ₀ = completionFormula M₀ ∧ Φextra`
iso-invariant, and trace-monotone iso-invariant `ψSafe`) satisfies:
1. soundness, termination, and completeness modulo isomorphisms (`thm_correctness` / Problem 5),
2. Properties 1, 2, and invariant Property 3 (`thm_properties123`),
3. unconstrained invertibility of `γ_π` and Property 4 invariant (`thm_property4` &
   `thm_permuter`). -/
theorem concrete_lts_permuter_full_correctness [Fintype Q] [Fintype L]
    (M₀ : LabeledTransitionSystem Q L) (B : Set Q)
    (Φextra : Proposition (TransVar Q L))
    (ψSafe : LabeledTransitionSystem Q L → Prop)
    (hAB : Disjoint (defaultPermutableStates M₀) B)
    (hΦextraIso : IsoInvariantFormula (AsgnIso (defaultPermutableStates M₀)) Φextra)
    (hψSafeIso : IsoInvariantSpec (defaultPermutableStates M₀) ψSafe)
    (hψSafeMono : IsTraceMonotoneSpec ψSafe) :
    let A := defaultPermutableStates M₀
    let Φ₀ := Proposition.and (completionFormula M₀) Φextra
    let ψ : LabeledTransitionSystem Q L → Prop := fun M ↦ ψSafe M ∧ NoBadLasso B M
    let γ := gammaLTS M₀.start B
    let π := permLTS A γ
    let γπ := permuterClosure (AsgnIso A) γ π
    (∀ st, GCGIsoCompleteRun Φ₀ ψ (ltsOfAsgn M₀.start) (AsgnIso A) γπ st →
      SolvesCompletionEnumModIso M₀ A (ltsOfAsgn M₀.start '' st.sol)
        (fun M ↦ Satisfies Φextra (asgnOfLTS M)) ψ) ∧
    (¬ ∃ run : ℕ → GCGState (TransVar Q L), run 0 = GCGState.init Φ₀ ∧
      ∀ n, GCGIsoStep ψ (ltsOfAsgn M₀.start) (AsgnIso A) γπ (run n) (run (n + 1))) ∧
    (∀ n st, GCGIsoPartialRun Φ₀ ψ (ltsOfAsgn M₀.start) (AsgnIso A) γπ n st →
      PropertySol Φ₀ (AsgnIso A) st ∧
      PropertyCand Φ₀ (AsgnIso A) st ∧
      PropertyGen Φ₀ (AsgnIso A) γπ st ∧
      PropertyPru Φ₀ (AsgnIso A) st) ∧
    IsInvertible Φ₀ (AsgnIso A) γπ := by
  intro A Φ₀ ψ γ π γπ
  have heqv : Equivalence (AsgnIso (L := L) A) := asgnIso_equivalence A
  have hAQ₀ : Disjoint A M₀.start := disjoint_defaultPermutableStates_start M₀
  have hΦiso : IsoInvariantFormula (AsgnIso A) Φ₀ := by
    rw [isoInvariantFormula_iff]
    intro σ ρ hiso
    rw [satisfies_and_iff, satisfies_and_iff]
    exact and_congr (completionFormula_isoInvariant M₀ hiso)
      ((isoInvariantFormula_iff _ _).mp hΦextraIso σ ρ hiso)
  have hψiso : IsoInvariantModelSpec (AsgnIso A) ψ (ltsOfAsgn M₀.start) := by
    rw [isoInvariantModelSpec_iff]
    intro σ ρ hiso
    have hM := (asgnIso_iff_isomorphicUpTo A M₀.start σ ρ).mp hiso
    have hAQ₀' : Disjoint A (ltsOfAsgn M₀.start σ).start := by
      simpa only [ltsOfAsgn_start] using hAQ₀
    exact and_congr ((isoInvariantSpec_iff A ψSafe).mp hψSafeIso _ _ hAQ₀' hM)
      ((isoInvariantSpec_iff A (NoBadLasso B)).mp (noBadLasso_isoInvariant hAB) _ _ hAQ₀' hM)
  have hproper : IsProper Φ₀ ψ (ltsOfAsgn M₀.start) γ :=
    gammaLTS_isProper M₀.start B Φ₀ hψSafeMono
  have hequiv : IsEquivariantGeneralizer A γ := gammaLTS_isEquivariant hAQ₀ hAB
  have hinv : IsInvertible Φ₀ (AsgnIso A) γ := hequiv.isInvertible Φ₀
  have hstrong : IsStrongPermuter (AsgnIso A) γ π := permLTS_isStrongPermuter A hequiv
  have hperm : IsPermuter Φ₀ ψ (ltsOfAsgn M₀.start) (AsgnIso A) γ π := hstrong.toIsPermuter
  have hpProper : IsProper Φ₀ ψ (ltsOfAsgn M₀.start) γπ :=
    permuterClosure_isProper heqv hΦiso hψiso hproper hperm
  have hcorr := thm_permuter_correctness heqv hΦiso hψiso hproper hperm
  have hpru := thm_permuter_property4_invariant heqv hΦiso hψiso hproper hinv hperm
  refine ⟨fun st hrun ↦ gcgIso_solves_completionEnumModIso M₀ A Φextra ψ γπ hpProper hrun,
    hcorr.2.1, fun n st hrun ↦ ?_,
    thm_permuter_invertible_of_strongPermuter heqv hinv hstrong⟩
  have h123 := thm_permuter_properties123 heqv hΦiso hψiso hproper hperm hrun
  exact ⟨h123.1, h123.2.1, h123.2.2.1, (maintainsPropertyPru_iff _ _ _ _ _).mp hpru n st hrun⟩

end ConcretePermuter

end Papers.arxiv_2306_02967
