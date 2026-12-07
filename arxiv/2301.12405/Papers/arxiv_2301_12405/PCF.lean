module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain Theory in Constructive
   and Predicative Univalent Foundations", arXiv:2301.12405 (v8),
   https://arxiv.org/abs/2301.12405v8. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.TypeTheory.SimpleType
public import Papers.arxiv_2301_12405.BasicDcpo
public import Papers.arxiv_2301_12405.Lifting
public import Papers.arxiv_2301_12405.QuotientsAndWTypes

/-!
# Scott's Model of PCF, Computational Adequacy, and Semidecidability

Chapter 5, Section 5.2 (`mainmatter/applications.tex`, lines 373–1338) of Tom de Jong,
*Domain Theory in Constructive and Predicative Univalent Foundations* (`arXiv:2301.12405v8`),
formalized under standard Lean axioms.

## Main declarations and source correspondence

- §5.2.1 (PCF types, `def:PCFterms`, `def:PCFnumerals`) → `PCFType`, `PCFTerm`, `pcfNumeral`.
- §5.2.1 (`def:small-step`, `def:refltransclos`, `refltransreduce`) →
  `PCFSmallStepPre`, `PCFSmallStep`, `ReflTransPre`, `ReflTransClos`, `reflTransClosUniversalEquiv`,
  `reflTransClos_le_iff`, `PCFSteps`, `pcfSteps_congruence`.
- §5.2.2 (`densemnumeral`) → `pcfDenoteBundled`, `pcfDenoteType`, `pcfDenoteTerm`,
  `pcfDenoteTerm_numeral`.
- §5.2.3 (Soundness, `Adequacy`, `def:R`, `logicalrelationsmall-step`, `logicalrelationbottom`,
  `mainlemma`) →
  `pcf_soundness`, `pcf_denote_k_zero_ne_k_succ_pred_zero`, `pcf_soundness_not_converse`,
  `pcfLogicalRel`, `pcfLogicalRelType`, `pcfLogicalRel_of_steps`, `pcfLogicalRel_bot`,
  `pcfLogicalRel_dirSup`, `pcfLogicalRel_fix`, `pcf_fundamental_theorem`,
  `pcf_computational_adequacy`, `pcf_denote_eq_numeral_iff`, `IsTotalFunctional`,
  `pcf_adequacy_of_totalFunctional`.
- §5.2.4 (`kstep-refltransclos`, `refltransclos-k-step-refltransclos`,
  `decidable-k-step-refl-trans-clos`, `semidecidability-of-PCF-props`) → `KStepPre`, `KStepClos`,
  `reflTransClosEquivTruncExistsKStepClos`, `IsSingleValuedRel`, `decidableType_kStepClos`,
  `pcfTermEquivWType`, `hasDecidableEqType_pcfTerm`, `pcfSmallStep_singleValued`,
  `decidableType_sigma_pcfSmallStep`, `pcf_isDefined_isSemidecidable`, `LiftingSemidecidable`,
  `pcfDenoteBaseSemidec`.

## Foundational notes

- In Definition 5.2.14 (`def:R`, `mainmatter/applications.tex`, line 893), quantifying
  predicatively over `d : ⟦τ⟧` in `Type 1` places the explicit subsingleton-type witness
  `pcfLogicalRelType` in `Type 1` (`Omega.{1}`) without propositional resizing, paired with
  `pcfLogicalRel` in `Prop`.

## Formalization Notes

- `mainmatter/applications.tex`, line 867 (`arXiv:2301.12405v8`): writes
  `⟦k zero⟧ = ⟦k (succ (pred zero))⟧`, whereas `⟦pred zero⟧ = η(0)` makes the RHS `x ↦ η(1)`
  (`pcf_denote_k_zero_ne_k_succ_pred_zero`); swapping to `k (pred (succ zero))` repairs the example
  (`pcf_soundness_not_converse`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12405

/-! ## PCF syntax and small-step operational semantics -/

/-- PCF types, reusing the canonical simple type hierarchy `SimpleType`. -/
abbrev PCFType : Type := SimpleType
/-- Combinatory PCF terms indexed by `PCFType`. -/
inductive PCFTerm : PCFType → Type
  /-- Ground constant representing `0` at the base type. -/
  | zero : PCFTerm .base
  /-- Successor constant of type `ι ⇒ ι`. -/
  | succ : PCFTerm (.arrow .base .base)
  /-- Predecessor constant of type `ι ⇒ ι`. -/
  | pred : PCFTerm (.arrow .base .base)
  /-- Conditional test-for-zero constant of type `ι ⇒ ι ⇒ ι ⇒ ι`. -/
  | ifz : PCFTerm (.arrow .base (.arrow .base (.arrow .base .base)))
  /-- Combinator `k` of type `σ ⇒ τ ⇒ σ`. -/
  | k {σ τ : PCFType} : PCFTerm (.arrow σ (.arrow τ σ))
  /-- Combinator `s` of type `(σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ`. -/
  | s {σ τ ρ : PCFType} :
      PCFTerm (.arrow (.arrow σ (.arrow τ ρ)) (.arrow (.arrow σ τ) (.arrow σ ρ)))
  /-- Fixed-point combinator `fix` of type `(σ ⇒ σ) ⇒ σ`. -/
  | fix {σ : PCFType} : PCFTerm (.arrow (.arrow σ σ) σ)
  /-- Typed left-associative term application. -/
  | app {σ τ : PCFType} : PCFTerm (.arrow σ τ) → PCFTerm σ → PCFTerm τ
/-- Canonical PCF numeral associated to a natural number `n`. -/
def pcfNumeral : ℕ → PCFTerm .base | 0 => .zero | n + 1 => .app .succ (pcfNumeral n)
@[simp] theorem pcfNumeral_zero : pcfNumeral 0 = .zero := rfl
@[simp] theorem pcfNumeral_succ (n : ℕ) : pcfNumeral (n + 1) = .app .succ (pcfNumeral n) := rfl
/-- Untruncated small-step reduction pre-relation between PCF terms of the same type. -/
inductive PCFSmallStepPre : ∀ {σ : PCFType}, PCFTerm σ → PCFTerm σ → Type
  /-- Predecessor of numeral zero reduces to numeral zero. -/
  | pred_zero : PCFSmallStepPre (.app .pred (pcfNumeral 0)) (pcfNumeral 0)
  /-- Predecessor of a successor numeral reduces to the preceding numeral. -/
  | pred_succ (n : ℕ) : PCFSmallStepPre (.app .pred (pcfNumeral (n + 1))) (pcfNumeral n)
  /-- Zero branch of conditional `ifz` on numeral zero. -/
  | ifz_zero (s t : PCFTerm .base) : PCFSmallStepPre (.app (.app (.app .ifz s) t) (pcfNumeral 0)) s
  /-- Nonzero branch of conditional `ifz` on a successor numeral. -/
  | ifz_succ (s t : PCFTerm .base) (n : ℕ) :
      PCFSmallStepPre (.app (.app (.app .ifz s) t) (pcfNumeral (n + 1))) t
  /-- Reduction rule for the `k` combinator. -/
  | k_step {σ τ : PCFType} (s : PCFTerm σ) (t : PCFTerm τ) : PCFSmallStepPre (.app (.app .k s) t) s
  /-- Reduction rule for the `s` combinator. -/
  | s_step {σ τ ρ : PCFType} (f : PCFTerm (.arrow σ (.arrow τ ρ))) (g : PCFTerm (.arrow σ τ))
      (t : PCFTerm σ) : PCFSmallStepPre (.app (.app (.app .s f) g) t) (.app (.app f t) (.app g t))
  /-- Unfolding reduction rule for the `fix` combinator. -/
  | fix_step {σ : PCFType} (f : PCFTerm (.arrow σ σ)) :
      PCFSmallStepPre (.app .fix f) (.app f (.app .fix f))
  /-- Left-application congruence rule. -/
  | app_left {σ τ : PCFType} {f g : PCFTerm (.arrow σ τ)} (t : PCFTerm σ) :
      PCFSmallStepPre f g → PCFSmallStepPre (.app f t) (.app g t)
  /-- Argument congruence rule under `succ`. -/
  | succ_cong {s t : PCFTerm .base} :
      PCFSmallStepPre s t → PCFSmallStepPre (.app .succ s) (.app .succ t)
  /-- Argument congruence rule under `pred`. -/
  | pred_cong {s t : PCFTerm .base} :
      PCFSmallStepPre s t → PCFSmallStepPre (.app .pred s) (.app .pred t)
  /-- Condition-argument congruence rule under `ifz`. -/
  | ifz_cong (s t : PCFTerm .base) {r r' : PCFTerm .base} : PCFSmallStepPre r r' →
      PCFSmallStepPre (.app (.app (.app .ifz s) t) r) (.app (.app (.app .ifz s) t) r')
/-- Propositionally truncated small-step reduction relation on PCF terms. -/
def PCFSmallStep {σ : PCFType} (s t : PCFTerm σ) : Type := Trunc (PCFSmallStepPre s t)
/-- Subsingleton instance for the propositionally truncated small-step relation. -/
instance instSubsingletonPCFSmallStep {σ : PCFType} (s t : PCFTerm σ) :
    Subsingleton (PCFSmallStep s t) := inferInstanceAs (Subsingleton (Trunc _))
/-- Propositional bridge predicate for one-step PCF reduction. -/
def PCFSmallStepProp {σ : PCFType} (s t : PCFTerm σ) : Prop := Nonempty (PCFSmallStepPre s t)
@[simp] theorem nonempty_pcfSmallStep_iff {σ : PCFType} {s t : PCFTerm σ} :
    Nonempty (PCFSmallStep s t) ↔ PCFSmallStepProp s t := nonempty_trunc_iff
/-- Untruncated inductive reflexive-transitive pre-closure of a type-valued binary relation. -/
inductive ReflTransPre.{u, v} {X : Type u} (R : X → X → Type v) : X → X → Type (max u v)
  /-- Inclusion of a base relation witness. -/
  | extend {x y : X} : R x y → ReflTransPre R x y
  /-- Reflexive zero-step witness. -/
  | refl (x : X) : ReflTransPre R x x
  /-- Transitive composition of pre-closure witnesses. -/
  | trans {x y z : X} : ReflTransPre R x y → ReflTransPre R y z → ReflTransPre R x z
/-- Propositionally truncated reflexive-transitive closure of a binary relation `R`. -/
def ReflTransClos.{u, v} {X : Type u} (R : X → X → Type v) (x y : X) : Type (max u v) :=
  Trunc (ReflTransPre R x y)
/-- `ReflTransClos R x y` is a subsingleton for all `x` and `y`. -/
instance instSubsingletonReflTransClos.{u, v} {X : Type u} (R : X → X → Type v) (x y : X) :
    Subsingleton (ReflTransClos R x y) := inferInstanceAs (Subsingleton (Trunc _))
/-- Inclusion of `R x y` into `ReflTransClos R x y`. -/
def ReflTransClos.extend.{u, v} {X : Type u} {R : X → X → Type v} {x y : X} (r : R x y) :
    ReflTransClos R x y := Trunc.mk (.extend r)
/-- Reflexivity of `ReflTransClos R`. -/
def ReflTransClos.refl.{u, v} {X : Type u} {R : X → X → Type v} (x : X) :
    ReflTransClos R x x := Trunc.mk (.refl x)
/-- Transitivity of `ReflTransClos R`. -/
def ReflTransClos.trans.{u, v} {X : Type u} {R : X → X → Type v} {x y z : X}
    (p : ReflTransClos R x y) (q : ReflTransClos R y z) : ReflTransClos R x z :=
  truncRecSubsingleton (fun p₀ ↦ truncRecSubsingleton (fun q₀ ↦ Trunc.mk (.trans p₀ q₀)) q) p
/-- Elimination of `ReflTransPre R` into any reflexive-transitive relation. -/
def reflTransPreElim.{u, v, w} {X : Type u} {R : X → X → Type v} {S : X → X → Type w}
    (hext : ∀ a b : X, R a b → S a b) (hrefl : ∀ a : X, S a a)
    (htrans : ∀ a b c : X, S a b → S b c → S a c) {a b : X} : ReflTransPre R a b → S a b
  | .extend r => hext _ _ r
  | .refl c => hrefl c
  | .trans p q => htrans _ _ _ (reflTransPreElim hext hrefl htrans p)
      (reflTransPreElim hext hrefl htrans q)
/-- Elimination of `ReflTransClos R` into any reflexive-transitive subsingleton relation. -/
def ReflTransClos.elim.{u, v, w} {X : Type u} {R : X → X → Type v} {S : X → X → Type w}
    [∀ x y, Subsingleton (S x y)] (hext : ∀ {x y : X}, R x y → S x y)
    (hrefl : ∀ x : X, S x x) (htrans : ∀ {x y z : X}, S x y → S y z → S x z) {x y : X} :
    ReflTransClos R x y → S x y :=
  truncRecSubsingleton (reflTransPreElim @hext hrefl @htrans)
/-- Universal property of `ReflTransClos R` as the least reflexive-transitive closure. -/
def reflTransClosUniversalEquiv.{u, v, w} {X : Type u} (R : X → X → Type v) (S : X → X → Type w)
    [∀ x y, Subsingleton (S x y)] (hrefl : ∀ x : X, S x x)
    (htrans : ∀ {x y z : X}, S x y → S y z → S x z) :
    (∀ x y : X, R x y → S x y) ≃ (∀ x y : X, ReflTransClos R x y → S x y) :=
  have _ : Subsingleton (∀ x y : X, R x y → S x y) :=
    @subsingleton_pi X _ fun _ ↦ @subsingleton_pi X _ fun _ ↦ subsingleton_pi
  have _ : Subsingleton (∀ x y : X, ReflTransClos R x y → S x y) :=
    @subsingleton_pi X _ fun _ ↦ @subsingleton_pi X _ fun _ ↦ subsingleton_pi
  ⟨fun h _ _ p ↦ ReflTransClos.elim (fun {x y} r ↦ h x y r) hrefl htrans p,
   fun h x y r ↦ h x y (.extend r), fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Propositional leastness characterization of `ReflTransClos R`. -/
theorem reflTransClos_le_iff.{u, v, w} {X : Type u} (R : X → X → Type v) (S : X → X → Type w)
    [∀ x y, Subsingleton (S x y)] (hrefl : ∀ x : X, S x x)
    (htrans : ∀ {x y z : X}, S x y → S y z → S x z) :
    Nonempty (∀ x y : X, ReflTransClos R x y → S x y) ↔ Nonempty (∀ x y : X, R x y → S x y) :=
  (reflTransClosUniversalEquiv R S hrefl htrans).symm.nonempty_congr
/-- Reflexive-transitive multi-step PCF reduction relation `s ▷* t`. -/
def PCFSteps {σ : PCFType} (s t : PCFTerm σ) : Type := ReflTransClos PCFSmallStep s t
/-- `PCFSteps s t` is a subsingleton for all PCF terms `s` and `t`. -/
instance instSubsingletonPCFSteps {σ : PCFType} (s t : PCFTerm σ) :
    Subsingleton (PCFSteps s t) := inferInstanceAs (Subsingleton (ReflTransClos _ _ _))
/-- Propositional bridge predicate for multi-step PCF reduction. -/
def PCFStepsProp {σ : PCFType} (s t : PCFTerm σ) : Prop := Nonempty (PCFSteps s t)
@[simp] theorem nonempty_pcfSteps_iff {σ : PCFType} {s t : PCFTerm σ} :
    Nonempty (PCFSteps s t) ↔ PCFStepsProp s t := Iff.rfl
/-- Promote a single pre-step `PCFSmallStepPre s t` to `PCFSteps s t`. -/
def PCFSteps.single {σ : PCFType} {s t : PCFTerm σ} (h : PCFSmallStepPre s t) : PCFSteps s t :=
  ReflTransClos.extend (Trunc.mk h)
/-- Reflexivity of `PCFSteps`. -/
def PCFSteps.refl {σ : PCFType} (t : PCFTerm σ) : PCFSteps t t := ReflTransClos.refl t
/-- Transitivity of `PCFSteps`. -/
def PCFSteps.trans {σ : PCFType} {r s t : PCFTerm σ} (h₁ : PCFSteps r s) (h₂ : PCFSteps s t) :
    PCFSteps r t := ReflTransClos.trans h₁ h₂
/-- Eliminate `PCFStepsProp s t` into a reflexive-transitive `Prop`-valued relation. -/
theorem PCFSteps.elimProp {σ : PCFType} {P : PCFTerm σ → PCFTerm σ → Prop}
    (hstep : ∀ {a b : PCFTerm σ}, PCFSmallStepPre a b → P a b) (hrefl : ∀ a : PCFTerm σ, P a a)
    (htrans : ∀ {a b c : PCFTerm σ}, P a b → P b c → P a c)
    {s t : PCFTerm σ} : PCFStepsProp s t → P s t := fun ⟨p⟩ ↦
  (ReflTransClos.elim (S := fun a b ↦ PLift (P a b))
    (fun r ↦ truncRecSubsingleton (fun r₀ ↦ ⟨hstep r₀⟩) r)
    (fun a ↦ ⟨hrefl a⟩) (fun ⟨h₁⟩ ⟨h₂⟩ ↦ ⟨htrans h₁ h₂⟩) p).down
/-- Congruence of `PCFSteps` under `succ`. -/
def PCFSteps.succ_cong {r' r : PCFTerm .base} (h : PCFSteps r' r) :
    PCFSteps (.app .succ r') (.app .succ r) :=
  ReflTransClos.elim (S := fun a b ↦ PCFSteps (.app .succ a) (.app .succ b))
    (fun s ↦ truncRecSubsingleton (fun s₀ ↦ .single (.succ_cong s₀)) s)
    (fun a ↦ .refl (.app .succ a)) (fun h₁ h₂ ↦ .trans h₁ h₂) h
/-- Congruence of `PCFSteps` under `pred`. -/
def PCFSteps.pred_cong {r' r : PCFTerm .base} (h : PCFSteps r' r) :
    PCFSteps (.app .pred r') (.app .pred r) :=
  ReflTransClos.elim (S := fun a b ↦ PCFSteps (.app .pred a) (.app .pred b))
    (fun s ↦ truncRecSubsingleton (fun s₀ ↦ .single (.pred_cong s₀)) s)
    (fun a ↦ .refl (.app .pred a)) (fun h₁ h₂ ↦ .trans h₁ h₂) h
/-- Congruence of `PCFSteps` in the third argument of `ifz`. -/
def PCFSteps.ifz_cong (s t : PCFTerm .base) {r' r : PCFTerm .base} (h : PCFSteps r' r) :
    PCFSteps (.app (.app (.app .ifz s) t) r') (.app (.app (.app .ifz s) t) r) :=
  ReflTransClos.elim
    (S := fun a b ↦ PCFSteps (.app (.app (.app .ifz s) t) a) (.app (.app (.app .ifz s) t) b))
    (fun u ↦ truncRecSubsingleton (fun u₀ ↦ .single (.ifz_cong s t u₀)) u)
    (fun _ ↦ .refl _) (fun h₁ h₂ ↦ .trans h₁ h₂) h
/-- Congruence of `PCFSteps` in the function position of an application. -/
def PCFSteps.app_left {σ τ : PCFType} {f g : PCFTerm (.arrow σ τ)} (t : PCFTerm σ)
    (h : PCFSteps f g) : PCFSteps (.app f t) (.app g t) :=
  ReflTransClos.elim (S := fun a b ↦ PCFSteps (.app a t) (.app b t))
    (fun u ↦ truncRecSubsingleton (fun u₀ ↦ .single (.app_left t u₀)) u)
    (fun a ↦ .refl (.app a t)) (fun h₁ h₂ ↦ .trans h₁ h₂) h
/-- Propositional congruence of `PCFSteps` under `succ`, `pred`, `ifz`, and left application. -/
theorem pcfSteps_congruence :
    (∀ {r' r : PCFTerm .base}, Nonempty (PCFSteps r' r) →
      Nonempty (PCFSteps (.app .succ r') (.app .succ r)) ∧
      Nonempty (PCFSteps (.app .pred r') (.app .pred r)) ∧
      ∀ s t : PCFTerm .base,
        Nonempty (PCFSteps (.app (.app (.app .ifz s) t) r') (.app (.app (.app .ifz s) t) r))) ∧
    (∀ {σ τ : PCFType} {f g : PCFTerm (.arrow σ τ)} (t : PCFTerm σ),
      Nonempty (PCFSteps f g) → Nonempty (PCFSteps (.app f t) (.app g t))) :=
  ⟨fun ⟨h⟩ ↦ ⟨⟨h.succ_cong⟩, ⟨h.pred_cong⟩, fun s t ↦ ⟨h.ifz_cong s t⟩⟩,
   fun t ⟨h⟩ ↦ ⟨h.app_left t⟩⟩

/-! ## Constructive Scott model of PCF in pointed `Type 0`-dcpos -/

/-- Interpretation of each `PCFType` as a bundled pointed `Type 0`-dcpo in `Type 1`. -/
@[reducible] def pcfDenoteBundled : PCFType → BundledPointedVdcpo.{0, 1}
  | .base => { carrier := Lifting.{0, 0} ℕ }
  | .arrow σ τ =>
    let Dσ := pcfDenoteBundled σ; let Dτ := pcfDenoteBundled τ
    { carrier := VScottHom.{0} Dσ.carrier Dτ.carrier }
/-- Underlying carrier type `⟦σ⟧ : Type 1` of the Scott interpretation of a PCF type `σ`. -/
abbrev pcfDenoteType (σ : PCFType) : Type 1 := (pcfDenoteBundled σ).carrier
/-- Partial order instance on `pcfDenoteType σ`. -/
instance instPartialOrderPcfDenoteType (σ : PCFType) : PartialOrder (pcfDenoteType σ) :=
  (pcfDenoteBundled σ).instPartialOrder
/-- `Type 0`-dcpo instance on `pcfDenoteType σ`. -/
instance instIsVdcpoPcfDenoteType (σ : PCFType) : IsVdcpo.{0, 1} (pcfDenoteType σ) :=
  (pcfDenoteBundled σ).instIsVdcpo
/-- Least-element (`OrderBot`) instance on `pcfDenoteType σ`. -/
instance instOrderBotPcfDenoteType (σ : PCFType) : OrderBot (pcfDenoteType σ) :=
  (pcfDenoteBundled σ).instOrderBot
theorem pcfDenoteType_base : pcfDenoteType .base = Lifting.{0, 0} ℕ := rfl
theorem pcfDenoteType_arrow (σ τ : PCFType) :
    pcfDenoteType (.arrow σ τ) = VScottHom.{0} (pcfDenoteType σ) (pcfDenoteType τ) := rfl
/-- Branching map `χ_{x, y} : ℕ → Lifting.{0, 0} ℕ` sending `0` to `x` and `n + 1` to `y`. -/
def pcfIfzBranch (x y : Lifting.{0, 0} ℕ) : ℕ → Lifting.{0, 0} ℕ | 0 => x | _ + 1 => y
@[simp] theorem pcfIfzBranch_zero (x y : Lifting.{0, 0} ℕ) : pcfIfzBranch x y 0 = x := rfl
@[simp] theorem pcfIfzBranch_succ (x y : Lifting.{0, 0} ℕ) (n : ℕ) :
    pcfIfzBranch x y (n + 1) = y := rfl
/-- Scott continuous interpretation of `ifz` via `curryScottHom` and `Lifting.kleisliExt`. -/
def pcfIfzHom : pcfDenoteType (.arrow .base (.arrow .base (.arrow .base .base))) :=
  curryScottHom <| curryScottHom
    (⟨fun ((x, y), z) ↦ Lifting.kleisliExt (pcfIfzBranch x y) z,
      isVdcpoContinuous_prod_iff.{0}.mpr
        ⟨fun (x, y) ↦ Lifting.isVdcpoContinuous_kleisliExt (pcfIfzBranch x y),
         fun z ↦ Lifting.isVdcpoContinuous_kleisliExt_fun
           (fun | 0 => VScottHom.fst.continuous | _ + 1 => VScottHom.snd.continuous) z⟩⟩ :
      VScottHom.{0} ((Lifting.{0, 0} ℕ × Lifting.{0, 0} ℕ) × Lifting.{0, 0} ℕ) (Lifting.{0, 0} ℕ))
/-- Scott continuous interpretation of the `k` combinator `(x, y) ↦ x`. -/
def pcfKHom {σ τ : PCFType} : pcfDenoteType (.arrow σ (.arrow τ σ)) := curryScottHom VScottHom.fst
/-- Scott continuous interpretation of the `s` combinator `(f, g, x) ↦ (f x) (g x)`. -/
def pcfSHom {σ τ ρ : PCFType} :
    pcfDenoteType (.arrow (.arrow σ (.arrow τ ρ)) (.arrow (.arrow σ τ) (.arrow σ ρ))) :=
  let P := (pcfDenoteType (.arrow σ (.arrow τ ρ)) × pcfDenoteType (.arrow σ τ)) × pcfDenoteType σ
  let fHom : VScottHom.{0} P (pcfDenoteType (.arrow σ (.arrow τ ρ))) :=
    VScottHom.fst.comp VScottHom.fst
  let gHom : VScottHom.{0} P (pcfDenoteType (.arrow σ τ)) := VScottHom.snd.comp VScottHom.fst
  let fxHom := evalScottHom.comp (VScottHom.prodMk fHom VScottHom.snd)
  let gxHom := evalScottHom.comp (VScottHom.prodMk gHom VScottHom.snd)
  curryScottHom (curryScottHom (evalScottHom.comp (VScottHom.prodMk fxHom gxHom)))
/-- Denotational semantics `⟦t⟧ : pcfDenoteType σ` of a PCF term `t : PCFTerm σ`. -/
noncomputable def pcfDenoteTerm : ∀ {σ : PCFType}, PCFTerm σ → pcfDenoteType σ
  | _, .zero => Lifting.eta.{0, 0} (0 : ℕ) | _, .succ => Lifting.mapScottHom.{0, 0, 0} Nat.succ
  | _, .pred => Lifting.mapScottHom.{0, 0, 0} Nat.pred | _, .ifz => pcfIfzHom
  | _, .k => pcfKHom | _, .s => pcfSHom | _, .fix => leastFixedPoint
  | _, .app s t => (pcfDenoteTerm s) (pcfDenoteTerm t)
@[simp] theorem pcfDenoteTerm_zero : pcfDenoteTerm .zero = Lifting.eta.{0, 0} (0 : ℕ) := rfl
@[simp] theorem pcfDenoteTerm_app {σ τ : PCFType} (s : PCFTerm (.arrow σ τ)) (t : PCFTerm σ) :
    pcfDenoteTerm (.app s t) = (pcfDenoteTerm s) (pcfDenoteTerm t) := rfl
@[simp] theorem pcfIfzHom_apply (x y z : pcfDenoteType .base) :
    pcfIfzHom x y z = Lifting.kleisliExt (pcfIfzBranch x y) z := rfl
@[simp] theorem pcfKHom_apply {σ τ : PCFType} (x : pcfDenoteType σ) (y : pcfDenoteType τ) :
    pcfKHom x y = x := rfl
@[simp] theorem pcfSHom_apply {σ τ ρ : PCFType}
    (f : pcfDenoteType (.arrow σ (.arrow τ ρ))) (g : pcfDenoteType (.arrow σ τ))
    (x : pcfDenoteType σ) : pcfSHom f g x = (f x) (g x) := rfl
@[simp] theorem pcfDenoteTerm_succ :
    pcfDenoteTerm .succ = Lifting.mapScottHom.{0, 0, 0} Nat.succ := rfl
@[simp] theorem pcfDenoteTerm_pred :
    pcfDenoteTerm .pred = Lifting.mapScottHom.{0, 0, 0} Nat.pred := rfl
@[simp] theorem pcfDenoteTerm_ifz : pcfDenoteTerm .ifz = pcfIfzHom := rfl
@[simp] theorem pcfDenoteTerm_k {σ τ : PCFType} : pcfDenoteTerm (@PCFTerm.k σ τ) = pcfKHom := rfl
@[simp] theorem pcfDenoteTerm_s {σ τ ρ : PCFType} :
    pcfDenoteTerm (@PCFTerm.s σ τ ρ) = pcfSHom := rfl
theorem pcfDenoteTerm_fix {σ : PCFType} : pcfDenoteTerm (@PCFTerm.fix σ) = leastFixedPoint := rfl
/-- Canonical denotational interpretation of PCF numerals: `⟦n̲⟧ = η(n)` for every `n : ℕ`. -/
@[simp] theorem pcfDenoteTerm_numeral : ∀ n : ℕ, pcfDenoteTerm (pcfNumeral n) = Lifting.eta.{0, 0} n
  | 0 => rfl | m + 1 => congrArg (Lifting.map Nat.succ) (pcfDenoteTerm_numeral m)

/-! ## Soundness, Tait–Streicher logical relation, and computational adequacy -/

/-- Single-step soundness of the Scott model of PCF. -/
theorem pcf_soundness_step {σ : PCFType} {s t : PCFTerm σ} (h : PCFSmallStepPre s t) :
    pcfDenoteTerm s = pcfDenoteTerm t := by
  induction h with
  | pred_zero | k_step _ _ | s_step _ _ _ => rfl
  | pred_succ n =>
    exact (congrArg (Lifting.map Nat.pred) (pcfDenoteTerm_numeral (n + 1))).trans
      (pcfDenoteTerm_numeral n).symm
  | ifz_zero u v =>
    exact Lifting.kleisliExt_apply_eta (pcfIfzBranch (pcfDenoteTerm u) (pcfDenoteTerm v)) 0
  | ifz_succ u v n =>
    exact (congrArg (Lifting.kleisliExt (pcfIfzBranch (pcfDenoteTerm u) (pcfDenoteTerm v)))
      (pcfDenoteTerm_numeral (n + 1))).trans
      (Lifting.kleisliExt_apply_eta (pcfIfzBranch (pcfDenoteTerm u) (pcfDenoteTerm v)) (n + 1))
  | fix_step f => exact (map_leastFixedPoint (pcfDenoteTerm f)).symm
  | app_left u _ ih => exact congrArg (fun g ↦ g (pcfDenoteTerm u)) ih
  | succ_cong _ ih => exact congrArg (fun x ↦ pcfDenoteTerm .succ x) ih
  | pred_cong _ ih => exact congrArg (fun x ↦ pcfDenoteTerm .pred x) ih
  | ifz_cong u v _ ih => exact congrArg (fun x ↦ pcfDenoteTerm (.app (.app .ifz u) v) x) ih
/-- Soundness of the Scott model of PCF: multi-step operational reduction preserves denotation. -/
theorem pcf_soundness {σ : PCFType} {s t : PCFTerm σ} (h : Nonempty (PCFSteps s t)) :
    pcfDenoteTerm s = pcfDenoteTerm t :=
  PCFSteps.elimProp pcf_soundness_step (fun _ ↦ rfl) Eq.trans h
private theorem eq_of_steps_app_k {σ τ : PCFType} {u : PCFTerm σ} {w : PCFTerm (.arrow τ σ)}
    (h : Nonempty (PCFSteps (.app (@PCFTerm.k σ τ) u) w)) : .app (@PCFTerm.k σ τ) u = w := by
  refine PCFSteps.elimProp (P := fun a b ↦ ∀ x : PCFTerm σ, a = .app .k x → a = b)
    (fun hs x hx ↦ ?_) (fun _ _ _ ↦ rfl)
    (fun h₁ h₂ x hx ↦ let eq₁ := h₁ x hx; eq₁.trans (h₂ x (eq₁.symm.trans hx))) h u rfl
  subst hx; cases hs with | app_left _ hf => nomatch hf
/-- Disproof of `⟦k zero⟧ = ⟦k (succ (pred zero))⟧`: evaluating at `⊥` gives `η(0) ≠ η(1)`. -/
theorem pcf_denote_k_zero_ne_k_succ_pred_zero (τ : PCFType) :
    pcfDenoteTerm (.app (@PCFTerm.k .base τ) .zero) ≠
      pcfDenoteTerm (.app (@PCFTerm.k .base τ) (.app .succ (.app .pred .zero))) := fun h ↦
  Nat.zero_ne_one <| Lifting.eta_injective
    (congrArg (fun f ↦ f ⊥) h : Lifting.eta.{0, 0} 0 = Lifting.eta.{0, 0} 1)
/-- Soundness non-converse: `k zero` and `k (pred (succ zero))` denote equally without steps. -/
theorem pcf_soundness_not_converse (τ : PCFType) :
    let t₁ : PCFTerm (.arrow τ .base) := .app .k .zero
    let t₂ : PCFTerm (.arrow τ .base) := .app .k (.app .pred (.app .succ .zero))
    pcfDenoteTerm t₁ = pcfDenoteTerm t₂ ∧
      ¬ Nonempty (PCFSteps t₁ t₂) ∧ ¬ Nonempty (PCFSteps t₂ t₁) := by
  refine ⟨VScottHom.ext fun _ ↦ rfl, fun h₁₂ ↦ ?_, fun h₂₁ ↦ ?_⟩
  · cases eq_of_steps_app_k h₁₂
  · cases eq_of_steps_app_k h₂₁
/-- Tait–Streicher logical relation `t R_σ d` between `PCFTerm σ` and `pcfDenoteType σ`. -/
def pcfLogicalRel : ∀ (σ : PCFType), PCFTerm σ → pcfDenoteType σ → Prop
  | .base, t, d => ∀ p : d.isDefined.El, Nonempty (PCFSteps t (pcfNumeral (d.liftValue p)))
  | .arrow τ ρ, s, f =>
    ∀ (t : PCFTerm τ) (d : pcfDenoteType τ), pcfLogicalRel τ t d → pcfLogicalRel ρ (.app s t) (f d)
/-- Predicative subsingleton-valued logical relation in `Type 1`. -/
def pcfLogicalRelType : ∀ (σ : PCFType), PCFTerm σ → pcfDenoteType σ → Type 1
  | .base, t, d => ULift.{1, 0} (∀ p : d.isDefined.El, PCFSteps t (pcfNumeral (d.liftValue p)))
  | .arrow τ ρ, s, f =>
    ∀ (t : PCFTerm τ) (d : pcfDenoteType τ),
      pcfLogicalRelType τ t d → pcfLogicalRelType ρ (.app s t) (f d)
/-- `pcfLogicalRelType σ t d` is a subsingleton for all `σ`, `t`, and `d`. -/
instance instSubsingletonPcfLogicalRelType :
    ∀ (σ : PCFType) (t : PCFTerm σ) (d : pcfDenoteType σ), Subsingleton (pcfLogicalRelType σ t d)
  | .base, _, _ => ⟨fun ⟨f⟩ ⟨g⟩ ↦ congrArg ULift.up (funext fun p ↦ Subsingleton.elim (f p) (g p))⟩
  | .arrow _ ρ, s, f => ⟨fun _ _ ↦ funext fun t ↦ funext fun d ↦ funext fun _ ↦
      have _ := instSubsingletonPcfLogicalRelType ρ (.app s t) (f d); Subsingleton.elim _ _⟩
/-- Equivalence between inhabitation of `pcfLogicalRelType σ t d` and `pcfLogicalRel σ t d`. -/
@[simp] theorem nonempty_pcfLogicalRelType_iff {σ : PCFType} :
    ∀ {t : PCFTerm σ} {d : pcfDenoteType σ},
      Nonempty (pcfLogicalRelType σ t d) ↔ pcfLogicalRel σ t d := by
  induction σ with
  | base => exact fun {_ _} ↦ ⟨fun ⟨⟨h⟩⟩ p ↦ ⟨h p⟩, fun h ↦ ⟨⟨fun p ↦ Classical.choice (h p)⟩⟩⟩
  | arrow _ _ ihτ ihρ => exact fun {_ _} ↦
      ⟨fun ⟨h⟩ u e hue ↦ ihρ.mp ⟨h u e (Classical.choice (ihτ.mpr hue))⟩,
       fun h ↦ ⟨fun u e hue ↦ Classical.choice (ihρ.mpr (h u e (ihτ.mp ⟨hue⟩)))⟩⟩
/-- Backward closure of `pcfLogicalRel` under multi-step operational reduction `PCFSteps`. -/
theorem pcfLogicalRel_of_steps {σ : PCFType} :
    ∀ {s t : PCFTerm σ} {d : pcfDenoteType σ},
      Nonempty (PCFSteps s t) → pcfLogicalRel σ t d → pcfLogicalRel σ s d := by
  induction σ with
  | base => exact fun ⟨h₁⟩ ht p ↦ let ⟨h₂⟩ := ht p; ⟨.trans h₁ h₂⟩
  | arrow _ _ _ ihρ => exact fun ⟨h₁⟩ ht u e hu ↦ ihρ ⟨h₁.app_left u⟩ (ht u e hu)
/-- Backward closure of `pcfLogicalRel` under a single pre-step `PCFSmallStepPre`. -/
theorem pcfLogicalRel_of_smallStepPre {σ : PCFType} {s t : PCFTerm σ} {d : pcfDenoteType σ}
    (hst : PCFSmallStepPre s t) (ht : pcfLogicalRel σ t d) : pcfLogicalRel σ s d :=
  pcfLogicalRel_of_steps ⟨.single hst⟩ ht
/-- Logical-relation witness for `PCFTerm.zero`. -/
theorem pcfLogicalRel_zero : pcfLogicalRel .base .zero (pcfDenoteTerm .zero) := fun _ ↦ ⟨.refl _⟩
/-- Logical-relation witness for `PCFTerm.succ`. -/
theorem pcfLogicalRel_succ : pcfLogicalRel (.arrow .base .base) .succ (pcfDenoteTerm .succ) :=
  fun _ _ ht p ↦ let ⟨h⟩ := ht p; ⟨h.succ_cong⟩
/-- Logical-relation witness for `PCFTerm.pred`. -/
theorem pcfLogicalRel_pred : pcfLogicalRel (.arrow .base .base) .pred (pcfDenoteTerm .pred) := by
  intro t d ht p; obtain ⟨h⟩ := ht p
  change Nonempty (PCFSteps (.app .pred t) (pcfNumeral (Nat.pred (d.liftValue p))))
  cases hn : d.liftValue p with
  | zero => exact ⟨.trans (hn ▸ h.pred_cong) (.single .pred_zero)⟩
  | succ m => exact ⟨.trans (hn ▸ h.pred_cong) (.single (.pred_succ m))⟩
/-- Logical-relation witness for `PCFTerm.ifz`. -/
theorem pcfLogicalRel_ifz :
    pcfLogicalRel (.arrow .base (.arrow .base (.arrow .base .base))) .ifz (pcfDenoteTerm .ifz) := by
  intro s x hs t y ht r z hr q
  obtain ⟨pz, pb⟩ := Lifting.kleisliExtElEquiv (pcfIfzBranch x y) z q
  change Nonempty (PCFSteps (.app (.app (.app .ifz s) t) r)
    (pcfNumeral ((Lifting.kleisliExt (pcfIfzBranch x y) z).liftValue q)))
  rw [Lifting.liftValue_kleisliExt (pcfIfzBranch x y) z pz pb q]
  obtain ⟨hrSteps⟩ := hr pz
  have hcong : PCFSteps (.app (.app (.app .ifz s) t) r)
      (.app (.app (.app .ifz s) t) (pcfNumeral (z.liftValue pz))) := hrSteps.ifz_cong s t
  revert pb hcong; cases z.liftValue pz with
  | zero =>
    exact fun pb hc ↦ let ⟨hs'⟩ := hs pb; ⟨.trans hc (.trans (.single (.ifz_zero s t)) hs')⟩
  | succ m =>
    exact fun pb hc ↦ let ⟨ht'⟩ := ht pb; ⟨.trans hc (.trans (.single (.ifz_succ s t m)) ht')⟩
/-- Logical-relation witness for `PCFTerm.k`. -/
theorem pcfLogicalRel_k {σ τ : PCFType} :
    pcfLogicalRel (.arrow σ (.arrow τ σ)) (@PCFTerm.k σ τ) (pcfDenoteTerm (@PCFTerm.k σ τ)) :=
  fun s _ hs t _ _ ↦ pcfLogicalRel_of_smallStepPre (.k_step s t) hs
/-- Logical-relation witness for `PCFTerm.s`. -/
theorem pcfLogicalRel_s {σ τ ρ : PCFType} :
    pcfLogicalRel (.arrow (.arrow σ (.arrow τ ρ)) (.arrow (.arrow σ τ) (.arrow σ ρ)))
      (@PCFTerm.s σ τ ρ) (pcfDenoteTerm (@PCFTerm.s σ τ ρ)) := fun f _ hf g dg hg t dt ht ↦
  pcfLogicalRel_of_smallStepPre (.s_step f g t) (hf t dt ht (.app g t) (dg dt) (hg t dt ht))
/-- Every PCF term `t` is logically related to the least element `⊥` of `pcfDenoteType σ`. -/
theorem pcfLogicalRel_bot : ∀ (σ : PCFType) (t : PCFTerm σ), pcfLogicalRel σ t ⊥
  | .base, _ => fun p ↦ p.down.down.elim
  | .arrow _ ρ, s => fun t _ _ ↦ pcfLogicalRel_bot ρ (.app s t)
/-- Closure of `pcfLogicalRel` under `Type 0`-indexed directed suprema in `pcfDenoteType σ`. -/
theorem pcfLogicalRel_dirSup (σ : PCFType) :
    ∀ (t : PCFTerm σ) {I : Type} (d : I → pcfDenoteType σ) (hd : IsDirectedFamily d),
      (∀ i : I, pcfLogicalRel σ t (d i)) → pcfLogicalRel σ t (dirSup d hd) := by
  induction σ with
  | base =>
    intro t I d hd h p; obtain ⟨i, hi⟩ := (Lifting.hold_isDefined_dirSup d hd).mp p.down.down
    rw [Lifting.liftValue_eq_of_eq (Lifting.dirSup_eq_of_isDefined d hd hi) p ⟨⟨hi⟩⟩]
    exact h i ⟨⟨hi⟩⟩
  | arrow τ ρ _ ihρ =>
    intro s I d hd h u e hu
    change pcfLogicalRel ρ (.app s u)
      ((dirSup (D := VScottHom.{0} (pcfDenoteType τ) (pcfDenoteType ρ)) d hd) e)
    rw [VScottHom.dirSup_apply d hd e]
    exact ihρ (.app s u) (fun i ↦ d i e) (isDirectedFamily_apply d hd e) fun i ↦ h i u e hu
/-- Logical relation for finite Kleene iterates `iterBot f n` of `fix`. -/
theorem pcfLogicalRel_iterBot {σ : PCFType} {t : PCFTerm (.arrow σ σ)}
    {f : pcfDenoteType (.arrow σ σ)} (ht : pcfLogicalRel (.arrow σ σ) t f) :
    ∀ n : ℕ, pcfLogicalRel σ (.app .fix t) (iterBot f n)
  | 0 => pcfLogicalRel_bot σ (.app .fix t)
  | n + 1 => pcfLogicalRel_of_smallStepPre (.fix_step t)
      (ht (.app .fix t) (iterBot f n) (pcfLogicalRel_iterBot ht n))
/-- Logical-relation witness for `PCFTerm.fix`. -/
theorem pcfLogicalRel_fix (σ : PCFType) :
    pcfLogicalRel (.arrow (.arrow σ σ) σ) (@PCFTerm.fix σ) (pcfDenoteTerm (@PCFTerm.fix σ)) := by
  intro t f ht; change pcfLogicalRel σ (.app .fix t) (leastFixedPoint f)
  rw [leastFixedPoint_apply]
  exact pcfLogicalRel_dirSup σ (.app .fix t) (liftNatChain.{0} (iterBot f))
    (isDirectedFamily_liftNatChain (iterBot_monotone f)) fun ⟨n, _⟩ ↦ pcfLogicalRel_iterBot ht n
/-- Fundamental Theorem: every PCF term `t` is logically related to `pcfDenoteTerm t`. -/
theorem pcf_fundamental_theorem : ∀ {σ : PCFType} (t : PCFTerm σ),
    pcfLogicalRel σ t (pcfDenoteTerm t)
  | _, .zero => pcfLogicalRel_zero | _, .succ => pcfLogicalRel_succ
  | _, .pred => pcfLogicalRel_pred | _, .ifz => pcfLogicalRel_ifz
  | _, .k => pcfLogicalRel_k | _, .s => pcfLogicalRel_s | _, .fix => pcfLogicalRel_fix _
  | _, .app s u => pcf_fundamental_theorem s u (pcfDenoteTerm u) (pcf_fundamental_theorem u)
/-- Computational Adequacy: if `pcfDenoteTerm t` is defined, `t` reduces to its numeral. -/
theorem pcf_computational_adequacy (t : PCFTerm .base) (p : (pcfDenoteTerm t).isDefined.El) :
    Nonempty (PCFSteps t (pcfNumeral ((pcfDenoteTerm t).liftValue p))) :=
  pcf_fundamental_theorem t p
/-- Bidirectional soundness and adequacy at numerals: `⟦t⟧ = ⟦n̲⟧ ↔ t ▷* n̲`. -/
theorem pcf_denote_eq_numeral_iff (t : PCFTerm .base) (n : ℕ) :
    pcfDenoteTerm t = pcfDenoteTerm (pcfNumeral n) ↔ Nonempty (PCFSteps t (pcfNumeral n)) := by
  refine ⟨fun h ↦ ?_, pcf_soundness⟩; rw [pcfDenoteTerm_numeral] at h
  let p : (pcfDenoteTerm t).isDefined.El := h.symm ▸ Lifting.topEl.{0}
  have hv : (pcfDenoteTerm t).liftValue p = n := Lifting.liftValue_eq_of_eq h p Lifting.topEl.{0}
  exact hv ▸ pcf_computational_adequacy t p
/-- Equivalent numeral-adequacy characterization directly against `Lifting.eta n`. -/
theorem pcf_denote_eq_eta_iff (t : PCFTerm .base) (n : ℕ) :
    pcfDenoteTerm t = Lifting.eta.{0, 0} n ↔ Nonempty (PCFSteps t (pcfNumeral n)) := by
  rw [← pcfDenoteTerm_numeral, pcf_denote_eq_numeral_iff]
/-- Totality predicate on PCF functionals `d : pcfDenoteType σ`, defined recursively on `σ`. -/
def IsTotalFunctional : ∀ (σ : PCFType), pcfDenoteType σ → Prop
  | .base, d => ∃ n : ℕ, d = pcfDenoteTerm (pcfNumeral n)
  | .arrow σ τ, f => ∀ d : pcfDenoteType σ, IsTotalFunctional σ d → IsTotalFunctional τ (f d)
/-- Right-nested iterated arrow type `σ₁ ⇒ σ₂ ⇒ ⋯ ⇒ σₙ ⇒ τ`. -/
def pcfIterArrow : List PCFType → PCFType → PCFType
  | [], τ => τ | σ :: σs, τ => .arrow σ (pcfIterArrow σs τ)
/-- Typed heterogeneous list of PCF argument terms matching a signature `List PCFType`. -/
inductive PCFTermArgs : List PCFType → Type
  /-- Empty argument spine. -/
  | nil : PCFTermArgs []
  /-- Cons of a head PCF term and remaining arguments. -/
  | cons {σ : PCFType} {σs : List PCFType} : PCFTerm σ → PCFTermArgs σs → PCFTermArgs (σ :: σs)
/-- Left-associated application `s t₁ ⋯ tₙ` of a curried PCF term to `PCFTermArgs σs`. -/
def pcfApplyArgs : ∀ {σs : List PCFType} {τ : PCFType},
    PCFTerm (pcfIterArrow σs τ) → PCFTermArgs σs → PCFTerm τ
  | [], _, s, .nil => s | _ :: _, _, s, .cons t ts => pcfApplyArgs (.app s t) ts
/-- Predicate asserting that every argument in `PCFTermArgs σs` denotes a total functional. -/
def PCFTermArgs.AllTotal : ∀ {σs : List PCFType}, PCFTermArgs σs → Prop
  | [], .nil => True | σ :: _, .cons t ts => IsTotalFunctional σ (pcfDenoteTerm t) ∧ ts.AllTotal
/-- Applying a total curried PCF term to total PCF arguments reduces to its output numeral. -/
theorem pcf_adequacy_of_totalFunctional {σs : List PCFType}
    (s : PCFTerm (pcfIterArrow σs .base)) (hs : IsTotalFunctional _ (pcfDenoteTerm s))
    (ts : PCFTermArgs σs) (hts : ts.AllTotal) :
    ∃ n : ℕ, pcfDenoteTerm (pcfApplyArgs s ts) = pcfDenoteTerm (pcfNumeral n) ∧
      Nonempty (PCFSteps (pcfApplyArgs s ts) (pcfNumeral n)) := by
  have htot : IsTotalFunctional .base (pcfDenoteTerm (pcfApplyArgs s ts)) := by
    induction ts with
    | nil => exact hs | cons t _ ih => exact ih (.app s t) (hs (pcfDenoteTerm t) hts.1) hts.2
  obtain ⟨n, hn⟩ := htot; exact ⟨n, hn, (pcf_denote_eq_numeral_iff _ n).mp hn⟩

/-! ## `k`-step reflexive-transitive closure and semidecidability at the base type -/

/-- Untruncated `k`-step reflexive-transitive pre-closure `x R_k y` of a binary relation `R`. -/
def KStepPre.{u, v} {X : Type u} (R : X → X → Type v) : ℕ → X → X → Type (max u v)
  | 0, x, y => ULift.{max u v, 0} (PLift (x = y)) | k + 1, x, z => Σ y : X, R x y × KStepPre R k y z
/-- Propositionally truncated `k`-step reflexive-transitive closure `x R^k y`. -/
def KStepClos.{u, v} {X : Type u} (R : X → X → Type v) (k : ℕ) (x y : X) : Type (max u v) :=
  Trunc (KStepPre R k x y)
/-- `KStepClos R k x y` is a subsingleton for all `k`, `x`, and `y`. -/
instance instSubsingletonKStepClos.{u, v} {X : Type u} (R : X → X → Type v) (k : ℕ) (x y : X) :
    Subsingleton (KStepClos R k x y) := inferInstanceAs (Subsingleton (Trunc _))
/-- Concatenation of untruncated multi-step paths producing a combined step count. -/
def kStepPreConcat.{u, v} {X : Type u} {R : X → X → Type v} :
    ∀ {k₁ : ℕ} {x y z : X}, KStepPre R k₁ x y → ∀ {k₂ : ℕ}, KStepPre R k₂ y z →
      Σ m : ℕ, KStepPre R m x z
  | 0, _, _, _, hxy, _, hyz => ⟨_, hxy.down.down ▸ hyz⟩
  | _ + 1, _, _, _, ⟨w, r, hwy⟩, _, hyz =>
    let ⟨m, hwm⟩ := kStepPreConcat hwy hyz; ⟨m + 1, ⟨w, r, hwm⟩⟩
/-- Forward conversion from `ReflTransPre R x y` to `Σ k : ℕ, KStepPre R k x y`. -/
def reflTransPreToSigmaKStep.{u, v} {X : Type u} {R : X → X → Type v} :
    ∀ {x y : X}, ReflTransPre R x y → Σ k : ℕ, KStepPre R k x y
  | _, _, .extend r => ⟨1, ⟨_, r, ULift.up ⟨rfl⟩⟩⟩ | _, _, .refl _ => ⟨0, ULift.up ⟨rfl⟩⟩
  | _, _, .trans p q => kStepPreConcat (reflTransPreToSigmaKStep p).2 (reflTransPreToSigmaKStep q).2
/-- Backward conversion from `KStepPre R k x y` to `ReflTransPre R x y`. -/
def kStepPreToReflTransPre.{u, v} {X : Type u} {R : X → X → Type v} :
    ∀ {k : ℕ} {x y : X}, KStepPre R k x y → ReflTransPre R x y
  | 0, x, _, h => h.down.down ▸ .refl x
  | _ + 1, _, _, ⟨_, r, hw⟩ => .trans (.extend r) (kStepPreToReflTransPre hw)
/-- Untruncated equivalence between `ReflTransPre R x y` and `∃ k, Nonempty (KStepPre R k x y)`. -/
theorem nonempty_reflTransPre_iff_exists_kStepPre.{u, v} {X : Type u} (R : X → X → Type v)
    (x y : X) : Nonempty (ReflTransPre R x y) ↔ ∃ k : ℕ, Nonempty (KStepPre R k x y) :=
  ⟨fun ⟨p⟩ ↦ let ⟨k, hk⟩ := reflTransPreToSigmaKStep p; ⟨k, ⟨hk⟩⟩,
   fun ⟨_, ⟨hk⟩⟩ ↦ ⟨kStepPreToReflTransPre hk⟩⟩
/-- Constructive equivalence between `ReflTransClos R x y` and `Trunc (Σ k, KStepClos R k x y)`. -/
def reflTransClosEquivTruncExistsKStepClos.{u, v} {X : Type u} (R : X → X → Type v) (x y : X) :
    ReflTransClos R x y ≃ Trunc (Σ k : ℕ, KStepClos R k x y) :=
  ⟨truncRecSubsingleton fun p ↦
     let ⟨k, hk⟩ := reflTransPreToSigmaKStep p; Trunc.mk ⟨k, Trunc.mk hk⟩,
   truncRecSubsingleton fun ⟨_, tk⟩ ↦
     truncRecSubsingleton (fun hk ↦ Trunc.mk (kStepPreToReflTransPre hk)) tk,
   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Propositional equivalence between `ReflTransClos R x y` and `∃ k : ℕ, KStepClos R k x y`. -/
theorem nonempty_reflTransClos_iff_exists_kStepClos.{u, v} {X : Type u} (R : X → X → Type v)
    (x y : X) : Nonempty (ReflTransClos R x y) ↔ ∃ k : ℕ, Nonempty (KStepClos R k x y) :=
  (reflTransClosEquivTruncExistsKStepClos R x y).nonempty_congr.trans nonempty_truncExists_iff
/-- Predicate asserting that a relation `R` is single-valued (deterministic). -/
def IsSingleValuedRel.{u, v} {X : Type u} (R : X → X → Type v) : Prop :=
  ∀ ⦃x y z : X⦄, Nonempty (R x y) → Nonempty (R x z) → y = z
/-- Type-level decidability of a binary relation `R`. -/
def IsDecidableRelType.{u, v} {X : Type u} (R : X → X → Type v) : Type (max u v) :=
  ∀ x y : X, DecidableType (R x y)
/-- Propositional truncation preserves `DecidableType` constructively. -/
def decidableType_trunc.{u} {X : Type u} : DecidableType X → DecidableType (Trunc X)
  | .inl x => .inl (Trunc.mk x) | .inr nx => .inr (truncRecSubsingleton nx)
/-- Decidability of `KStepPre R k x z` from decidable equality, determinism, and step search. -/
def decidableType_kStepPre.{u, v} {X : Type u} {R : X → X → Type v} (hEq : HasDecidableEqType X)
    (hSV : IsSingleValuedRel R) (hStep : ∀ x : X, DecidableType (Σ y : X, R x y)) :
    ∀ (k : ℕ) (x z : X), DecidableType (KStepPre R k x z)
  | 0, x, z => decidableType_of_maps ULift.up ULift.down (hEq x z)
  | k + 1, x, z => match hStep x with
    | .inr hno => .inr fun ⟨y, rxy, _⟩ ↦ hno ⟨y, rxy⟩
    | .inl ⟨y, rxy⟩ => match decidableType_kStepPre hEq hSV hStep k y z with
      | .inl ryz => .inl ⟨y, rxy, ryz⟩
      | .inr hnyz => .inr fun ⟨_, rxy', ry'z⟩ ↦ hnyz (hSV ⟨rxy'⟩ ⟨rxy⟩ ▸ ry'z)
/-- Decidability of `KStepClos R k x z` from decidable equality, determinism, and step search. -/
def decidableType_kStepClos.{u, v} {X : Type u} {R : X → X → Type v} (hEq : HasDecidableEqType X)
    (hSV : IsSingleValuedRel R) (hStep : ∀ x : X, DecidableType (Σ y : X, R x y))
    (k : ℕ) (x z : X) : DecidableType (KStepClos R k x z) :=
  decidableType_trunc (decidableType_kStepPre hEq hSV hStep k x z)

/-! ## Decidable equality of `PCFTerm` via indexed `W`-types and semidecidability -/

/-- Code type for the four base constants `zero`, `succ`, `pred`, and `ifz`. -/
abbrev PCFBaseConstCode : Type := TwoType.{0} ⊕ TwoType.{0}
/-- Constructor code type for the seven zero-arity combinator families of `PCFTerm`. -/
abbrev PCFConstCode : Type :=
  PCFBaseConstCode ⊕ (PCFType × PCFType) ⊕ (PCFType × PCFType × PCFType) ⊕ PCFType
/-- Full constructor code type for encoding `PCFTerm` as an `IndexedWType` over `PCFType`. -/
abbrev PCFCtor : Type := PCFConstCode ⊕ (PCFType × PCFType)
/-- Branching arity family for `PCFCtor` (`PEmpty` on constants, `TwoType.{0}` on `app`). -/
def pcfWArity : PCFCtor → Type | .inl _ => PEmpty.{1} | .inr _ => TwoType.{0}
/-- Target sort map `PCFCtor → PCFType` for the `IndexedWType` encoding of `PCFTerm`. -/
def pcfWTarget : PCFCtor → PCFType
  | .inl (.inl (.inl (.inl _))) => .base
  | .inl (.inl (.inl (.inr _))) | .inl (.inl (.inr (.inl _))) => .arrow .base .base
  | .inl (.inl (.inr (.inr _))) => .arrow .base (.arrow .base (.arrow .base .base))
  | .inl (.inr (.inl (σ, τ))) => .arrow σ (.arrow τ σ)
  | .inl (.inr (.inr (.inl (σ, τ, ρ)))) =>
    .arrow (.arrow σ (.arrow τ ρ)) (.arrow (.arrow σ τ) (.arrow σ ρ))
  | .inl (.inr (.inr (.inr σ))) => .arrow (.arrow σ σ) σ | .inr (_, τ) => τ
/-- Source sort map `(Σ a : PCFCtor, pcfWArity a) → PCFType` for `PCFTerm`. -/
def pcfWSource : (Σ a : PCFCtor, pcfWArity a) → PCFType
  | ⟨.inl _, b⟩ => PEmpty.elim b | ⟨.inr (σ, τ), .inl _⟩ => .arrow σ τ | ⟨.inr (σ, _), .inr _⟩ => σ
/-- Indexed `W`-type carrier encoding `PCFTerm` over `PCFType`. -/
abbrev PCFWType : PCFType → Type := IndexedWType pcfWSource pcfWTarget
/-- Forward encoding `PCFTerm σ → PCFWType σ`. -/
def pcfTermToW : ∀ {σ : PCFType}, PCFTerm σ → PCFWType σ
  | _, .zero => IndexedWType.isup (Sum.inl (Sum.inl (Sum.inl twoZero))) fun b ↦ PEmpty.elim b
  | _, .succ => IndexedWType.isup (Sum.inl (Sum.inl (Sum.inl twoOne))) fun b ↦ PEmpty.elim b
  | _, .pred => IndexedWType.isup (Sum.inl (Sum.inl (Sum.inr twoZero))) fun b ↦ PEmpty.elim b
  | _, .ifz => IndexedWType.isup (Sum.inl (Sum.inl (Sum.inr twoOne))) fun b ↦ PEmpty.elim b
  | _, @PCFTerm.k σ τ =>
    IndexedWType.isup (Sum.inl (Sum.inr (Sum.inl (σ, τ)))) fun b ↦ PEmpty.elim b
  | _, @PCFTerm.s σ τ ρ =>
    IndexedWType.isup (Sum.inl (Sum.inr (Sum.inr (Sum.inl (σ, τ, ρ))))) fun b ↦ PEmpty.elim b
  | _, @PCFTerm.fix σ =>
    IndexedWType.isup (Sum.inl (Sum.inr (Sum.inr (Sum.inr σ)))) fun b ↦ PEmpty.elim b
  | _, @PCFTerm.app σ τ u v =>
    IndexedWType.isup (Sum.inr (σ, τ)) fun | Sum.inl _ => pcfTermToW u | Sum.inr _ => pcfTermToW v
/-- Inverse decoding `PCFWType σ → PCFTerm σ`. -/
def pcfWToTerm : ∀ {σ : PCFType}, PCFWType σ → PCFTerm σ
  | _, .isup (.inl (.inl (.inl (.inl _)))) _ => .zero
  | _, .isup (.inl (.inl (.inl (.inr _)))) _ => .succ
  | _, .isup (.inl (.inl (.inr (.inl _)))) _ => .pred
  | _, .isup (.inl (.inl (.inr (.inr _)))) _ => .ifz
  | _, .isup (.inl (.inr (.inl _))) _ => .k | _, .isup (.inl (.inr (.inr (.inl _)))) _ => .s
  | _, .isup (.inl (.inr (.inr (.inr _)))) _ => .fix
  | _, .isup (.inr _) f => .app (pcfWToTerm (f twoZero)) (pcfWToTerm (f twoOne))
/-- Equivalence between `PCFTerm σ` and its indexed `W`-type representation `PCFWType σ`. -/
def pcfTermEquivWType (σ : PCFType) : PCFTerm σ ≃ PCFWType σ :=
  ⟨pcfTermToW, pcfWToTerm, fun t ↦ by
     induction t with
     | zero | succ | pred | ifz | k | s | fix => rfl
     | app _ _ ih₁ ih₂ => exact congrArg₂ PCFTerm.app ih₁ ih₂,
   fun w ↦ by
     have h : ∀ {τ : PCFType} (w' : PCFWType τ), pcfTermToW (pcfWToTerm w') = w' := fun w' ↦ by
       induction w' with | isup a _ ih =>
         rcases a with a₀ | ⟨σ₁, τ₁⟩
         · rcases a₀ with ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)) | ⟨_, _⟩ | ⟨_, _, _⟩ | _ <;>
             exact congrArg (IndexedWType.isup (s := pcfWSource) (t := pcfWTarget) _)
               (funext fun b ↦ PEmpty.elim b)
         · exact congrArg (IndexedWType.isup (s := pcfWSource) (t := pcfWTarget)
             (Sum.inr (σ₁, τ₁))) (funext fun | Sum.inl ⟨⟩ => ih twoZero | Sum.inr ⟨⟩ => ih twoOne)
     exact h w⟩
/-- `PCFTerm σ` has decidable equality (`HasDecidableEqType`) via `IndexedWType`. -/
def hasDecidableEqType_pcfTerm (σ : PCFType) : HasDecidableEqType (PCFTerm σ) :=
  let hS := hasDecidableEqType_simpleType; let hS2 := hasDecidableEqType_prod hS hS
  let hS3 := hasDecidableEqType_prod hS hS2
  let hBase := hasDecidableEqType_sum hasDecidableEqType_twoType hasDecidableEqType_twoType
  let hCtor : HasDecidableEqType PCFCtor := hasDecidableEqType_sum
    (hasDecidableEqType_sum hBase (hasDecidableEqType_sum hS2 (hasDecidableEqType_sum hS3 hS))) hS2
  hasDecidableEqType_of_equiv (pcfTermEquivWType σ)
    (IndexedWType.hasDecidableEqType_of_isHSet.{0, 0, 0, 0} (hedberg_theorem hS) hCtor
      (fun | .inl _ => isPiCompact_pempty | .inr _ => isPiCompact_twoType) σ)
/-- Canonical `DecidableEq` instance on `PCFTerm σ` derived from `hasDecidableEqType_pcfTerm`. -/
instance instDecidableEqPCFTerm (σ : PCFType) : DecidableEq (PCFTerm σ) :=
  hasDecidableEqTypeEquivDecidableEq _ (hasDecidableEqType_pcfTerm σ)
/-- Certified recognizer testing whether a PCF term is a numeral `pcfNumeral n`. -/
def pcfAsNumeralCert : ∀ {σ : PCFType} (t : PCFTerm σ),
    Option (Σ n : ℕ, PLift (HEq t (pcfNumeral n)))
  | _, .zero => some ⟨0, ⟨HEq.rfl⟩⟩
  | _, .app .succ r =>
    (pcfAsNumeralCert r).map fun ⟨n, ⟨hr⟩⟩ ↦ ⟨n + 1, ⟨by cases eq_of_heq hr; exact HEq.rfl⟩⟩
  | _, _ => none
private theorem pcfAsNumeralCert_numeral :
    ∀ n : ℕ, (pcfAsNumeralCert (pcfNumeral n)).map Sigma.fst = some n
  | 0 => rfl
  | n + 1 => by
    have hc := pcfAsNumeralCert_numeral n; dsimp only [pcfNumeral, pcfAsNumeralCert]
    rcases h : pcfAsNumeralCert (pcfNumeral n) with _ | ⟨m, _⟩ <;> simp_all
/-- Non-recursive head-redex recognizer on `PCFTerm σ`. -/
def pcfStepHead : ∀ {σ : PCFType} (s : PCFTerm σ),
    Option (Σ t : PCFTerm σ, PCFSmallStepPre s t)
  | _, .app .pred r => match pcfAsNumeralCert r with
    | some ⟨0, ⟨heq⟩⟩ => some ⟨pcfNumeral 0, eq_of_heq heq ▸ .pred_zero⟩
    | some ⟨n + 1, ⟨heq⟩⟩ => some ⟨pcfNumeral n, eq_of_heq heq ▸ .pred_succ n⟩ | none => none
  | _, .app (.app (.app .ifz u) v) r => match pcfAsNumeralCert r with
    | some ⟨0, ⟨heq⟩⟩ => some ⟨u, eq_of_heq heq ▸ .ifz_zero u v⟩
    | some ⟨n + 1, ⟨heq⟩⟩ => some ⟨v, eq_of_heq heq ▸ .ifz_succ u v n⟩ | none => none
  | _, .app (.app .k u) v => some ⟨u, .k_step u v⟩
  | _, .app (.app (.app .s f) g) u => some ⟨.app (.app f u) (.app g u), .s_step f g u⟩
  | _, .app .fix f => some ⟨.app f (.app .fix f), .fix_step f⟩ | _, _ => none
/-- Congruence combiner for `succ`, `pred`, and `ifz` spines. -/
def pcfStepCong : ∀ {τ σ : PCFType} (f : PCFTerm (.arrow τ σ)) {r r' : PCFTerm τ},
    PCFSmallStepPre r r' → Option (Σ t : PCFTerm σ, PCFSmallStepPre (.app f r) t)
  | _, _, .succ, _, _, hr => some ⟨_, .succ_cong hr⟩
  | _, _, .pred, _, _, hr => some ⟨_, .pred_cong hr⟩
  | _, _, .app (.app .ifz u) v, _, _, hr => some ⟨_, .ifz_cong u v hr⟩ | _, _, _, _, _, _ => none
/-- Certified partial one-step reducer returning `some ⟨t, h⟩` iff `PCFSmallStepPre s t` holds. -/
def pcfStepCert : ∀ {σ : PCFType} (s : PCFTerm σ), Option (Σ t : PCFTerm σ, PCFSmallStepPre s t)
  | _, .app f arg => match pcfStepCert f with
    | some ⟨g, hg⟩ => some ⟨.app g arg, .app_left arg hg⟩
    | none => match pcfStepCert arg with
      | some ⟨_, hr⟩ =>
        match pcfStepCong f hr with | some w => some w | none => pcfStepHead (.app f arg)
      | none => pcfStepHead (.app f arg)
  | _, _ => none
/-- Numerals are normal forms: `pcfStepCert (pcfNumeral n) = none` for every `n : ℕ`. -/
theorem pcfStepCert_numeral : ∀ n : ℕ, pcfStepCert (pcfNumeral n) = none
  | 0 => by simp [pcfStepCert] | n + 1 => by simp [pcfStepCert, pcfStepCert_numeral n, pcfStepHead]
private theorem pcfStepCert_app_ifz₁ (u : PCFTerm .base) : pcfStepCert (.app .ifz u) = none := by
  have h0 : pcfStepCert PCFTerm.ifz = none := by simp [pcfStepCert]
  rw [pcfStepCert, h0]; rcases pcfStepCert u with _ | ⟨_, _⟩ <;> rfl
private theorem pcfStepCert_app_ifz₂ (u v : PCFTerm .base) :
    pcfStepCert (.app (.app .ifz u) v) = none := by
  rw [pcfStepCert, pcfStepCert_app_ifz₁ u]; rcases pcfStepCert v with _ | ⟨_, _⟩ <;> rfl
private theorem pcfStepCert_app_k {σ τ : PCFType} (u : PCFTerm σ) :
    pcfStepCert (.app (@PCFTerm.k σ τ) u) = none := by
  have h0 : pcfStepCert (@PCFTerm.k σ τ) = none := by simp [pcfStepCert]
  rw [pcfStepCert, h0]; rcases pcfStepCert u with _ | ⟨_, _⟩ <;> cases σ <;> cases τ <;> rfl
private theorem pcfStepCert_app_s₁ {σ τ ρ : PCFType} (f : PCFTerm (.arrow σ (.arrow τ ρ))) :
    pcfStepCert (.app (@PCFTerm.s σ τ ρ) f) = none := by
  have h0 : pcfStepCert (@PCFTerm.s σ τ ρ) = none := by simp [pcfStepCert]
  rw [pcfStepCert, h0]
  rcases pcfStepCert f with _ | ⟨_, _⟩ <;> cases σ <;> cases τ <;> cases ρ <;> rfl
private theorem pcfStepCert_app_s₂ {σ τ ρ : PCFType} (f : PCFTerm (.arrow σ (.arrow τ ρ)))
    (g : PCFTerm (.arrow σ τ)) : pcfStepCert (.app (.app (@PCFTerm.s σ τ ρ) f) g) = none := by
  rw [pcfStepCert, pcfStepCert_app_s₁ f]
  rcases pcfStepCert g with _ | ⟨_, _⟩ <;> cases σ <;> cases τ <;> cases ρ <;> rfl
/-- Completeness of `pcfStepCert`: every `PCFSmallStepPre s t` witness is found by `pcfStepCert`. -/
theorem pcfStepCert_complete {σ : PCFType} {s t : PCFTerm σ} (h : PCFSmallStepPre s t) :
    (pcfStepCert s).map Sigma.fst = some t := by
  have hsucc : pcfStepCert PCFTerm.succ = none := by simp [pcfStepCert]
  have hpred : pcfStepCert PCFTerm.pred = none := by simp [pcfStepCert]
  induction h with
  | pred_zero => simp [pcfStepCert, pcfStepHead, pcfAsNumeralCert]
  | pred_succ n =>
    have hc := pcfAsNumeralCert_numeral (n + 1)
    rw [pcfStepCert, hpred, pcfStepCert_numeral (n + 1)]; dsimp only [pcfStepHead]
    (rcases hcert : pcfAsNumeralCert (pcfNumeral (n + 1)) with _ | ⟨_ | m, _⟩ <;>
      (rw [hcert] at hc; cases hc)); rfl
  | ifz_zero u v =>
    rw [pcfStepCert, pcfStepCert_app_ifz₂ u v, pcfStepCert_numeral 0]
    simp [pcfStepHead, pcfAsNumeralCert]
  | ifz_succ u v n =>
    have hc := pcfAsNumeralCert_numeral (n + 1)
    rw [pcfStepCert, pcfStepCert_app_ifz₂ u v, pcfStepCert_numeral (n + 1)]
    dsimp only [pcfStepHead]
    (rcases hcert : pcfAsNumeralCert (pcfNumeral (n + 1)) with _ | ⟨_ | m, _⟩ <;>
      (rw [hcert] at hc; cases hc)); rfl
  | @k_step σ₀ τ₀ u v =>
    rw [pcfStepCert, pcfStepCert_app_k u]
    rcases pcfStepCert v with _ | ⟨_, _⟩ <;> cases σ₀ <;> cases τ₀ <;>
      simp [pcfStepCong, pcfStepHead]
  | @s_step σ₀ τ₀ ρ₀ f g u =>
    rw [pcfStepCert, pcfStepCert_app_s₂ f g]
    rcases pcfStepCert u with _ | ⟨_, _⟩ <;> cases σ₀ <;> cases τ₀ <;> cases ρ₀ <;>
      simp [pcfStepCong, pcfStepHead]
  | @fix_step σ₀ f =>
    have hfix : pcfStepCert (@PCFTerm.fix σ₀) = none := by simp [pcfStepCert]
    rw [pcfStepCert, hfix]
    rcases pcfStepCert f with _ | ⟨_, _⟩ <;> cases σ₀ <;> simp [pcfStepCong, pcfStepHead]
  | @app_left _ _ f _ _ _ ih =>
    rw [pcfStepCert]; rcases hcert : pcfStepCert f with _ | ⟨_, _⟩ <;> simp_all
  | @succ_cong r _ _ ih =>
    rw [pcfStepCert, hsucc]; rcases hr : pcfStepCert r with _ | ⟨_, _⟩ <;> simp_all [pcfStepCong]
  | @pred_cong r _ _ ih =>
    rw [pcfStepCert, hpred]; rcases hr : pcfStepCert r with _ | ⟨_, _⟩ <;> simp_all [pcfStepCong]
  | @ifz_cong u v r _ _ ih =>
    rw [pcfStepCert, pcfStepCert_app_ifz₂ u v]
    rcases hr : pcfStepCert r with _ | ⟨_, _⟩ <;> simp_all [pcfStepCong]
/-- Determinism of the untruncated small-step relation `PCFSmallStepPre`. -/
theorem pcfSmallStepPre_det {σ : PCFType} {s t₁ t₂ : PCFTerm σ}
    (h₁ : PCFSmallStepPre s t₁) (h₂ : PCFSmallStepPre s t₂) : t₁ = t₂ :=
  Option.some.inj ((pcfStepCert_complete h₁).symm.trans (pcfStepCert_complete h₂))
/-- The PCF small-step relation `PCFSmallStep` is single-valued. -/
theorem pcfSmallStep_singleValued (σ : PCFType) : IsSingleValuedRel (@PCFSmallStep σ) :=
  fun _ _ _ h₁ h₂ ↦
    let ⟨r₁⟩ := nonempty_pcfSmallStep_iff.mp h₁; let ⟨r₂⟩ := nonempty_pcfSmallStep_iff.mp h₂
    pcfSmallStepPre_det r₁ r₂
/-- Constructive decidability of `Σ t : PCFTerm σ, PCFSmallStepPre s t` for every `s`. -/
def decidableType_sigma_pcfSmallStepPre {σ : PCFType} (s : PCFTerm σ) :
    DecidableType (Σ t : PCFTerm σ, PCFSmallStepPre s t) :=
  match hs : pcfStepCert s with
  | some w => .inl w
  | none => .inr fun ⟨_, ht⟩ ↦ by have hc := pcfStepCert_complete ht; rw [hs] at hc; nomatch hc
/-- Constructive decidability of `Σ t : PCFTerm σ, PCFSmallStep s t` for every `s`. -/
def decidableType_sigma_pcfSmallStep {σ : PCFType} (s : PCFTerm σ) :
    DecidableType (Σ t : PCFTerm σ, PCFSmallStep s t) :=
  match decidableType_sigma_pcfSmallStepPre s with
  | .inl ⟨t, h⟩ => .inl ⟨t, Trunc.mk h⟩
  | .inr hno => .inr fun ⟨t, h⟩ ↦ truncRecSubsingleton (fun h₀ ↦ hno ⟨t, h₀⟩) h
/-- Constructive decidability of `KStepClos PCFSmallStep k s t` for all `k`, `s`, and `t`. -/
def decidableType_pcfKStepClos {σ : PCFType} (k : ℕ) (s t : PCFTerm σ) :
    DecidableType (KStepClos PCFSmallStep k s t) :=
  decidableType_kStepClos (hasDecidableEqType_pcfTerm σ) (pcfSmallStep_singleValued σ)
    decidableType_sigma_pcfSmallStep k s t
/-- `Decidable` instance for `Nonempty (KStepClos PCFSmallStep k s t)`. -/
instance instDecidableNonemptyPcfKStepClos {σ : PCFType} (k : ℕ) (s t : PCFTerm σ) :
    Decidable (Nonempty (KStepClos PCFSmallStep k s t)) :=
  match decidableType_pcfKStepClos k s t with
  | .inl p => isTrue ⟨p⟩ | .inr np => isFalse fun ⟨p⟩ ↦ PEmpty.elim (np p)
/-- A base PCF term has defined denotation iff it reduces to some numeral `pcfNumeral n`. -/
theorem pcf_isDefined_iff_exists_steps_numeral (t : PCFTerm .base) :
    (pcfDenoteTerm t).isDefined.Hold ↔ ∃ n : ℕ, Nonempty (PCFSteps t (pcfNumeral n)) :=
  ⟨fun h ↦ ⟨(pcfDenoteTerm t).liftValue ⟨⟨h⟩⟩, pcf_computational_adequacy t ⟨⟨h⟩⟩⟩,
   fun ⟨n, hn⟩ ↦
     ((pcf_soundness hn).trans (pcfDenoteTerm_numeral n)) ▸ Lifting.hold_isDefined_eta n⟩
/-- Definedness of `pcfDenoteTerm t` at the base type is equivalent to `∃ n k, t ▷^k n̲`. -/
theorem pcf_isDefined_iff_exists_kStepClos (t : PCFTerm .base) :
    (pcfDenoteTerm t).isDefined.Hold ↔
      ∃ (n k : ℕ), Nonempty (KStepClos PCFSmallStep k t (pcfNumeral n)) :=
  (pcf_isDefined_iff_exists_steps_numeral t).trans
    (exists_congr fun n ↦ nonempty_reflTransClos_iff_exists_kStepClos PCFSmallStep t (pcfNumeral n))
/-- For every base PCF term `t`, `(pcfDenoteTerm t).isDefined` is semidecidable without assuming
countable choice. -/
theorem pcf_isDefined_isSemidecidable (t : PCFTerm .base) :
    IsSemidecidable (pcfDenoteTerm t).isDefined := by
  refine isSemidecidable_iff_exists_nat_vec.mpr
    ⟨2, fun v ↦ Nonempty (KStepClos PCFSmallStep (v 1) t (pcfNumeral (v 0))), inferInstance, ?_⟩
  exact (pcf_isDefined_iff_exists_kStepClos t).trans
    ⟨fun ⟨n, k, h⟩ ↦ ⟨![n, k], by simpa using h⟩, fun ⟨v, hv⟩ ↦ ⟨v 0, v 1, hv⟩⟩
/-- Restricted lifting `L_sd(X)` over semidecidable propositions `P : Omega.{v}`. -/
def LiftingSemidecidable.{v, u} (X : Type u) : Type (max (v + 1) u) :=
  Σ P : Omega.{v}, SemidecidableData P × (P.El → X)
/-- Forgetful inclusion `LiftingSemidecidable.{v, u} X → Lifting.{v, u} X`. -/
def LiftingSemidecidable.toLifting.{v, u} {X : Type u} (l : LiftingSemidecidable.{v, u} X) :
    Lifting.{v, u} X := ⟨l.1, l.2.2⟩
/-- Factorization of `pcfDenoteTerm` at `.base` through `LiftingSemidecidable.{0, 0} ℕ`. -/
noncomputable def pcfDenoteBaseSemidec (t : PCFTerm .base) : LiftingSemidecidable.{0, 0} ℕ :=
  ⟨(pcfDenoteTerm t).isDefined,
   Classical.choice (nonempty_semidecidableData_iff.mpr (pcf_isDefined_isSemidecidable t)),
   (pcfDenoteTerm t).liftValue⟩
@[simp] theorem toLifting_pcfDenoteBaseSemidec (t : PCFTerm .base) :
    (pcfDenoteBaseSemidec t).toLifting = pcfDenoteTerm t := rfl

end Papers.arxiv_2301_12405
