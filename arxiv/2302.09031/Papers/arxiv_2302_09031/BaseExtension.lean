module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pym, Eike Ritter, Edmund Robinson,
   "Categorical Proof-Theoretic Semantics", arXiv:2302.09031, https://arxiv.org/abs/2302.09031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic

/-!
# Base-Extension Semantics and Natural Deduction for IPL

Base-extension proof-theoretic semantics for intuitionistic propositional logic (`IntFormula A`),
atomic derivations (`BaseDeriv`), simultaneous and single-variable substitution with associativity,
natural deduction (`NJDeriv`), flattening (`FlatteningData`), Sandqvist's simulation base (`baseN`),
Theorem 5.1, soundness (`Valid.of_njProvable`), and completeness (`njProvable_of_valid`) for finite
assumption sets over infinite atom carriers.

## Main declarations

- `BaseRule`, `Base`, `baseAtoms`, `BaseVar`, `BaseDeriv`, `BaseProvable`: rules, bases, de Bruijn
  variables, derivations, weakening, monotonicity, substitution, `substHead`, associativity.
- `BValid`, `BConseq`, `LiteralBConseq`, `Valid`: Sandqvist validity, base consequence, literal
  `(Inf)` witness, and global validity.
- `NJDeriv`, `NJProvable`, `njProvable_iff_intProvable`: NJ calculus and `IntProvable` equivalence.
- `FlatteningData`, `exists_flatteningData`, `baseN`, `bValid_iff_bValid_flat_of_baseN_subset`,
  `bValid_baseN_ctx`, `Valid.of_njProvable`, `njProvable_of_valid`: flattening, base `N`,
  Sandqvist's Theorem 5.1, soundness, completeness, and sharpness/non-vacuity witnesses.

## Source correspondence

- `sn-cpts.tex`:
  `BaseRule`, `Base`, `baseAtoms`, `BaseVar`, `BaseDeriv`, `BaseProvable`, `BValid`, `BConseq`,
  `bValid_imp_iff_bConseq`, `bValid_or_iff_bConseq`, `LiteralBConseq`, `Valid`.
- `sn-cpts.tex`: `NJDeriv`, `NJProvable`, `njProvable_iff_intProvable`,
  `Valid.of_njProvable`, `njProvable_of_valid`, `FlatteningData`, `FlatteningData.natOp`,
  `exists_flatteningData`, `IsBaseNRule`, `baseN`, `bValid_iff_bValid_flat_of_baseN_subset`,
  `bValid_baseN_ctx`.
- `sn-cpts.tex` (Sec. 3, L659; `\label{lemmaAssoc}` L679): `BaseDeriv.substHead`,
  `BaseDeriv.subst_subst`, `BaseDeriv.substHead_substHead`, `BaseDeriv.substHead_substHead_ctx`.

## Formalization Notes

- `\label{def:validity-in-a-base}` (L512): literal `(Inf)` concludes `\Vdash_{\mathcal{B}} \phi`
  for `\Vdash_{\mathcal{C}} \phi`; `LiteralBConseq` / `not_literalBConseq_empty_var_self` refute
  it on `∅`, while `BConseq` concludes at `C`.
- `\label{def:N}` (L575): `\supset E` prints `(\phi \supset \psi)^\flat , (\Rightarrow \phi^\flat)
  \Rightarrow \psi^\psi` for `(\Rightarrow (\phi \supset \psi)^\flat), (\Rightarrow \phi^\flat)
  \Rightarrow \psi^\flat`; `baseN` uses the intended rule.
- `\label{thm:BaseCompleteness}` (L552), `\label{def:flatnat}` (L560): completeness requires
  finite `Γ` and `[Infinite A]` (`valid_range_var_bot`, `not_njProvable_range_var_bot`;
  `valid_singleton_var_bot_punit`, `not_njProvable_singleton_var_bot_punit`).
-/
@[expose] public section
namespace Papers.arxiv_2302_09031
universe u
/-! ### Atomic Base Rules and Base Derivations -/
section BaseDerivations
variable {A : Type u}
/-- Second-order atomic rule `((P₁ ⇒ q₁), ..., (Pₙ ⇒ qₙ)) ⇒ r` in a base. -/
@[ext] structure BaseRule (A : Type u) : Type u where
  /-- Premise sequents `(Pᵢ, qᵢ)` of the rule. -/ premises : List (List A × A)
  /-- Conclusion atom `r` of the rule. -/ conclusion : A
  deriving DecidableEq
namespace BaseRule
/-- Set of all atoms occurring in the premises or conclusion of `R : BaseRule A`. -/
def atoms (R : BaseRule A) : Set A :=
  {a | a = R.conclusion ∨ ∃ pq ∈ R.premises, a ∈ pq.1 ∨ a = pq.2}
lemma atoms_def (R : BaseRule A) :
    R.atoms = {a | a = R.conclusion ∨ ∃ pq ∈ R.premises, a ∈ pq.1 ∨ a = pq.2} := rfl
@[simp, grind =] lemma mem_atoms_iff {R : BaseRule A} {a : A} :
    a ∈ R.atoms ↔ a = R.conclusion ∨ ∃ pq ∈ R.premises, a ∈ pq.1 ∨ a = pq.2 := Iff.rfl
end BaseRule
/-- A base is a set of second-order atomic rules over `A`. -/
abbrev Base (A : Type u) : Type u := Set (BaseRule A)
/-- Set of all atoms occurring in any rule of a base `B : Base A`. -/
def baseAtoms (B : Base A) : Set A := {a | ∃ R ∈ B, a ∈ R.atoms}
lemma baseAtoms_def (B : Base A) : baseAtoms B = {a | ∃ R ∈ B, a ∈ R.atoms} := rfl
@[simp, grind =] lemma mem_baseAtoms_iff {B : Base A} {a : A} :
    a ∈ baseAtoms B ↔ ∃ R ∈ B, a ∈ R.atoms := Iff.rfl
/-- `baseAtoms` is monotone with respect to base inclusion. -/
theorem baseAtoms_mono {B C : Base A} (hBC : B ⊆ C) : baseAtoms B ⊆ baseAtoms C :=
  fun _ ⟨R, hR, ha⟩ ↦ ⟨R, hBC hR, ha⟩
@[simp] lemma baseAtoms_empty : baseAtoms (∅ : Base A) = ∅ := by ext a; simp
@[simp] lemma baseAtoms_union (B C : Base A) : baseAtoms (B ∪ C) = baseAtoms B ∪ baseAtoms C := by
  ext a; simp only [mem_baseAtoms_iff, Set.mem_union]
  exact ⟨fun ⟨R, hR, ha⟩ ↦ hR.elim (fun h ↦ Or.inl ⟨R, h, ha⟩) (fun h ↦ Or.inr ⟨R, h, ha⟩),
    fun h ↦ h.elim (fun ⟨R, hR, ha⟩ ↦ ⟨R, Or.inl hR, ha⟩) (fun ⟨R, hR, ha⟩ ↦ ⟨R, Or.inr hR, ha⟩)⟩
/-- Proof-relevant de Bruijn variable index witnessing `p` in an atomic context `P : List A`. -/
inductive BaseVar {A : Type u} : A → List A → Type u where
  /-- Head variable of `p :: P`. -/ | head {p : A} {P : List A} : BaseVar p (p :: P)
  /-- Tail shift of `p` in `P` to `q :: P`. -/ | tail {p q : A} {P : List A} :
      BaseVar p P → BaseVar p (q :: P)
namespace BaseVar
/-- Forgetful projection from `BaseVar p P` to list membership `p ∈ P`. -/
theorem toMem {p : A} {P : List A} : BaseVar p P → p ∈ P
  | .head => List.mem_cons_self | .tail v => List.mem_cons_of_mem _ v.toMem
@[simp, grind =] theorem nonempty_iff_mem {p : A} {P : List A} :
    Nonempty (BaseVar p P) ↔ p ∈ P := by
  refine ⟨fun ⟨v⟩ ↦ v.toMem, fun hp ↦ ?_⟩
  induction P with
  | nil => cases hp
  | cons q Q ih =>
    rcases List.mem_cons.mp hp with rfl | hQ; exacts [⟨.head⟩, let ⟨v⟩ := ih hQ; ⟨.tail v⟩]
/-- Lifts a variable renaming `ρ : BaseVar a P → BaseVar a Q` across a prefix `R : List A`. -/
def lift {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) :
    (R : List A) → ∀ {a}, BaseVar a (R ++ P) → BaseVar a (R ++ Q)
  | [], _, v => ρ v | _ :: _, _, .head => .head | _ :: xs, _, .tail v => .tail (lift ρ xs v)
@[simp] lemma lift_nil {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) {a : A}
    (v : BaseVar a P) : lift ρ [] v = ρ v := rfl
@[simp] lemma lift_cons_head {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) (x : A)
    (xs : List A) : lift ρ (x :: xs) .head = .head := rfl
@[simp] lemma lift_cons_tail {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) (x : A)
    (xs : List A) {a : A} (v : BaseVar a (xs ++ P)) :
    lift ρ (x :: xs) (.tail v) = .tail (lift ρ xs v) := rfl
lemma lift_congr {P Q : List A} {ρ₁ ρ₂ : ∀ {a}, BaseVar a P → BaseVar a Q}
    (h : ∀ {a} (v : BaseVar a P), ρ₁ v = ρ₂ v) :
    ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)), lift ρ₁ R v = lift ρ₂ R v
  | [], _, v => h v | _ :: _, _, .head => rfl
  | _ :: xs, _, .tail v => congrArg tail (lift_congr h xs v)
@[simp] lemma lift_id {P : List A} :
    ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)), lift (fun w ↦ w) R v = v
  | [], _, _ => rfl | _ :: _, _, .head => rfl
  | _ :: xs, _, .tail v => congrArg tail (lift_id xs v)
lemma lift_comp {P Q S : List A} (ρ₁ : ∀ {a}, BaseVar a P → BaseVar a Q)
    (ρ₂ : ∀ {a}, BaseVar a Q → BaseVar a S) : ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)),
      lift ρ₂ R (lift ρ₁ R v) = lift (fun w ↦ ρ₂ (ρ₁ w)) R v
  | [], _, _ => rfl | _ :: _, _, .head => rfl
  | _ :: xs, _, .tail v => congrArg tail (lift_comp ρ₁ ρ₂ xs v)
/-- Embeds `BaseVar p P` into `BaseVar p (R ++ P)`. -/
def appendRight {p : A} {P : List A} : (R : List A) → BaseVar p P → BaseVar p (R ++ P)
  | [], v => v | _ :: xs, v => .tail (appendRight xs v)
/-- Embeds `BaseVar p P` into `BaseVar p (P ++ R)`. -/
def appendLeft {p : A} {P : List A} (R : List A) : BaseVar p P → BaseVar p (P ++ R)
  | .head => .head | .tail v => .tail (appendLeft R v)
/-- Witness of `a` at the end of `P ++ [a]`. -/
def appendRightMem : (P : List A) → (a : A) → BaseVar a (P ++ [a])
  | [], _ => .head | _ :: xs, a => .tail (appendRightMem xs a)
/-- Inserts an unused atom `q₁` below the head variable `q₂`. -/
def skipSecond {a q₁ q₂ : A} {P : List A} : BaseVar a (q₂ :: P) → BaseVar a (q₂ :: q₁ :: P)
  | .head => .head | .tail v => .tail (.tail v)
end BaseVar
/-- Proof-relevant atomic derivations `(X : P) ⊢_B Φ : p` in a base `B : Base A`. -/
inductive BaseDeriv {A : Type u} (B : Base A) : List A → A → Type u where
  /-- Variable rule `(Ref)`: hypothesis from context `P`. -/
  | var {P : List A} {p : A} : BaseVar p P → BaseDeriv B P p
  /-- Rule application `(App_R)` for `R ∈ B`. -/
  | app {P : List A} (R : BaseRule A) : R ∈ B →
      ((i : Fin R.premises.length) → BaseDeriv B ((R.premises[i]).1 ++ P) (R.premises[i]).2) →
      BaseDeriv B P R.conclusion
namespace BaseDeriv
/-- Applies a zero-premise rule `R ∈ B` with `R.premises = []`. -/
def app0 {B : Base A} {P : List A} (R : BaseRule A) (hR : R ∈ B) (hprems : R.premises = []) :
    BaseDeriv B P R.conclusion := .app R hR (fun i ↦ Fin.elim0 (by simpa [hprems] using i))
private lemma app_congr {B : Base A} {P : List A} {R : BaseRule A} {hR : R ∈ B}
    {f g : (i : Fin R.premises.length) → BaseDeriv B ((R.premises[i]).1 ++ P) (R.premises[i]).2}
    (h : ∀ i, f i = g i) : BaseDeriv.app R hR f = .app R hR g :=
  congrArg (BaseDeriv.app R hR) (funext h)
section Weakening
variable {B : Base A}
/-- Weakens / renames variables in a derivation along `ρ : BaseVar a P → BaseVar a Q`. -/
def weaken {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) :
    ∀ {r : A}, BaseDeriv B P r → BaseDeriv B Q r
  | _, .var v => .var (ρ v)
  | _, .app R hR d => .app R hR (fun i ↦ (d i).weaken (BaseVar.lift ρ (R.premises[i]).1))
lemma weaken_def {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) {r : A}
    (d : BaseDeriv B P r) : d.weaken ρ = match d with
      | .var v => .var (ρ v)
      | .app R hR f => .app R hR (fun i ↦ (f i).weaken (BaseVar.lift ρ (R.premises[i]).1)) := by
  cases d <;> rfl
@[simp] lemma weaken_var {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) {p : A}
    (v : BaseVar p P) : (BaseDeriv.var (B := B) v).weaken ρ = .var (ρ v) := rfl
@[simp] lemma weaken_app {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) (R : BaseRule A)
    (hR : R ∈ B) (d : (i : Fin R.premises.length) →
      BaseDeriv B ((R.premises[i]).1 ++ P) (R.premises[i]).2) :
    (BaseDeriv.app R hR d).weaken ρ =
      .app R hR (fun i ↦ (d i).weaken (BaseVar.lift ρ (R.premises[i]).1)) := rfl
lemma weaken_congr {P Q : List A} {ρ₁ ρ₂ : ∀ {a}, BaseVar a P → BaseVar a Q}
    (h : ∀ {a} (v : BaseVar a P), ρ₁ v = ρ₂ v) :
    ∀ {r : A} (d : BaseDeriv B P r), d.weaken ρ₁ = d.weaken ρ₂
  | _, .var v => congrArg BaseDeriv.var (h v)
  | _, .app _ _ _ => app_congr fun _ ↦ weaken_congr (fun v ↦ BaseVar.lift_congr h _ v) _
@[simp] theorem weaken_id {P : List A} : ∀ {r : A} (d : BaseDeriv B P r), d.weaken (fun v ↦ v) = d
  | _, .var _ => rfl | _, .app _ _ d => app_congr fun i ↦
      (weaken_congr (fun v ↦ BaseVar.lift_id _ v) (d i)).trans (weaken_id (d i))
/-- Composition law for `BaseDeriv.weaken`. -/
theorem weaken_weaken {P Q S : List A} (ρ₁ : ∀ {a}, BaseVar a P → BaseVar a Q)
    (ρ₂ : ∀ {a}, BaseVar a Q → BaseVar a S) :
    ∀ {r : A} (d : BaseDeriv B P r), (d.weaken ρ₁).weaken ρ₂ = d.weaken (fun v ↦ ρ₂ (ρ₁ v))
  | _, .var _ => rfl | _, .app _ _ d => app_congr fun i ↦
      (weaken_weaken _ _ (d i)).trans (weaken_congr (fun v ↦ BaseVar.lift_comp ρ₁ ρ₂ _ v) (d i))
/-- Weakens a derivation by prepending one atom `q` to the context. -/
def weakenHead {P : List A} (q : A) {r : A} (d : BaseDeriv B P r) : BaseDeriv B (q :: P) r :=
  d.weaken (fun v ↦ .tail v)
lemma weakenHead_def {P : List A} (q : A) {r : A} (d : BaseDeriv B P r) :
    d.weakenHead q = d.weaken (fun v ↦ .tail v) := rfl
/-- Weakens a derivation by prepending an atomic list `Q` to the context. -/
def weakenPrefix {P : List A} (Q : List A) {r : A} (d : BaseDeriv B P r) :
    BaseDeriv B (Q ++ P) r := d.weaken (BaseVar.appendRight Q)
lemma weakenPrefix_def {P : List A} (Q : List A) {r : A} (d : BaseDeriv B P r) :
    d.weakenPrefix Q = d.weaken (BaseVar.appendRight Q) := rfl
end Weakening
section Mono
variable {B C D : Base A}
/-- Transfers a derivation along base inclusion `B ⊆ C`. -/
def mono (hBC : B ⊆ C) : ∀ {P : List A} {r : A}, BaseDeriv B P r → BaseDeriv C P r
  | _, _, .var v => .var v | _, _, .app R hR d => .app R (hBC hR) (fun i ↦ (d i).mono hBC)
lemma mono_def (hBC : B ⊆ C) {P : List A} {r : A} (d : BaseDeriv B P r) :
    d.mono hBC = match d with
      | .var v => .var v
      | .app R hR f => .app R (hBC hR) (fun i ↦ (f i).mono hBC) := by cases d <;> rfl
@[simp] lemma mono_var (hBC : B ⊆ C) {P : List A} {p : A} (v : BaseVar p P) :
    (BaseDeriv.var (B := B) v).mono hBC = .var v := rfl
@[simp] lemma mono_app (hBC : B ⊆ C) {P : List A} (R : BaseRule A) (hR : R ∈ B)
    (d : (i : Fin R.premises.length) → BaseDeriv B ((R.premises[i]).1 ++ P) (R.premises[i]).2) :
    (BaseDeriv.app R hR d).mono hBC = .app R (hBC hR) (fun i ↦ (d i).mono hBC) := rfl
@[simp] theorem mono_refl : ∀ {P : List A} {r : A} (d : BaseDeriv B P r), d.mono Set.Subset.rfl = d
  | _, _, .var _ => rfl | _, _, .app _ _ d => app_congr fun i ↦ mono_refl (d i)
/-- Transitivity of base inclusion on derivations. -/
theorem mono_trans (hBC : B ⊆ C) (hCD : C ⊆ D) :
    ∀ {P : List A} {r : A} (d : BaseDeriv B P r), (d.mono hBC).mono hCD = d.mono (hBC.trans hCD)
  | _, _, .var _ => rfl | _, _, .app _ _ d => app_congr fun i ↦ mono_trans hBC hCD (d i)
/-- Commutation of base monotonicity with variable weakening. -/
theorem mono_weaken (hBC : B ⊆ C) {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) :
    ∀ {r : A} (d : BaseDeriv B P r), (d.weaken ρ).mono hBC = (d.mono hBC).weaken ρ
  | _, .var _ => rfl | _, .app _ _ d => app_congr fun i ↦ mono_weaken hBC _ (d i)
end Mono
section Subst
variable {B : Base A}
/-- Lifts a simultaneous substitution `σ : BaseVar a P → BaseDeriv B Q a` across prefix `R`. -/
def substLift {P Q : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a) :
    (R : List A) → ∀ {a}, BaseVar a (R ++ P) → BaseDeriv B (R ++ Q) a
  | [], _, v => σ v | _ :: _, _, .head => .var .head
  | q :: xs, _, .tail v => (substLift σ xs v).weakenHead q
@[simp] lemma substLift_nil {P Q : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a) {a : A}
    (v : BaseVar a P) : substLift σ [] v = σ v := rfl
@[simp] lemma substLift_cons_head {P Q : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a)
    (q : A) (xs : List A) : substLift σ (q :: xs) .head = .var .head := rfl
@[simp] lemma substLift_cons_tail {P Q : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a)
    (q : A) (xs : List A) {a : A} (v : BaseVar a (xs ++ P)) :
    substLift σ (q :: xs) (.tail v) = (substLift σ xs v).weakenHead q := rfl
lemma substLift_congr {P Q : List A} {σ₁ σ₂ : ∀ {a}, BaseVar a P → BaseDeriv B Q a}
    (h : ∀ {a} (v : BaseVar a P), σ₁ v = σ₂ v) :
    ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)), substLift σ₁ R v = substLift σ₂ R v
  | [], _, v => h v | _ :: _, _, .head => rfl
  | q :: xs, _, .tail v => congrArg (weakenHead q) (substLift_congr h xs v)
/-- Simultaneous substitution `Ψ[σ]` replacing each variable in `P` by a derivation from `Q`. -/
def subst : ∀ {P Q : List A} {r : A},
    BaseDeriv B P r → (∀ {a}, BaseVar a P → BaseDeriv B Q a) → BaseDeriv B Q r
  | _, _, _, .var v, σ => σ v
  | _, _, _, .app R hR d, σ => .app R hR (fun i ↦ (d i).subst (substLift σ (R.premises[i]).1))
lemma subst_def {P Q : List A} {r : A} (d : BaseDeriv B P r)
    (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a) : d.subst σ = match d with
      | .var v => σ v
      | .app R hR f => .app R hR (fun i ↦ (f i).subst (substLift σ (R.premises[i]).1)) := by
  cases d <;> rfl
@[simp] lemma subst_var {P Q : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a) {p : A}
    (v : BaseVar p P) : (BaseDeriv.var v).subst σ = σ v := rfl
@[simp] lemma subst_app {P Q : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a) (R : BaseRule A)
    (hR : R ∈ B) (d : (i : Fin R.premises.length) →
      BaseDeriv B ((R.premises[i]).1 ++ P) (R.premises[i]).2) :
    (BaseDeriv.app R hR d).subst σ =
      .app R hR (fun i ↦ (d i).subst (substLift σ (R.premises[i]).1)) := rfl
lemma subst_congr {P Q : List A} {σ₁ σ₂ : ∀ {a}, BaseVar a P → BaseDeriv B Q a}
    (h : ∀ {a} (v : BaseVar a P), σ₁ v = σ₂ v) :
    ∀ {r : A} (d : BaseDeriv B P r), d.subst σ₁ = d.subst σ₂
  | _, .var v => h v
  | _, .app _ _ _ => app_congr fun _ ↦ subst_congr (fun v ↦ substLift_congr h _ v) _
private lemma substLift_lift {P Q S : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q)
    (σ : ∀ {a}, BaseVar a Q → BaseDeriv B S a) : ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)),
      substLift σ R (BaseVar.lift ρ R v) = substLift (fun w ↦ σ (ρ w)) R v
  | [], _, _ => rfl | _ :: _, _, .head => rfl
  | q :: xs, _, .tail v => congrArg (weakenHead q) (substLift_lift ρ σ xs v)
/-- Naturality of substitution with respect to variable weakening/renaming on the left. -/
theorem weaken_subst {P Q S : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q)
    (σ : ∀ {a}, BaseVar a Q → BaseDeriv B S a) :
    ∀ {r : A} (d : BaseDeriv B P r), (d.weaken ρ).subst σ = d.subst (fun v ↦ σ (ρ v))
  | _, .var _ => rfl | _, .app _ _ d => app_congr fun i ↦
      (weaken_subst _ _ (d i)).trans (subst_congr (fun v ↦ substLift_lift ρ σ _ v) (d i))
private lemma weaken_substLift {P Q S : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a)
    (ρ : ∀ {a}, BaseVar a Q → BaseVar a S) : ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)),
      (substLift σ R v).weaken (BaseVar.lift ρ R) = substLift (fun w ↦ (σ w).weaken ρ) R v
  | [], _, _ => rfl | _ :: _, _, .head => rfl
  | q :: xs, _, .tail v => (weaken_weaken _ _ _).trans <|
      (weaken_weaken (BaseVar.lift ρ xs) (fun w ↦ .tail w) _).symm.trans <|
        congrArg (weakenHead q) (weaken_substLift σ ρ xs v)
/-- Naturality of weakening/renaming with respect to substitution on the left. -/
theorem subst_weaken {P Q S : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a)
    (ρ : ∀ {a}, BaseVar a Q → BaseVar a S) :
    ∀ {r : A} (d : BaseDeriv B P r), (d.subst σ).weaken ρ = d.subst (fun v ↦ (σ v).weaken ρ)
  | _, .var _ => rfl | _, .app _ _ d => app_congr fun i ↦
      (subst_weaken _ _ (d i)).trans (subst_congr (fun v ↦ weaken_substLift σ ρ _ v) (d i))
private lemma mono_substLift {C : Base A} (hBC : B ⊆ C) {P Q : List A}
    (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a) : ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)),
      (substLift σ R v).mono hBC = substLift (fun w ↦ (σ w).mono hBC) R v
  | [], _, _ => rfl | _ :: _, _, .head => rfl
  | q :: xs, _, .tail v => by
    simp only [substLift_cons_tail, weakenHead_def, mono_weaken]
    exact congrArg (weakenHead q) (mono_substLift hBC σ xs v)
/-- Commutation of base monotonicity with simultaneous substitution. -/
theorem mono_subst {C : Base A} (hBC : B ⊆ C) {P Q : List A}
    (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a) : ∀ {r : A} (d : BaseDeriv B P r),
      (d.subst σ).mono hBC = (d.mono hBC).subst (fun v ↦ (σ v).mono hBC)
  | _, .var _ => rfl | _, .app _ _ d => app_congr fun i ↦
      (mono_subst hBC _ (d i)).trans
        (subst_congr (fun v ↦ mono_substLift hBC σ _ v) ((d i).mono hBC))
private lemma substLift_id {P : List A} : ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)),
    substLift (fun {a} (w : BaseVar a P) ↦ BaseDeriv.var (B := B) w) R v = .var v
  | [], _, _ => rfl | _ :: _, _, .head => rfl
  | _ :: xs, _, .tail v => (congrArg (weakenHead _) (substLift_id xs v)).trans rfl
/-- Right identity law for simultaneous substitution: `Ψ[var] = Ψ`. -/
@[simp] theorem subst_id :
    ∀ {P : List A} {r : A} (d : BaseDeriv B P r), d.subst (fun v ↦ .var v) = d
  | _, _, .var _ => rfl | _, _, .app _ _ d => app_congr fun i ↦
      (subst_congr (fun v ↦ substLift_id _ v) (d i)).trans (subst_id (d i))
private lemma substLift_substLift {P Q S : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a)
    (τ : ∀ {a}, BaseVar a Q → BaseDeriv B S a) : ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)),
      (substLift σ R v).subst (substLift τ R) = substLift (fun w ↦ (σ w).subst τ) R v
  | [], _, _ => rfl | _ :: _, _, .head => rfl
  | q :: xs, _, .tail v => (weaken_subst _ _ _).trans <|
      (subst_weaken (substLift τ xs) (fun u ↦ .tail u) _).symm.trans <|
        congrArg (weakenHead q) (substLift_substLift σ τ xs v)
/-- Associativity of simultaneous substitution on base derivations. -/
theorem subst_subst {P Q S : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a)
    (τ : ∀ {a}, BaseVar a Q → BaseDeriv B S a) :
    ∀ {r : A} (d : BaseDeriv B P r), (d.subst σ).subst τ = d.subst (fun v ↦ (σ v).subst τ)
  | _, .var _ => rfl | _, .app _ _ d => app_congr fun i ↦
      (subst_subst _ _ (d i)).trans (subst_congr (fun v ↦ substLift_substLift σ τ _ v) (d i))
end Subst
section SubstHead
variable {B : Base A} {P : List A}
/-- Substitution environment replacing the head variable `q` by `Φ` and keeping `P` unchanged. -/
def substHeadEnv {q : A} (Φ : BaseDeriv B P q) : ∀ {a}, BaseVar a (q :: P) → BaseDeriv B P a
  | _, .head => Φ | _, .tail v => .var v
/-- Single-variable head substitution `Ψ[Φ / y]` (Lemma L659). -/
def substHead {q r : A} (Ψ : BaseDeriv B (q :: P) r) (Φ : BaseDeriv B P q) : BaseDeriv B P r :=
  Ψ.subst (substHeadEnv Φ)
lemma substHead_def {q r : A} (Ψ : BaseDeriv B (q :: P) r) (Φ : BaseDeriv B P q) :
    Ψ.substHead Φ = Ψ.subst (substHeadEnv Φ) := rfl
@[simp] lemma substHead_var_head {q : A} (Φ : BaseDeriv B P q) :
    (BaseDeriv.var (B := B) (.head : BaseVar q (q :: P))).substHead Φ = Φ := rfl
@[simp] lemma substHead_var_tail {q p : A} (v : BaseVar p P) (Φ : BaseDeriv B P q) :
    (BaseDeriv.var (B := B) (.tail v : BaseVar p (q :: P))).substHead Φ = .var v := rfl
lemma substHead_app {q : A} (Φ : BaseDeriv B P q) (R : BaseRule A) (hR : R ∈ B)
    (d : (i : Fin R.premises.length) → BaseDeriv B ((R.premises[i]).1 ++ q :: P)
      (R.premises[i]).2) : (BaseDeriv.app R hR d).substHead Φ =
      .app R hR (fun i ↦ (d i).subst (substLift (substHeadEnv Φ) (R.premises[i]).1)) := rfl
/-- Associativity of single-variable substitution when `y₁` does not occur in `Ψ`
(`lemmaAssoc`, L679): `(Ψ[y₁ ↦ tail][Φ₂ / y₂])[Φ₁ / y₁] = Ψ[Φ₂[Φ₁ / y₁] / y₂]`. -/
theorem substHead_substHead {q₁ q₂ r : A} (Φ₁ : BaseDeriv B P q₁) (Φ₂ : BaseDeriv B (q₁ :: P) q₂)
    (Ψ : BaseDeriv B (q₂ :: P) r) :
    ((Ψ.weaken BaseVar.skipSecond).substHead Φ₂).substHead Φ₁ =
      Ψ.substHead (Φ₂.substHead Φ₁) := by
  simp only [substHead_def, weaken_subst, subst_subst]
  exact subst_congr (fun v ↦ by cases v <;> rfl) Ψ
/-- Associativity of sequential head substitution in a two-variable context `q₂ :: q₁ :: P`. -/
theorem substHead_substHead_ctx {q₁ q₂ r : A} (Φ₁ : BaseDeriv B P q₁)
    (Φ₂ : BaseDeriv B (q₁ :: P) q₂) (Ψ : BaseDeriv B (q₂ :: q₁ :: P) r) :
    (Ψ.substHead Φ₂).substHead Φ₁ =
      (Ψ.subst (substLift (substHeadEnv Φ₁) [q₂])).substHead (Φ₂.substHead Φ₁) := by
  simp only [substHead_def, subst_subst]; refine subst_congr (fun v ↦ ?_) Ψ
  cases v with
  | head => rfl
  | tail w => cases w with
    | tail _ => rfl
    | head =>
      change Φ₁ = (Φ₁.weakenHead q₂).subst (substHeadEnv (Φ₂.substHead Φ₁))
      rw [weakenHead_def, weaken_subst]; exact (subst_id Φ₁).symm
end SubstHead
/-- Deduction lemma for zero-premise rules: eliminating `⟨[], a⟩` into context suffix `[a]`. -/
def ofInsertEmptyRule [DecidableEq A] {B : Base A} {a : A} :
    ∀ {P : List A} {r : A}, BaseDeriv (insert ⟨[], a⟩ B) P r → BaseDeriv B (P ++ [a]) r
  | P, _, .var v => .var (v.appendLeft [a])
  | P, _, .app R hR d =>
    if h : R = ⟨[], a⟩ then h ▸ .var (BaseVar.appendRightMem P a)
    else .app R ((Set.mem_insert_iff.mp hR).resolve_left h)
      (fun i ↦ (List.append_assoc (R.premises[i]).1 P [a]) ▸ (d i).ofInsertEmptyRule)
end BaseDeriv
/-- Provability `P ⊢_B p` in a base `B`, defined as nonemptiness of `BaseDeriv B P p`. -/
def BaseProvable (B : Base A) (P : List A) (p : A) : Prop := Nonempty (BaseDeriv B P p)
lemma baseProvable_def (B : Base A) (P : List A) (p : A) :
    BaseProvable B P p = Nonempty (BaseDeriv B P p) := rfl
@[simp, grind =] lemma baseProvable_iff {B : Base A} {P : List A} {p : A} :
    BaseProvable B P p ↔ Nonempty (BaseDeriv B P p) := Iff.rfl
namespace BaseProvable
lemma var {B : Base A} {P : List A} {p : A} (v : BaseVar p P) : BaseProvable B P p := ⟨.var v⟩
/-- Hypothesis rule for `BaseProvable` from list membership `p ∈ P`. -/
theorem hyp {B : Base A} {P : List A} {p : A} (hp : p ∈ P) : BaseProvable B P p :=
  let ⟨v⟩ := BaseVar.nonempty_iff_mem.mpr hp; ⟨.var v⟩
/-- Rule application for `BaseProvable` from a rule `R ∈ B` and provable premises. -/
theorem app {B : Base A} {P : List A} {R : BaseRule A} (hR : R ∈ B)
    (hprems : ∀ pq ∈ R.premises, BaseProvable B (pq.1 ++ P) pq.2) :
    BaseProvable B P R.conclusion := by
  classical exact ⟨.app R hR fun i ↦
    Classical.choice (hprems (R.premises[i]) (List.getElem_mem i.isLt))⟩
/-- Base inclusion monotonicity for `BaseProvable`. -/
theorem mono {B C : Base A} (hBC : B ⊆ C) {P : List A} {p : A}
    (h : BaseProvable B P p) : BaseProvable C P p := h.elim fun d ↦ ⟨d.mono hBC⟩
/-- Context subset weakening for `BaseProvable`. -/
theorem weaken {B : Base A} {P Q : List A} (hPQ : P ⊆ Q) {p : A}
    (h : BaseProvable B P p) : BaseProvable B Q p := by
  classical exact h.elim fun d ↦
    ⟨d.weaken (fun v ↦ Classical.choice (BaseVar.nonempty_iff_mem.mpr (hPQ v.toMem)))⟩
/-- Single-formula cut rule for `BaseProvable`. -/
theorem cut {B : Base A} {P : List A} {q r : A}
    (hΦ : BaseProvable B P q) (hΨ : BaseProvable B (q :: P) r) : BaseProvable B P r :=
  ⟨hΨ.some.substHead hΦ.some⟩
theorem insert_emptyRule_iff {B : Base A} {a r : A} :
    BaseProvable (insert ⟨[], a⟩ B) [] r ↔ BaseProvable B [a] r := by
  classical exact ⟨fun ⟨d⟩ ↦ ⟨d.ofInsertEmptyRule⟩, fun ⟨d⟩ ↦
    ⟨(d.mono (Set.subset_insert _ _)).substHead (.app0 ⟨[], a⟩ (Set.mem_insert _ _) rfl)⟩⟩
end BaseProvable
end BaseDerivations
/-! ### Sandqvist's Base-Extension Validity and Consequence Relations -/
section BaseSemantics
variable {A : Type u}
/-- Validity of `φ : IntFormula A` in a base `B : Base A` (`⊩_B φ`, Sandqvist semantics). -/
def BValid : Base A → IntFormula A → Prop
  | B, .var p => BaseProvable B [] p | B, .bot => ∀ p : A, BaseProvable B [] p
  | B, .and φ ψ => BValid B φ ∧ BValid B ψ
  | B, .imp φ ψ => ∀ C : Base A, B ⊆ C → BValid C φ → BValid C ψ
  | B, .or φ ψ => ∀ (p : A) (C : Base A), B ⊆ C →
      (∀ D : Base A, C ⊆ D → BValid D φ → BaseProvable D [] p) →
      (∀ D : Base A, C ⊆ D → BValid D ψ → BaseProvable D [] p) → BaseProvable C [] p
@[simp] lemma bValid_var (B : Base A) (p : A) : BValid B (.var p) ↔ BaseProvable B [] p := Iff.rfl
@[simp] lemma bValid_bot (B : Base A) : BValid B .bot ↔ ∀ p : A, BaseProvable B [] p := Iff.rfl
@[simp] lemma bValid_and (B : Base A) (φ ψ : IntFormula A) :
    BValid B (φ.and ψ) ↔ BValid B φ ∧ BValid B ψ := Iff.rfl
lemma bValid_imp_def (B : Base A) (φ ψ : IntFormula A) :
    BValid B (φ.imp ψ) ↔ ∀ C : Base A, B ⊆ C → BValid C φ → BValid C ψ := Iff.rfl
lemma bValid_or_def (B : Base A) (φ ψ : IntFormula A) :
    BValid B (φ.or ψ) ↔ ∀ (p : A) (C : Base A), B ⊆ C →
      (∀ D : Base A, C ⊆ D → BValid D φ → BValid D (.var p)) →
      (∀ D : Base A, C ⊆ D → BValid D ψ → BValid D (.var p)) → BValid C (.var p) := Iff.rfl
/-- Base-extension validity is monotone under base extensions `B ⊆ C`. -/
theorem BValid.mono {B C : Base A} (hBC : B ⊆ C) : ∀ {φ : IntFormula A}, BValid B φ → BValid C φ
  | .var _, h => BaseProvable.mono hBC h | .bot, h => fun p ↦ BaseProvable.mono hBC (h p)
  | .and _ _, h => ⟨h.1.mono hBC, h.2.mono hBC⟩
  | .imp _ _, h => fun D hCD hφ ↦ h D (hBC.trans hCD) hφ
  | .or _ _, h => fun p D hCD hφ hψ ↦ h p D (hBC.trans hCD) hφ hψ
/-- Ex falso quodlibet for base-extension validity: `⊩_B ⊥` implies `⊩_B φ`. -/
theorem bValid_of_bValid_bot {B : Base A} (hbot : BValid B .bot) :
    ∀ φ : IntFormula A, BValid B φ
  | .var p => hbot p | .bot => hbot
  | .and φ ψ => ⟨bValid_of_bValid_bot hbot φ, bValid_of_bValid_bot hbot ψ⟩
  | .imp _ ψ => fun _ hBC _ ↦ bValid_of_bValid_bot (hbot.mono hBC) ψ
  | .or _ _ => fun p _ hBC _ _ ↦ (hbot.mono hBC) p
/-- Disjunction elimination lifted from atoms to arbitrary formulas `χ` in `BValid`. -/
theorem bValid_of_orE {B : Base A} {φ₁ φ₂ : IntFormula A} (hdisj : BValid B (φ₁.or φ₂)) :
    ∀ {χ : IntFormula A}, (∀ C : Base A, B ⊆ C → BValid C φ₁ → BValid C χ) →
      (∀ C : Base A, B ⊆ C → BValid C φ₂ → BValid C χ) → BValid B χ
  | .var p, h₁, h₂ => hdisj p B Set.Subset.rfl h₁ h₂
  | .bot, h₁, h₂ => fun p ↦
      hdisj p B Set.Subset.rfl (fun D hBD hD ↦ h₁ D hBD hD p) (fun D hBD hD ↦ h₂ D hBD hD p)
  | .and _ _, h₁, h₂ =>
      ⟨bValid_of_orE hdisj (fun C hBC hC ↦ (h₁ C hBC hC).1) (fun C hBC hC ↦ (h₂ C hBC hC).1),
       bValid_of_orE hdisj (fun C hBC hC ↦ (h₁ C hBC hC).2) (fun C hBC hC ↦ (h₂ C hBC hC).2)⟩
  | .imp _ _, h₁, h₂ => fun _ hBC hχ₁ ↦ bValid_of_orE (hdisj.mono hBC)
      (fun D hCD hD ↦ h₁ D (hBC.trans hCD) hD D Set.Subset.rfl (hχ₁.mono hCD))
      (fun D hCD hD ↦ h₂ D (hBC.trans hCD) hD D Set.Subset.rfl (hχ₁.mono hCD))
  | .or _ _, h₁, h₂ => fun p C hBC hk₁ hk₂ ↦ hdisj p C hBC
      (fun D hCD hD ↦ h₁ D (hBC.trans hCD) hD p D Set.Subset.rfl
        (fun E hDE ↦ hk₁ E (hCD.trans hDE)) (fun E hDE ↦ hk₂ E (hCD.trans hDE)))
      (fun D hCD hD ↦ h₂ D (hBC.trans hCD) hD p D Set.Subset.rfl
        (fun E hDE ↦ hk₁ E (hCD.trans hDE)) (fun E hDE ↦ hk₂ E (hCD.trans hDE)))
/-- Semantic consequence in a base `Θ ⊩_B φ` (`(Inf)` clause, concluding `BValid C φ`). -/
def BConseq (B : Base A) (Θ : Set (IntFormula A)) (φ : IntFormula A) : Prop :=
  ∀ C : Base A, B ⊆ C → (∀ θ ∈ Θ, BValid C θ) → BValid C φ
lemma bConseq_def (B : Base A) (Θ : Set (IntFormula A)) (φ : IntFormula A) :
    BConseq B Θ φ = ∀ C : Base A, B ⊆ C → (∀ θ ∈ Θ, BValid C θ) → BValid C φ := rfl
@[simp, grind =] lemma bConseq_iff {B : Base A} {Θ : Set (IntFormula A)} {φ : IntFormula A} :
    BConseq B Θ φ ↔ ∀ C : Base A, B ⊆ C → (∀ θ ∈ Θ, BValid C θ) → BValid C φ := Iff.rfl
/-- Reflexivity of base semantic consequence: `{φ} ⊩_B φ`. -/
theorem bConseq_self (B : Base A) (φ : IntFormula A) : BConseq B {φ} φ := fun _ _ h ↦ h φ rfl
theorem bConseq_empty_iff (B : Base A) (φ : IntFormula A) : BConseq B ∅ φ ↔ BValid B φ :=
  ⟨fun h ↦ h B Set.Subset.rfl (fun _ hm ↦ hm.elim), fun h _ hBC _ ↦ h.mono hBC⟩
theorem bValid_imp_iff_bConseq {B : Base A} {φ ψ : IntFormula A} :
    BValid B (φ.imp ψ) ↔ BConseq B {φ} ψ :=
  ⟨fun h C hBC hΘ ↦ h C hBC (hΘ φ rfl),
   fun h C hBC hφ ↦ h C hBC (fun _ hθ ↦ by rcases Set.mem_singleton_iff.mp hθ; exact hφ)⟩
theorem bValid_or_iff_bConseq {B : Base A} {φ ψ : IntFormula A} :
    BValid B (φ.or ψ) ↔ ∀ (p : A) (C : Base A), B ⊆ C →
      BConseq C {φ} (.var p) → BConseq C {ψ} (.var p) → BValid C (.var p) :=
  ⟨fun h p C hBC h₁ h₂ ↦ h p C hBC
      (fun D hCD hD ↦ h₁ D hCD (fun _ hθ ↦ by rcases Set.mem_singleton_iff.mp hθ; exact hD))
      (fun D hCD hD ↦ h₂ D hCD (fun _ hθ ↦ by rcases Set.mem_singleton_iff.mp hθ; exact hD)),
   fun h p C hBC h₁ h₂ ↦ h p C hBC (fun D hCD hΘ ↦ h₁ D hCD (hΘ φ rfl))
      (fun D hCD hΘ ↦ h₂ D hCD (hΘ ψ rfl))⟩
/-- Literal reading of `(Inf)` in `sn-cpts.tex` L512, concluding `BValid B φ` when `Θ.Nonempty`. -/
def LiteralBConseq (B : Base A) (Θ : Set (IntFormula A)) (φ : IntFormula A) : Prop :=
  (Θ.Nonempty → ∀ C : Base A, B ⊆ C → (∀ θ ∈ Θ, BValid C θ) → BValid B φ) ∧ (Θ = ∅ → BValid B φ)
lemma literalBConseq_def (B : Base A) (Θ : Set (IntFormula A)) (φ : IntFormula A) :
    LiteralBConseq B Θ φ = ((Θ.Nonempty → ∀ C : Base A, B ⊆ C → (∀ θ ∈ Θ, BValid C θ) →
      BValid B φ) ∧ (Θ = ∅ → BValid B φ)) := rfl
/-- Erratum counterexample for the literal L512 `(Inf)` wording: `{(var 0)} ⊩_∅ (var 0)` fails. -/
theorem not_literalBConseq_empty_var_self :
    ¬ LiteralBConseq (∅ : Base ℕ) {IntFormula.var 0} (.var 0) := by
  intro ⟨h, _⟩
  have hzero : BValid (∅ : Base ℕ) (.var 0) :=
    h ⟨.var 0, rfl⟩ {⟨[], 0⟩} (Set.empty_subset _) fun θ hθ ↦ by
      rcases Set.mem_singleton_iff.mp hθ; exact ⟨.app0 ⟨[], 0⟩ rfl rfl⟩
  have hnot : ∀ {r : ℕ}, BaseDeriv (∅ : Base ℕ) [] r → False := fun d ↦ by
    cases d with | var v => cases v | app _ hR _ => exact hR
  exact hnot hzero.some
/-- Global base-extension validity `Γ ⊩ φ`: every base validating all `ψ ∈ Γ` validates `φ`. -/
def Valid (Γ : Set (IntFormula A)) (φ : IntFormula A) : Prop :=
  ∀ B : Base A, (∀ ψ ∈ Γ, BValid B ψ) → BValid B φ
lemma valid_def (Γ : Set (IntFormula A)) (φ : IntFormula A) :
    Valid Γ φ = ∀ B : Base A, (∀ ψ ∈ Γ, BValid B ψ) → BValid B φ := rfl
@[simp, grind =] lemma valid_iff {Γ : Set (IntFormula A)} {φ : IntFormula A} :
    Valid Γ φ ↔ ∀ B : Base A, (∀ ψ ∈ Γ, BValid B ψ) → BValid B φ := Iff.rfl
theorem valid_iff_bConseq_empty {Γ : Set (IntFormula A)} {φ : IntFormula A} :
    Valid Γ φ ↔ BConseq (∅ : Base A) Γ φ :=
  ⟨fun h B _ hΓ ↦ h B hΓ, fun h B hΓ ↦ h B (Set.empty_subset B) hΓ⟩
end BaseSemantics

/-! ### Natural Deduction NJ and Equivalence with `IntProvable` -/

section NaturalDeduction
variable {A : Type u}
/-- Natural deduction derivations `Γ ⊢ φ` in Prawitz's sequential system NJ (`fig:nj`). -/
inductive NJDeriv {A : Type u} : List (IntFormula A) → IntFormula A → Type u where
  /-- Hypothesis rule: `φ ∈ Γ`. -/ | hyp {Γ : List (IntFormula A)} {φ : IntFormula A} :
      φ ∈ Γ → NJDeriv Γ φ
  /-- Falsum elimination `(⊥E)`. -/ | botE {Γ : List (IntFormula A)} {φ : IntFormula A} :
      NJDeriv Γ .bot → NJDeriv Γ φ
  /-- Conjunction introduction `(∧I)`. -/ | andI {Γ : List (IntFormula A)} {φ ψ : IntFormula A} :
      NJDeriv Γ φ → NJDeriv Γ ψ → NJDeriv Γ (φ.and ψ)
  /-- Left conjunction elimination `(∧E₁)`. -/
  | andEL {Γ : List (IntFormula A)} {φ ψ : IntFormula A} : NJDeriv Γ (φ.and ψ) → NJDeriv Γ φ
  /-- Right conjunction elimination `(∧E₂)`. -/
  | andER {Γ : List (IntFormula A)} {φ ψ : IntFormula A} : NJDeriv Γ (φ.and ψ) → NJDeriv Γ ψ
  /-- Left disjunction introduction `(∨I₁)`. -/
  | orIL {Γ : List (IntFormula A)} {φ ψ : IntFormula A} : NJDeriv Γ φ → NJDeriv Γ (φ.or ψ)
  /-- Right disjunction introduction `(∨I₂)`. -/
  | orIR {Γ : List (IntFormula A)} {φ ψ : IntFormula A} : NJDeriv Γ ψ → NJDeriv Γ (φ.or ψ)
  /-- Disjunction elimination `(∨E)`. -/ | orE {Γ : List (IntFormula A)} {φ ψ χ : IntFormula A} :
      NJDeriv Γ (φ.or ψ) → NJDeriv (φ :: Γ) χ → NJDeriv (ψ :: Γ) χ → NJDeriv Γ χ
  /-- Implication introduction `(⊃I)`. -/ | impI {Γ : List (IntFormula A)} {φ ψ : IntFormula A} :
      NJDeriv (φ :: Γ) ψ → NJDeriv Γ (φ.imp ψ)
  /-- Implication elimination `(⊃E)`. -/ | impE {Γ : List (IntFormula A)} {φ ψ : IntFormula A} :
      NJDeriv Γ φ → NJDeriv Γ (φ.imp ψ) → NJDeriv Γ ψ
namespace NJDeriv
lemma cons_subset_cons {α : Type u} (x : α) {L₁ L₂ : List α} (h : L₁ ⊆ L₂) :
    x :: L₁ ⊆ x :: L₂ := fun _ hy ↦
  (List.mem_cons.mp hy).elim (· ▸ List.mem_cons_self) (fun hmem ↦ List.mem_cons_of_mem x (h hmem))
/-- Weakening of contexts for `NJDeriv`. -/
def weaken {Γ Δ : List (IntFormula A)} (hsub : Γ ⊆ Δ) :
    ∀ {φ : IntFormula A}, NJDeriv Γ φ → NJDeriv Δ φ
  | _, .hyp h => .hyp (hsub h) | _, .botE d => .botE (d.weaken hsub)
  | _, .andI d₁ d₂ => .andI (d₁.weaken hsub) (d₂.weaken hsub)
  | _, .andEL d => .andEL (d.weaken hsub) | _, .andER d => .andER (d.weaken hsub)
  | _, .orIL d => .orIL (d.weaken hsub) | _, .orIR d => .orIR (d.weaken hsub)
  | _, .orE d d₁ d₂ => .orE (d.weaken hsub) (d₁.weaken (cons_subset_cons _ hsub))
      (d₂.weaken (cons_subset_cons _ hsub))
  | _, .impI d => .impI (d.weaken (cons_subset_cons _ hsub))
  | _, .impE d₁ d₂ => .impE (d₁.weaken hsub) (d₂.weaken hsub)
/-- Translates an `NJDeriv L φ` derivation into `IntProvable {ψ | ψ ∈ L} φ`. -/
theorem toIntProvable : ∀ {L : List (IntFormula A)} {φ : IntFormula A},
    NJDeriv L φ → IntProvable {ψ | ψ ∈ L} φ
  | _, _, .hyp h => .hyp h | _, _, .botE d => .mp (.axEFQ _) d.toIntProvable
  | _, _, .andI d₁ d₂ => d₁.toIntProvable.and_intro d₂.toIntProvable
  | _, _, .andEL d => d.toIntProvable.and_elim_left
  | _, _, .andER d => d.toIntProvable.and_elim_right
  | _, _, .orIL d => .mp (.axD1 _ _) d.toIntProvable
  | _, _, .orIR d => .mp (.axD2 _ _) d.toIntProvable
  | L, _, .orE (φ := φ) (ψ := ψ) d d₁ d₂ => IntProvable.or_elim
      (IntProvable.insert_iff.mp (d₁.toIntProvable.mono (fun (_ : IntFormula A) hx ↦ by
        simpa [List.mem_cons] using hx)))
      (IntProvable.insert_iff.mp (d₂.toIntProvable.mono (fun (_ : IntFormula A) hx ↦ by
        simpa [List.mem_cons] using hx))) d.toIntProvable
  | L, _, .impI d => IntProvable.insert_iff.mp
      (d.toIntProvable.mono (fun _ hx ↦ by simpa [List.mem_cons] using hx))
  | _, _, .impE d₁ d₂ => .mp d₂.toIntProvable d₁.toIntProvable
end NJDeriv
/-- Natural deduction provability `Γ ⊢ φ` from a possibly infinite set `Γ` via finite contexts. -/
def NJProvable (Γ : Set (IntFormula A)) (φ : IntFormula A) : Prop :=
  ∃ L : List (IntFormula A), (∀ ψ ∈ L, ψ ∈ Γ) ∧ Nonempty (NJDeriv L φ)
lemma njProvable_def (Γ : Set (IntFormula A)) (φ : IntFormula A) :
    NJProvable Γ φ = ∃ L : List (IntFormula A), (∀ ψ ∈ L, ψ ∈ Γ) ∧ Nonempty (NJDeriv L φ) := rfl
@[simp, grind =] lemma njProvable_iff {Γ : Set (IntFormula A)} {φ : IntFormula A} :
    NJProvable Γ φ ↔ ∃ L : List (IntFormula A), (∀ ψ ∈ L, ψ ∈ Γ) ∧ Nonempty (NJDeriv L φ) :=
  Iff.rfl
/-- Equivalence between natural deduction provability `NJProvable` and Hilbert `IntProvable`. -/
theorem njProvable_iff_intProvable {Γ : Set (IntFormula A)} {φ : IntFormula A} :
    NJProvable Γ φ ↔ IntProvable Γ φ := by
  refine ⟨fun ⟨L, hL, ⟨d⟩⟩ ↦ d.toIntProvable.mono (fun _ h ↦ hL _ h), fun h ↦ ?_⟩
  induction h with
  | hyp hmem => exact ⟨[_], by simpa using hmem, ⟨.hyp List.mem_cons_self⟩⟩
  | mp _ _ ih₁ ih₂ => rcases ih₁ with ⟨L₁, hL₁, ⟨d₁⟩⟩; rcases ih₂ with ⟨L₂, hL₂, ⟨d₂⟩⟩; exact
    ⟨L₁ ++ L₂, fun x hx ↦ (List.mem_append.mp hx).elim (hL₁ x) (hL₂ x),
      ⟨.impE (d₂.weaken (List.subset_append_right L₁ L₂))
        (d₁.weaken (List.subset_append_left L₁ L₂))⟩⟩
  | axI1 φ ψ => exact ⟨[], nofun, ⟨.impI (.impI (.hyp (by simp)))⟩⟩
  | axI2 φ ψ χ => exact ⟨[], nofun, ⟨.impI (.impI (.impI (.impE (φ := ψ)
      (.impE (φ := φ) (.hyp (by simp)) (.hyp (by simp)))
      (.impE (φ := φ) (.hyp (by simp)) (.hyp (by simp))))))⟩⟩
  | axC1 φ ψ => exact ⟨[], nofun, ⟨.impI (.andEL (ψ := ψ) (.hyp (by simp)))⟩⟩
  | axC2 φ ψ => exact ⟨[], nofun, ⟨.impI (.andER (φ := φ) (.hyp (by simp)))⟩⟩
  | axC3 φ ψ => exact ⟨[], nofun, ⟨.impI (.impI (.andI (.hyp (by simp)) (.hyp (by simp))))⟩⟩
  | axD1 φ ψ => exact ⟨[], nofun, ⟨.impI (.orIL (.hyp (by simp)))⟩⟩
  | axD2 φ ψ => exact ⟨[], nofun, ⟨.impI (.orIR (.hyp (by simp)))⟩⟩
  | axD3 φ ψ χ => exact ⟨[], nofun, ⟨.impI (.impI (.impI (.orE (φ := φ) (ψ := ψ) (.hyp (by simp))
      (.impE (φ := φ) (.hyp (by simp)) (.hyp (by simp)))
      (.impE (φ := ψ) (.hyp (by simp)) (.hyp (by simp))))))⟩⟩
  | axEFQ φ => exact ⟨[], nofun, ⟨.impI (.botE (.hyp (by simp)))⟩⟩
end NaturalDeduction
/-! ### Soundness of NJ with respect to Base-Extension Validity -/
section Soundness
variable {A : Type u}
/-- Soundness of single `NJDeriv` steps in any base `B : Base A`. -/
theorem bValid_of_njDeriv {B : Base A} : ∀ {L : List (IntFormula A)} {φ : IntFormula A},
    NJDeriv L φ → (∀ ψ ∈ L, BValid B ψ) → BValid B φ
  | _, _, .hyp h, hB => hB _ h
  | _, φ, .botE d, hB => bValid_of_bValid_bot (bValid_of_njDeriv d hB) φ
  | _, _, .andI d₁ d₂, hB => ⟨bValid_of_njDeriv d₁ hB, bValid_of_njDeriv d₂ hB⟩
  | _, _, .andEL d, hB => (bValid_of_njDeriv d hB).1
  | _, _, .andER d, hB => (bValid_of_njDeriv d hB).2
  | _, _, .orIL d, hB => fun _ _ hBC h₁ _ ↦ h₁ _ Set.Subset.rfl ((bValid_of_njDeriv d hB).mono hBC)
  | _, _, .orIR d, hB => fun _ _ hBC _ h₂ ↦ h₂ _ Set.Subset.rfl ((bValid_of_njDeriv d hB).mono hBC)
  | _, _, .orE d d₁ d₂, hB => bValid_of_orE (bValid_of_njDeriv d hB)
      (fun _ hBC hφ ↦ bValid_of_njDeriv d₁ fun _ hθ ↦
        (List.mem_cons.mp hθ).elim (· ▸ hφ) (fun hL ↦ (hB _ hL).mono hBC))
      (fun _ hBC hψ ↦ bValid_of_njDeriv d₂ fun _ hθ ↦
        (List.mem_cons.mp hθ).elim (· ▸ hψ) (fun hL ↦ (hB _ hL).mono hBC))
  | _, _, .impI d, hB => fun _ hBC hφ ↦ bValid_of_njDeriv d fun _ hθ ↦
      (List.mem_cons.mp hθ).elim (· ▸ hφ) (fun hL ↦ (hB _ hL).mono hBC)
  | _, _, .impE d₁ d₂, hB => (bValid_of_njDeriv d₂ hB) B Set.Subset.rfl (bValid_of_njDeriv d₁ hB)
/-- Soundness (`thm:BaseSoundness`): natural deduction provability implies validity. -/
theorem Valid.of_njProvable {Γ : Set (IntFormula A)} {φ : IntFormula A} (h : NJProvable Γ φ) :
    Valid Γ φ := by
  rcases h with ⟨L, hL, ⟨d⟩⟩; exact fun B hB ↦ bValid_of_njDeriv d (fun ψ hψ ↦ hB ψ (hL ψ hψ))
/-- Hilbert provability implies base-extension validity. -/
theorem Valid.of_intProvable {Γ : Set (IntFormula A)} {φ : IntFormula A} (h : IntProvable Γ φ) :
    Valid Γ φ := Valid.of_njProvable (njProvable_iff_intProvable.mpr h)
end Soundness
/-! ### Flattening, Base `N`, Sandqvist's Theorem 5.1, and Completeness -/
section Completeness
variable {A : Type u}
/-- Boolean predicate identifying atomic formulas `.var p`. -/
def isAtomicFormula : IntFormula A → Bool | .var _ => true | _ => false
@[simp] lemma isAtomicFormula_var (p : A) : isAtomicFormula (IntFormula.var p) = true := rfl
@[simp] lemma isAtomicFormula_bot : isAtomicFormula (IntFormula.bot : IntFormula A) = false := rfl
@[simp] lemma isAtomicFormula_and (φ ψ : IntFormula A) : isAtomicFormula (φ.and ψ) = false := rfl
@[simp] lemma isAtomicFormula_or (φ ψ : IntFormula A) : isAtomicFormula (φ.or ψ) = false := rfl
@[simp] lemma isAtomicFormula_imp (φ ψ : IntFormula A) : isAtomicFormula (φ.imp ψ) = false := rfl
lemma isAtomicFormula_eq_false_iff {δ : IntFormula A} :
    isAtomicFormula δ = false ↔ ∀ p : A, δ ≠ .var p := by cases δ <;> simp
/-- Ordered list of all subformulas of `φ : IntFormula A`. -/
def subformulaList : IntFormula A → List (IntFormula A)
  | .var p => [.var p] | .bot => [.bot]
  | .and φ ψ => (.and φ ψ) :: (subformulaList φ ++ subformulaList ψ)
  | .or φ ψ => (.or φ ψ) :: (subformulaList φ ++ subformulaList ψ)
  | .imp φ ψ => (.imp φ ψ) :: (subformulaList φ ++ subformulaList ψ)
@[simp] lemma self_mem_subformulaList : ∀ φ : IntFormula A, φ ∈ subformulaList φ
  | .var _ | .bot | .and _ _ | .or _ _ | .imp _ _ => List.mem_cons_self
/-- A finite set of formulas `Δ` is subformula-closed if it contains all immediate subformulas. -/
def IsSubformulaClosed (Δ : Finset (IntFormula A)) : Prop :=
  ∀ {χ φ : IntFormula A}, φ ∈ Δ → IntFormula.ImmediateSubformula χ φ → χ ∈ Δ
namespace IsSubformulaClosed
lemma and_left {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ) {φ ψ : IntFormula A}
    (h : φ.and ψ ∈ Δ) : φ ∈ Δ := hΔ h (Or.inl rfl)
lemma and_right {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ) {φ ψ : IntFormula A}
    (h : φ.and ψ ∈ Δ) : ψ ∈ Δ := hΔ h (Or.inr rfl)
lemma or_left {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ) {φ ψ : IntFormula A}
    (h : φ.or ψ ∈ Δ) : φ ∈ Δ := hΔ h (Or.inl rfl)
lemma or_right {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ) {φ ψ : IntFormula A}
    (h : φ.or ψ ∈ Δ) : ψ ∈ Δ := hΔ h (Or.inr rfl)
lemma imp_left {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ) {φ ψ : IntFormula A}
    (h : φ.imp ψ ∈ Δ) : φ ∈ Δ := hΔ h (Or.inl rfl)
lemma imp_right {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ) {φ ψ : IntFormula A}
    (h : φ.imp ψ ∈ Δ) : ψ ∈ Δ := hΔ h (Or.inr rfl)
end IsSubformulaClosed
private lemma subformulaList_closed {χ ψ θ : IntFormula A}
    (hψ : ψ ∈ subformulaList θ) (him : IntFormula.ImmediateSubformula χ ψ) :
    χ ∈ subformulaList θ := by
  induction θ with
  | var _ | bot => simp only [subformulaList, List.mem_singleton] at hψ; subst hψ; cases him
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [subformulaList, List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | hmem | hmem
    · simp only [IntFormula.immediateSubformula_and, IntFormula.immediateSubformula_or,
        IntFormula.immediateSubformula_imp] at him
      rcases him with rfl | rfl
      exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulaList _)),
        List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulaList _))]
    exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (iha hmem)),
      List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hmem))]
/-- Flattening assignment `δ ↦ δ^♭` (`def:flatnat`) on a finite set of formulas `Δ`. -/
structure FlatteningData {A : Type u} (Δ : Finset (IntFormula A)) : Type u where
  /-- Flattening map sending formulas to atoms, fixing atomic formulas `(.var p)^♭ = p`. -/
  flat : IntFormula A → A
  /-- Flattening fixes every atomic variable. -/ flat_var : ∀ p : A, flat (.var p) = p
  /-- Non-atomic formulas in `Δ` map to fresh atoms absent from all `varSet`s in `Δ`. -/
  flat_not_mem_varSet : ∀ {δ : IntFormula A}, δ ∈ Δ → (∀ p : A, δ ≠ .var p) →
    ∀ ψ ∈ Δ, flat δ ∉ ψ.varSet
  /-- Flattening is injective on non-atomic formulas in `Δ`. -/
  flat_injOn : Set.InjOn flat {δ | δ ∈ Δ ∧ ∀ p : A, δ ≠ .var p}
namespace FlatteningData
/-- On `Δ`, `F.flat` is injective on all formulas (atomic and non-atomic alike). -/
theorem flat_injOn_all {Δ : Finset (IntFormula A)} (F : FlatteningData Δ) :
    Set.InjOn F.flat Δ := by
  intro δ₁ h₁ δ₂ h₂ heq; cases δ₁ with
  | var p => cases δ₂ with
    | var q => rw [F.flat_var p, F.flat_var q] at heq; rw [heq]
    | bot | and _ _ | or _ _ | imp _ _ =>
      have hnot := F.flat_not_mem_varSet h₂ (by simp) (.var p) h₁
      rw [← heq, F.flat_var p] at hnot; exact absurd (Set.mem_singleton p) hnot
  | bot | and _ _ | or _ _ | imp _ _ => cases δ₂ with
    | var q =>
      have hnot := F.flat_not_mem_varSet h₁ (by simp) (.var q) h₂
      rw [heq, F.flat_var q] at hnot; exact absurd (Set.mem_singleton q) hnot
    | bot | and _ _ | or _ _ | imp _ _ => exact F.flat_injOn ⟨h₁, by simp⟩ ⟨h₂, by simp⟩ heq
/-- Inverse operation `p^♮` (`def:flatnat`): recovers `φ ∈ Δ` when `φ^♭ = p`, else `.var p`. -/
noncomputable def natOp {Δ : Finset (IntFormula A)} (F : FlatteningData Δ) (p : A) :
    IntFormula A := by
  classical exact if h : ∃ δ ∈ Δ, F.flat δ = p then h.choose else .var p
lemma natOp_def {Δ : Finset (IntFormula A)} (F : FlatteningData Δ) (p : A) :
    F.natOp p = by classical exact if h : ∃ δ ∈ Δ, F.flat δ = p then h.choose else .var p :=
  rfl
@[simp] theorem natOp_flat {Δ : Finset (IntFormula A)} (F : FlatteningData Δ) {δ : IntFormula A}
    (hδ : δ ∈ Δ) : F.natOp (F.flat δ) = δ := by
  classical rw [natOp_def]; split_ifs with hex
  · exact F.flat_injOn_all hex.choose_spec.1 hδ hex.choose_spec.2
  · exact absurd ⟨δ, hδ, rfl⟩ hex
/-- On any atom `p` outside the non-atomic image `F.flat '' Δ`, `F.natOp p = .var p`. -/
theorem natOp_eq_var_of_forall_ne {Δ : Finset (IntFormula A)} (F : FlatteningData Δ) {p : A}
    (hp : ∀ δ ∈ Δ, (∀ q : A, δ ≠ .var q) → F.flat δ ≠ p) : F.natOp p = .var p := by
  classical rw [natOp_def]; split_ifs with hex
  · rcases hex.choose_spec with ⟨hmem, heq⟩; cases hch : hex.choose with
    | var q => rw [hch, F.flat_var] at heq; rw [heq]
    | bot | and _ _ | or _ _ | imp _ _ =>
      rw [hch] at hmem heq; exact absurd heq (hp _ hmem (by simp))
  · rfl
end FlatteningData
private lemma exists_fresh_assoc_list [Infinite A] (used : Finset A) :
    ∀ L : List (IntFormula A),
      ∃ f : IntFormula A → A, (∀ x ∈ L, f x ∉ used) ∧ Set.InjOn f {x | x ∈ L}
  | [] => ⟨fun _ ↦ Classical.arbitrary A, nofun, nofun⟩
  | x :: xs => by
    classical
    obtain ⟨f, hfresh, hinj⟩ := exists_fresh_assoc_list used xs
    by_cases hx : x ∈ xs
    · refine ⟨f, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hfresh x hx) (hfresh y),
        fun y₁ hy₁ y₂ hy₂ heq ↦ hinj ?_ ?_ heq⟩
      exacts [(List.mem_cons.mp hy₁).elim (· ▸ hx) id, (List.mem_cons.mp hy₂).elim (· ▸ hx) id]
    · obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (used ∪ xs.toFinset.image f)
      simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, not_or, not_exists,
        not_and] at ha
      refine ⟨fun y ↦ if y = x then a else f y, fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hxs
        exacts [by simp [ha.1], by simp [ne_of_mem_of_not_mem hxs hx, hfresh y hxs]]
      · rcases List.mem_cons.mp hy₁ with rfl | h1 <;> rcases List.mem_cons.mp hy₂ with rfl | h2
        · rfl
        · simp only [↓reduceIte, ne_of_mem_of_not_mem h2 hx] at heq
          exact absurd heq.symm (ha.2 y₂ h2)
        · simp only [ne_of_mem_of_not_mem h1 hx, ↓reduceIte] at heq; exact absurd heq (ha.2 y₁ h1)
        · simp only [ne_of_mem_of_not_mem h1 hx, ne_of_mem_of_not_mem h2 hx, ↓reduceIte] at heq
          exact hinj h1 h2 heq
/-- Existence of `FlatteningData Δ` for every finite `Δ` over an infinite atom carrier `A`. -/
theorem exists_flatteningData [Infinite A] (Δ : Finset (IntFormula A)) :
    Nonempty (FlatteningData Δ) := by
  classical
  let nonAtoms : List (IntFormula A) := (Δ.filter (fun δ ↦ !isAtomicFormula δ)).toList
  obtain ⟨f, hfresh, hinj⟩ :=
    exists_fresh_assoc_list (Δ.biUnion (fun ψ ↦ ψ.varList.toFinset)) nonAtoms
  have memNA : ∀ {δ}, δ ∈ Δ → (∀ p : A, δ ≠ .var p) → δ ∈ nonAtoms := fun hδ hna ↦ by
    simp only [nonAtoms, Finset.mem_toList, Finset.mem_filter]
    exact ⟨hδ, by simp [isAtomicFormula_eq_false_iff.mpr hna]⟩
  refine ⟨⟨fun δ ↦ match δ with | .var p => p | _ => f δ, fun _ ↦ rfl, ?_, ?_⟩⟩
  · intro δ hδ hna ψ hψ hmem; cases δ with
    | var p => exact absurd rfl (hna p)
    | bot | and _ _ | or _ _ | imp _ _ => exact hfresh _ (memNA hδ hna) (Finset.mem_biUnion.mpr
        ⟨ψ, hψ, List.mem_toFinset.mpr (IntFormula.mem_varList_iff.mpr hmem)⟩)
  · intro δ₁ h₁ δ₂ h₂ heq
    refine hinj (memNA h₁.1 h₁.2) (memNA h₂.1 h₂.2) ?_
    cases δ₁ with
    | var p => exact absurd rfl (h₁.2 p)
    | bot | and _ _ | or _ _ | imp _ _ =>
      cases δ₂ with
      | var q => exact absurd rfl (h₂.2 q)
      | bot | and _ _ | or _ _ | imp _ _ => exact heq
/-- Inductive characterization of the rules of Sandqvist's simulation base `N_{Δ^♭}` (`def:N`). -/
inductive IsBaseNRule {Δ : Finset (IntFormula A)} (F : FlatteningData Δ) : BaseRule A → Prop where
  /-- Implication introduction `(φ^♭ ⇒ ψ^♭) ⇒ (φ ⊃ ψ)^♭`. -/ | impI {φ ψ : IntFormula A}
      (h : φ.imp ψ ∈ Δ) : IsBaseNRule F ⟨[([F.flat φ], F.flat ψ)], F.flat (φ.imp ψ)⟩
  /-- Repaired implication elimination `(⇒ (φ ⊃ ψ)^♭), (⇒ φ^♭) ⇒ ψ^♭`. -/
  | impE {φ ψ : IntFormula A} (h : φ.imp ψ ∈ Δ) :
      IsBaseNRule F ⟨[([], F.flat (φ.imp ψ)), ([], F.flat φ)], F.flat ψ⟩
  /-- Conjunction introduction `(⇒ φ^♭), (⇒ ψ^♭) ⇒ (φ ∧ ψ)^♭`. -/
  | andI {φ ψ : IntFormula A} (h : φ.and ψ ∈ Δ) :
      IsBaseNRule F ⟨[([], F.flat φ), ([], F.flat ψ)], F.flat (φ.and ψ)⟩
  /-- Left conjunction elimination `(⇒ (φ ∧ ψ)^♭) ⇒ φ^♭`. -/ | andEL {φ ψ : IntFormula A}
      (h : φ.and ψ ∈ Δ) : IsBaseNRule F ⟨[([], F.flat (φ.and ψ))], F.flat φ⟩
  /-- Right conjunction elimination `(⇒ (φ ∧ ψ)^♭) ⇒ ψ^♭`. -/ | andER {φ ψ : IntFormula A}
      (h : φ.and ψ ∈ Δ) : IsBaseNRule F ⟨[([], F.flat (φ.and ψ))], F.flat ψ⟩
  /-- Left disjunction introduction `(⇒ φ^♭) ⇒ (φ ∨ ψ)^♭`. -/ | orIL {φ ψ : IntFormula A}
      (h : φ.or ψ ∈ Δ) : IsBaseNRule F ⟨[([], F.flat φ)], F.flat (φ.or ψ)⟩
  /-- Right disjunction introduction `(⇒ ψ^♭) ⇒ (φ ∨ ψ)^♭`. -/ | orIR {φ ψ : IntFormula A}
      (h : φ.or ψ ∈ Δ) : IsBaseNRule F ⟨[([], F.flat ψ)], F.flat (φ.or ψ)⟩
  /-- Disjunction elimination `(⇒ (φ ∨ ψ)^♭), (φ^♭ ⇒ p), (ψ^♭ ⇒ p) ⇒ p`. -/
  | orE {φ ψ : IntFormula A} (p : A) (h : φ.or ψ ∈ Δ) :
      IsBaseNRule F ⟨[([], F.flat (φ.or ψ)), ([F.flat φ], p), ([F.flat ψ], p)], p⟩
  /-- Falsum elimination `(⇒ ⊥^♭) ⇒ p`. -/
  | bot (p : A) (h : IntFormula.bot ∈ Δ) : IsBaseNRule F ⟨[([], F.flat IntFormula.bot)], p⟩
/-- Sandqvist's simulation base `N_{Δ^♭}` (`def:N`, with repaired `⊃E` rule). -/
def baseN {Δ : Finset (IntFormula A)} (F : FlatteningData Δ) : Base A := {R | IsBaseNRule F R}
/-- Simulation base `N_{Δ^♭}` extended by zero-premise axioms `⇒ γ^♭` for `γ ∈ Γ₀`. -/
def baseNWith {Δ : Finset (IntFormula A)} (F : FlatteningData Δ) (Γ₀ : Finset (IntFormula A)) :
    Base A := baseN F ∪ {R | ∃ γ ∈ Γ₀, R = ⟨[], F.flat γ⟩}
lemma baseN_subset_baseNWith {Δ : Finset (IntFormula A)} (F : FlatteningData Δ)
    (Γ₀ : Finset (IntFormula A)) : baseN F ⊆ baseNWith F Γ₀ := Set.subset_union_left
private lemma app_prem1 {B : Base A} {P Q : List A} {q r : A} (hR : ⟨[(Q, q)], r⟩ ∈ B)
    (h₁ : BaseProvable B (Q ++ P) q) : BaseProvable B P r :=
  BaseProvable.app hR fun _ hpq ↦ by
    simp only [List.mem_singleton] at hpq; rcases hpq with rfl; exact h₁
private lemma app_prem2 {B : Base A} {P Q₁ Q₂ : List A} {q₁ q₂ r : A}
    (hR : ⟨[(Q₁, q₁), (Q₂, q₂)], r⟩ ∈ B) (h₁ : BaseProvable B (Q₁ ++ P) q₁)
    (h₂ : BaseProvable B (Q₂ ++ P) q₂) : BaseProvable B P r :=
  BaseProvable.app hR fun _ hpq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl; exacts [h₁, h₂]
private lemma app_prem3 {B : Base A} {P Q₁ Q₂ Q₃ : List A} {q₁ q₂ q₃ r : A}
    (hR : ⟨[(Q₁, q₁), (Q₂, q₂), (Q₃, q₃)], r⟩ ∈ B) (h₁ : BaseProvable B (Q₁ ++ P) q₁)
    (h₂ : BaseProvable B (Q₂ ++ P) q₂) (h₃ : BaseProvable B (Q₃ ++ P) q₃) : BaseProvable B P r :=
  BaseProvable.app hR fun _ hpq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl | rfl; exacts [h₁, h₂, h₃]
/-- Sandqvist's Theorem 5.1: over any `B ⊇ baseN F`, every `δ ∈ Δ` is valid iff `δ^♭` is. -/
theorem bValid_iff_bValid_flat_of_baseN_subset {Δ : Finset (IntFormula A)}
    (hΔ : IsSubformulaClosed Δ) (F : FlatteningData Δ) :
    ∀ {δ : IntFormula A}, δ ∈ Δ → ∀ {B : Base A}, baseN F ⊆ B →
      (BValid B δ ↔ BValid B (.var (F.flat δ)))
  | .var p, _, _, _ => by rw [F.flat_var p]
  | .bot, hδ, _, hNB =>
    ⟨fun h ↦ h (F.flat .bot), fun h p ↦ app_prem1 (hNB (IsBaseNRule.bot p hδ)) h⟩
  | .and φ ψ, hδ, _, hNB =>
    have ih₁ := bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΔ.and_left hδ) hNB
    have ih₂ := bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΔ.and_right hδ) hNB
    ⟨fun h ↦ app_prem2 (hNB (IsBaseNRule.andI hδ)) (ih₁.mp h.1) (ih₂.mp h.2),
     fun h ↦ ⟨ih₁.mpr (app_prem1 (hNB (IsBaseNRule.andEL hδ)) h),
       ih₂.mpr (app_prem1 (hNB (IsBaseNRule.andER hδ)) h)⟩⟩
  | .imp φ ψ, hδ, B, hNB => by
    refine ⟨fun h ↦ ?_, fun h C hBC hCφ ↦ ?_⟩
    · have hNC : baseN F ⊆ insert ⟨[], F.flat φ⟩ B := hNB.trans (Set.subset_insert _ _)
      exact app_prem1 (hNB (IsBaseNRule.impI hδ)) (BaseProvable.insert_emptyRule_iff.mp
        ((bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΔ.imp_right hδ) hNC).mp
          (h _ (Set.subset_insert _ _) ((bValid_iff_bValid_flat_of_baseN_subset hΔ F
            (hΔ.imp_left hδ) hNC).mpr ⟨.app0 ⟨[], F.flat φ⟩ (Set.mem_insert _ _) rfl⟩))))
    · have hNC : baseN F ⊆ C := hNB.trans hBC
      exact (bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΔ.imp_right hδ) hNC).mpr
        (app_prem2 (hNC (IsBaseNRule.impE hδ)) (h.mono hBC)
          ((bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΔ.imp_left hδ) hNC).mp hCφ))
  | .or φ ψ, hδ, B, hNB => by
    refine ⟨fun h ↦ ?_, fun h p C hBC h₁ h₂ ↦ ?_⟩
    · exact h (F.flat (φ.or ψ)) B Set.Subset.rfl
        (fun D hBD hDφ ↦ app_prem1 ((hNB.trans hBD) (IsBaseNRule.orIL hδ))
          ((bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΔ.or_left hδ) (hNB.trans hBD)).mp hDφ))
        (fun D hBD hDψ ↦ app_prem1 ((hNB.trans hBD) (IsBaseNRule.orIR hδ))
          ((bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΔ.or_right hδ) (hNB.trans hBD)).mp hDψ))
    · have hNC : baseN F ⊆ C := hNB.trans hBC
      exact app_prem3 (hNC (IsBaseNRule.orE p hδ)) (h.mono hBC)
        (BaseProvable.insert_emptyRule_iff.mp <| h₁ (insert ⟨[], F.flat φ⟩ C)
          (Set.subset_insert _ _) ((bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΔ.or_left hδ)
            (hNC.trans (Set.subset_insert _ _))).mpr
              ⟨.app0 ⟨[], F.flat φ⟩ (Set.mem_insert _ _) rfl⟩))
        (BaseProvable.insert_emptyRule_iff.mp <| h₂ (insert ⟨[], F.flat ψ⟩ C)
          (Set.subset_insert _ _) ((bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΔ.or_right hδ)
            (hNC.trans (Set.subset_insert _ _))).mpr
              ⟨.app0 ⟨[], F.flat ψ⟩ (Set.mem_insert _ _) rfl⟩))
/-- Every formula `γ ∈ Γ₀ ⊆ Δ` is valid in the extended simulation base `baseNWith F Γ₀`. -/
theorem bValid_baseN_ctx {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {Γ₀ : Finset (IntFormula A)} (hΓ : Γ₀ ⊆ Δ) :
    ∀ γ ∈ Γ₀, BValid (baseNWith F Γ₀) γ := fun γ hγ ↦
  (bValid_iff_bValid_flat_of_baseN_subset hΔ F (hΓ hγ) (baseN_subset_baseNWith F Γ₀)).mpr
    ⟨.app0 ⟨[], F.flat γ⟩ (Or.inr ⟨γ, hγ, rfl⟩) rfl⟩
private lemma njProvable_of_baseDeriv_baseNWith {Δ : Finset (IntFormula A)}
    (hΔ : IsSubformulaClosed Δ) (F : FlatteningData Δ) (Γ₀ : Finset (IntFormula A)) (hΓ : Γ₀ ⊆ Δ) :
    ∀ {P : List A} {p : A},
      BaseDeriv (baseNWith F Γ₀) P p → Nonempty (NJDeriv (P.map F.natOp ++ Γ₀.toList) (F.natOp p))
  | _, _, .var v => ⟨.hyp (List.mem_append_left _ (List.mem_map_of_mem v.toMem))⟩
  | P, _, .app R hR d => by
    have ih : ∀ i : Fin R.premises.length,
        Nonempty (NJDeriv (((R.premises[i]).1 ++ P).map F.natOp ++ Γ₀.toList)
          (F.natOp (R.premises[i]).2)) := fun i ↦ njProvable_of_baseDeriv_baseNWith hΔ F Γ₀ hΓ (d i)
    rcases hR with hN | ⟨γ, hγ, rfl⟩
    · cases hN with
      | @impI φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦ (F.natOp_flat h).symm ▸ ⟨.impI (by
          simpa [F.natOp_flat (hΔ.imp_left h), F.natOp_flat (hΔ.imp_right h)] using hd)⟩
      | @impE φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd₀ ↦ (ih ⟨1, by simp⟩).elim fun hd₁ ↦
          (F.natOp_flat (hΔ.imp_right h)).symm ▸ ⟨.impE (by simpa [F.natOp_flat (hΔ.imp_left h)]
            using hd₁) (by simpa [F.natOp_flat h] using hd₀)⟩
      | @andI φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd₀ ↦ (ih ⟨1, by simp⟩).elim fun hd₁ ↦
          (F.natOp_flat h).symm ▸ ⟨.andI (by simpa [F.natOp_flat (hΔ.and_left h)] using hd₀)
            (by simpa [F.natOp_flat (hΔ.and_right h)] using hd₁)⟩
      | @andEL φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦
          (F.natOp_flat (hΔ.and_left h)).symm ▸ ⟨.andEL (by simpa [F.natOp_flat h] using hd)⟩
      | @andER φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦
          (F.natOp_flat (hΔ.and_right h)).symm ▸ ⟨.andER (by simpa [F.natOp_flat h] using hd)⟩
      | @orIL φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦
          (F.natOp_flat h).symm ▸ ⟨.orIL (by simpa [F.natOp_flat (hΔ.or_left h)] using hd)⟩
      | @orIR φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦
          (F.natOp_flat h).symm ▸ ⟨.orIR (by simpa [F.natOp_flat (hΔ.or_right h)] using hd)⟩
      | @orE φ ψ p h => exact (ih ⟨0, by simp⟩).elim fun hd₀ ↦ (ih ⟨1, by simp⟩).elim fun hd₁ ↦
          (ih ⟨2, by simp⟩).elim fun hd₂ ↦ ⟨.orE (by simpa [F.natOp_flat h] using hd₀)
            (by simpa [F.natOp_flat (hΔ.or_left h)] using hd₁)
            (by simpa [F.natOp_flat (hΔ.or_right h)] using hd₂)⟩
      | bot p h => exact (ih ⟨0, by simp⟩).elim fun hd ↦
          ⟨.botE (by simpa [F.natOp_flat h] using hd)⟩
    · exact (F.natOp_flat (hΓ hγ)).symm ▸
        ⟨.hyp (List.mem_append_right _ (Finset.mem_toList.mpr hγ))⟩
/-- Completeness for finite `Finset` contexts over an infinite atom carrier. -/
theorem njProvable_of_valid_finset [Infinite A] {Γ₀ : Finset (IntFormula A)} {φ : IntFormula A}
    (hvalid : Valid (↑Γ₀ : Set (IntFormula A)) φ) : NJProvable (↑Γ₀ : Set (IntFormula A)) φ := by
  classical
  let Δ : Finset (IntFormula A) := (insert φ Γ₀).biUnion (fun ψ ↦ (subformulaList ψ).toFinset)
  have hΔ : IsSubformulaClosed Δ := by
    intro χ ψ hψ him; simp only [Δ, Finset.mem_biUnion, List.mem_toFinset] at hψ ⊢
    rcases hψ with ⟨θ, hθ, hmem⟩; exact ⟨θ, hθ, subformulaList_closed hmem him⟩
  have hφΔ : φ ∈ Δ := Finset.mem_biUnion.mpr
    ⟨φ, Finset.mem_insert_self _ _, List.mem_toFinset.mpr (self_mem_subformulaList φ)⟩
  have hΓΔ : Γ₀ ⊆ Δ := fun γ hγ ↦ Finset.mem_biUnion.mpr
    ⟨γ, Finset.mem_insert_of_mem hγ, List.mem_toFinset.mpr (self_mem_subformulaList γ)⟩
  obtain ⟨F⟩ := exists_flatteningData Δ
  obtain ⟨d⟩ := (bValid_iff_bValid_flat_of_baseN_subset hΔ F hφΔ
    (baseN_subset_baseNWith F Γ₀)).mp (hvalid (baseNWith F Γ₀) fun γ hγ ↦
      bValid_baseN_ctx hΔ F hΓΔ γ hγ)
  obtain ⟨hnj⟩ := njProvable_of_baseDeriv_baseNWith hΔ F Γ₀ hΓΔ d
  rw [List.map_nil, List.nil_append, F.natOp_flat hφΔ] at hnj
  exact ⟨Γ₀.toList, fun ψ hψ ↦ Finset.mem_toList.mp hψ, ⟨hnj⟩⟩
/-- Completeness (`thm:BaseCompleteness`): finite-context validity implies NJ under `[Infinite A]`.
-/
theorem njProvable_of_valid [Infinite A] {Γ : Set (IntFormula A)} (hΓ : Γ.Finite)
    {φ : IntFormula A} (hvalid : Valid Γ φ) : NJProvable Γ φ := by
  have hcoe : (↑hΓ.toFinset : Set (IntFormula A)) = Γ := hΓ.coe_toFinset
  rw [← hcoe] at hvalid ⊢; exact njProvable_of_valid_finset hvalid
end Completeness
/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/
section NonVacuity
variable {A : Type u}
/-- Non-vacuity check: `(φ ∧ ψ) ⊃ φ` is globally valid in every atom type. -/
theorem valid_and_imp_left (φ ψ : IntFormula A) :
    Valid (∅ : Set (IntFormula A)) ((φ.and ψ).imp φ) :=
  Valid.of_njProvable ⟨[], nofun, ⟨.impI (.andEL (.hyp List.mem_cons_self))⟩⟩
/-- Negative check: excluded middle `var p ∨ ¬(var p)` is not valid whenever `p ≠ q`. -/
theorem not_valid_em_of_ne {p q : A} (hpq : p ≠ q) :
    ¬ Valid (∅ : Set (IntFormula A)) ((IntFormula.var p).or (IntFormula.var p).neg) := by
  intro hvalid; let C : Base A := {⟨[([p], q)], p⟩}
  have honly : ∀ {P : List A} {r : A}, BaseDeriv C P r → (∀ x ∈ P, x = p) → r = p := by
    intro P r d hP
    cases d with
    | var v => exact hP _ v.toMem
    | app R hR _ => simp only [C, Set.mem_singleton_iff] at hR; rw [hR]
  have hem : BValid (∅ : Base A) ((IntFormula.var p).or (IntFormula.var p).neg) :=
    hvalid ∅ (fun _ h ↦ h.elim)
  obtain ⟨r, _, ⟨d⟩⟩ : ∃ r, r = p ∧ BaseProvable C [] r := ⟨p, rfl, hem p C (Set.empty_subset _)
    (fun _ _ hD ↦ hD) fun D hCD hneg ↦ app_prem1 (hCD rfl) (BaseProvable.insert_emptyRule_iff.mp
      (hneg (insert ⟨[], p⟩ D) (Set.subset_insert _ _) ⟨.app0 ⟨[], p⟩ (Set.mem_insert _ _) rfl⟩ q))⟩
  cases d with
  | var v => cases v
  | app R hR args =>
    have hR' : R = ⟨[([p], q)], p⟩ := hR; rw [hR'] at args
    exact hpq.symm (honly (args ⟨0, by simp⟩) fun x hx ↦ by simpa using hx)
/-- Negative check: excluded middle fails to be globally valid over any nontrivial atom type. -/
theorem not_valid_em [Nontrivial A] (p : A) :
    ¬ Valid (∅ : Set (IntFormula A)) ((IntFormula.var p).or (IntFormula.var p).neg) :=
  let ⟨_, hne⟩ := exists_ne p; not_valid_em_of_ne hne.symm
/-- Sharpness witness for finiteness of `Γ`: `Set.range var ⊩ ⊥` holds over `ℕ`. -/
theorem valid_range_var_bot : Valid (Set.range (IntFormula.var : ℕ → IntFormula ℕ)) .bot :=
  fun _ h p ↦ h (.var p) ⟨p, rfl⟩
/-- Sharpness witness for finiteness of `Γ`: `Set.range var ⊬ ⊥` in NJ over `ℕ`. -/
theorem not_njProvable_range_var_bot :
    ¬ NJProvable (Set.range (IntFormula.var : ℕ → IntFormula ℕ)) .bot := fun h ↦
  Bool.false_ne_true ((njProvable_iff_intProvable.mp h).eval_eq_top
    (by rintro _ ⟨n, rfl⟩; rfl : IntFormula.ModelsTheory (fun _ : ℕ ↦ true) _))
/-- Sharpness witness for `[Infinite A]`: `{var ()} ⊩ ⊥` holds over `PUnit`. -/
theorem valid_singleton_var_bot_punit :
    Valid ({IntFormula.var ()} : Set (IntFormula PUnit)) .bot := fun _ h _ ↦ h (.var ()) rfl
/-- Sharpness witness for `[Infinite A]`: `{var ()} ⊬ ⊥` in NJ over `PUnit`. -/
theorem not_njProvable_singleton_var_bot_punit :
    ¬ NJProvable ({IntFormula.var ()} : Set (IntFormula PUnit)) .bot := fun h ↦
  Bool.false_ne_true ((njProvable_iff_intProvable.mp h).eval_eq_top (fun _ hψ ↦ by
    rcases Set.mem_singleton_iff.mp hψ; rfl : IntFormula.ModelsTheory (fun _ : PUnit ↦ true) _))
/-- Erratum counterexample for the literal L575 `\supset E` printing in `\label{def:N}`: if
`baseN` used the literal rule `(⇒ (φ ⊃ ψ)^♭), (⇒ φ^♭) ⇒ ψ^ψ` (with typo `ψ^ψ` and without
empty premise prefix, or using an unflattened `(φ ⊃ ψ)` atom as conclusion), Sandqvist's
Theorem 5.1 fails for `φ = var 0`, `ψ = var 1`, where `bValid_iff_bValid_flat_of_baseN_subset`
instead holds with the intended rule `(⇒ (φ ⊃ ψ)^♭), (⇒ φ^♭) ⇒ ψ^♭`. -/
theorem not_bValid_imp_elim_without_impE_rule :
    ∃ (Δ : Finset (IntFormula ℕ)) (_ : IsSubformulaClosed Δ) (F : FlatteningData Δ),
      let impFormula := (IntFormula.var 0).imp (.var 1)
      let BNoImpE : Base ℕ := (baseN F \ {⟨[([], F.flat impFormula), ([], 0)], 1⟩}) ∪
        {⟨[], F.flat impFormula⟩, ⟨[], 0⟩}
      impFormula ∈ Δ ∧ BValid BNoImpE (.var (F.flat impFormula)) ∧
        ¬ BValid BNoImpE impFormula := by
  let impFormula : IntFormula ℕ := (IntFormula.var 0).imp (.var 1)
  let Δ : Finset (IntFormula ℕ) := {.var 0, .var 1, impFormula}
  have hΔ : IsSubformulaClosed Δ := by
    intro χ ψ hψ him
    simp only [Δ, impFormula, Finset.mem_insert, Finset.mem_singleton] at hψ ⊢
    rcases hψ with rfl | rfl | rfl
    · cases him
    · cases him
    · rcases him with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  let F : FlatteningData Δ :=
    { flat := fun δ ↦ match δ with | .var p => p | _ => 2
      flat_var := fun _ ↦ rfl
      flat_not_mem_varSet := by
        intro δ _ hna ψ hψ
        cases δ with
        | var p => exact absurd rfl (hna p)
        | bot | and _ _ | or _ _ | imp _ _ =>
          simp only [Δ, impFormula, Finset.mem_insert, Finset.mem_singleton] at hψ
          rcases hψ with rfl | rfl | rfl <;> simp
      flat_injOn := by
        intro δ₁ ⟨h₁m, h₁na⟩ δ₂ ⟨h₂m, h₂na⟩ _
        simp only [Δ, impFormula, Finset.mem_insert, Finset.mem_singleton] at h₁m h₂m
        rcases h₁m with rfl | rfl | rfl
        · exact absurd rfl (h₁na 0)
        · exact absurd rfl (h₁na 1)
        · rcases h₂m with rfl | rfl | rfl
          · exact absurd rfl (h₂na 0)
          · exact absurd rfl (h₂na 1)
          · rfl }
  let rImpE : BaseRule ℕ := ⟨[([], F.flat impFormula), ([], 0)], 1⟩
  let BNoImpE : Base ℕ := (baseN F \ {rImpE}) ∪ {⟨[], F.flat impFormula⟩, ⟨[], 0⟩}
  have noOne : ∀ {r : ℕ}, BaseDeriv BNoImpE [] r → r ≠ 1 := by
    intro r d hr
    cases d with
    | var v => cases v
    | app R hR _ =>
        rcases hR with ⟨hN, hne⟩ | hpair
        · cases hN with
          | @impI φ ψ h =>
              simp only [Δ, impFormula, Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h <;> cases h
              have hconcl : F.flat impFormula = 1 := hr
              have hflat2 : F.flat impFormula = 2 := rfl
              rw [hflat2] at hconcl
              exact absurd hconcl (by decide)
          | @impE φ ψ h =>
              simp only [Δ, impFormula, Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h <;> cases h
              exact hne rfl
          | @andI _ _ h | @andEL _ _ h | @andER _ _ h | @orIL _ _ h | @orIR _ _ h
          | @orE _ _ _ h =>
              simp only [Δ, impFormula, Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h <;> cases h
          | bot _ h =>
              simp only [Δ, impFormula, Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h <;> cases h
        · rcases hpair with h | h <;> rw [h] at hr
          · exact absurd hr (by decide)
          · exact absurd hr (by decide)
  refine ⟨Δ, hΔ, F, ?_, ?_, fun hvalid ↦ ?_⟩
  · simp [Δ, impFormula]
  · exact ⟨.app0 ⟨[], F.flat impFormula⟩ (Or.inr (Or.inl rfl)) rfl⟩
  · have h1 : BValid BNoImpE (.var 1) :=
      hvalid BNoImpE Set.Subset.rfl ⟨.app0 ⟨[], 0⟩ (Or.inr (Or.inr rfl)) rfl⟩
    exact noOne h1.some rfl
end NonVacuity
end Papers.arxiv_2302_09031
