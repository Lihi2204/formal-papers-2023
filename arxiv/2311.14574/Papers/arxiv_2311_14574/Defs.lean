module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bonatto, "Two Galois connections for
   left quasigroups", arXiv:2311.14574, https://arxiv.org/abs/2311.14574. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Composition
public import PaperLib.Algebra.TQuasigroup.Basic
public import PaperLib.Algebra.Universal.Pixley
public import PaperLib.Algebra.YangBaxter.LeftQuasigroup
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Order.Setoid.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Foundations: Left Quasigroups, Congruences, Quotients, and Displacement Groups

Foundational formalization of Section 1.1 and Section 1.2 of Marco Bonatto's
*Two Galois connections for left quasigroups* (`arXiv:2311.14574`, `Galois_3.tex:165-264`).

## Main declarations

- `LeftQuasigroupOp`, `leftQuasigroupLanguage`, `Con`, `Quot`, `quotMk`, `quotLift`,
  `quotKerEquivOfSurjective`, `conCorrespondence`, `quotCon`, `quotSetoid`: first-order language
  of left quasigroups $\{\cdot, \backslash\}$, congruences, quotient left quasigroups, universal
  factorization, isomorphism theorems, and congruence correspondence.
- `Subalgebra`, `subalgebraOfIdempotentClass`, `idemSet`, `IsRack`, `IsQuandle`, `toRack`,
  `toQuandle`, `IsLatin`, `IsMaltsevLQ`, `IsSimple`: subalgebras, idempotent elements, racks,
  quandles, latin left quasigroups, Mal'cev left quasigroups, and simplicity.
- `lmlt`, `leftMulGen`, `disRel`, `dis`, `disUpperLiteral`, `disUpper`, `orbitSetoid`,
  `cayleySetoid`, `IsConnectedBy`, `IsConnected`, `IsSuperconnected`, `IsSemiregular`:
  left multiplication and displacement groups, orbit and Cayley relations, connectedness, and
  semiregularity.
- `lmlt_eq_dis_mul_zpowers`, `mem_dis_iff_exists_prod_zpow`, `lmltMap`, `disMap`,
  `ker_disMap_eq_disUpper`: structure of $\mathrm{LMlt}(Q)$ and $\mathrm{Dis}(Q)$ and quotient
  maps $\pi_\alpha$.

## Source correspondence

- `Galois_3.tex:168-257`: Definitions of left/right quasigroups, $E(Q)$, racks, quandles, latin
  and Mal'cev left quasigroups, `Equiv(Q)`, `Con(Q)`, $\mathrm{LMlt}(Q)$, $\mathrm{Dis}_\alpha$,
  $\mathrm{Dis}^\alpha$, $\mathrm{Dis}(Q)$, $\mathcal{O}_N$, $\mathrm{con}_N$, $\pi_\alpha$, and
  semiregularity.

## Formalization Notes

- `Galois_3.tex:221` defines $\mathrm{Dis}^\alpha$ inside $\mathrm{LMlt}(Q)$ rather than
  $\mathrm{Dis}(Q)$; `disUpper` formalizes the corrected intersection with $\mathrm{Dis}(Q)$
  matching `Galois_3.tex:255`, while `disUpperLiteral` preserves the literal definition for the
  counterexample in `Examples.lean`.
-/

public section

universe u v w

namespace Papers.arxiv_2311_14574

open FirstOrder FirstOrder.Language

/-! ### First-Order Language of Left Quasigroups and Congruence Type -/

/-- Binary operation symbols of `leftQuasigroupLanguage`: multiplication `*` and left division
`\`. -/
inductive LeftQuasigroupOp : ℕ → Type
  /-- Multiplication symbol `*`. -/
  | mul : LeftQuasigroupOp 2
  /-- Left division symbol `\`. -/
  | ldiv : LeftQuasigroupOp 2
  deriving DecidableEq

/-- First-order algebraic language of left quasigroups `(*, \)`. -/
@[expose] def leftQuasigroupLanguage : Language.{0, 0} where
  Functions := LeftQuasigroupOp
  Relations _ := Empty

/-- `leftQuasigroupLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicLeftQuasigroupLanguage : leftQuasigroupLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `leftQuasigroupLanguage`-structure on any `[LeftQuasigroup Q]`. -/
@[instance_reducible]
instance instLeftQuasigroupLangStruct {Q : Type*} [LeftQuasigroup Q] :
    leftQuasigroupLanguage.Structure Q where
  funMap {n} f x := match n, f with
    | 2, .mul => x 0 * x 1
    | 2, .ldiv => LeftQuasigroup.ldiv (x 0) (x 1)
  RelMap {_} r := Empty.elim r

@[simp]
theorem funMap_mul {Q : Type*} [LeftQuasigroup Q] (x : Fin 2 → Q) :
    Structure.funMap (L := leftQuasigroupLanguage) LeftQuasigroupOp.mul x = x 0 * x 1 := rfl

@[simp]
theorem funMap_ldiv {Q : Type*} [LeftQuasigroup Q] (x : Fin 2 → Q) :
    Structure.funMap (L := leftQuasigroupLanguage) LeftQuasigroupOp.ldiv x =
      LeftQuasigroup.ldiv (x 0) (x 1) := rfl

/-- Bundled congruences on a left quasigroup `Q`, reusing `FirstOrder.Language.Congruence`. -/
abbrev Con (Q : Type*) [LeftQuasigroup Q] : Type _ :=
  leftQuasigroupLanguage.Congruence Q

/-- Converts a magma homomorphism `f : Q₁ →ₙ* Q₂` between left quasigroups into a
`leftQuasigroupLanguage`-homomorphism (using `MulHom.map_ldiv`). -/
@[expose] def mulHomToLang {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (f : Q₁ →ₙ* Q₂) : Q₁ →[leftQuasigroupLanguage] Q₂ where
  toFun := f
  map_fun' {n} op x := match n, op with
    | 2, .mul => f.map_mul (x 0) (x 1)
    | 2, .ldiv => MulHom.map_ldiv f (x 0) (x 1)
  map_rel' {_} r := isEmptyElim r

@[simp, grind =]
theorem mulHomToLang_apply {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (f : Q₁ →ₙ* Q₂) (x : Q₁) : mulHomToLang f x = f x := rfl

namespace Con

section Basic
variable {Q : Type*} [LeftQuasigroup Q]

/-- Constructs a left quasigroup congruence from a `Setoid` compatible with `*` and `ldiv`. -/
@[expose] def mk' (s : Setoid Q)
    (hmul : ∀ {x₁ x₂ y₁ y₂ : Q}, s x₁ x₂ → s y₁ y₂ → s (x₁ * y₁) (x₂ * y₂))
    (hldiv : ∀ {x₁ x₂ y₁ y₂ : Q}, s x₁ x₂ → s y₁ y₂ →
      s (LeftQuasigroup.ldiv x₁ y₁) (LeftQuasigroup.ldiv x₂ y₂)) : Con Q where
  toSetoid := s
  fun_equiv' {n} op {_ _} h := match n, op with
    | 2, .mul => hmul (h 0) (h 1)
    | 2, .ldiv => hldiv (h 0) (h 1)

@[simp]
theorem mk'_rel (s : Setoid Q) (hmul hldiv) {x y : Q} : mk' s hmul hldiv x y ↔ s x y := Iff.rfl

/-- Congruence compatibility with multiplication `*`. -/
theorem mul_equiv (α : Con Q) {x₁ x₂ y₁ y₂ : Q} (hx : α x₁ x₂) (hy : α y₁ y₂) :
    α (x₁ * y₁) (x₂ * y₂) :=
  α.fun_equiv LeftQuasigroupOp.mul (x := ![x₁, y₁]) (y := ![x₂, y₂]) fun i ↦ by
    fin_cases i; exacts [hx, hy]

/-- Congruence compatibility with left division `ldiv`. -/
theorem ldiv_equiv (α : Con Q) {x₁ x₂ y₁ y₂ : Q} (hx : α x₁ x₂) (hy : α y₁ y₂) :
    α (LeftQuasigroup.ldiv x₁ y₁) (LeftQuasigroup.ldiv x₂ y₂) :=
  α.fun_equiv LeftQuasigroupOp.ldiv (x := ![x₁, y₁]) (y := ![x₂, y₂]) fun i ↦ by
    fin_cases i; exacts [hx, hy]

/-- Order comparison on `Con Q` agrees with order comparison of underlying `Setoid`s. -/
theorem le_iff_toSetoid {α β : Con Q} : α ≤ β ↔ α.toSetoid ≤ β.toSetoid := Iff.rfl

/-- Kernel congruence of a left quasigroup homomorphism `f : Q₁ →ₙ* Q₂`. -/
@[expose] def ker {Q₂ : Type*} [LeftQuasigroup Q₂] (f : Q →ₙ* Q₂) : Con Q :=
  Congruence.ker (mulHomToLang f)

theorem ker_def {Q₂ : Type*} [LeftQuasigroup Q₂] (f : Q →ₙ* Q₂) :
    ker f = Congruence.ker (mulHomToLang f) := rfl

@[simp, grind =]
theorem ker_rel {Q₂ : Type*} [LeftQuasigroup Q₂] (f : Q →ₙ* Q₂) {x y : Q} :
    ker f x y ↔ f x = f y := Iff.rfl

end Basic

end Con

/-! ### Quotient Left Quasigroups and Congruence Correspondence -/

/-- Quotient carrier `Q / α` for a congruence `α : Con Q`. Defined as a wrapper type distinct from
`Congruence.Quotient α` so `LeftQuasigroup (Quot α)` yields a unique `Structure` instance. -/
@[expose] def Quot {Q : Type u} [LeftQuasigroup Q] (α : Con Q) : Type u :=
  _root_.Quotient α.toSetoid

section Quotient
variable {Q : Type*} [LeftQuasigroup Q]

/-- Canonical `LeftQuasigroup` structure on `Quot α`. -/
instance instLeftQuasigroupQuot (α : Con Q) : LeftQuasigroup (Quot α) where
  mul := _root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk α.toSetoid (x * y))
    fun _ _ _ _ hx hy ↦ _root_.Quotient.sound (α.mul_equiv hx hy)
  ldiv := _root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk α.toSetoid (LeftQuasigroup.ldiv x y))
    fun _ _ _ _ hx hy ↦ _root_.Quotient.sound (α.ldiv_equiv hx hy)
  mul_ldiv_cancel := _root_.Quotient.ind₂ fun x y ↦
    congrArg (_root_.Quotient.mk α.toSetoid) (LeftQuasigroup.mul_ldiv_cancel x y)
  ldiv_mul_cancel := _root_.Quotient.ind₂ fun x y ↦
    congrArg (_root_.Quotient.mk α.toSetoid) (LeftQuasigroup.ldiv_mul_cancel x y)

/-- Canonical quotient homomorphism `Q →ₙ* Quot α`. -/
@[expose] def quotMk (α : Con Q) : Q →ₙ* Quot α where
  toFun := _root_.Quotient.mk α.toSetoid
  map_mul' _ _ := rfl

theorem quotMk_def (α : Con Q) : ⇑(quotMk α) = _root_.Quotient.mk α.toSetoid := rfl

@[simp, grind =]
theorem quotMk_mul (α : Con Q) (x y : Q) : quotMk α x * quotMk α y = quotMk α (x * y) := rfl

@[simp, grind =]
theorem quotMk_ldiv (α : Con Q) (x y : Q) :
    LeftQuasigroup.ldiv (quotMk α x) (quotMk α y) = quotMk α (LeftQuasigroup.ldiv x y) := rfl

@[simp, grind =]
theorem quotMk_eq_iff {α : Con Q} {x y : Q} : quotMk α x = quotMk α y ↔ α x y :=
  _root_.Quotient.eq

/-- The canonical projection `quotMk α` is surjective. -/
theorem quotMk_surjective (α : Con Q) : Function.Surjective (quotMk α) :=
  _root_.Quotient.mk_surjective

@[simp]
theorem ker_quotMk (α : Con Q) : Con.ker (quotMk α) = α :=
  Congruence.ext fun _ _ ↦ quotMk_eq_iff

/-- Induction principle on elements of `Quot α`. -/
@[elab_as_elim]
theorem quotInduction {α : Con Q} {p : Quot α → Prop} (q : Quot α) (h : ∀ x : Q, p (quotMk α x)) :
    p q :=
  _root_.Quotient.inductionOn q h

/-- `Quot α` is nonempty whenever `Q` is nonempty. -/
instance instNonemptyQuot {α : Con Q} [h : Nonempty Q] : Nonempty (Quot α) :=
  h.map (quotMk α)

/-- Universal factorization of homomorphisms `f : Q →ₙ* Q'` invariant under `α`. -/
@[expose] def quotLift {Q' : Type*} [LeftQuasigroup Q'] (α : Con Q) (f : Q →ₙ* Q')
    (hf : α ≤ Con.ker f) : Quot α →ₙ* Q' where
  toFun q := _root_.Quotient.liftOn q f fun _ _ h ↦ hf h
  map_mul' := _root_.Quotient.ind₂ fun x y ↦ f.map_mul x y

@[simp, grind =]
theorem quotLift_apply {Q' : Type*} [LeftQuasigroup Q'] (α : Con Q) (f : Q →ₙ* Q')
    (hf : α ≤ Con.ker f) (x : Q) : quotLift α f hf (quotMk α x) = f x := rfl

@[simp]
theorem quotLift_comp_quotMk {Q' : Type*} [LeftQuasigroup Q'] (α : Con Q) (f : Q →ₙ* Q')
    (hf : α ≤ Con.ker f) : (quotLift α f hf).comp (quotMk α) = f := by
  ext; rfl

theorem quotLift_unique {Q' : Type*} [LeftQuasigroup Q'] (α : Con Q) (f : Q →ₙ* Q')
    (hf : α ≤ Con.ker f) {g : Quot α →ₙ* Q'} (hg : g.comp (quotMk α) = f) :
    g = quotLift α f hf := by
  ext q
  induction q using quotInduction with | h x
  exact DFunLike.congr_fun hg x

/-- First isomorphism theorem for left quasigroups: `Quot (Con.ker f) ≃* Q'` for any surjective
homomorphism `f : Q →ₙ* Q'`. -/
@[expose] noncomputable def quotKerEquivOfSurjective {Q' : Type*} [LeftQuasigroup Q']
    (f : Q →ₙ* Q') (hf : Function.Surjective f) : Quot (Con.ker f) ≃* Q' :=
  MulEquiv.ofBijective (quotLift (Con.ker f) f le_rfl)
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using quotInduction with | h x
      induction q₂ using quotInduction with | h y
      exact quotMk_eq_iff.mpr h,
     fun y ↦ let ⟨x, hx⟩ := hf y; ⟨quotMk (Con.ker f) x, hx⟩⟩

@[simp, grind =]
theorem quotKerEquivOfSurjective_apply {Q' : Type*} [LeftQuasigroup Q'] (f : Q →ₙ* Q')
    (hf : Function.Surjective f) (x : Q) :
    quotKerEquivOfSurjective f hf (quotMk (Con.ker f) x) = f x := rfl

/-- Canonical `leftQuasigroupLanguage`-isomorphism between `Congruence.Quotient α` and `Quot α`. -/
@[expose] def quotEquivLangQuot (α : Con Q) : α.Quotient ≃[leftQuasigroupLanguage] Quot α where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' {n} op q := match n, op with
    | 2, .mul => by
      induction q using Congruence.induction_on_fin with | h x
      exact Congruence.funMap_toQuotient (L := leftQuasigroupLanguage) α
        (LeftQuasigroupOp.mul : leftQuasigroupLanguage.Functions 2) x
    | 2, .ldiv => by
      induction q using Congruence.induction_on_fin with | h x
      exact Congruence.funMap_toQuotient (L := leftQuasigroupLanguage) α
        (LeftQuasigroupOp.ldiv : leftQuasigroupLanguage.Functions 2) x
  map_rel' {_} r := isEmptyElim r

@[simp]
theorem quotEquivLangQuot_toQuotient (α : Con Q) (x : Q) :
    quotEquivLangQuot α (α.toQuotient x) = quotMk α x := rfl

@[simp]
theorem quotEquivLangQuot_symm_quotMk (α : Con Q) (x : Q) :
    (quotEquivLangQuot α).symm (quotMk α x) = α.toQuotient x := rfl

/-- Quotient congruence `β / α` on `Quot α` for `α ≤ β : Con Q`. -/
@[expose] def quotCon {α β : Con Q} (h : α ≤ β) : Con (Quot α) :=
  Con.ker (quotLift α (quotMk β) fun _ _ hxy ↦ quotMk_eq_iff.mpr (h hxy))

theorem quotCon_def {α β : Con Q} (h : α ≤ β) :
    quotCon h = Con.ker (quotLift α (quotMk β) fun _ _ hxy ↦ quotMk_eq_iff.mpr (h hxy)) := rfl

@[simp, grind =]
theorem quotCon_rel {α β : Con Q} (h : α ≤ β) (x y : Q) :
    quotCon h (quotMk α x) (quotMk α y) ↔ β x y := quotMk_eq_iff

@[simp]
theorem quotCon_refl (α : Con Q) : quotCon (le_refl α) = ⊥ := by
  ext q₁ q₂
  induction q₁ using quotInduction with | h x
  induction q₂ using quotInduction with | h y
  simp only [quotCon_rel, Congruence.bot_rel, quotMk_eq_iff]

@[simp]
theorem quotCon_top (α : Con Q) : quotCon (le_top : α ≤ ⊤) = ⊤ := by
  ext q₁ q₂
  induction q₁ using quotInduction with | h x
  induction q₂ using quotInduction with | h y
  simp only [quotCon_rel, Congruence.top_rel]

/-- Lattice correspondence `{β : Con Q // α ≤ β} ≃o Con (Quot α)` sending `β` to `β / α`. -/
@[expose] def conCorrespondence (α : Con Q) : {β : Con Q // α ≤ β} ≃o Con (Quot α) where
  toFun β := quotCon β.2
  invFun η := ⟨η.comap (mulHomToLang (quotMk α)), fun x y hxy ↦ by
    change η (quotMk α x) (quotMk α y)
    rw [quotMk_eq_iff.mpr hxy]
    exact η.refl _⟩
  left_inv β := by ext x y; exact quotCon_rel β.2 x y
  right_inv η := by
    ext q₁ q₂
    induction q₁ using quotInduction with | h x
    induction q₂ using quotInduction with | h y
    exact quotCon_rel _ x y
  map_rel_iff' {β₁ β₂} :=
    ⟨fun h x y hxy ↦ (quotCon_rel β₂.2 x y).mp (h ((quotCon_rel β₁.2 x y).mpr hxy)),
     fun h q₁ q₂ hq ↦ by
      induction q₁ using quotInduction with | h x
      induction q₂ using quotInduction with | h y
      exact (quotCon_rel β₂.2 x y).mpr (h ((quotCon_rel β₁.2 x y).mp hq))⟩

@[simp]
theorem conCorrespondence_apply (α : Con Q) (β : {β : Con Q // α ≤ β}) :
    conCorrespondence α β = quotCon β.2 := rfl

@[simp]
theorem conCorrespondence_symm_apply_coe (α : Con Q) (η : Con (Quot α)) :
    ((conCorrespondence α).symm η : Con Q) = η.comap (mulHomToLang (quotMk α)) := rfl

/-- Induced quotient equivalence relation `r / α` on `Quot α` for `α.toSetoid ≤ r`. -/
@[expose] def quotSetoid {α : Con Q} {r : Setoid Q} (h : α.toSetoid ≤ r) : Setoid (Quot α) where
  r := _root_.Quotient.lift₂ r fun x₁ x₂ y₁ y₂ hx hy ↦
    propext ⟨fun hxy ↦ r.trans (r.symm (h hx)) (r.trans hxy (h hy)),
           fun hxy ↦ r.trans (h hx) (r.trans hxy (r.symm (h hy)))⟩
  iseqv :=
    { refl := fun q ↦ by induction q using quotInduction with | h x; exact r.refl x
      symm := fun {q₁ q₂} hq ↦ by
        induction q₁ using quotInduction with | h x
        induction q₂ using quotInduction with | h y
        exact r.symm hq
      trans := fun {q₁ q₂ q₃} h₁ h₂ ↦ by
        induction q₁ using quotInduction with | h x
        induction q₂ using quotInduction with | h y
        induction q₃ using quotInduction with | h z
        exact r.trans h₁ h₂ }

@[simp]
theorem quotSetoid_rel {α : Con Q} {r : Setoid Q} (h : α.toSetoid ≤ r) (x y : Q) :
    quotSetoid h (quotMk α x) (quotMk α y) ↔ r x y := Iff.rfl

end Quotient

/-! ### Subalgebras, Idempotent Elements, and Special Classes -/

/-- A subalgebra of a left quasigroup `Q` is a subset closed under `*` and `ldiv`. -/
structure Subalgebra (Q : Type*) [LeftQuasigroup Q] where
  /-- Underlying carrier subset of `Q`. -/
  carrier : Set Q
  /-- Closure under multiplication. -/
  mul_mem' : ∀ ⦃x y : Q⦄, x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  /-- Closure under left division. -/
  ldiv_mem' : ∀ ⦃x y : Q⦄, x ∈ carrier → y ∈ carrier → LeftQuasigroup.ldiv x y ∈ carrier

namespace Subalgebra
section Lattice
variable {Q : Type*} [LeftQuasigroup Q]

instance instSetLike : SetLike (Subalgebra Q) Q where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

instance instPartialOrder : PartialOrder (Subalgebra Q) := .ofSetLike (Subalgebra Q)

@[ext]
theorem ext {S T : Subalgebra Q} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

theorem mul_mem (S : Subalgebra Q) {x y : Q} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  S.mul_mem' hx hy

theorem ldiv_mem (S : Subalgebra Q) {x y : Q} (hx : x ∈ S) (hy : y ∈ S) :
    LeftQuasigroup.ldiv x y ∈ S := S.ldiv_mem' hx hy

/-- Canonical `LeftQuasigroup` instance on a subalgebra subtype `↥S`. -/
instance instLeftQuasigroup (S : Subalgebra Q) : LeftQuasigroup S where
  mul x y := ⟨x.1 * y.1, S.mul_mem x.2 y.2⟩
  ldiv x y := ⟨LeftQuasigroup.ldiv x.1 y.1, S.ldiv_mem x.2 y.2⟩
  mul_ldiv_cancel x y := Subtype.ext (LeftQuasigroup.mul_ldiv_cancel x.1 y.1)
  ldiv_mul_cancel x y := Subtype.ext (LeftQuasigroup.ldiv_mul_cancel x.1 y.1)

@[simp, grind =]
theorem coe_mul (S : Subalgebra Q) (x y : S) : ((x * y : S) : Q) = (x : Q) * (y : Q) := rfl

@[simp, grind =]
theorem coe_ldiv (S : Subalgebra Q) (x y : S) :
    ((LeftQuasigroup.ldiv x y : S) : Q) = LeftQuasigroup.ldiv (x : Q) (y : Q) := rfl

/-- Canonical inclusion homomorphism `S →ₙ* Q` of a subalgebra. -/
@[expose] def subtype (S : Subalgebra Q) : S →ₙ* Q where
  toFun := Subtype.val
  map_mul' _ _ := rfl

@[simp, grind =]
theorem subtype_apply (S : Subalgebra Q) (x : S) : S.subtype x = x.1 := rfl

instance instTop : Top (Subalgebra Q) where
  top := ⟨Set.univ, fun {_ _} _ _ ↦ trivial, fun {_ _} _ _ ↦ trivial⟩

instance instBot : Bot (Subalgebra Q) where
  bot := ⟨∅, fun {_ _} hx _ ↦ hx.elim, fun {_ _} hx _ ↦ hx.elim⟩

instance instInhabited : Inhabited (Subalgebra Q) := ⟨⊥⟩

instance instMin : Min (Subalgebra Q) where
  min S T :=
    { carrier := (S : Set Q) ∩ T
      mul_mem' := fun {_ _} hx hy ↦ ⟨S.mul_mem hx.1 hy.1, T.mul_mem hx.2 hy.2⟩
      ldiv_mem' := fun {_ _} hx hy ↦ ⟨S.ldiv_mem hx.1 hy.1, T.ldiv_mem hx.2 hy.2⟩ }

instance instInfSet : InfSet (Subalgebra Q) where
  sInf 𝒜 :=
    { carrier := ⋂ S ∈ 𝒜, (S : Set Q)
      mul_mem' := fun {_ _} hx hy ↦ Set.mem_iInter₂.2 fun S hS ↦
        S.mul_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS)
      ldiv_mem' := fun {_ _} hx hy ↦ Set.mem_iInter₂.2 fun S hS ↦
        S.ldiv_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS) }

@[simp]
theorem mem_top (x : Q) : x ∈ (⊤ : Subalgebra Q) := trivial

@[simp]
theorem notMem_bot (x : Q) : x ∉ (⊥ : Subalgebra Q) := id

@[simp, grind =]
theorem mem_inf {S T : Subalgebra Q} {x : Q} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

@[simp, grind =]
theorem mem_sInf {𝒜 : Set (Subalgebra Q)} {x : Q} : x ∈ sInf 𝒜 ↔ ∀ S ∈ 𝒜, x ∈ S :=
  Set.mem_iInter₂

instance instCompleteLattice : CompleteLattice (Subalgebra Q) :=
  { completeLatticeOfInf (Subalgebra Q) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), bot := ⊥, bot_le := fun _ _ hx ↦ hx.elim,
    top := ⊤, le_top := fun _ _ _ ↦ trivial, inf := (· ⊓ ·), sInf := InfSet.sInf,
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Subalgebra generated by a subset `s : Set Q`. -/
@[expose] def closure (s : Set Q) : Subalgebra Q := sInf {S : Subalgebra Q | s ⊆ S}

theorem subset_closure {s : Set Q} : s ⊆ (closure s : Set Q) :=
  fun _ hx ↦ Set.mem_iInter₂.2 fun _ hS ↦ hS hx

@[simp, grind =]
theorem closure_le {s : Set Q} {S : Subalgebra Q} : closure s ≤ S ↔ s ⊆ S :=
  ⟨Set.Subset.trans subset_closure, fun h ↦ sInf_le h⟩

/-- Image of a subalgebra under a left quasigroup homomorphism. -/
@[expose] def map {Q' : Type*} [LeftQuasigroup Q'] (f : Q →ₙ* Q') (S : Subalgebra Q) :
    Subalgebra Q' where
  carrier := f '' S
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, S.mul_mem hx hy, f.map_mul x y⟩
  ldiv_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨LeftQuasigroup.ldiv x y, S.ldiv_mem hx hy, MulHom.map_ldiv f x y⟩

@[simp, grind =]
theorem mem_map {Q' : Type*} [LeftQuasigroup Q'] {f : Q →ₙ* Q'} {S : Subalgebra Q} {y : Q'} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

/-- Preimage of a subalgebra under a left quasigroup homomorphism. -/
@[expose] def comap {Q' : Type*} [LeftQuasigroup Q'] (f : Q →ₙ* Q') (T : Subalgebra Q') :
    Subalgebra Q where
  carrier := f ⁻¹' T
  mul_mem' {_ _} hx hy := by rw [Set.mem_preimage, f.map_mul]; exact T.mul_mem hx hy
  ldiv_mem' {_ _} hx hy := by rw [Set.mem_preimage, MulHom.map_ldiv]; exact T.ldiv_mem hx hy

@[simp, grind =]
theorem mem_comap {Q' : Type*} [LeftQuasigroup Q'] {f : Q →ₙ* Q'} {T : Subalgebra Q'} {x : Q} :
    x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

end Lattice

/-- If `α : Con Q` and `[x]_α` is idempotent in `Quot α`, then the block `[x]_α` is a subalgebra
of `Q` (`Galois_3.tex:234`). -/
@[expose] def ofIdempotentClass {Q : Type*} [LeftQuasigroup Q] {α : Con Q} {x : Q}
    (hx : quotMk α x * quotMk α x = quotMk α x) : Subalgebra Q where
  carrier := {y : Q | α x y}
  mul_mem' {y z} hy hz := by
    change α x (y * z)
    have hxx : α x (x * x) := α.symm (quotMk_eq_iff.mp hx)
    exact α.trans hxx (α.mul_equiv hy hz)
  ldiv_mem' {y z} hy hz := by
    change α x (LeftQuasigroup.ldiv y z)
    have hxx : α (x * x) x := quotMk_eq_iff.mp hx
    have hxd : α x (LeftQuasigroup.ldiv x x) := by
      have := α.ldiv_equiv (α.refl x) hxx
      rwa [LeftQuasigroup.ldiv_mul_cancel] at this
    exact α.trans hxd (α.ldiv_equiv hy hz)

@[simp, grind =]
theorem mem_ofIdempotentClass {Q : Type*} [LeftQuasigroup Q] {α : Con Q} {x y : Q}
    (hx : quotMk α x * quotMk α x = quotMk α x) :
    y ∈ ofIdempotentClass hx ↔ α x y := Iff.rfl

end Subalgebra

section SpecialClasses

/-- Set of idempotent elements $E(Q) = \{x \in Q \mid x * x = x\}$ (`Galois_3.tex:182`). -/
@[expose] def idemSet (Q : Type*) [Mul Q] : Set Q := {x : Q | x * x = x}

theorem idemSet_def (Q : Type*) [Mul Q] : idemSet Q = {x : Q | x * x = x} := rfl

@[simp, grind =]
theorem mem_idemSet_iff {Q : Type*} [Mul Q] {x : Q} : x ∈ idemSet Q ↔ x * x = x := Iff.rfl

theorem isIdempotent_iff_idemSet_eq_univ (Q : Type*) [Mul Q] :
    Quasigroup.IsIdempotent Q ↔ idemSet Q = Set.univ := by
  simp [Quasigroup.isIdempotent_iff, Set.eq_univ_iff_forall]

/-- A left quasigroup `Q` is a rack if multiplication is left self-distributive:
`x * (y * z) = (x * y) * (x * z)` (`Galois_3.tex:200`). -/
@[expose] def IsRack (Q : Type*) [LeftQuasigroup Q] : Prop :=
  ∀ x y z : Q, x * (y * z) = (x * y) * (x * z)

theorem isRack_def (Q : Type*) [LeftQuasigroup Q] :
    IsRack Q = ∀ x y z : Q, x * (y * z) = (x * y) * (x * z) := rfl

@[simp, grind =]
theorem isRack_iff {Q : Type*} [LeftQuasigroup Q] :
    IsRack Q ↔ ∀ x y z : Q, x * (y * z) = (x * y) * (x * z) := Iff.rfl

/-- A left quasigroup `Q` is a quandle if it is an idempotent rack (`Galois_3.tex:200`). -/
@[expose] def IsQuandle (Q : Type*) [LeftQuasigroup Q] : Prop :=
  IsRack Q ∧ Quasigroup.IsIdempotent Q

theorem isQuandle_def (Q : Type*) [LeftQuasigroup Q] :
    IsQuandle Q = (IsRack Q ∧ Quasigroup.IsIdempotent Q) := rfl

@[simp, grind =]
theorem isQuandle_iff {Q : Type*} [LeftQuasigroup Q] :
    IsQuandle Q ↔ IsRack Q ∧ Quasigroup.IsIdempotent Q := Iff.rfl

/-- Bridges a `LeftQuasigroup` satisfying `IsRack Q` to Mathlib's `Rack Q`. -/
@[expose, instance_reducible]
def toRack (Q : Type*) [LeftQuasigroup Q] (h : IsRack Q) : Rack Q where
  act x y := x * y
  invAct x y := LeftQuasigroup.ldiv x y
  self_distrib {x y z} := h x y z
  left_inv x y := LeftQuasigroup.ldiv_mul_cancel x y
  right_inv x y := LeftQuasigroup.mul_ldiv_cancel x y

/-- Bridges a `LeftQuasigroup` satisfying `IsQuandle Q` to Mathlib's `Quandle Q`. -/
@[expose, instance_reducible]
def toQuandle (Q : Type*) [LeftQuasigroup Q] (h : IsQuandle Q) : Quandle Q :=
  { toRack Q h.1 with fix := fun {x} ↦ h.2 x }

/-- Views any Mathlib `Rack R` as a `LeftQuasigroup R` (`*` is `Shelf.act`, `ldiv` is
`Rack.invAct`). -/
@[expose, instance_reducible]
def rackToLeftQuasigroup (R : Type*) [Rack R] : LeftQuasigroup R where
  mul x y := Shelf.act x y
  ldiv x y := Rack.invAct x y
  mul_ldiv_cancel x y := Rack.act_invAct_eq x y
  ldiv_mul_cancel x y := Rack.invAct_act_eq x y

/-- A left quasigroup `Q` is latin if every right multiplication `(· * x)` is bijective
(`Galois_3.tex:201`). -/
@[expose] def IsLatin (Q : Type*) [LeftQuasigroup Q] : Prop :=
  ∀ x : Q, Function.Bijective (· * x)

theorem isLatin_def (Q : Type*) [LeftQuasigroup Q] :
    IsLatin Q = ∀ x : Q, Function.Bijective (· * x) := rfl

@[simp, grind =]
theorem isLatin_iff {Q : Type*} [LeftQuasigroup Q] :
    IsLatin Q ↔ ∀ x : Q, Function.Bijective (· * x) := Iff.rfl

/-- For a left quasigroup, being latin agrees with `Quasigroup.IsRightQuasigroup Q`. -/
theorem isLatin_iff_isRightQuasigroup (Q : Type*) [LeftQuasigroup Q] :
    IsLatin Q ↔ Quasigroup.IsRightQuasigroup Q := by
  simp only [isLatin_iff, Quasigroup.isRightQuasigroup_iff, Function.Bijective,
    Function.Injective, Function.Surjective]
  refine ⟨fun h a b ↦ ?_, fun h a ↦ ⟨fun y₁ y₂ hy ↦ ?_, fun b ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := (h a).2 b
    exact ⟨y, hy, fun z hz ↦ (h a).1 (hz.trans hy.symm)⟩
  · obtain ⟨y, _, hu⟩ := h a (y₁ * a)
    exact (hu y₁ rfl).trans (hu y₂ hy.symm).symm
  · obtain ⟨y, hy, _⟩ := h a b
    exact ⟨y, hy⟩

/-- Packages a latin left quasigroup as a two-sided `Quasigroup`. -/
@[expose, instance_reducible]
noncomputable def toQuasigroupOfIsLatin (Q : Type*) [LeftQuasigroup Q] (h : IsLatin Q) :
    Quasigroup Q :=
  Quasigroup.ofLeftRight
    (fun a b ↦ ⟨LeftQuasigroup.ldiv a b, LeftQuasigroup.mul_ldiv_cancel a b,
      fun x hx ↦ by rw [← hx, LeftQuasigroup.ldiv_mul_cancel]⟩)
    ((isLatin_iff_isRightQuasigroup Q).mp h)

/-- A left quasigroup `Q` is Mal'cev if it admits a ternary Mal'cev term in
`leftQuasigroupLanguage` (`Galois_3.tex:207`). -/
@[expose] def IsMaltsevLQ (Q : Type*) [LeftQuasigroup Q] : Prop :=
  ∃ m : leftQuasigroupLanguage.Term (Fin 3), IsMaltsevTermOn leftQuasigroupLanguage Q m

theorem isMaltsevLQ_def (Q : Type*) [LeftQuasigroup Q] :
    IsMaltsevLQ Q = ∃ m : leftQuasigroupLanguage.Term (Fin 3),
      IsMaltsevTermOn leftQuasigroupLanguage Q m := rfl

@[simp, grind =]
theorem isMaltsevLQ_iff {Q : Type*} [LeftQuasigroup Q] :
    IsMaltsevLQ Q ↔ ∃ m : leftQuasigroupLanguage.Term (Fin 3),
      IsMaltsevTermOn leftQuasigroupLanguage Q m := Iff.rfl

/-- `IsMaltsevLQ Q` is equivalent to the variety `classHSP {Q}` admitting a Mal'cev term. -/
theorem isMaltsevLQ_iff_classHSP (Q : Type w) [LeftQuasigroup Q] :
    IsMaltsevLQ Q ↔ ∃ m : leftQuasigroupLanguage.Term (Fin 3),
      IsMaltsevTerm (classHSP {CategoryTheory.Bundled.of (c := leftQuasigroupLanguage.Structure) Q})
        m := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun B hB ↦ ?_⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, hm _ (subset_classHSP _ (Set.mem_singleton _))⟩⟩
  exact IsMaltsevTerm.isMaltsevTermOn_of_mem_classHSP
    (K := {CategoryTheory.Bundled.of (c := leftQuasigroupLanguage.Structure) Q})
    (fun A hA ↦ by cases hA; exact hm) hB

/-- A left quasigroup `Q` is simple if it is nontrivial and has only `⊥` and `⊤` congruences. -/
@[expose] def IsSimple (Q : Type*) [LeftQuasigroup Q] : Prop :=
  Nontrivial Q ∧ ∀ α : Con Q, α = ⊥ ∨ α = ⊤

theorem isSimple_def (Q : Type*) [LeftQuasigroup Q] :
    IsSimple Q = (Nontrivial Q ∧ ∀ α : Con Q, α = ⊥ ∨ α = ⊤) := rfl

@[simp, grind =]
theorem isSimple_iff {Q : Type*} [LeftQuasigroup Q] :
    IsSimple Q ↔ Nontrivial Q ∧ ∀ α : Con Q, α = ⊥ ∨ α = ⊤ := Iff.rfl

end SpecialClasses

/-! ### Left Multiplication Group, Displacement Operators, Orbits, and Cayley Relations -/

section GroupsAndOperators

/-- The left multiplication group $\mathrm{LMlt}(Q) = \langle L_x \mid x \in Q \rangle \le
\mathrm{Sym}(Q)$ (`Galois_3.tex:175`). -/
@[expose] def lmlt (Q : Type*) [LeftQuasigroup Q] : Subgroup (Equiv.Perm Q) :=
  Subgroup.closure (Set.range (LeftQuasigroup.leftMulPerm (Q := Q)))

theorem lmlt_def (Q : Type*) [LeftQuasigroup Q] :
    lmlt Q = Subgroup.closure (Set.range (LeftQuasigroup.leftMulPerm (Q := Q))) := rfl

section LeftMul
variable {Q : Type*} [LeftQuasigroup Q]

/-- Left translation $L_x$ bundled as an element of $\mathrm{LMlt}(Q)$. -/
@[expose] def leftMulGen (x : Q) : lmlt Q :=
  ⟨LeftQuasigroup.leftMulPerm x, Subgroup.subset_closure ⟨x, rfl⟩⟩

@[simp, grind =]
theorem coe_leftMulGen (x : Q) : (leftMulGen x : Equiv.Perm Q) = LeftQuasigroup.leftMulPerm x := rfl

@[simp, grind =]
theorem leftMulGen_apply (x y : Q) : (leftMulGen x).1 y = x * y := rfl

@[simp, grind =]
theorem leftMulGen_inv_apply (x y : Q) : ((leftMulGen x)⁻¹).1 y = LeftQuasigroup.ldiv x y := rfl

/-- Induction principle on `lmlt Q` generated by `{leftMulGen x | x : Q}`. -/
@[elab_as_elim]
theorem lmlt_induction {p : lmlt Q → Prop} (hgen : ∀ x : Q, p (leftMulGen x))
    (hone : p 1) (hmul : ∀ a b, p a → p b → p (a * b)) (hinv : ∀ a, p a → p a⁻¹)
    (g : lmlt Q) : p g := by
  have hmem : g.1 ∈ Subgroup.closure (Set.range (LeftQuasigroup.leftMulPerm (Q := Q))) := g.2
  have hind : ∀ x (hx : x ∈ lmlt Q), p ⟨x, hx⟩ := fun x hx ↦ by
    refine Subgroup.closure_induction ?_ hone ?_ ?_ hx
    · rintro _ ⟨q, rfl⟩; exact hgen q
    · intro a b ha hb iha ihb; exact hmul ⟨a, ha⟩ ⟨b, hb⟩ iha ihb
    · intro a ha iha; exact hinv ⟨a, ha⟩ iha
  exact hind g.1 hmem

/-- Relative displacement group $\mathrm{Dis}_r = \langle h L_x L_y^{-1} h^{-1} \mid
r\, x\, y,\; h \in \mathrm{LMlt}(Q) \rangle \le \mathrm{LMlt}(Q)$ (`Galois_3.tex:220`). -/
@[expose] def disRel (r : Q → Q → Prop) : Subgroup (lmlt Q) :=
  Subgroup.closure
    {g : lmlt Q | ∃ (h : lmlt Q) (x y : Q), r x y ∧ g = h * leftMulGen x * (leftMulGen y)⁻¹ * h⁻¹}

theorem disRel_def (r : Q → Q → Prop) :
    disRel r = Subgroup.closure
      {g : lmlt Q | ∃ (h : lmlt Q) (x y : Q),
        r x y ∧ g = h * leftMulGen x * (leftMulGen y)⁻¹ * h⁻¹} := rfl

theorem mem_disRel_gen {r : Q → Q → Prop} (h : lmlt Q) {x y : Q} (hxy : r x y) :
    h * leftMulGen x * (leftMulGen y)⁻¹ * h⁻¹ ∈ disRel r :=
  Subgroup.subset_closure ⟨h, x, y, hxy, rfl⟩

theorem leftMulGen_mul_inv_mem_disRel {r : Q → Q → Prop} {x y : Q} (hxy : r x y) :
    leftMulGen x * (leftMulGen y)⁻¹ ∈ disRel r := by
  simpa using mem_disRel_gen 1 hxy

theorem disRel_mono {r₁ r₂ : Q → Q → Prop} (h : ∀ x y, r₁ x y → r₂ x y) :
    disRel r₁ ≤ disRel r₂ :=
  Subgroup.closure_mono fun _ ⟨k, x, y, hxy, heq⟩ ↦ ⟨k, x, y, h x y hxy, heq⟩

instance disRel_normal (r : Q → Q → Prop) : (disRel r).Normal where
  conj_mem g hg k := by
    rw [disRel_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with ⟨h, x, y, hxy, rfl⟩
      have heq : k * (h * leftMulGen x * (leftMulGen y)⁻¹ * h⁻¹) * k⁻¹ =
          (k * h) * leftMulGen x * (leftMulGen y)⁻¹ * (k * h)⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
      rw [heq]
      exact mem_disRel_gen (k * h) hxy
    | one => simp
    | mul a b _ _ ih₁ ih₂ =>
      have heq : k * (a * b) * k⁻¹ = (k * a * k⁻¹) * (k * b * k⁻¹) := by
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [heq]; exact Subgroup.mul_mem _ ih₁ ih₂
    | inv a _ ih =>
      have heq : k * a⁻¹ * k⁻¹ = (k * a * k⁻¹)⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      rw [heq]; exact Subgroup.inv_mem _ ih

end LeftMul

/-- The displacement group $\mathrm{Dis}(Q) = \mathrm{Dis}_{1_Q}$ (`Galois_3.tex:225`). -/
@[expose] def dis (Q : Type*) [LeftQuasigroup Q] : Subgroup (lmlt Q) :=
  disRel (fun _ _ : Q ↦ True)

theorem dis_def (Q : Type*) [LeftQuasigroup Q] : dis Q = disRel (fun _ _ : Q ↦ True) := rfl

instance dis_normal (Q : Type*) [LeftQuasigroup Q] : (dis Q).Normal :=
  disRel_normal _

section DisplacementAndRelations
variable {Q : Type*} [LeftQuasigroup Q]

theorem disRel_le_dis (r : Q → Q → Prop) : disRel r ≤ dis Q :=
  disRel_mono fun _ _ _ ↦ trivial

/-- Literal subgroup `{h ∈ LMlt(Q) | ∀ x, r (h x) x}` from `Galois_3.tex:221`. -/
@[expose] def disUpperLiteral (r : Setoid Q) : Subgroup (lmlt Q) where
  carrier := {h : lmlt Q | ∀ x : Q, r (h.1 x) x}
  one_mem' x := r.refl x
  mul_mem' {a b} ha hb x := r.trans (ha (b.1 x)) (hb x)
  inv_mem' {a} ha x := by
    have h1 := ha (a⁻¹.1 x)
    have hact : a.1 (a⁻¹.1 x) = x := by
      change (a * a⁻¹).1 x = x
      rw [mul_inv_cancel]; rfl
    rw [hact] at h1
    exact r.symm h1

@[simp, grind =]
theorem mem_disUpperLiteral_iff {r : Setoid Q} {h : lmlt Q} :
    h ∈ disUpperLiteral r ↔ ∀ x : Q, r (h.1 x) x := Iff.rfl

/-- Corrected upper displacement operator $\mathrm{Dis}^r = \{h \in \mathrm{Dis}(Q) \mid
\forall x,\; r(h(x), x)\}$ matching `Galois_3.tex:255`. -/
@[expose] def disUpper (r : Setoid Q) : Subgroup (lmlt Q) :=
  dis Q ⊓ disUpperLiteral r

theorem disUpper_def (r : Setoid Q) : disUpper r = dis Q ⊓ disUpperLiteral r := rfl

@[simp, grind =]
theorem mem_disUpper_iff {r : Setoid Q} {h : lmlt Q} :
    h ∈ disUpper r ↔ h ∈ dis Q ∧ ∀ x : Q, r (h.1 x) x := Iff.rfl

theorem disUpper_le_dis (r : Setoid Q) : disUpper r ≤ dis Q := inf_le_left

theorem disUpper_mono {r₁ r₂ : Setoid Q} (h : r₁ ≤ r₂) : disUpper r₁ ≤ disUpper r₂ :=
  fun _ ⟨hd, hx⟩ ↦ ⟨hd, fun x ↦ h (hx x)⟩

private theorem lmlt_congr_pair (α : Con Q) (u : lmlt Q) :
    (∀ ⦃a b : Q⦄, α a b → α (u.1 a) (u.1 b)) ∧
      (∀ ⦃a b : Q⦄, α a b → α (u⁻¹.1 a) (u⁻¹.1 b)) := by
  induction u using lmlt_induction with
  | hgen z =>
    exact ⟨fun _ _ h ↦ α.mul_equiv (α.refl z) h,
      fun _ _ h ↦ α.ldiv_equiv (α.refl z) h⟩
  | hone => exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  | hmul _ _ iha ihb =>
    refine ⟨fun _ _ h ↦ iha.1 (ihb.1 h), fun _ _ h ↦ ?_⟩
    rw [mul_inv_rev]
    exact ihb.2 (iha.2 h)
  | hinv _ iha => exact ⟨iha.2, iha.1⟩

/-- Every element of `lmlt Q` preserves every congruence `α : Con Q`. -/
theorem lmlt_congr (α : Con Q) (u : lmlt Q) {a b : Q} (h : α a b) : α (u.1 a) (u.1 b) :=
  (lmlt_congr_pair α u).1 h

/-- Every inverse element of `lmlt Q` preserves every congruence `α : Con Q`. -/
theorem lmlt_inv_congr (α : Con Q) (u : lmlt Q) {a b : Q} (h : α a b) : α (u⁻¹.1 a) (u⁻¹.1 b) :=
  (lmlt_congr_pair α u).2 h

instance disUpper_normal (α : Con Q) : (disUpper α.toSetoid).Normal where
  conj_mem g hg k := by
    refine ⟨(dis_normal Q).conj_mem g hg.1 k, fun x ↦ ?_⟩
    have h1 := lmlt_congr α k (hg.2 (k⁻¹.1 x))
    have hact : k.1 (k⁻¹.1 x) = x := by
      change (k * k⁻¹).1 x = x
      rw [mul_inv_cancel]; rfl
    rw [hact] at h1
    exact h1

/-- Orbit equivalence relation $\mathcal{O}_N$ induced by a subgroup $N \le \mathrm{LMlt}(Q)$
(`Galois_3.tex:237`). -/
@[expose] def orbitSetoid (N : Subgroup (lmlt Q)) : Setoid Q where
  r x y := ∃ h ∈ N, x = h.1 y
  iseqv :=
    { refl := fun x ↦ ⟨1, N.one_mem, rfl⟩
      symm := fun {x y} ⟨h, hh, heq⟩ ↦ ⟨h⁻¹, N.inv_mem hh, by
        subst heq
        change y = (h⁻¹ * h).1 y
        rw [inv_mul_cancel]; rfl⟩
      trans := fun ⟨h₁, hh₁, hxy⟩ ⟨h₂, hh₂, hyz⟩ ↦ ⟨h₁ * h₂, N.mul_mem hh₁ hh₂, by
        rw [hxy, hyz]; rfl⟩ }

@[simp]
theorem orbitSetoid_rel (N : Subgroup (lmlt Q)) {x y : Q} :
    orbitSetoid N x y ↔ ∃ h ∈ N, x = h.1 y := Iff.rfl

theorem orbitSetoid_mono {N M : Subgroup (lmlt Q)} (h : N ≤ M) :
    orbitSetoid N ≤ orbitSetoid M :=
  fun _ _ ⟨g, hg, heq⟩ ↦ ⟨g, h hg, heq⟩

@[simp]
theorem orbitSetoid_bot : orbitSetoid (⊥ : Subgroup (lmlt Q)) = ⊥ := by
  ext x y
  simp only [orbitSetoid_rel, Subgroup.mem_bot, exists_eq_left, Subgroup.coe_one,
    Equiv.Perm.coe_one, id_eq]
  rfl

/-- Cayley equivalence relation $\mathrm{con}_N$ induced by a subgroup $N \le \mathrm{LMlt}(Q)$:
$x \,\mathrm{con}_N\, y \iff L_x L_y^{-1} \in N$ (`Galois_3.tex:238`). -/
@[expose] def cayleySetoid (N : Subgroup (lmlt Q)) : Setoid Q where
  r x y := leftMulGen x * (leftMulGen y)⁻¹ ∈ N
  iseqv :=
    { refl := fun x ↦ by simp
      symm := fun {x y} h ↦ by
        have hinv := N.inv_mem h
        simpa only [mul_inv_rev, inv_inv] using hinv
      trans := fun {x y z} h₁ h₂ ↦ by
        have hmul := N.mul_mem h₁ h₂
        simpa only [mul_assoc, inv_mul_cancel_left] using hmul }

@[simp]
theorem cayleySetoid_rel (N : Subgroup (lmlt Q)) {x y : Q} :
    cayleySetoid N x y ↔ leftMulGen x * (leftMulGen y)⁻¹ ∈ N := Iff.rfl

theorem cayleySetoid_mono {N M : Subgroup (lmlt Q)} (h : N ≤ M) :
    cayleySetoid N ≤ cayleySetoid M :=
  fun _ _ hxy ↦ h hxy

end DisplacementAndRelations

section ConnectednessAndSemiregularity

/-- `Q` is connected by a subgroup `N ≤ lmlt Q` if `orbitSetoid N = ⊤` (`Galois_3.tex:243`). -/
@[expose] def IsConnectedBy (Q : Type*) [LeftQuasigroup Q] (N : Subgroup (lmlt Q)) : Prop :=
  orbitSetoid N = ⊤

theorem isConnectedBy_def (Q : Type*) [LeftQuasigroup Q] (N : Subgroup (lmlt Q)) :
    IsConnectedBy Q N = (orbitSetoid N = ⊤) := rfl

@[simp, grind =]
theorem isConnectedBy_iff {Q : Type*} [LeftQuasigroup Q] {N : Subgroup (lmlt Q)} :
    IsConnectedBy Q N ↔ ∀ x y : Q, ∃ h ∈ N, x = h.1 y := by
  simp only [IsConnectedBy, Setoid.ext_iff, orbitSetoid_rel]
  exact ⟨fun h x y ↦ (h x y).mpr trivial, fun h x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x y⟩⟩

/-- `Q` is connected if `lmlt Q` acts transitively on `Q` (`Galois_3.tex:243`). -/
@[expose] def IsConnected (Q : Type*) [LeftQuasigroup Q] : Prop :=
  IsConnectedBy Q ⊤

theorem isConnected_def (Q : Type*) [LeftQuasigroup Q] :
    IsConnected Q = IsConnectedBy Q ⊤ := rfl

@[simp, grind =]
theorem isConnected_iff {Q : Type*} [LeftQuasigroup Q] :
    IsConnected Q ↔ ∀ x y : Q, ∃ h : lmlt Q, x = h.1 y := by
  simp [IsConnected]

/-- `Q` is superconnected if every subalgebra of `Q` is connected (`Galois_3.tex:243`). -/
@[expose] def IsSuperconnected (Q : Type*) [LeftQuasigroup Q] : Prop :=
  ∀ S : Subalgebra Q, IsConnected S

theorem isSuperconnected_def (Q : Type*) [LeftQuasigroup Q] :
    IsSuperconnected Q = ∀ S : Subalgebra Q, IsConnected S := rfl

@[simp, grind =]
theorem isSuperconnected_iff {Q : Type*} [LeftQuasigroup Q] :
    IsSuperconnected Q ↔ ∀ S : Subalgebra Q, IsConnected S := Iff.rfl

theorem IsConnectedBy.isConnected {Q : Type*} [LeftQuasigroup Q] {N : Subgroup (lmlt Q)}
    (h : IsConnectedBy Q N) : IsConnected Q :=
  isConnected_iff.mpr fun x y ↦ let ⟨g, _, hg⟩ := isConnectedBy_iff.mp h x y; ⟨g, hg⟩

theorem isConnected_of_surjective {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (f : Q₁ →ₙ* Q₂) (hf : Function.Surjective f) (h : IsConnected Q₁) : IsConnected Q₂ := by
  rw [isConnected_iff] at h ⊢
  intro y₁ y₂
  obtain ⟨x₁, rfl⟩ := hf y₁
  obtain ⟨x₂, rfl⟩ := hf y₂
  obtain ⟨u, hu⟩ := h x₁ x₂
  have hl : ∀ g : lmlt Q₁, ∃ g' : lmlt Q₂, ∀ z : Q₁, f (g.1 z) = g'.1 (f z) := fun g ↦ by
    induction g using lmlt_induction with
    | hgen a => exact ⟨leftMulGen (f a), fun z ↦ f.map_mul a z⟩
    | hone => exact ⟨1, fun _ ↦ rfl⟩
    | hmul a b iha ihb =>
      obtain ⟨a', ha'⟩ := iha; obtain ⟨b', hb'⟩ := ihb
      exact ⟨a' * b', fun z ↦ by simp [ha', hb']⟩
    | hinv a iha =>
      obtain ⟨a', ha'⟩ := iha
      refine ⟨a'⁻¹, fun z ↦ ?_⟩
      have hact : a'.1 (f (a⁻¹.1 z)) = a'.1 (a'⁻¹.1 (f z)) := by
        rw [← ha', show a.1 (a⁻¹.1 z) = (a * a⁻¹).1 z from rfl, mul_inv_cancel,
          show a'.1 (a'⁻¹.1 (f z)) = (a' * a'⁻¹).1 (f z) from rfl, mul_inv_cancel]; rfl
      exact a'.1.injective hact
  obtain ⟨u', hu'⟩ := hl u
  exact ⟨u', by rw [hu, hu']⟩

theorem IsSuperconnected.isConnected {Q : Type*} [LeftQuasigroup Q]
    (h : IsSuperconnected Q) : IsConnected Q := by
  refine isConnected_of_surjective (Subalgebra.subtype (⊤ : Subalgebra Q)) ?_ (h ⊤)
  exact fun x ↦ ⟨⟨x, Subalgebra.mem_top x⟩, rfl⟩

/-- Pointwise stabilizer $\mathrm{Dis}(Q)_x = \{h \in \mathrm{Dis}(Q) \mid h(x) = x\}$
(`Galois_3.tex:253`). -/
@[expose] def disPointStabilizer (Q : Type*) [LeftQuasigroup Q] (x : Q) : Subgroup (dis Q) where
  carrier := {h : dis Q | h.1.1 x = x}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.1.1 (b.1.1 x) = x; rw [hb, ha]
  inv_mem' {a} ha := by
    change a⁻¹.1.1 x = x
    have hact : a.1.1 (a⁻¹.1.1 x) = a.1.1 x := by
      calc a.1.1 (a⁻¹.1.1 x) = (a * a⁻¹).1.1 x := rfl
        _ = (1 : dis Q).1.1 x := by rw [mul_inv_cancel]
        _ = x := rfl
        _ = a.1.1 x := ha.symm
    exact a.1.1.injective hact

@[simp, grind =]
theorem mem_disPointStabilizer_iff {Q : Type*} [LeftQuasigroup Q] {x : Q} {h : dis Q} :
    h ∈ disPointStabilizer Q x ↔ h.1.1 x = x := Iff.rfl

/-- `Q` is semiregular if every pointwise stabilizer $\mathrm{Dis}(Q)_x$ is trivial
(`Galois_3.tex:253`). -/
@[expose] def IsSemiregular (Q : Type*) [LeftQuasigroup Q] : Prop :=
  ∀ x : Q, disPointStabilizer Q x = ⊥

theorem isSemiregular_def (Q : Type*) [LeftQuasigroup Q] :
    IsSemiregular Q = ∀ x : Q, disPointStabilizer Q x = ⊥ := rfl

@[simp, grind =]
theorem isSemiregular_iff {Q : Type*} [LeftQuasigroup Q] :
    IsSemiregular Q ↔ ∀ x : Q, ∀ h ∈ dis Q, h.1 x = x → h = 1 := by
  simp only [IsSemiregular, Subgroup.eq_bot_iff_forall, mem_disPointStabilizer_iff, Subtype.forall,
    Subtype.ext_iff, Subgroup.coe_one]

end ConnectednessAndSemiregularity

section StructureLTT
variable {Q : Type*} [LeftQuasigroup Q]

private def lmltWord (xs : List (Q × ℤ)) : lmlt Q :=
  (xs.map fun p ↦ leftMulGen p.1 ^ p.2).prod

private def wordSum (xs : List (Q × ℤ)) : ℤ :=
  (xs.map Prod.snd).sum

private lemma lmltWord_append (xs ys : List (Q × ℤ)) :
    lmltWord (xs ++ ys) = lmltWord xs * lmltWord ys := by
  simp [lmltWord]

omit [LeftQuasigroup Q] in
private lemma wordSum_append (xs ys : List (Q × ℤ)) :
    wordSum (xs ++ ys) = wordSum xs + wordSum ys := by
  simp [wordSum]

private lemma lmltWord_inv (xs : List (Q × ℤ)) :
    (lmltWord xs)⁻¹ = lmltWord (xs.reverse.map fun p ↦ (p.1, -p.2)) := by
  induction xs with
  | nil => simp [lmltWord]
  | cons p xs ih =>
    simp only [lmltWord, List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one, zpow_neg] at ih ⊢
    rw [ih]

omit [LeftQuasigroup Q] in
private lemma wordSum_inv (xs : List (Q × ℤ)) :
    wordSum (xs.reverse.map fun p ↦ (p.1, -p.2)) = -wordSum xs := by
  induction xs with
  | nil => simp [wordSum]
  | cons p xs ih =>
    simp only [wordSum, List.map_cons, List.sum_cons, List.reverse_cons, List.map_append,
      List.sum_append, List.map_nil, List.sum_nil, add_zero] at ih ⊢
    rw [ih]; ring

private lemma exists_lmltWord_eq (g : lmlt Q) : ∃ xs : List (Q × ℤ), g = lmltWord xs := by
  induction g using lmlt_induction with
  | hgen x => exact ⟨[(x, 1)], by simp [lmltWord]⟩
  | hone => exact ⟨[], by simp [lmltWord]⟩
  | hmul _ _ iha ihb =>
    obtain ⟨xs, rfl⟩ := iha; obtain ⟨ys, rfl⟩ := ihb
    exact ⟨xs ++ ys, (lmltWord_append xs ys).symm⟩
  | hinv _ iha =>
    obtain ⟨xs, rfl⟩ := iha
    exact ⟨xs.reverse.map fun p ↦ (p.1, -p.2), lmltWord_inv xs⟩

private lemma npow_leftMulGen_eq_dis_mul (x₀ y : Q) :
    ∀ n : ℕ, ∃ d ∈ dis Q, leftMulGen y ^ n = d * leftMulGen x₀ ^ n
  | 0 => ⟨1, (dis Q).one_mem, by simp⟩
  | n + 1 => by
    obtain ⟨d, hd, hrec⟩ := npow_leftMulGen_eq_dis_mul x₀ y n
    have hstep : leftMulGen y * (leftMulGen x₀)⁻¹ ∈ dis Q := leftMulGen_mul_inv_mem_disRel trivial
    have hconj : leftMulGen x₀ ^ n * (leftMulGen y * (leftMulGen x₀)⁻¹) *
        (leftMulGen x₀ ^ n)⁻¹ ∈ dis Q := (dis_normal Q).conj_mem _ hstep _
    refine ⟨d * (leftMulGen x₀ ^ n * (leftMulGen y * (leftMulGen x₀)⁻¹) *
        (leftMulGen x₀ ^ n)⁻¹), (dis Q).mul_mem hd hconj, ?_⟩
    rw [pow_succ, pow_succ, hrec]
    group

private lemma zpow_leftMulGen_eq_dis_mul (x₀ y : Q) (k : ℤ) :
    ∃ d ∈ dis Q, leftMulGen y ^ k = d * leftMulGen x₀ ^ k := by
  cases k with
  | ofNat n =>
    obtain ⟨d, hd, heq⟩ := npow_leftMulGen_eq_dis_mul x₀ y n
    exact ⟨d, hd, by simpa using heq⟩
  | negSucc n =>
    obtain ⟨d, hd, heq⟩ := npow_leftMulGen_eq_dis_mul x₀ y (n + 1)
    have hinv : leftMulGen y ^ Int.negSucc n = (leftMulGen y ^ (n + 1))⁻¹ := by
      rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast]
    have hinv0 : leftMulGen x₀ ^ Int.negSucc n = (leftMulGen x₀ ^ (n + 1))⁻¹ := by
      rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast]
    have hconj : (leftMulGen x₀ ^ (n + 1))⁻¹ * d⁻¹ * leftMulGen x₀ ^ (n + 1) ∈ dis Q := by
      simpa only [inv_inv] using (dis_normal Q).conj_mem d⁻¹ ((dis Q).inv_mem hd)
        (leftMulGen x₀ ^ (n + 1))⁻¹
    refine ⟨(leftMulGen x₀ ^ (n + 1))⁻¹ * d⁻¹ * leftMulGen x₀ ^ (n + 1), hconj, ?_⟩
    rw [hinv, hinv0, heq, mul_inv_rev]
    group

private lemma lmltWord_eq_dis_mul_zpow (x₀ : Q) (xs : List (Q × ℤ)) :
    ∃ d ∈ dis Q, lmltWord xs = d * leftMulGen x₀ ^ wordSum xs := by
  induction xs with
  | nil => exact ⟨1, (dis Q).one_mem, by simp [lmltWord, wordSum]⟩
  | cons p ys ih =>
    obtain ⟨d₁, hd₁, hp⟩ := zpow_leftMulGen_eq_dis_mul x₀ p.1 p.2
    obtain ⟨d₂, hd₂, hys⟩ := ih
    have hconj : leftMulGen x₀ ^ p.2 * d₂ * (leftMulGen x₀ ^ p.2)⁻¹ ∈ dis Q :=
      (dis_normal Q).conj_mem d₂ hd₂ _
    refine ⟨d₁ * (leftMulGen x₀ ^ p.2 * d₂ * (leftMulGen x₀ ^ p.2)⁻¹),
      (dis Q).mul_mem hd₁ hconj, ?_⟩
    have hl : lmltWord (p :: ys) = leftMulGen p.1 ^ p.2 * lmltWord ys := by
      simp [lmltWord]
    have hw : wordSum (p :: ys) = p.2 + wordSum ys := by
      simp [wordSum]
    rw [hl, hw, hp, hys, zpow_add]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- `[LTT, Lemma 1.4]` (first part): $\mathrm{LMlt}(Q) = \mathrm{Dis}(Q)\langle L_x \rangle$ for
every $x \in Q$ (`Galois_3.tex:227`). -/
theorem lmlt_eq_dis_mul_zpowers (x : Q) (g : lmlt Q) :
    ∃ d ∈ dis Q, ∃ k : ℤ, g = d * leftMulGen x ^ k := by
  obtain ⟨xs, rfl⟩ := exists_lmltWord_eq g
  obtain ⟨d, hd, h⟩ := lmltWord_eq_dis_mul_zpow x xs
  exact ⟨d, hd, wordSum xs, h⟩

theorem dis_sup_zpowers_eq_top (x : Q) :
    dis Q ⊔ Subgroup.zpowers (leftMulGen x) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨d, hd, k, rfl⟩ := lmlt_eq_dis_mul_zpowers x g
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hd)
    (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers (leftMulGen x) k))

/-- `[LTT, Lemma 1.4]` (second part): $\mathrm{Dis}(Q)$ consists precisely of the products
$L_{x_1}^{k_1} \cdots L_{x_n}^{k_n}$ with $\sum_j k_j = 0$ (`Galois_3.tex:228`). -/
theorem mem_dis_iff_exists_prod_zpow {g : lmlt Q} :
    g ∈ dis Q ↔ ∃ (n : ℕ) (x : Fin n → Q) (k : Fin n → ℤ),
      (∑ i, k i = 0) ∧ g = (List.ofFn fun i : Fin n ↦ leftMulGen (x i) ^ k i).prod := by
  refine ⟨fun hg ↦ ?_, fun ⟨n, x, k, hsum, hg⟩ ↦ ?_⟩
  · have hword : ∀ u ∈ dis Q, ∃ xs : List (Q × ℤ), wordSum xs = 0 ∧ u = lmltWord xs := by
      intro u hu
      rw [dis_def, disRel_def] at hu
      induction hu using Subgroup.closure_induction with
      | mem _ hm =>
        rcases hm with ⟨h, a, b, _, rfl⟩
        obtain ⟨xs, rfl⟩ := exists_lmltWord_eq h
        refine ⟨xs ++ [(a, 1), (b, -1)] ++ (xs.reverse.map fun p ↦ (p.1, -p.2)), ?_, ?_⟩
        · rw [wordSum_append, wordSum_append, wordSum_inv]
          simp [wordSum]
        · rw [lmltWord_append, lmltWord_append, ← lmltWord_inv]
          simp [lmltWord, mul_assoc]
      | one => exact ⟨[], rfl, by simp [lmltWord]⟩
      | mul _ _ _ _ iha ihb =>
        obtain ⟨xs, hxs, rfl⟩ := iha; obtain ⟨ys, hys, rfl⟩ := ihb
        exact ⟨xs ++ ys, by rw [wordSum_append, hxs, hys, add_zero],
          (lmltWord_append xs ys).symm⟩
      | inv _ _ iha =>
        obtain ⟨xs, hxs, rfl⟩ := iha
        exact ⟨xs.reverse.map fun p ↦ (p.1, -p.2), by rw [wordSum_inv, hxs, neg_zero],
          lmltWord_inv xs⟩
    obtain ⟨xs, hsum, rfl⟩ := hword g hg
    refine ⟨xs.length, fun i ↦ (xs.get i).1, fun i ↦ (xs.get i).2, ?_, ?_⟩
    · have hmap : List.ofFn (fun i : Fin xs.length ↦ (xs.get i).2) = xs.map Prod.snd :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [← List.sum_ofFn, hmap]
      exact hsum
    · have hmap : List.ofFn (fun i : Fin xs.length ↦ leftMulGen (xs.get i).1 ^ (xs.get i).2) =
          xs.map fun p ↦ leftMulGen p.1 ^ p.2 :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [hmap]
      rfl
  · subst hg
    cases n with
    | zero => simp
    | succ m =>
      let xs := List.ofFn fun i : Fin (m + 1) ↦ (x i, k i)
      have hprod : (List.ofFn fun i : Fin (m + 1) ↦ leftMulGen (x i) ^ k i).prod =
          lmltWord xs := by
        simp only [lmltWord, xs, List.map_ofFn]; rfl
      have hws : wordSum xs = 0 := by
        simpa only [wordSum, xs, List.map_ofFn, Function.comp_def, List.sum_ofFn] using hsum
      obtain ⟨d, hd, heq⟩ := lmltWord_eq_dis_mul_zpow (x 0) xs
      rw [hws, zpow_zero, mul_one] at heq
      rwa [hprod, heq]

end StructureLTT

section QuotientMaps
variable {Q : Type*} [LeftQuasigroup Q]

/-- Canonical surjective homomorphism $\mathrm{LMlt}(Q) \to \mathrm{LMlt}(Q/\alpha)$ induced by
a congruence $\alpha$ (`Galois_3.tex:249`). -/
@[expose] def lmltMap (α : Con Q) : lmlt Q →* lmlt (Quot α) where
  toFun h := ⟨{
    toFun := _root_.Quotient.lift (fun x ↦ quotMk α (h.1 x)) fun _ _ hab ↦
      quotMk_eq_iff.mpr (lmlt_congr α h hab)
    invFun := _root_.Quotient.lift (fun x ↦ quotMk α (h⁻¹.1 x)) fun _ _ hab ↦
      quotMk_eq_iff.mpr (lmlt_inv_congr α h hab)
    left_inv q := by
      induction q using quotInduction with | h x
      change quotMk α (h⁻¹.1 (h.1 x)) = quotMk α x
      rw [show h⁻¹.1 (h.1 x) = (h⁻¹ * h).1 x from rfl, inv_mul_cancel]; rfl
    right_inv q := by
      induction q using quotInduction with | h x
      change quotMk α (h.1 (h⁻¹.1 x)) = quotMk α x
      rw [show h.1 (h⁻¹.1 x) = (h * h⁻¹).1 x from rfl, mul_inv_cancel]; rfl
  }, by
    let p : lmlt Q → Equiv.Perm (Quot α) := fun u ↦
      { toFun := _root_.Quotient.lift (fun x ↦ quotMk α (u.1 x)) fun _ _ hab ↦
          quotMk_eq_iff.mpr (lmlt_congr α u hab)
        invFun := _root_.Quotient.lift (fun x ↦ quotMk α (u⁻¹.1 x)) fun _ _ hab ↦
          quotMk_eq_iff.mpr (lmlt_inv_congr α u hab)
        left_inv q := by
          induction q using quotInduction with | h x
          change quotMk α (u⁻¹.1 (u.1 x)) = quotMk α x
          rw [show u⁻¹.1 (u.1 x) = (u⁻¹ * u).1 x from rfl, inv_mul_cancel]; rfl
        right_inv q := by
          induction q using quotInduction with | h x
          change quotMk α (u.1 (u⁻¹.1 x)) = quotMk α x
          rw [show u.1 (u⁻¹.1 x) = (u * u⁻¹).1 x from rfl, mul_inv_cancel]; rfl }
    change p h ∈ lmlt (Quot α)
    induction h using lmlt_induction with
    | hgen x =>
      have heq : p (leftMulGen x) = LeftQuasigroup.leftMulPerm (quotMk α x) := by
        ext q; induction q using quotInduction with | h y; rfl
      rw [heq]; exact (leftMulGen (quotMk α x)).2
    | hone =>
      have heq : p 1 = 1 := by ext q; induction q using quotInduction with | h y; rfl
      rw [heq]; exact (lmlt (Quot α)).one_mem
    | hmul a b iha ihb =>
      have heq : p (a * b) = p a * p b := by
        ext q; induction q using quotInduction with | h y; rfl
      rw [heq]; exact (lmlt (Quot α)).mul_mem iha ihb
    | hinv a iha =>
      have heq : p a⁻¹ = (p a)⁻¹ := by
        ext q; induction q using quotInduction with | h y; rfl
      rw [heq]; exact (lmlt (Quot α)).inv_mem iha⟩
  map_one' := by ext q; induction q using quotInduction with | h y; rfl
  map_mul' a b := by ext q; induction q using quotInduction with | h y; rfl

@[simp, grind =]
theorem lmltMap_apply_quotMk (α : Con Q) (h : lmlt Q) (x : Q) :
    (lmltMap α h).1 (quotMk α x) = quotMk α (h.1 x) := rfl

@[simp]
theorem lmltMap_leftMulGen (α : Con Q) (x : Q) :
    lmltMap α (leftMulGen x) = leftMulGen (quotMk α x) := by
  ext q; induction q using quotInduction with | h y; rfl

theorem lmltMap_surjective (α : Con Q) : Function.Surjective (lmltMap α) := by
  intro g
  induction g using lmlt_induction with
  | hgen q =>
    obtain ⟨x, rfl⟩ := quotMk_surjective α q
    exact ⟨leftMulGen x, lmltMap_leftMulGen α x⟩
  | hone => exact ⟨1, map_one _⟩
  | hmul a b iha ihb =>
    obtain ⟨a', rfl⟩ := iha; obtain ⟨b', rfl⟩ := ihb
    exact ⟨a' * b', map_mul _ _ _⟩
  | hinv a iha =>
    obtain ⟨a', rfl⟩ := iha
    exact ⟨a'⁻¹, map_inv _ _⟩

theorem lmltMap_mem_dis (α : Con Q) {h : lmlt Q} (hh : h ∈ dis Q) :
    lmltMap α h ∈ dis (Quot α) := by
  rw [dis_def, disRel_def] at hh
  induction hh using Subgroup.closure_induction with
  | mem _ hm =>
    rcases hm with ⟨k, x, y, _, rfl⟩
    simp only [map_mul, map_inv, lmltMap_leftMulGen]
    exact mem_disRel_gen (lmltMap α k) trivial
  | one => simp
  | mul _ _ _ _ iha ihb =>
    simpa only [map_mul] using (dis (Quot α)).mul_mem iha ihb
  | inv _ _ iha =>
    simpa only [map_inv] using (dis (Quot α)).inv_mem iha

/-- Quotient displacement homomorphism $\pi_\alpha : \mathrm{Dis}(Q) \to \mathrm{Dis}(Q/\alpha)$
(`Galois_3.tex:250`). -/
@[expose] def disMap (α : Con Q) : dis Q →* dis (Quot α) where
  toFun h := ⟨lmltMap α h.1, lmltMap_mem_dis α h.2⟩
  map_one' := by ext q; induction q using quotInduction with | h y; rfl
  map_mul' a b := by ext q; induction q using quotInduction with | h y; rfl

@[simp, grind =]
theorem coe_disMap (α : Con Q) (h : dis Q) :
    ((disMap α h : dis (Quot α)) : lmlt (Quot α)) = lmltMap α h.1 := rfl

@[simp, grind =]
theorem disMap_apply_quotMk (α : Con Q) (h : dis Q) (x : Q) :
    (disMap α h).1.1 (quotMk α x) = quotMk α (h.1.1 x) := rfl

theorem disMap_leftMulGen_mul_inv (α : Con Q) (x y : Q) :
    disMap α ⟨leftMulGen x * (leftMulGen y)⁻¹, leftMulGen_mul_inv_mem_disRel trivial⟩ =
      ⟨leftMulGen (quotMk α x) * (leftMulGen (quotMk α y))⁻¹,
        leftMulGen_mul_inv_mem_disRel trivial⟩ := by
  ext q; induction q using quotInduction with | h z; rfl

theorem disMap_surjective (α : Con Q) : Function.Surjective (disMap α) := by
  intro ⟨g, hg⟩
  rw [dis_def, disRel_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem u hm =>
    rcases hm with ⟨k', q₁, q₂, _, rfl⟩
    obtain ⟨k, rfl⟩ := lmltMap_surjective α k'
    obtain ⟨x, rfl⟩ := quotMk_surjective α q₁
    obtain ⟨y, rfl⟩ := quotMk_surjective α q₂
    refine ⟨⟨k * leftMulGen x * (leftMulGen y)⁻¹ * k⁻¹, mem_disRel_gen k trivial⟩, ?_⟩
    ext; simp only [coe_disMap, map_mul, map_inv, lmltMap_leftMulGen]
  | one => exact ⟨1, map_one _⟩
  | mul a b ha hb iha ihb =>
    obtain ⟨a', ha'⟩ := iha ha; obtain ⟨b', hb'⟩ := ihb hb
    exact ⟨a' * b', by rw [map_mul, ha', hb']; rfl⟩
  | inv a ha iha =>
    obtain ⟨a', ha'⟩ := iha ha
    exact ⟨a'⁻¹, by rw [map_inv, ha']; rfl⟩

@[simp, grind =]
theorem disMap_eq_one_iff (α : Con Q) {h : dis Q} :
    disMap α h = 1 ↔ (h : lmlt Q) ∈ disUpper α.toSetoid := by
  rw [Subtype.ext_iff, Subgroup.coe_one, coe_disMap]
  refine ⟨fun heq ↦ ⟨h.2, fun x ↦ ?_⟩, fun ⟨_, hx⟩ ↦ ?_⟩
  · have hq := DFunLike.congr_fun (congrArg Subtype.val heq) (quotMk α x)
    exact quotMk_eq_iff.mp hq
  · ext q
    induction q using quotInduction with | h x
    exact quotMk_eq_iff.mpr (hx x)

theorem mem_ker_disMap_iff (α : Con Q) {h : dis Q} :
    h ∈ (disMap α).ker ↔ (h : lmlt Q) ∈ disUpper α.toSetoid := by
  rw [MonoidHom.mem_ker, disMap_eq_one_iff]

theorem ker_disMap_eq_disUpper (α : Con Q) :
    (disMap α).ker = (disUpper α.toSetoid).subgroupOf (dis Q) := by
  ext h
  rw [mem_ker_disMap_iff, Subgroup.mem_subgroupOf]

theorem map_ker_disMap_eq_disUpper (α : Con Q) :
    (disMap α).ker.map (dis Q).subtype = disUpper α.toSetoid := by
  ext h
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
  refine ⟨?_, fun ⟨hd, hx⟩ ↦ ⟨⟨h, hd⟩, (mem_ker_disMap_iff α).mpr ⟨hd, hx⟩, rfl⟩⟩
  rintro ⟨y, hker, rfl⟩
  exact (mem_ker_disMap_iff α).mp hker

theorem disRel_le_disUpper (α : Con Q) : disRel α ≤ disUpper α.toSetoid := by
  rw [disRel_def, Subgroup.closure_le]
  rintro _ ⟨k, x, y, hxy, rfl⟩
  refine ⟨mem_disRel_gen k trivial, fun z ↦ ?_⟩
  have hstep : α ((leftMulGen x * (leftMulGen y)⁻¹).1 (k⁻¹.1 z)) (k⁻¹.1 z) := by
    change α (x * LeftQuasigroup.ldiv y (k⁻¹.1 z)) (k⁻¹.1 z)
    have hmul := α.mul_equiv hxy (α.refl (LeftQuasigroup.ldiv y (k⁻¹.1 z)))
    rwa [LeftQuasigroup.mul_ldiv_cancel] at hmul
  have h3 := lmlt_congr α k hstep
  have hact : k.1 (k⁻¹.1 z) = z := by
    change (k * k⁻¹).1 z = z
    rw [mul_inv_cancel]; rfl
  change α (k.1 ((leftMulGen x * (leftMulGen y)⁻¹).1 (k⁻¹.1 z))) z
  simpa only [hact] using h3

/-- Subgroup $\mathrm{Dis}(Q)_{[x]} = \{h \in \mathrm{Dis}(Q) \mid h(x)\,\alpha\, x\}$
stabilizing the congruence class $[x]_\alpha$ (`Galois_3.tex:255`). -/
@[expose] def classStabilizer (α : Con Q) (x : Q) : Subgroup (dis Q) where
  carrier := {h : dis Q | α (h.1.1 x) x}
  one_mem' := α.refl x
  mul_mem' {a b} ha hb := α.trans (lmlt_congr α a.1 hb) ha
  inv_mem' {a} ha := by
    have h1 := lmlt_inv_congr α a.1 ha
    change α (a⁻¹.1.1 (a.1.1 x)) (a⁻¹.1.1 x) at h1
    rw [show a⁻¹.1.1 (a.1.1 x) = (a⁻¹ * a).1.1 x from rfl, inv_mul_cancel] at h1
    exact α.symm h1

@[simp, grind =]
theorem mem_classStabilizer_iff {α : Con Q} {x : Q} {h : dis Q} :
    h ∈ classStabilizer α x ↔ α (h.1.1 x) x := Iff.rfl

theorem classStabilizer_eq_comap (α : Con Q) (x : Q) :
    classStabilizer α x = (disPointStabilizer (Quot α) (quotMk α x)).comap (disMap α) := by
  ext h
  simp [quotMk_eq_iff]

theorem ker_disMap_le_classStabilizer (α : Con Q) (x : Q) :
    (disMap α).ker ≤ classStabilizer α x := by
  intro h hh
  rw [mem_ker_disMap_iff] at hh
  exact hh.2 x

end QuotientMaps

end GroupsAndOperators

end Papers.arxiv_2311_14574

