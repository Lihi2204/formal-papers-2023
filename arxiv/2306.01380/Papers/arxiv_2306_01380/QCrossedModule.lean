module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emzar Khmaladze, Manuel Ladra, "$q$-crossed
   modules and $q$-capability of Lie algebras", arXiv:2306.01380v1,
   https://arxiv.org/abs/2306.01380v1, DOI: https://doi.org/10.1142/s0219498825501233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.CrossedModule
public import Mathlib.Algebra.Lie.Free

import PaperLib.Algebra.Lie.Abelianization
import Mathlib.Algebra.Lie.TransferInstance

/-!
# $q$-Crossed Modules, $q$-Central Extensions, and $q$-Capability of Lie Algebras

This module develops the foundational structures of $q$-crossed modules of Lie algebras,
$q$-central extensions, free Lie algebra presentations, $q$-capability, and strong $q$-capability
over an arbitrary commutative ring `R` and non-negative integer `q : ℕ`, formalizing the first
half of Section 2 together with the capability definitions and free-presentation conventions of
Emzar Khmaladze and Manuel Ladra, *$q$-crossed modules and $q$-capability of Lie algebras*
(`arXiv:2306.01380`):

1. **Ground-ring $q$-torsion-freeness**: `IsQTorsionFree R q` requires `q • r = 0` to imply
   `r = 0` for all `r : R`, with positivity over nontrivial rings and concrete instances on `ℤ`
   and `ℚ` for `0 < q`.
2. **$q$-center and $q$-central extensions**: the $q$-center `qCenter R q L` consisting of central
   elements annihilated by `q`, its functoriality under surjective homomorphisms, and $q$-central
   extensions `IsQCentralExtension q π`.
3. **$q$-crossed modules and fixed-base morphisms**: `IsQCrossed q C` on canonical
   `LieAlgebra.CrossedModule R M L`, morphisms over a fixed base `FixedBaseHom`, the canonical
   derivation action of a central extension (`centralExtensionAct`) and triviality of its induced
   action on the kernel (`centralExtensionKerAct_eq_zero`), and the bidirectional correspondence
   between $q$-central extensions and surjective $q$-crossed modules.
4. **$q$-capability and strong $q$-capability**: `IsQCapable` and `IsStronglyQCapable`, universe-
   invariant congruence and quotient criteria, and coincidence at `q = 0`.
5. **Free Lie algebras and canonical free presentations**: `IsFreeLieAlgebra R F` (satisfied by
   every `FreeLieAlgebra R X` and invariant under `LieEquiv`) and `freePresentation R L`.

## Main declarations

* `Papers.«arxiv-2306.01380».IsQTorsionFree`, `Papers.«arxiv-2306.01380».qCenter`,
  `Papers.«arxiv-2306.01380».IsQCentralExtension`.
* `Papers.«arxiv-2306.01380».centralExtensionAct`,
  `Papers.«arxiv-2306.01380».centralExtensionKerAct`, `Papers.«arxiv-2306.01380».IsQCrossed`,
  `Papers.«arxiv-2306.01380».FixedBaseHom`.
* `Papers.«arxiv-2306.01380».IsQCapable`, `Papers.«arxiv-2306.01380».IsStronglyQCapable`.
* `Papers.«arxiv-2306.01380».IsFreeLieAlgebra`, `Papers.«arxiv-2306.01380».freePresentation`.

## Source correspondence

In `main.tex` (`arXiv:2306.01380`):
* Section `\ref{S:crossed}` (lines 187–215): `centralExtensionAct`,
  `centralExtensionAct_apply_of_eq`, `centralExtensionKerAct`, `centralExtensionKerAct_eq_zero`.
* Definition `\label{Def_q crossed}` (lines 216–228): `IsQCrossed`, `isQCrossed_zero`,
  `FixedBaseHom`.
* Unlabelled lemma in Section `\ref{S:crossed}` (lines 233–245): `qCenter`, `IsQCentralExtension`,
  `IsQCentralExtension.toCrossedModule`, `isQCrossed_toCrossedModule`,
  `IsQCrossed.kerIdeal_le_qCenter`, `IsQCrossed.isQCentralExtension_bdry`.
* Section `\ref{S:additional}` (lines 505–519): `IsFreeLieAlgebra`, `freePresentation`.
* Definition `\label{Def q-capable}` (lines 545–550): `IsQCapable`.
* Definition `\label{Def strong}` (lines 825–829): `IsStronglyQCapable`,
  `IsStronglyQCapable.toIsQCapable`, `isStronglyQCapable_zero_iff`.
-/

public section

namespace Papers.arxiv_2306_01380

open LieAlgebra

universe uR uL uL' uM uM₁ uM₂ uM₃ uE uH uF uX

/-- Quotient Lie algebra equivalence induced by equality of Lie ideals. -/
def quotientIdealEquivOfEq {R : Type uR} [CommRing R] {L : Type uL}
    [LieRing L] [LieAlgebra R L] {I J : LieIdeal R L} (h : I = J) :
    (L ⧸ I) ≃ₗ⁅R⁆ (L ⧸ J) where
  toLieHom := LieIdeal.factor h.le
  invFun := LieIdeal.factor h.ge
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    change LieIdeal.factor h.ge (LieIdeal.factor h.le (LieSubmodule.Quotient.mk x)) = _
    simp only [LieIdeal.factor_apply]
    rfl
  right_inv q := Quotient.inductionOn' q fun x ↦ by
    change LieIdeal.factor h.le (LieIdeal.factor h.ge (LieSubmodule.Quotient.mk x)) = _
    simp only [LieIdeal.factor_apply]
    rfl

@[simp, grind =]
theorem quotientIdealEquivOfEq_mk {R : Type uR} [CommRing R] {L : Type uL}
    [LieRing L] [LieAlgebra R L] {I J : LieIdeal R L} (h : I = J) (x : L) :
    quotientIdealEquivOfEq h (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk x := by
  change LieIdeal.factor h.le (LieSubmodule.Quotient.mk x) = _
  rw [LieIdeal.factor_apply]

@[simp, grind =]
theorem quotientIdealEquivOfEq_symm {R : Type uR} [CommRing R] {L : Type uL}
    [LieRing L] [LieAlgebra R L] {I J : LieIdeal R L} (h : I = J) :
    (quotientIdealEquivOfEq h).symm = quotientIdealEquivOfEq h.symm := by
  ext q
  refine Quotient.inductionOn' q fun x ↦ ?_
  change LieIdeal.factor h.ge (LieSubmodule.Quotient.mk x) =
    quotientIdealEquivOfEq h.symm (LieSubmodule.Quotient.mk x)
  rw [LieIdeal.factor_apply, quotientIdealEquivOfEq_mk]

/-! ### 1. Ground-ring $q$-torsion-freeness -/

section QTorsionFree

/-- A commutative ring `R` is `q`-torsion-free if `q • r = 0` implies `r = 0` for all `r : R`. -/
def IsQTorsionFree (R : Type uR) [CommRing R] (q : ℕ) : Prop :=
  ∀ r : R, q • r = 0 → r = 0

@[simp, grind =]
theorem isQTorsionFree_iff (R : Type uR) [CommRing R] (q : ℕ) :
    IsQTorsionFree R q ↔ ∀ r : R, q • r = 0 → r = 0 :=
  Iff.rfl

/-- Any `q`-torsion-free nontrivial commutative ring has `0 < q`. -/
theorem pos_of_isQTorsionFree {R : Type uR} [CommRing R] [Nontrivial R] {q : ℕ}
    (h : IsQTorsionFree R q) : 0 < q := by
  by_contra hq
  have hq0 : q = 0 := Nat.eq_zero_of_not_pos hq
  exact one_ne_zero (h 1 (by simp [hq0]))

/-- The integers are `q`-torsion-free for every positive `q : ℕ`. -/
theorem isQTorsionFree_int {q : ℕ} (hq : 0 < q) : IsQTorsionFree ℤ q := by
  intro r hr
  rw [nsmul_eq_mul, mul_eq_zero] at hr
  exact hr.resolve_left (Nat.cast_ne_zero.mpr hq.ne')

/-- The rationals are `q`-torsion-free for every positive `q : ℕ`. -/
theorem isQTorsionFree_rat {q : ℕ} (hq : 0 < q) : IsQTorsionFree ℚ q := by
  intro r hr
  rw [nsmul_eq_mul, mul_eq_zero] at hr
  exact hr.resolve_left (Nat.cast_ne_zero.mpr hq.ne')

end QTorsionFree

/-! ### 2. The $q$-center of a Lie algebra -/

section QCenter

variable (R : Type uR) [CommRing R] (q : ℕ)
variable (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- The `q`-center `Z_q(L) = {x ∈ Z(L) | q • x = 0}` of an `R`-Lie algebra `L`, as a Lie ideal. -/
def qCenter : LieIdeal R L where
  carrier := {x : L | x ∈ center R L ∧ q • x = 0}
  zero_mem' := ⟨(center R L).zero_mem, smul_zero q⟩
  add_mem' hx hy := ⟨(center R L).add_mem hx.1 hy.1, by rw [smul_add, hx.2, hy.2, add_zero]⟩
  smul_mem' r _ hx := ⟨(center R L).smul_mem r hx.1, by rw [smul_comm, hx.2, smul_zero]⟩
  lie_mem {x y} hy := by
    rw [hy.1 x]
    exact ⟨(center R L).zero_mem, smul_zero q⟩

@[simp, grind =]
theorem mem_qCenter_iff {x : L} :
    x ∈ qCenter R q L ↔ (∀ y : L, ⁅y, x⁆ = 0) ∧ q • x = 0 :=
  Iff.rfl

/-- Membership in `qCenter R q L` in terms of `center R L` and `q`-torsion. -/
theorem mem_qCenter_iff_mem_center {x : L} :
    x ∈ qCenter R q L ↔ x ∈ center R L ∧ q • x = 0 :=
  Iff.rfl

/-- The `q`-center of `L` is contained in the center of `L`. -/
theorem qCenter_le_center : qCenter R q L ≤ center R L :=
  fun _ hx ↦ hx.1

/-- For `q = 0`, the `q`-center coincides with the usual center. -/
@[simp, grind =]
theorem qCenter_zero : qCenter R 0 L = center R L := by
  ext x
  simp

/-- For `q = 1`, the `q`-center is trivial. -/
@[simp, grind =]
theorem qCenter_one : qCenter R 1 L = ⊥ := by
  ext x
  simp only [mem_qCenter_iff, one_smul, LieSubmodule.mem_bot, and_iff_right_iff_imp]
  rintro rfl y
  exact lie_zero y

variable {R q L}
variable {L' : Type uL'} [LieRing L'] [LieAlgebra R L']

/-- A surjective Lie algebra homomorphism carries the center into the center. -/
theorem map_center_le_of_surjective {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f) :
    (center R L).map f ≤ center R L' := by
  rw [LieIdeal.map_le_iff_le_comap]
  intro x hx
  rw [LieIdeal.mem_comap, LieModule.mem_maxTrivSubmodule]
  intro y'
  obtain ⟨y, rfl⟩ := hf y'
  rw [← LieHom.map_lie, hx y, map_zero]

/-- A surjective Lie algebra homomorphism carries the `q`-center into the `q`-center. -/
theorem map_qCenter_le_of_surjective {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f) :
    (qCenter R q L).map f ≤ qCenter R q L' := by
  rw [LieIdeal.map_le_iff_le_comap]
  intro x hx
  rw [LieIdeal.mem_comap, mem_qCenter_iff_mem_center]
  refine ⟨map_center_le_of_surjective hf (LieIdeal.mem_map hx.1), ?_⟩
  rw [← map_nsmul, hx.2, map_zero]

end QCenter

/-! ### 3. $q$-central extensions and induced central-extension actions -/

section QCentralExtension

variable {R : Type uR} [CommRing R]
variable {E : Type uE} [LieRing E] [LieAlgebra R E]
variable {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- A Lie algebra homomorphism `π : E →ₗ⁅R⁆ L` is a `q`-central extension if it is surjective and
its kernel is contained in `qCenter R q E`. -/
def IsQCentralExtension (q : ℕ) (π : E →ₗ⁅R⁆ L) : Prop :=
  Function.Surjective π ∧ π.ker ≤ qCenter R q E

@[simp, grind =]
theorem isQCentralExtension_iff (q : ℕ) (π : E →ₗ⁅R⁆ L) :
    IsQCentralExtension q π ↔ Function.Surjective π ∧ π.ker ≤ qCenter R q E :=
  Iff.rfl

/-- A `q`-central extension is surjective. -/
theorem IsQCentralExtension.surjective {q : ℕ} {π : E →ₗ⁅R⁆ L} (hπ : IsQCentralExtension q π) :
    Function.Surjective π :=
  hπ.1

/-- The kernel of a `q`-central extension is contained in the `q`-center of the domain. -/
theorem IsQCentralExtension.ker_le_qCenter {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) : π.ker ≤ qCenter R q E :=
  hπ.2

/-- The kernel of a `q`-central extension is central in the domain. -/
theorem IsQCentralExtension.ker_le_center {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) : π.ker ≤ center R E :=
  hπ.2.trans (qCenter_le_center R q E)

/-- Every element in the kernel of a `q`-central extension is annihilated by `q`. -/
theorem IsQCentralExtension.q_smul_eq_zero_of_mem_ker {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) {k : E} (hk : k ∈ π.ker) : q • k = 0 :=
  (hπ.2 hk).2

/-- If `π.ker ≤ center R E` and `π e₁ = π e₂`, then `⁅e₁, e⁆ = ⁅e₂, e⁆` for all `e`. -/
theorem lie_eq_of_apply_eq_of_ker_le_center {π : E →ₗ⁅R⁆ L}
    (hker : π.ker ≤ center R E) {e₁ e₂ : E} (he : π e₁ = π e₂) (e : E) :
    ⁅e₁, e⁆ = ⁅e₂, e⁆ := by
  have hmem : e₁ - e₂ ∈ π.ker := by
    rw [LieHom.mem_ker, map_sub, he, sub_self]
  have h1 : ⁅e₁ - e₂, e⁆ = 0 := by
    rw [← lie_skew, hker hmem e, neg_zero]
  exact sub_eq_zero.mp (by rwa [sub_lie] at h1)

/-- If `π.ker ≤ qCenter R q E` and `π e₁ = π e₂`, then `q • e₁ = q • e₂`. -/
theorem q_smul_eq_of_apply_eq_of_ker_le_qCenter {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hker : π.ker ≤ qCenter R q E) {e₁ e₂ : E} (he : π e₁ = π e₂) :
    q • e₁ = q • e₂ := by
  have hmem : e₁ - e₂ ∈ π.ker := by
    rw [LieHom.mem_ker, map_sub, he, sub_self]
  have h0 : q • (e₁ - e₂) = 0 := (hker hmem).2
  rwa [smul_sub, sub_eq_zero] at h0

/-- In a `q`-central extension, the left bracket `⁅e₁, e⁆` depends only on `π e₁`. -/
theorem IsQCentralExtension.lie_eq_of_apply_eq {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) {e₁ e₂ : E} (he : π e₁ = π e₂) (e : E) :
    ⁅e₁, e⁆ = ⁅e₂, e⁆ :=
  lie_eq_of_apply_eq_of_ker_le_center hπ.ker_le_center he e

/-- In a `q`-central extension, `q • e₁` depends only on `π e₁`. -/
theorem IsQCentralExtension.q_smul_eq_of_apply_eq {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) {e₁ e₂ : E} (he : π e₁ = π e₂) :
    q • e₁ = q • e₂ :=
  q_smul_eq_of_apply_eq_of_ker_le_qCenter hπ.ker_le_qCenter he

private theorem ad_eval (x y : E) :
    LieDerivation.ad R E x y = ⁅x, y⁆ := by
  rw [← LieDerivation.coeFn_coe, LieDerivation.coe_ad_apply_eq_ad_apply]
  rfl

/-- The canonical Lie action of `L` on `E` by derivations associated to a central extension
`π : E →ₗ⁅R⁆ L`: for `g : L`, choosing `e_g : E` with `π e_g = g`, the action sends `e` to
`⁅e_g, e⁆` independently of the choice of lift `e_g`. -/
noncomputable def centralExtensionAct (π : E →ₗ⁅R⁆ L) (hsurj : Function.Surjective π)
    (hker : π.ker ≤ center R E) : L →ₗ⁅R⁆ LieDerivation R E E where
  toFun g := LieDerivation.ad R E (hsurj g).choose
  map_add' g₁ g₂ := by
    ext e
    simp only [LieDerivation.add_apply, ad_eval]
    have hsum : π ((hsurj g₁).choose + (hsurj g₂).choose) = g₁ + g₂ := by
      rw [map_add, (hsurj g₁).choose_spec, (hsurj g₂).choose_spec]
    rw [lie_eq_of_apply_eq_of_ker_le_center hker
      ((hsurj (g₁ + g₂)).choose_spec.trans hsum.symm) e, add_lie]
  map_smul' r g := by
    ext e
    simp only [RingHom.id_apply, LieDerivation.coe_smul, Pi.smul_apply, ad_eval]
    have hsmul : π (r • (hsurj g).choose) = r • g := by
      rw [map_smul, (hsurj g).choose_spec]
    rw [lie_eq_of_apply_eq_of_ker_le_center hker
      ((hsurj (r • g)).choose_spec.trans hsmul.symm) e, smul_lie]
  map_lie' {g₁ g₂} := by
    ext e
    have hlie : π ⁅(hsurj g₁).choose, (hsurj g₂).choose⁆ = ⁅g₁, g₂⁆ := by
      rw [LieHom.map_lie, (hsurj g₁).choose_spec, (hsurj g₂).choose_spec]
    rw [← LieHom.map_lie, ad_eval, ad_eval]
    exact lie_eq_of_apply_eq_of_ker_le_center hker
      ((hsurj ⁅g₁, g₂⁆).choose_spec.trans hlie.symm) e

/-- Evaluating `centralExtensionAct` using any lift `e_g` of `g` yields `⁅e_g, e⁆`, showing
independence of the choice of lift. -/
theorem centralExtensionAct_apply_of_eq (π : E →ₗ⁅R⁆ L) (hsurj : Function.Surjective π)
    (hker : π.ker ≤ center R E) {e_g : E} {g : L} (h : π e_g = g) (e : E) :
    centralExtensionAct π hsurj hker g e = ⁅e_g, e⁆ := by
  change LieDerivation.ad R E (hsurj g).choose e = ⁅e_g, e⁆
  rw [ad_eval]
  exact lie_eq_of_apply_eq_of_ker_le_center hker ((hsurj g).choose_spec.trans h.symm) e

@[simp, grind =]
theorem centralExtensionAct_apply_apply (π : E →ₗ⁅R⁆ L) (hsurj : Function.Surjective π)
    (hker : π.ker ≤ center R E) (e_g e : E) :
    centralExtensionAct π hsurj hker (π e_g) e = ⁅e_g, e⁆ :=
  centralExtensionAct_apply_of_eq π hsurj hker rfl e

/-- The central-extension action of `L` on `E` vanishes on `π.ker`. -/
theorem centralExtensionAct_apply_of_mem_ker (π : E →ₗ⁅R⁆ L) (hsurj : Function.Surjective π)
    (hker : π.ker ≤ center R E) (g : L) {k : E} (hk : k ∈ π.ker) :
    centralExtensionAct π hsurj hker g k = 0 := by
  obtain ⟨e_g, rfl⟩ := hsurj g
  rw [centralExtensionAct_apply_apply]
  exact hker hk e_g

section KerAct

variable {H : Type uH} [LieRing H] [LieAlgebra R H]

private theorem centralExtensionKerAct_term_eq_zero (π : E →ₗ⁅R⁆ L)
    (hsurj : Function.Surjective π) (hker : π.ker ≤ center R E)
    (i : H →ₗ⁅R⁆ E) (hi : Function.Injective i) (hrange : i.range = π.ker)
    (g : L) (h : H) (hmem : centralExtensionAct π hsurj hker g (i h) ∈ i.range) :
    (i.equivRangeOfInjective hi).symm ⟨centralExtensionAct π hsurj hker g (i h), hmem⟩ = 0 := by
  apply hi
  have hval : i ((i.equivRangeOfInjective hi).symm
      ⟨centralExtensionAct π hsurj hker g (i h), hmem⟩) =
      centralExtensionAct π hsurj hker g (i h) :=
    congrArg Subtype.val ((i.equivRangeOfInjective hi).apply_symm_apply _)
  have hh : i h ∈ π.ker := by
    rw [← LieIdeal.mem_toLieSubalgebra, ← hrange]
    exact i.mem_range_self h
  rw [hval, centralExtensionAct_apply_of_mem_ker π hsurj hker g hh, map_zero]

/-- For a central extension `0 → H --i--> E --π--> L → 0`, the induced Lie action of `L` on `H`
given by `g · h = i⁻¹([e_g, i(h)])` for any lift `e_g` of `g`. -/
noncomputable def centralExtensionKerAct (π : E →ₗ⁅R⁆ L) (hsurj : Function.Surjective π)
    (hker : π.ker ≤ center R E) (i : H →ₗ⁅R⁆ E) (hi : Function.Injective i)
    (hrange : i.range = π.ker) : L →ₗ⁅R⁆ LieDerivation R H H where
  toFun g :=
    { toFun := fun h ↦
        (i.equivRangeOfInjective hi).symm
          ⟨centralExtensionAct π hsurj hker g (i h), by
            have hh : i h ∈ π.ker := by
              rw [← LieIdeal.mem_toLieSubalgebra, ← hrange]
              exact i.mem_range_self h
            rw [centralExtensionAct_apply_of_mem_ker π hsurj hker g hh]
            exact i.range.zero_mem⟩
      map_add' := fun _ _ ↦ by
        simp only [centralExtensionKerAct_term_eq_zero π hsurj hker i hi hrange, add_zero]
      map_smul' := fun _ _ ↦ by
        simp only [centralExtensionKerAct_term_eq_zero π hsurj hker i hi hrange,
          RingHom.id_apply, smul_zero]
      leibniz' := fun _ _ ↦ by
        simp only [AddHom.coe_mk, LinearMap.coe_mk,
          centralExtensionKerAct_term_eq_zero π hsurj hker i hi hrange, lie_zero, sub_self] }
  map_add' _ _ := by
    ext h
    simp only [LieDerivation.add_apply, LieDerivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk,
      centralExtensionKerAct_term_eq_zero π hsurj hker i hi hrange, add_zero]
  map_smul' _ _ := by
    ext h
    simp only [RingHom.id_apply, LieDerivation.coe_smul, Pi.smul_apply, LieDerivation.mk_coe,
      LinearMap.coe_mk, AddHom.coe_mk,
      centralExtensionKerAct_term_eq_zero π hsurj hker i hi hrange, smul_zero]
  map_lie' {_ _} := by
    ext h
    simp only [LieDerivation.lie_apply, LieDerivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk,
      centralExtensionKerAct_term_eq_zero π hsurj hker i hi hrange, sub_self]

/-- The induced action of `L` on the kernel `H` satisfies `i (g · h) = ⁅e_g, i h⁆` for any lift
`e_g` of `g`. -/
theorem map_centralExtensionKerAct_of_eq (π : E →ₗ⁅R⁆ L) (hsurj : Function.Surjective π)
    (hker : π.ker ≤ center R E) (i : H →ₗ⁅R⁆ E) (hi : Function.Injective i)
    (hrange : i.range = π.ker) {e_g : E} {g : L} (hg : π e_g = g) (h : H) :
    i (centralExtensionKerAct π hsurj hker i hi hrange g h) = ⁅e_g, i h⁆ := by
  have hval : i (centralExtensionKerAct π hsurj hker i hi hrange g h) =
      centralExtensionAct π hsurj hker g (i h) :=
    congrArg Subtype.val ((i.equivRangeOfInjective hi).apply_symm_apply _)
  exact hval.trans (centralExtensionAct_apply_of_eq π hsurj hker hg (i h))

/-- Because `i.range = π.ker ≤ center R E`, the induced action of `L` on the kernel `H` of a
central extension is identically zero. -/
theorem centralExtensionKerAct_eq_zero (π : E →ₗ⁅R⁆ L) (hsurj : Function.Surjective π)
    (hker : π.ker ≤ center R E) (i : H →ₗ⁅R⁆ E) (hi : Function.Injective i)
    (hrange : i.range = π.ker) :
    centralExtensionKerAct π hsurj hker i hi hrange = 0 := by
  ext g h
  apply hi
  obtain ⟨e_g, rfl⟩ := hsurj g
  rw [map_centralExtensionKerAct_of_eq π hsurj hker i hi hrange rfl h]
  have hh : i h ∈ π.ker := by
    rw [← LieIdeal.mem_toLieSubalgebra, ← hrange]
    exact i.mem_range_self h
  rw [hker hh e_g, zero_apply, LieDerivation.zero_apply, map_zero]

end KerAct

end QCentralExtension

/-! ### 4. $q$-crossed modules, fixed-base morphisms, and correspondence with $q$-central
extensions -/

section QCrossed

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [LieRing M] [LieAlgebra R M]
variable {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- A crossed `L`-module `C : CrossedModule R M L` is a `q`-crossed `L`-module if every element of
its kernel ideal `C.kerIdeal` is annihilated by `q`. -/
def IsQCrossed (q : ℕ) (C : CrossedModule R M L) : Prop :=
  ∀ k ∈ C.kerIdeal, q • k = 0

@[simp, grind =]
theorem isQCrossed_iff (q : ℕ) (C : CrossedModule R M L) :
    IsQCrossed q C ↔ ∀ k ∈ C.kerIdeal, q • k = 0 :=
  Iff.rfl

/-- Every crossed module is a `0`-crossed module. -/
theorem isQCrossed_zero (C : CrossedModule R M L) : IsQCrossed 0 C :=
  fun k _ ↦ zero_smul ℕ k

/-- The kernel ideal of a `q`-crossed module is contained in `qCenter R q M`. -/
theorem IsQCrossed.kerIdeal_le_qCenter {q : ℕ} {C : CrossedModule R M L} (hC : IsQCrossed q C) :
    C.kerIdeal ≤ qCenter R q M :=
  fun k hk ↦ ⟨C.kerIdeal_le_center hk, hC k hk⟩

/-- The boundary map of a surjective `q`-crossed module is a `q`-central extension. -/
theorem IsQCrossed.isQCentralExtension_bdry {q : ℕ} {C : CrossedModule R M L}
    (hC : IsQCrossed q C) (hsurj : Function.Surjective C.bdry) :
    IsQCentralExtension q C.bdry :=
  ⟨hsurj, by rw [← C.kerIdeal_def]; exact hC.kerIdeal_le_qCenter⟩

end QCrossed

section FixedBaseHom

variable {R : Type uR} [CommRing R]
variable {L : Type uL} [LieRing L] [LieAlgebra R L]
variable {M₁ : Type uM₁} [LieRing M₁] [LieAlgebra R M₁]
variable {M₂ : Type uM₂} [LieRing M₂] [LieAlgebra R M₂]
variable {M₃ : Type uM₃} [LieRing M₃] [LieAlgebra R M₃]

/-- A morphism of (`q`-)crossed `L`-modules over a fixed base Lie algebra `L` is an
`L`-equivariant Lie algebra homomorphism `toLieHom : M₁ →ₗ⁅R⁆ M₂` commuting with the boundary
maps into `L`. -/
@[ext]
structure FixedBaseHom (C₁ : CrossedModule R M₁ L) (C₂ : CrossedModule R M₂ L) where
  /-- The underlying Lie algebra homomorphism `M₁ → M₂`. -/
  toLieHom : M₁ →ₗ⁅R⁆ M₂
  /-- Equivariance with respect to the `L`-actions: `φ(x · m) = x · φ(m)`. -/
  map_act : ∀ (x : L) (m : M₁), toLieHom (C₁.act x m) = C₂.act x (toLieHom m)
  /-- Compatibility with the boundary maps: `∂₂ ∘ φ = ∂₁`. -/
  bdry_comp : C₂.bdry.comp toLieHom = C₁.bdry

namespace FixedBaseHom

variable {C₁ : CrossedModule R M₁ L} {C₂ : CrossedModule R M₂ L} {C₃ : CrossedModule R M₃ L}

@[simp, grind =]
theorem bdry_apply (f : FixedBaseHom C₁ C₂) (m : M₁) :
    C₂.bdry (f.toLieHom m) = C₁.bdry m :=
  DFunLike.congr_fun f.bdry_comp m

/-- The identity morphism of crossed `L`-modules. -/
def id (C : CrossedModule R M₁ L) : FixedBaseHom C C where
  toLieHom := LieHom.id
  map_act _ _ := rfl
  bdry_comp := by ext m; rfl

@[simp, grind =]
theorem id_toLieHom (C : CrossedModule R M₁ L) : (id C).toLieHom = LieHom.id := by
  rfl

/-- Composition of morphisms of crossed `L`-modules. -/
def comp (g : FixedBaseHom C₂ C₃) (f : FixedBaseHom C₁ C₂) : FixedBaseHom C₁ C₃ where
  toLieHom := g.toLieHom.comp f.toLieHom
  map_act x m := by simp only [LieHom.comp_apply, f.map_act, g.map_act]
  bdry_comp := by
    ext m
    simp only [LieHom.comp_apply, g.bdry_apply, f.bdry_apply]

@[simp, grind =]
theorem comp_toLieHom (g : FixedBaseHom C₂ C₃) (f : FixedBaseHom C₁ C₂) :
    (g.comp f).toLieHom = g.toLieHom.comp f.toLieHom := by
  rfl

@[simp, grind =]
theorem id_comp (f : FixedBaseHom C₁ C₂) : (id C₂).comp f = f := by
  ext m; rfl

@[simp, grind =]
theorem comp_id (f : FixedBaseHom C₁ C₂) : f.comp (id C₁) = f := by
  ext m; rfl

/-- Composition of fixed-base morphisms is associative. -/
theorem comp_assoc {M₄ : Type*} [LieRing M₄] [LieAlgebra R M₄] {C₄ : CrossedModule R M₄ L}
    (h : FixedBaseHom C₃ C₄) (g : FixedBaseHom C₂ C₃) (f : FixedBaseHom C₁ C₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext m; rfl

/-- View a fixed-base morphism as a general `CrossedModule.Hom` with identity map on `L`. -/
def toCrossedModuleHom (f : FixedBaseHom C₁ C₂) : CrossedModule.Hom C₁ C₂ where
  toFunM := f.toLieHom
  toFunL := LieHom.id
  comm_bdry m := f.bdry_apply m
  comm_act x m := f.map_act x m

@[simp, grind =]
theorem toCrossedModuleHom_toFunM (f : FixedBaseHom C₁ C₂) :
    f.toCrossedModuleHom.toFunM = f.toLieHom := by
  rfl

@[simp, grind =]
theorem toCrossedModuleHom_toFunL (f : FixedBaseHom C₁ C₂) :
    f.toCrossedModuleHom.toFunL = LieHom.id := by
  rfl

end FixedBaseHom

end FixedBaseHom

section QCentralToCrossed

variable {R : Type uR} [CommRing R]
variable {E : Type uE} [LieRing E] [LieAlgebra R E]
variable {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- A `q`-central extension `π : E →ₗ⁅R⁆ L` defines a crossed `L`-module with boundary `π` and
derivation action `centralExtensionAct`. -/
noncomputable def IsQCentralExtension.toCrossedModule {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) : CrossedModule R E L where
  bdry := π
  act := centralExtensionAct π hπ.surjective hπ.ker_le_center
  bdry_act g e := by
    obtain ⟨e_g, rfl⟩ := hπ.surjective g
    rw [centralExtensionAct_apply_apply, LieHom.map_lie]
  act_bdry e₁ e₂ := centralExtensionAct_apply_apply π hπ.surjective hπ.ker_le_center e₁ e₂

@[simp, grind =]
theorem IsQCentralExtension.toCrossedModule_bdry {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) : hπ.toCrossedModule.bdry = π := by
  rfl

/-- Definitional identity for the action of `hπ.toCrossedModule`. -/
theorem IsQCentralExtension.toCrossedModule_act_def {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) :
    hπ.toCrossedModule.act = centralExtensionAct π hπ.surjective hπ.ker_le_center := by
  rfl

/-- Evaluating the action of `hπ.toCrossedModule` on any lift `e_g` of `g`. -/
theorem IsQCentralExtension.toCrossedModule_act_apply_of_eq {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) {e_g : E} {g : L} (hg : π e_g = g) (e : E) :
    hπ.toCrossedModule.act g e = ⁅e_g, e⁆ :=
  centralExtensionAct_apply_of_eq π hπ.surjective hπ.ker_le_center hg e

@[simp, grind =]
theorem IsQCentralExtension.toCrossedModule_act_apply_apply {q : ℕ} {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) (e_g e : E) :
    hπ.toCrossedModule.act (π e_g) e = ⁅e_g, e⁆ :=
  centralExtensionAct_apply_apply π hπ.surjective hπ.ker_le_center e_g e

/-- The crossed module associated to a `q`-central extension is a `q`-crossed module. -/
theorem isQCrossed_toCrossedModule {q : ℕ} {π : E →ₗ⁅R⁆ L} (hπ : IsQCentralExtension q π) :
    IsQCrossed q hπ.toCrossedModule :=
  fun _ hk ↦ hπ.q_smul_eq_zero_of_mem_ker
    (by rwa [hπ.toCrossedModule.kerIdeal_def, hπ.toCrossedModule_bdry] at hk)

end QCentralToCrossed

/-! ### 5. $q$-capability and strong $q$-capability -/

section Capability

private theorem exists_small_witness_of_equiv_quotient_qCenter
    {R : Type uR} [CommRing R] {q : ℕ}
    {L : Type uL} [LieRing L] [LieAlgebra R L]
    {M : Type uM} [LieRing M] [LieAlgebra R M]
    (e : L ≃ₗ⁅R⁆ M ⧸ qCenter R q M) :
    ∃ (M' : Type (max uR uL)) (_ : LieRing M') (_ : LieAlgebra R M'),
      (center R M = qCenter R q M → center R M' = qCenter R q M') ∧
        Nonempty (L ≃ₗ⁅R⁆ M' ⧸ qCenter R q M') := by
  let s : L → M := fun x ↦ ((qCenter R q M).surjective_mkQ (e x)).choose
  have hs : ∀ x : L, (qCenter R q M).mkQ (s x) = e x :=
    fun x ↦ ((qCenter R q M).surjective_mkQ (e x)).choose_spec
  let φ : FreeLieAlgebra R L →ₗ⁅R⁆ M := FreeLieAlgebra.lift R s
  let M' : Type (max uR uL) := FreeLieAlgebra R L ⧸ φ.ker
  let ψ : M' →ₗ⁅R⁆ M := φ.ker.liftQ φ le_rfl
  have hψ_inj : Function.Injective ψ := (LieIdeal.liftQ_injective_iff φ.ker φ le_rfl).mpr le_rfl
  have hψ_of : ∀ x : L, ψ (LieSubmodule.Quotient.mk (FreeLieAlgebra.of R x)) = s x := fun x ↦ by
    rw [LieIdeal.liftQ_apply]
    exact FreeLieAlgebra.lift_of_apply s x
  let π : M' →ₗ⁅R⁆ L := e.symm.toLieHom.comp ((qCenter R q M).mkQ.comp ψ)
  have hπ_surj : Function.Surjective π := by
    intro x
    refine ⟨LieSubmodule.Quotient.mk (FreeLieAlgebra.of R x), ?_⟩
    simp only [π, LieHom.comp_apply, LieEquiv.coe_toLieHom, hψ_of, hs, LieEquiv.symm_apply_apply]
  have hcenter_iff : ∀ y : M', y ∈ center R M' ↔ ψ y ∈ center R M := by
    intro y
    constructor
    · intro hy m
      let x : L := e.symm ((qCenter R q M).mkQ m)
      have hdiff : m - s x ∈ qCenter R q M := by
        rw [← LieIdeal.mkQ_eq_zero, map_sub, hs, LieEquiv.apply_symm_apply, sub_self]
      have h1 : ⁅m - s x, ψ y⁆ = 0 := by
        rw [← lie_skew, (qCenter_le_center R q M hdiff) (ψ y), neg_zero]
      have h2 : ⁅s x, ψ y⁆ = 0 := by
        rw [← hψ_of x, ← LieHom.map_lie, hy _, map_zero]
      have h3 : ⁅m, ψ y⁆ = ⁅m - s x, ψ y⁆ + ⁅s x, ψ y⁆ := by
        rw [sub_lie, sub_add_cancel]
      rw [h3, h1, h2, add_zero]
    · intro hy y'
      apply hψ_inj
      rw [LieHom.map_lie, hy (ψ y'), map_zero]
  have hqCenter_iff : ∀ y : M', y ∈ qCenter R q M' ↔ ψ y ∈ qCenter R q M := by
    intro y
    rw [mem_qCenter_iff_mem_center, mem_qCenter_iff_mem_center, hcenter_iff y]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro hq
      rw [← map_nsmul, hq, map_zero]
    · intro hq
      apply hψ_inj
      rw [map_nsmul, hq, map_zero]
  have hker : π.ker = qCenter R q M' := by
    ext y
    rw [LieHom.mem_ker, hqCenter_iff y]
    simp only [π, LieHom.comp_apply, LieEquiv.coe_toLieHom]
    rw [map_eq_zero_iff e.symm e.symm.injective, LieIdeal.mkQ_eq_zero]
  refine ⟨M', inferInstance, inferInstance, ?_, ?_⟩
  · intro hZ
    ext y
    rw [hcenter_iff y, hqCenter_iff y, hZ]
  · exact ⟨((quotientIdealEquivOfEq hker.symm).trans (π.quotKerEquivOfSurjective hπ_surj)).symm⟩

/-- A Lie algebra `L` over `R` is `q`-capable if there exists an `R`-Lie algebra `M` such that
`L ≃ₗ⁅R⁆ M ⧸ qCenter R q M`. -/
def IsQCapable (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L] [LieAlgebra R L] :
    Prop :=
  ∃ (M : Type (max uR uL)) (_ : LieRing M) (_ : LieAlgebra R M),
    Nonempty (L ≃ₗ⁅R⁆ M ⧸ qCenter R q M)

@[simp, grind =]
theorem isQCapable_iff (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] :
    IsQCapable R q L ↔
      ∃ (M : Type (max uR uL)) (_ : LieRing M) (_ : LieAlgebra R M),
        Nonempty (L ≃ₗ⁅R⁆ M ⧸ qCenter R q M) :=
  Iff.rfl

/-- A Lie algebra admitting a surjective homomorphism `π : M →ₗ⁅R⁆ L` (from a Lie algebra `M` in
any universe) whose kernel equals `qCenter R q M` is `q`-capable. -/
theorem isQCapable_of_surjective_ker_eq_qCenter {R : Type uR} [CommRing R] {q : ℕ}
    {M : Type uM} [LieRing M] [LieAlgebra R M] {L : Type uL} [LieRing L] [LieAlgebra R L]
    (π : M →ₗ⁅R⁆ L) (hsurj : Function.Surjective π) (hker : π.ker = qCenter R q M) :
    IsQCapable R q L := by
  let e : L ≃ₗ⁅R⁆ M ⧸ qCenter R q M :=
    ((quotientIdealEquivOfEq hker.symm).trans (π.quotKerEquivOfSurjective hsurj)).symm
  obtain ⟨M', instLR, instLA, _, he⟩ := exists_small_witness_of_equiv_quotient_qCenter e
  exact ⟨M', instLR, instLA, he⟩

/-- `q`-capability is invariant under Lie algebra equivalences (across arbitrary universes). -/
theorem isQCapable_congr {R : Type uR} [CommRing R] {q : ℕ}
    {L : Type uL} [LieRing L] [LieAlgebra R L] {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') : IsQCapable R q L ↔ IsQCapable R q L' := by
  constructor
  · rintro ⟨M, _, _, ⟨eM⟩⟩
    obtain ⟨M', instLR, instLA, _, he⟩ :=
      exists_small_witness_of_equiv_quotient_qCenter (e.symm.trans eM)
    exact ⟨M', instLR, instLA, he⟩
  · rintro ⟨M, _, _, ⟨eM⟩⟩
    obtain ⟨M', instLR, instLA, _, he⟩ :=
      exists_small_witness_of_equiv_quotient_qCenter (e.trans eM)
    exact ⟨M', instLR, instLA, he⟩

/-- Every Lie algebra with trivial `q`-center is `q`-capable. -/
theorem isQCapable_of_qCenter_eq_bot {R : Type uR} [CommRing R] {q : ℕ}
    {L : Type uL} [LieRing L] [LieAlgebra R L] (h : qCenter R q L = ⊥) :
    IsQCapable R q L :=
  isQCapable_of_surjective_ker_eq_qCenter (LieHom.id : L →ₗ⁅R⁆ L) Function.surjective_id
    (by rw [h]; ext x; simp)

/-- A Lie algebra `L` over `R` is strongly `q`-capable (i.e., `q`-capable in the sense of Ellis)
if there exists an `R`-Lie algebra `M` with `center R M = qCenter R q M` and
`L ≃ₗ⁅R⁆ M ⧸ center R M`. -/
def IsStronglyQCapable (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] : Prop :=
  ∃ (M : Type (max uR uL)) (_ : LieRing M) (_ : LieAlgebra R M),
    center R M = qCenter R q M ∧ Nonempty (L ≃ₗ⁅R⁆ M ⧸ center R M)

@[simp, grind =]
theorem isStronglyQCapable_iff (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] :
    IsStronglyQCapable R q L ↔
      ∃ (M : Type (max uR uL)) (_ : LieRing M) (_ : LieAlgebra R M),
        center R M = qCenter R q M ∧ Nonempty (L ≃ₗ⁅R⁆ M ⧸ center R M) :=
  Iff.rfl

/-- Every strongly `q`-capable Lie algebra is `q`-capable. -/
theorem IsStronglyQCapable.toIsQCapable {R : Type uR} [CommRing R] {q : ℕ}
    {L : Type uL} [LieRing L] [LieAlgebra R L] (h : IsStronglyQCapable R q L) :
    IsQCapable R q L := by
  rcases h with ⟨M, instLR, instLA, hZ, ⟨e⟩⟩
  exact ⟨M, instLR, instLA, ⟨e.trans (quotientIdealEquivOfEq hZ)⟩⟩

/-- Strong `q`-capability is invariant under Lie algebra equivalences (across arbitrary
universes). -/
theorem isStronglyQCapable_congr {R : Type uR} [CommRing R] {q : ℕ}
    {L : Type uL} [LieRing L] [LieAlgebra R L] {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') : IsStronglyQCapable R q L ↔ IsStronglyQCapable R q L' := by
  constructor
  · rintro ⟨M, _, _, hZ, ⟨eM⟩⟩
    obtain ⟨M', instLR, instLA, hZ', ⟨eM'⟩⟩ :=
      exists_small_witness_of_equiv_quotient_qCenter
        (e.symm.trans (eM.trans (quotientIdealEquivOfEq hZ)))
    have hZM' := hZ' hZ
    exact ⟨M', instLR, instLA, hZM', ⟨eM'.trans (quotientIdealEquivOfEq hZM'.symm)⟩⟩
  · rintro ⟨M, _, _, hZ, ⟨eM⟩⟩
    obtain ⟨M', instLR, instLA, hZ', ⟨eM'⟩⟩ :=
      exists_small_witness_of_equiv_quotient_qCenter
        (e.trans (eM.trans (quotientIdealEquivOfEq hZ)))
    have hZM' := hZ' hZ
    exact ⟨M', instLR, instLA, hZM', ⟨eM'.trans (quotientIdealEquivOfEq hZM'.symm)⟩⟩

/-- A Lie algebra admitting a surjective homomorphism `π : M →ₗ⁅R⁆ L` whose kernel equals
`center R M = qCenter R q M` is strongly `q`-capable. -/
theorem isStronglyQCapable_of_surjective_ker_eq_center {R : Type uR} [CommRing R] {q : ℕ}
    {M : Type uM} [LieRing M] [LieAlgebra R M] {L : Type uL} [LieRing L] [LieAlgebra R L]
    (π : M →ₗ⁅R⁆ L) (hsurj : Function.Surjective π)
    (hZ : center R M = qCenter R q M) (hker : π.ker = center R M) :
    IsStronglyQCapable R q L := by
  let e : L ≃ₗ⁅R⁆ M ⧸ qCenter R q M :=
    ((quotientIdealEquivOfEq (hker.trans hZ).symm).trans (π.quotKerEquivOfSurjective hsurj)).symm
  obtain ⟨M', instLR, instLA, hZ', ⟨eM'⟩⟩ := exists_small_witness_of_equiv_quotient_qCenter e
  have hZM' := hZ' hZ
  exact ⟨M', instLR, instLA, hZM', ⟨eM'.trans (quotientIdealEquivOfEq hZM'.symm)⟩⟩

/-- For `q = 0`, strong `0`-capability coincides with `0`-capability (ordinary capability). -/
theorem isStronglyQCapable_zero_iff (R : Type uR) [CommRing R] (L : Type uL)
    [LieRing L] [LieAlgebra R L] :
    IsStronglyQCapable R 0 L ↔ IsQCapable R 0 L := by
  refine ⟨IsStronglyQCapable.toIsQCapable, ?_⟩
  rintro ⟨M, instLR, instLA, ⟨e⟩⟩
  have hZ : center R M = qCenter R 0 M := (qCenter_zero R M).symm
  exact ⟨M, instLR, instLA, hZ, ⟨e.trans (quotientIdealEquivOfEq hZ.symm)⟩⟩

end Capability

/-! ### 6. Free Lie algebras and canonical free presentations -/

section FreeLiePresentation

/-- Equivalence of free Lie algebras induced by a bijection of generating types. -/
noncomputable def freeLieAlgebraEquivOfEquiv (R : Type uR) [CommRing R]
    {X : Type uX} {Y : Type*} (e : X ≃ Y) :
    FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R Y where
  toLieHom := FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ e)
  invFun := FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ e.symm)
  left_inv x := by
    have hcomp :
        (FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ e.symm)).comp
          (FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ e)) = LieHom.id :=
      FreeLieAlgebra.hom_ext fun a ↦ by simp
    exact DFunLike.congr_fun hcomp x
  right_inv y := by
    have hcomp :
        (FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ e)).comp
          (FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ e.symm)) = LieHom.id :=
      FreeLieAlgebra.hom_ext fun b ↦ by simp
    exact DFunLike.congr_fun hcomp y

@[simp, grind =]
theorem freeLieAlgebraEquivOfEquiv_of (R : Type uR) [CommRing R]
    {X : Type uX} {Y : Type*} (e : X ≃ Y) (x : X) :
    freeLieAlgebraEquivOfEquiv R e (FreeLieAlgebra.of R x) = FreeLieAlgebra.of R (e x) := by
  change FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ e) (FreeLieAlgebra.of R x) = _
  exact FreeLieAlgebra.lift_of_apply (FreeLieAlgebra.of R ∘ e) x

/-- An `R`-Lie algebra `F` is free (`IsFreeLieAlgebra R F`) if it is isomorphic as an `R`-Lie
algebra to `FreeLieAlgebra R X` for some generating type `X` in the universe of `F`. -/
class IsFreeLieAlgebra (R : Type uR) [CommRing R] (F : Type uF) [LieRing F] [LieAlgebra R F] :
    Prop where
  /-- Existence of a generating type `X` and an `R`-Lie algebra isomorphism
  `F ≃ₗ⁅R⁆ FreeLieAlgebra R X`. -/
  exists_equiv : ∃ (X : Type uF), Nonempty (F ≃ₗ⁅R⁆ FreeLieAlgebra R X)

/-- Every `FreeLieAlgebra R X` satisfies `IsFreeLieAlgebra R (FreeLieAlgebra R X)`. -/
instance instIsFreeLieAlgebraFreeLieAlgebra (R : Type uR) [CommRing R] (X : Type uX) :
    IsFreeLieAlgebra R (FreeLieAlgebra R X) where
  exists_equiv := ⟨ULift.{uR} X, ⟨freeLieAlgebraEquivOfEquiv R Equiv.ulift.symm⟩⟩

/-- Canonical free presentation `FreeLieAlgebra R L →ₗ⁅R⁆ L` sending each generator `of R x` to
`x`. -/
noncomputable def freePresentation (R : Type uR) [CommRing R] (L : Type uL)
    [LieRing L] [LieAlgebra R L] : FreeLieAlgebra R L →ₗ⁅R⁆ L :=
  FreeLieAlgebra.lift R id

/-- Definitional formula for `freePresentation R L`. -/
theorem freePresentation_def (R : Type uR) [CommRing R] (L : Type uL)
    [LieRing L] [LieAlgebra R L] :
    freePresentation R L = FreeLieAlgebra.lift R id := by
  rfl

@[simp, grind =]
theorem freePresentation_of (R : Type uR) [CommRing R] {L : Type uL}
    [LieRing L] [LieAlgebra R L] (x : L) :
    freePresentation R L (FreeLieAlgebra.of R x) = x :=
  FreeLieAlgebra.lift_of_apply id x

/-- The canonical free presentation `freePresentation R L` is surjective. -/
theorem surjective_freePresentation (R : Type uR) [CommRing R] (L : Type uL)
    [LieRing L] [LieAlgebra R L] :
    Function.Surjective (freePresentation R L) :=
  fun x ↦ ⟨FreeLieAlgebra.of R x, freePresentation_of R x⟩

end FreeLiePresentation

end Papers.arxiv_2306_01380
