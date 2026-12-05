module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Partial groupoid representations and a relation with the Birget-Rhodes
   expansion", arXiv:2304.00191, https://arxiv.org/abs/2304.00191. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Idempotent

/-!
# Partial Groupoid Representations

This module formalizes partial groupoid representations of a partial groupoid `𝒢` with finitely
many identities on a unital associative ring `A` (`arXiv:2304.00191`, Section 2.1), together with
their elementary structural properties and the commuting family of local idempotents
`ε(g) = π(g) π(g⁻¹)`.

## Main declarations

* `Papers.arxiv_2304_00191.IsPartialRep`: predicate characterizing partial groupoid
  representations `π : G → A`.
* `Papers.arxiv_2304_00191.PartialRep`: bundled partial groupoid representation equipped with
  `FunLike`.
* `Papers.arxiv_2304_00191.IsPartialRep.mul_dom`,
  `Papers.arxiv_2304_00191.IsPartialRep.ran_mul`,
  `Papers.arxiv_2304_00191.IsPartialRep.mul_eq_zero_of_not_comp`: domain/range absorption and
  vanishing on non-composable pairs.
* `Papers.arxiv_2304_00191.partialIdem`: the canonical element `ε(g) = π(g) π(g⁻¹)`.
* `Papers.arxiv_2304_00191.IsPartialRep.partialIdem_isIdempotentElem`,
  `Papers.arxiv_2304_00191.IsPartialRep.partialIdem_comm_of_ran_eq`: idempotence of `ε(g)` and
  commutativity of `ε(g)` and `ε(h)` whenever `r(g) = r(h)`.

## Source correspondence

* Definition 2.1 (`\label{defparrep}`, `main.tex:109-120`): `IsPartialRep`, `PartialRep`.
* Remark 2.2 (`\label{obs2}`, `main.tex:122-124`): `IsPartialRep.mul_dom`,
  `IsPartialRep.ran_mul`, `IsPartialRep.mul_eq_zero_of_not_comp`.
* Lemma 2.3 (`\label{lemma33}`, `main.tex:126-147`) and Equation (1):
  `partialIdem`, `IsPartialRep.partialIdem_isIdempotentElem`,
  `IsPartialRep.inv_mul_partialIdem_of_ran_eq`, `IsPartialRep.partialIdem_comm_of_ran_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_00191

open CategoryTheory PartialGroupoid

universe u v w

/-- A partial groupoid representation of a partial groupoid `𝒢` with finitely many identities on a
unital associative ring `A` is a map `π : G → A` such that:
1. `π g * π h * π (𝒢.inv h) = π (𝒢.mul g h hgh) * π (𝒢.inv h)` whenever `hgh : 𝒢.Comp g h`;
2. `π (𝒢.inv g) * π g * π h = π (𝒢.inv g) * π (𝒢.mul g h hgh)` whenever `hgh : 𝒢.Comp g h`;
3. `π g * π (𝒢.inv g) * π g = π g` for all `g : G`;
4. `∑ e : 𝒢.identities, π e.1 = 1` and `π e * π f = 0` for distinct identities `e ≠ f` in `𝒢`. -/
structure IsPartialRep {G : Type u} (𝒢 : PartialGroupoid G) [Fintype 𝒢.identities]
    {A : Type v} [Ring A] (π : G → A) : Prop where
  /-- Right partial multiplicativity: `π(g) π(h) π(h⁻¹) = π(gh) π(h⁻¹)` for `(g, h) ∈ 𝒢₂`. -/
  mul_comp_inv : ∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h),
    π g * π h * π (𝒢.inv h) = π (𝒢.mul g h hgh) * π (𝒢.inv h)
  /-- Left partial multiplicativity: `π(g⁻¹) π(g) π(h) = π(g⁻¹) π(gh)` for `(g, h) ∈ 𝒢₂`. -/
  inv_mul_comp : ∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h),
    π (𝒢.inv g) * π g * π h = π (𝒢.inv g) * π (𝒢.mul g h hgh)
  /-- Partial inverse regularity: `π(g) π(g⁻¹) π(g) = π(g)` for all `g ∈ G`. -/
  mul_inv_mul : ∀ g : G, π g * π (𝒢.inv g) * π g = π g
  /-- Partition of unity on identities: `∑ e ∈ 𝒢₀, π(e) = 1`. -/
  sum_identities : ∑ e : 𝒢.identities, π e.1 = 1
  /-- Orthogonality of distinct identities: `π(e) π(f) = 0` for `e, f ∈ 𝒢₀` with `e ≠ f`. -/
  mul_of_isIdentity_ne : ∀ ⦃e f : G⦄, 𝒢.IsIdentity e → 𝒢.IsIdentity f → e ≠ f → π e * π f = 0

/-- Bundled partial groupoid representation of `𝒢` on a unital associative ring `A`. -/
@[ext]
structure PartialRep {G : Type u} (𝒢 : PartialGroupoid G) [Fintype 𝒢.identities]
    (A : Type v) [Ring A] where
  /-- The underlying map `G → A`. -/
  toFun : G → A
  /-- Proof that `toFun` satisfies the partial representation axioms. -/
  isPartialRep' : IsPartialRep 𝒢 toFun

instance instFunLikePartialRep {G : Type u} {𝒢 : PartialGroupoid G} [Fintype 𝒢.identities]
    {A : Type v} [Ring A] : FunLike (PartialRep 𝒢 A) G A where
  coe π := π.toFun
  coe_injective _ _ h := PartialRep.ext h

@[simp]
lemma PartialRep.coe_mk {G : Type u} {𝒢 : PartialGroupoid G} [Fintype 𝒢.identities]
    {A : Type v} [Ring A] (f : G → A) (hf : IsPartialRep 𝒢 f) :
    ((⟨f, hf⟩ : PartialRep 𝒢 A) : G → A) = f := rfl

/-- Extract the `IsPartialRep` predicate from a bundled `PartialRep`. -/
lemma PartialRep.isPartialRep {G : Type u} {𝒢 : PartialGroupoid G} [Fintype 𝒢.identities]
    {A : Type v} [Ring A] (π : PartialRep 𝒢 A) : IsPartialRep 𝒢 π :=
  π.isPartialRep'

section Properties

variable {G : Type u} {𝒢 : PartialGroupoid G} [Fintype 𝒢.identities] {A : Type v} [Ring A]
variable {π : G → A}

/-- Right domain absorption: `π(g) π(d(g)) = π(g)`. -/
lemma IsPartialRep.mul_dom (hπ : IsPartialRep 𝒢 π) (g : G) :
    π g * π (𝒢.dom g) = π g := by
  have h1 := hπ.inv_mul_comp (𝒢.comp_inv_self g)
  rw [𝒢.inv_inv, 𝒢.mul_inv_self] at h1
  rw [← h1, hπ.mul_inv_mul g]

/-- Left range absorption: `π(r(g)) π(g) = π(g)`. -/
lemma IsPartialRep.ran_mul (hπ : IsPartialRep 𝒢 π) (g : G) :
    π (𝒢.ran g) * π g = π g := by
  have h1 := hπ.mul_comp_inv (𝒢.comp_self_inv g)
  rw [𝒢.inv_inv, 𝒢.mul_self_inv] at h1
  rw [← h1, hπ.mul_inv_mul g]

/-- Non-composable elements multiply to zero: if `(g, h) ∉ 𝒢₂`, then `π(g) π(h) = 0`. -/
lemma IsPartialRep.mul_eq_zero_of_not_comp (hπ : IsPartialRep 𝒢 π) {g h : G}
    (hgh : ¬ 𝒢.Comp g h) : π g * π h = 0 := by
  have hne : 𝒢.dom g ≠ 𝒢.ran h := fun heq ↦ hgh (𝒢.comp_iff_dom_eq_ran.mpr heq)
  have hzero : π (𝒢.dom g) * π (𝒢.ran h) = 0 :=
    hπ.mul_of_isIdentity_ne (𝒢.isIdentity_dom g) (𝒢.isIdentity_ran h) hne
  calc π g * π h
      = (π g * π (𝒢.dom g)) * (π (𝒢.ran h) * π h) := by rw [hπ.mul_dom, hπ.ran_mul]
    _ = π g * (π (𝒢.dom g) * π (𝒢.ran h)) * π h := by simp only [_root_.mul_assoc]
    _ = 0 := by rw [hzero, mul_zero, zero_mul]

/-- Every identity `e ∈ 𝒢₀` is mapped by `π` to an idempotent in `A`. -/
lemma IsPartialRep.isIdempotentElem_of_isIdentity (hπ : IsPartialRep 𝒢 π) {e : G}
    (he : 𝒢.IsIdentity e) : IsIdempotentElem (π e) := by
  change π e * π e = π e
  conv_lhs => rhs; rw [← 𝒢.dom_eq_of_isIdentity he]
  exact hπ.mul_dom e

/-- Post-composing a partial representation with a unital ring homomorphism yields a partial
representation. -/
lemma IsPartialRep.ringHom_comp (hπ : IsPartialRep 𝒢 π) {B : Type w} [Ring B] (φ : A →+* B) :
    IsPartialRep 𝒢 (φ ∘ π) where
  mul_comp_inv g h hgh := by
    simp only [Function.comp_apply, ← map_mul, hπ.mul_comp_inv hgh]
  inv_mul_comp g h hgh := by
    simp only [Function.comp_apply, ← map_mul, hπ.inv_mul_comp hgh]
  mul_inv_mul g := by
    simp only [Function.comp_apply, ← map_mul, hπ.mul_inv_mul g]
  sum_identities := by
    simp only [Function.comp_apply, ← map_sum, hπ.sum_identities, map_one]
  mul_of_isIdentity_ne e f he hf hne := by
    simp only [Function.comp_apply, ← map_mul, hπ.mul_of_isIdentity_ne he hf hne, map_zero]

/-- The local idempotent `ε(g) = π(g) π(g⁻¹)` attached to `g : G`. -/
@[expose] noncomputable def partialIdem (𝒢 : PartialGroupoid G) (π : G → A) (g : G) : A :=
  π g * π (𝒢.inv g)

lemma partialIdem_def (𝒢 : PartialGroupoid G) (π : G → A) (g : G) :
    partialIdem 𝒢 π g = π g * π (𝒢.inv g) := rfl

/-- For every `g : G`, `ε(g) = π(g) π(g⁻¹)` is an idempotent in `A`. -/
lemma IsPartialRep.partialIdem_isIdempotentElem (hπ : IsPartialRep 𝒢 π) (g : G) :
    IsIdempotentElem (partialIdem 𝒢 π g) := by
  change (π g * π (𝒢.inv g)) * (π g * π (𝒢.inv g)) = π g * π (𝒢.inv g)
  calc (π g * π (𝒢.inv g)) * (π g * π (𝒢.inv g))
      = (π g * π (𝒢.inv g) * π g) * π (𝒢.inv g) := by simp only [_root_.mul_assoc]
    _ = π g * π (𝒢.inv g) := by rw [hπ.mul_inv_mul g]

/-- For an identity `e ∈ 𝒢₀`, `ε(e) = π(e)`. -/
lemma IsPartialRep.partialIdem_of_isIdentity (hπ : IsPartialRep 𝒢 π) {e : G}
    (he : 𝒢.IsIdentity e) : partialIdem 𝒢 π e = π e := by
  rw [partialIdem_def, 𝒢.inv_eq_of_isIdentity he]
  exact hπ.isIdempotentElem_of_isIdentity he

/-- Left absorption of `π(r(g))` into `ε(g)`: `π(r(g)) ε(g) = ε(g)`. -/
lemma IsPartialRep.ran_mul_partialIdem (hπ : IsPartialRep 𝒢 π) (g : G) :
    π (𝒢.ran g) * partialIdem 𝒢 π g = partialIdem 𝒢 π g := by
  rw [partialIdem_def, ← _root_.mul_assoc, hπ.ran_mul g]

/-- Right absorption of `π(r(g))` into `ε(g)`: `ε(g) π(r(g)) = ε(g)`. -/
lemma IsPartialRep.partialIdem_mul_ran (hπ : IsPartialRep 𝒢 π) (g : G) :
    partialIdem 𝒢 π g * π (𝒢.ran g) = partialIdem 𝒢 π g := by
  rw [partialIdem_def, _root_.mul_assoc, ← 𝒢.dom_inv g, hπ.mul_dom (𝒢.inv g)]

private lemma inv_mul_eq_mul_inv (𝒢 : PartialGroupoid G) {g h : G}
    (hcomp : 𝒢.Comp (𝒢.inv h) g) (hcomp_gh : 𝒢.Comp (𝒢.inv g) h) :
    𝒢.inv (𝒢.mul (𝒢.inv h) g hcomp) = 𝒢.mul (𝒢.inv g) h hcomp_gh := by
  refine (𝒢.inv_mul hcomp).trans ?_
  congr 1
  exact 𝒢.inv_inv h

private lemma mul_inv_right_eq_inv (𝒢 : PartialGroupoid G) {g h : G} (hr : 𝒢.ran g = 𝒢.ran h)
    (hcomp : 𝒢.Comp (𝒢.inv h) g) (hcomp2 : 𝒢.Comp (𝒢.mul (𝒢.inv h) g hcomp) (𝒢.inv g)) :
    𝒢.mul (𝒢.mul (𝒢.inv h) g hcomp) (𝒢.inv g) hcomp2 = 𝒢.inv h := by
  apply Option.some.inj
  have hb : (𝒢.mul? (𝒢.inv h) g).bind (𝒢.mul? · (𝒢.inv g)) =
      some (𝒢.mul (𝒢.mul (𝒢.inv h) g hcomp) (𝒢.inv g) hcomp2) := by
    rw [𝒢.mul?_eq_some hcomp, Option.bind_some, 𝒢.mul?_eq_some hcomp2]
  rw [← hb, ← 𝒢.mul?_assoc (𝒢.inv h) g (𝒢.inv g), 𝒢.mul?_self_inv g, Option.bind_some,
    hr, ← 𝒢.dom_inv h, 𝒢.mul?_dom]

private lemma mul_mul_inv_eq_self (𝒢 : PartialGroupoid G) {g h : G} (hr : 𝒢.ran g = 𝒢.ran h)
    (hcomp : 𝒢.Comp (𝒢.inv h) g) (hcompx : 𝒢.Comp h (𝒢.mul (𝒢.inv h) g hcomp)) :
    𝒢.mul h (𝒢.mul (𝒢.inv h) g hcomp) hcompx = g := by
  apply Option.some.inj
  have hb : (𝒢.mul? (𝒢.inv h) g).bind (𝒢.mul? h ·) =
      some (𝒢.mul h (𝒢.mul (𝒢.inv h) g hcomp) hcompx) := by
    rw [𝒢.mul?_eq_some hcomp, Option.bind_some, 𝒢.mul?_eq_some hcompx]
  rw [← hb, 𝒢.mul?_assoc h (𝒢.inv h) g, 𝒢.mul?_self_inv h, Option.bind_some, ← hr, 𝒢.mul?_ran]

/-- Intertwining identity for local idempotents: whenever `r(g) = r(h)`,
`π(h⁻¹) ε(g) = ε(h⁻¹ g) π(h⁻¹)`. -/
lemma IsPartialRep.inv_mul_partialIdem_of_ran_eq (hπ : IsPartialRep 𝒢 π) {g h : G}
    (hr : 𝒢.ran g = 𝒢.ran h) :
    let hcomp : 𝒢.Comp (𝒢.inv h) g := 𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_inv, hr])
    π (𝒢.inv h) * partialIdem 𝒢 π g =
      partialIdem 𝒢 π (𝒢.mul (𝒢.inv h) g hcomp) * π (𝒢.inv h) := by
  intro hcomp
  let x := 𝒢.mul (𝒢.inv h) g hcomp
  have hcomp2 : 𝒢.Comp x (𝒢.inv g) :=
    𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_mul hcomp, 𝒢.ran_inv])
  have hprod2 : 𝒢.mul x (𝒢.inv g) hcomp2 = 𝒢.inv h :=
    mul_inv_right_eq_inv 𝒢 hr hcomp hcomp2
  have step1 : π (𝒢.inv h) * π g * π (𝒢.inv g) = π x * π (𝒢.inv g) :=
    hπ.mul_comp_inv hcomp
  have step2 : π (𝒢.inv x) * π x * π (𝒢.inv g) = π (𝒢.inv x) * π (𝒢.inv h) := by
    have h2 := hπ.inv_mul_comp hcomp2
    rwa [hprod2] at h2
  calc π (𝒢.inv h) * partialIdem 𝒢 π g
      = π (𝒢.inv h) * π g * π (𝒢.inv g) := by rw [partialIdem_def, _root_.mul_assoc]
    _ = π x * π (𝒢.inv g) := step1
    _ = (π x * π (𝒢.inv x) * π x) * π (𝒢.inv g) := by rw [hπ.mul_inv_mul x]
    _ = π x * (π (𝒢.inv x) * π x * π (𝒢.inv g)) := by simp only [_root_.mul_assoc]
    _ = π x * (π (𝒢.inv x) * π (𝒢.inv h)) := by rw [step2]
    _ = partialIdem 𝒢 π x * π (𝒢.inv h) := by rw [partialIdem_def, _root_.mul_assoc]

/-- Commutativity of local idempotents on the same range fiber: if `r(g) = r(h)`, then
`ε(g) ε(h) = ε(h) ε(g)`. -/
lemma IsPartialRep.partialIdem_comm_of_ran_eq (hπ : IsPartialRep 𝒢 π) {g h : G}
    (hr : 𝒢.ran g = 𝒢.ran h) :
    partialIdem 𝒢 π g * partialIdem 𝒢 π h = partialIdem 𝒢 π h * partialIdem 𝒢 π g := by
  have hcomp : 𝒢.Comp (𝒢.inv h) g := 𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_inv, hr])
  let x := 𝒢.mul (𝒢.inv h) g hcomp
  have hcomp_gh : 𝒢.Comp (𝒢.inv g) h := by
    have hc := (𝒢.comp_inv_iff).mpr hcomp
    rwa [𝒢.inv_inv] at hc
  have hinvx : 𝒢.inv x = 𝒢.mul (𝒢.inv g) h hcomp_gh :=
    inv_mul_eq_mul_inv 𝒢 hcomp hcomp_gh
  have hcompx : 𝒢.Comp h x :=
    𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.ran_mul hcomp, 𝒢.ran_inv])
  have hprodx : 𝒢.mul h x hcompx = g :=
    mul_mul_inv_eq_self 𝒢 hr hcomp hcompx
  have h1 : π h * π x * π (𝒢.inv x) = π g * π (𝒢.inv x) := by
    have h1' := hπ.mul_comp_inv hcompx
    rwa [hprodx] at h1'
  have hcomp_g_invx : 𝒢.Comp g (𝒢.inv x) :=
    𝒢.comp_iff_dom_eq_ran.mpr (by rw [hinvx, 𝒢.ran_mul hcomp_gh, 𝒢.ran_inv])
  have hprod_g_invx : 𝒢.mul g (𝒢.inv x) hcomp_g_invx = h := by
    apply Option.some.inj
    have hb : (𝒢.mul? (𝒢.inv g) h).bind (𝒢.mul? g ·) =
        some (𝒢.mul g (𝒢.inv x) hcomp_g_invx) := by
      rw [𝒢.mul?_eq_some hcomp_gh, Option.bind_some, ← hinvx, 𝒢.mul?_eq_some hcomp_g_invx]
    rw [← hb, 𝒢.mul?_assoc g (𝒢.inv g) h, 𝒢.mul?_self_inv g, Option.bind_some, hr, 𝒢.mul?_ran]
  have h3 : π g * π (𝒢.inv g) * π h = π g * π (𝒢.inv x) := by
    have h3' := hπ.inv_mul_comp hcomp_gh
    rw [𝒢.inv_inv, ← hinvx] at h3'
    exact h3'
  symm
  calc partialIdem 𝒢 π h * partialIdem 𝒢 π g
      = π h * (π (𝒢.inv h) * partialIdem 𝒢 π g) := by rw [partialIdem_def, _root_.mul_assoc]
    _ = π h * (partialIdem 𝒢 π x * π (𝒢.inv h)) := by
        rw [hπ.inv_mul_partialIdem_of_ran_eq hr]
    _ = (π h * π x * π (𝒢.inv x)) * π (𝒢.inv h) := by
        rw [partialIdem_def]
        simp only [_root_.mul_assoc]
    _ = (π g * π (𝒢.inv x)) * π (𝒢.inv h) := by rw [h1]
    _ = (π g * π (𝒢.inv g) * π h) * π (𝒢.inv h) := by rw [← h3]
    _ = partialIdem 𝒢 π g * partialIdem 𝒢 π h := by
        rw [partialIdem_def, partialIdem_def]
        simp only [_root_.mul_assoc]

/-- Intertwining from the left when `d(g) = r(h)`: `π(g) ε(h) = ε(gh) π(g)`. -/
lemma IsPartialRep.mul_partialIdem_of_dom_eq_ran (hπ : IsPartialRep 𝒢 π) {g h : G}
    (hdr : 𝒢.dom g = 𝒢.ran h) :
    let hgh : 𝒢.Comp g h := 𝒢.comp_iff_dom_eq_ran.mpr hdr
    π g * partialIdem 𝒢 π h = partialIdem 𝒢 π (𝒢.mul g h hgh) * π g := by
  intro hgh
  have hr : 𝒢.ran h = 𝒢.ran (𝒢.inv g) := by rw [𝒢.ran_inv, hdr]
  have h1 := hπ.inv_mul_partialIdem_of_ran_eq hr
  have hinv_g : 𝒢.inv (𝒢.inv g) = g := 𝒢.inv_inv g
  have hmul_eq : 𝒢.mul (𝒢.inv (𝒢.inv g)) h
      (𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_inv, hr])) = 𝒢.mul g h hgh := by
    congr 1
  calc π g * partialIdem 𝒢 π h
      = π (𝒢.inv (𝒢.inv g)) * partialIdem 𝒢 π h := by rw [hinv_g]
    _ = partialIdem 𝒢 π (𝒢.mul (𝒢.inv (𝒢.inv g)) h _) * π (𝒢.inv (𝒢.inv g)) := h1
    _ = partialIdem 𝒢 π (𝒢.mul g h hgh) * π g := by rw [hmul_eq, hinv_g]

/-- Vanishing from the left when `d(g) ≠ r(h)`: `π(g) ε(h) = 0`. -/
lemma IsPartialRep.mul_partialIdem_eq_zero_of_dom_ne_ran (hπ : IsPartialRep 𝒢 π) {g h : G}
    (hdr : 𝒢.dom g ≠ 𝒢.ran h) :
    π g * partialIdem 𝒢 π h = 0 := by
  have hnc : ¬ 𝒢.Comp g h := fun hc ↦ hdr (𝒢.comp_iff_dom_eq_ran.mp hc)
  rw [partialIdem_def, ← _root_.mul_assoc, hπ.mul_eq_zero_of_not_comp hnc, zero_mul]

/-- Intertwining from the right when `r(g) = r(h)`: `ε(h) π(g) = π(g) ε(g⁻¹ h)`. -/
lemma IsPartialRep.partialIdem_mul_of_ran_eq (hπ : IsPartialRep 𝒢 π) {g h : G}
    (hr : 𝒢.ran g = 𝒢.ran h) :
    let hgh : 𝒢.Comp (𝒢.inv g) h := 𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_inv, hr])
    partialIdem 𝒢 π h * π g = π g * partialIdem 𝒢 π (𝒢.mul (𝒢.inv g) h hgh) := by
  intro hgh
  have hdr : 𝒢.dom g = 𝒢.ran (𝒢.mul (𝒢.inv g) h hgh) := by
    rw [𝒢.ran_mul hgh, 𝒢.ran_inv]
  have hleft := hπ.mul_partialIdem_of_dom_eq_ran hdr
  have hprod : 𝒢.mul g (𝒢.mul (𝒢.inv g) h hgh) (𝒢.comp_iff_dom_eq_ran.mpr hdr) = h := by
    apply Option.some.inj
    have hb : (𝒢.mul? (𝒢.inv g) h).bind (𝒢.mul? g ·) =
        some (𝒢.mul g (𝒢.mul (𝒢.inv g) h hgh) (𝒢.comp_iff_dom_eq_ran.mpr hdr)) := by
      rw [𝒢.mul?_eq_some hgh, Option.bind_some, 𝒢.mul?_eq_some]
    rw [← hb, 𝒢.mul?_assoc g (𝒢.inv g) h, 𝒢.mul?_self_inv g, Option.bind_some, hr, 𝒢.mul?_ran]
  dsimp only at hleft
  rw [hprod] at hleft
  exact hleft.symm

/-- Vanishing from the right when `r(g) ≠ r(h)`: `ε(h) π(g) = 0`. -/
lemma IsPartialRep.partialIdem_mul_eq_zero_of_ran_ne (hπ : IsPartialRep 𝒢 π) {g h : G}
    (hr : 𝒢.ran g ≠ 𝒢.ran h) :
    partialIdem 𝒢 π h * π g = 0 := by
  have hnc : ¬ 𝒢.Comp (𝒢.inv h) g := fun hc ↦
    hr ((𝒢.dom_inv h).symm.trans (𝒢.comp_iff_dom_eq_ran.mp hc)).symm
  rw [partialIdem_def, _root_.mul_assoc, hπ.mul_eq_zero_of_not_comp hnc, mul_zero]

end Properties

end Papers.arxiv_2304_00191
