module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangyong Lee, "The rational hull of
   modules", arXiv:2309.12621, https://arxiv.org/abs/2309.12621v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.MaximalQuotient.RationalHull
public import PaperLib.RingTheory.OreLocalization.ConductorIdeal
public import Mathlib.RingTheory.Ideal.Int

import PaperLib.Algebra.Module.BaerInjective
import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.Ideal.NatInt
import TauCeti.Algebra.Module.Injective.Basic

/-!
# Direct Sums of Rational Hulls: Internal Helpers and Counterexamples

Auxiliary infrastructure for `Papers.arxiv-2309.12621.DirectSum`, providing the internal
rational-hull density equivalence (`rationalHullEquivOfDense`), the right `ℤ`-module helpers, and
the two infinite non-Noetherian sharpness examples from Section 3 (`Remark 3.3` and
`Example 3.7(i)-(ii)`) of Gangyong Lee, *The rational hull of modules* (`arXiv:2309.12621`).

## Main declarations

- `Ring.CoordModule`: coordinate right $R$-module on carrier $A$ via `eval : Λ → R →+* A`.
- `Ring.cofiniteConstSubring`, `Ring.not_isRightNoetherianRing_cofiniteConstSubring`,
  `Ring.CofiniteZModTwoCoord`, `Ring.injective_cofiniteZModTwoCoord`,
  `Ring.isRationallyComplete_cofiniteZModTwoCoord`,
  `Ring.isRelDense_range_rationalHullEmbed_cofiniteZModTwoCoord`,
  `Ring.cofiniteZModTwoSumToPi`, `Ring.rationalHullCofiniteZModTwoSumEquivPi`,
  `Ring.not_surjective_cofiniteZModTwoSumToPi`,
  `Ring.not_isRationallyComplete_dfinsupp_cofiniteZModTwoCoord`,
  `Ring.isEmpty_rationalHull_dfinsupp_cofiniteZModTwoCoord_equiv`: Example 3.7(i) over
  $\langle \bigoplus_{k \in \Lambda} \mathbb{Z}_2, 1 \rangle \le \prod_{k \in \Lambda}
  \mathbb{Z}_2$.
- `Ring.eventuallyConstIntSubring`, `Ring.not_isRightNoetherianRing_eventuallyConstIntSubring`,
  `Ring.EventuallyConstIntCoord`, `Ring.EventuallyConstRatCoord`,
  `Ring.injective_eventuallyConstRatCoord`, `Ring.eventuallyConstIntToRatCoord`,
  `Ring.rationalHullEventuallyConstIntCoordEquiv`,
  `Ring.isRelDense_range_rationalHullEmbed_eventuallyConstIntCoord`,
  `Ring.eventuallyConstIntSubringToPiRat`, `Ring.eventuallyConstIntSumToPiRat`,
  `Ring.rationalHullEventuallyConstIntSumEquivPiRat`, `Ring.eventuallyConstRatSumToPiRat`,
  `Ring.not_surjective_eventuallyConstRatSumToPiRat`,
  `Ring.not_isRationallyComplete_dfinsupp_eventuallyConstRatCoord`,
  `Ring.isEmpty_rationalHull_dfinsupp_eventuallyConstIntCoord_equiv`: Example 3.7(ii) over the
  eventually-constant subring of $\prod_{k \in \Lambda} \mathbb{Z}$.

## Source correspondence

- `main.tex`, Section 3, Remark 3.3 (lines 453–455) and
  Example 3.7 (`\label{sumexam}`, lines 502–509).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12621

open PaperLib

universe u v w

/-! ### 1. Shared Internal Comparison & `ℤᵐᵒᵖ` Helpers -/

section InternalHelpers

theorem isRelDense_of_isEssential_range {A : Type*} [Semiring A]
    {P M F : Type*} [AddCommMonoid P] [Module A P] [AddCommGroup M] [Module A M]
    [AddCommGroup F] [Module A F] {N : Submodule A P} (hN : N.IsRelDense M)
    {g : M →ₗ[A] F} (hg : Function.Injective g)
    (hess : TauCeti.IsEssential (LinearMap.range g)) : N.IsRelDense F := by
  rw [Submodule.isRelDense_iff] at hN ⊢
  intro p y hy
  obtain ⟨b, ⟨m, hm⟩, hby0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hess y hy
  obtain ⟨a, habp, ham0⟩ := hN (b • p) m fun h0 ↦ hby0 (by rw [← hm, h0, map_zero])
  refine ⟨a * b, by rwa [mul_smul], fun h0 ↦ ham0 (hg ?_)⟩
  rw [mul_smul, ← hm, ← map_smul] at h0
  exact h0.trans (map_zero g).symm

/-- Canonical $A$-linear equivalence $\widetilde{E}(M) \simeq_A F$ induced by an injective
$A$-linear map `g : M →ₗ[A] F` with dense image into a rationally complete $A$-module `F`. -/
noncomputable def rationalHullEquivOfDense {A : Type u} [Ring A]
    {M F : Type v} [AddCommGroup M] [Module A M] [AddCommGroup F] [Module A F] [Small.{v} A]
    [Module.IsRationallyComplete A F] {g : M →ₗ[A] F} (hg : Function.Injective g)
    (hden : (LinearMap.range g).IsDenseSubmodule) : Module.RationalHull A M ≃ₗ[A] F := by
  let j := Module.rationalHullEmbed A M
  have hj_inj := Module.rationalHullEmbed_injective A M
  have hj_denF : (LinearMap.range j).IsRelDense F := isRelDense_of_isEssential_range
    ((Submodule.isDenseSubmodule_iff_isRelDense_self.mp
      (Module.isDenseSubmodule_range_rationalHullEmbed A M)).of_injective_right hj_inj)
    hg hden.isEssential
  let e₀ : M ≃ₗ[A] LinearMap.range j := LinearEquiv.ofInjective j hj_inj
  let φ := hj_denF.extensionOfIsRationallyComplete (g ∘ₗ (e₀.symm : LinearMap.range j →ₗ[A] M))
  have hφj : φ ∘ₗ j = g := by
    ext m
    have heval := hj_denF.extensionOfIsRationallyComplete_apply_coe
      (g ∘ₗ (e₀.symm : LinearMap.range j →ₗ[A] M)) (e₀ m)
    change φ (j m) = g m
    rw [show j m = (e₀ m).1 from rfl, heval, LinearMap.comp_apply, LinearEquiv.coe_coe,
      e₀.symm_apply_apply]
  have hφ_inj : Function.Injective φ :=
    (Module.isEssential_range_rationalHullEmbed A M).injective_of_injective_comp (hφj.symm ▸ hg)
  have hrange_le : LinearMap.range g ≤ LinearMap.range φ := by
    rintro _ ⟨m, rfl⟩
    exact ⟨j m, LinearMap.congr_fun hφj m⟩
  exact LinearEquiv.ofBijective φ ⟨hφ_inj,
    Module.IsRationallyComplete.surjective_of_isDenseSubmodule_range φ hφ_inj (hden.mono hrange_le)⟩

theorem rationalHullEquivOfDense_apply_rationalHullEmbed {A : Type u} [Ring A]
    {M F : Type v} [AddCommGroup M] [Module A M] [AddCommGroup F] [Module A F] [Small.{v} A]
    [Module.IsRationallyComplete A F] {g : M →ₗ[A] F} (hg : Function.Injective g)
    (hden : (LinearMap.range g).IsDenseSubmodule) (m : M) :
    rationalHullEquivOfDense hg hden (Module.rationalHullEmbed A M m) = g m := by
  let j := Module.rationalHullEmbed A M
  have hj_inj := Module.rationalHullEmbed_injective A M
  have hj_denF : (LinearMap.range j).IsRelDense F := isRelDense_of_isEssential_range
    ((Submodule.isDenseSubmodule_iff_isRelDense_self.mp
      (Module.isDenseSubmodule_range_rationalHullEmbed A M)).of_injective_right hj_inj)
    hg hden.isEssential
  let e₀ : M ≃ₗ[A] LinearMap.range j := LinearEquiv.ofInjective j hj_inj
  change hj_denF.extensionOfIsRationallyComplete
    (g ∘ₗ (e₀.symm : LinearMap.range j →ₗ[A] M)) (e₀ m).1 = g m
  rw [hj_denF.extensionOfIsRationallyComplete_apply_coe, LinearMap.comp_apply,
    LinearEquiv.coe_coe, e₀.symm_apply_apply]

theorem op_int_smul_eq_zsmul {X : Type*} [AddCommGroup X] [Module ℤᵐᵒᵖ X]
    (n : ℤ) (x : X) : MulOpposite.op n • x = n • x := by
  let φ : ℤ →+ X :=
    { toFun := fun k ↦ MulOpposite.op k • x
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [MulOpposite.op_add, add_smul] }
  have h : φ (n • (1 : ℤ)) = n • φ 1 := φ.map_zsmul n 1
  rw [zsmul_one] at h
  change MulOpposite.op n • x = n • (MulOpposite.op (1 : ℤ) • x) at h
  rwa [MulOpposite.op_one, one_smul] at h

/-- Upgrade an additive group equivalence between right `ℤ`-modules to a `ℤᵐᵒᵖ`-linear
equivalence. -/
def addEquivToIntOpLinearEquiv {X Y : Type*} [AddCommGroup X] [Module ℤᵐᵒᵖ X]
    [AddCommGroup Y] [Module ℤᵐᵒᵖ Y] (e : X ≃+ Y) : X ≃ₗ[ℤᵐᵒᵖ] Y :=
  { e with
    map_smul' := fun r x ↦ by
      obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
      change e (MulOpposite.op n • x) = MulOpposite.op n • e x
      rw [op_int_smul_eq_zsmul, op_int_smul_eq_zsmul, map_zsmul] }

theorem isRationallyComplete_intOp_of_int {M : Type v} [AddCommGroup M] [Module ℤᵐᵒᵖ M]
    (hM : Module.IsRationallyComplete ℤ M) : Module.IsRationallyComplete ℤᵐᵒᵖ M := by
  rw [Module.isRationallyComplete_iff] at hM ⊢
  intro F _ _ g hg hden
  let gZ : M →ₗ[ℤ] F :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun n m ↦ by
        rw [RingHom.id_apply, ← op_int_smul_eq_zsmul, ← op_int_smul_eq_zsmul, g.map_smul] }
  refine hM gZ hg (Submodule.isDenseSubmodule_iff.mpr fun x y hy ↦ ?_)
  obtain ⟨r, hr1, hr2⟩ := Submodule.isDenseSubmodule_iff.mp hden x y hy
  obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
  exact ⟨n, by rwa [← op_int_smul_eq_zsmul], by rwa [← op_int_smul_eq_zsmul]⟩

end InternalHelpers

/-! ### 2. Infinite Non-Noetherian Sharpness Witnesses (Remark 3.3 & Example 3.7) -/

section NonNoetherianCounterexamples

/-- Coordinate right $R$-module on carrier $A$ at index $k \in \Lambda$ induced by ring
homomorphisms `eval : Λ → R →+* A`, with right action `op r • ⟨x⟩ = ⟨x * eval k r⟩`. -/
@[ext]
structure Ring.CoordModule.{u₁, u₂, u₃, u₄} {Λ : Type u₃} {R : Type u₄} [NonAssocSemiring R]
    (A : Type u₂) [NonAssocSemiring A] (eval : Λ → R →+* A) (_k : Λ) : Type (max u₁ u₂) where
  /-- Underlying value in `A` at coordinate `k`. -/
  val : A

/-- Additive commutative group structure on `Ring.CoordModule A eval k`. -/
scoped instance Ring.CoordModule.instAddCommGroup.{u₁, u₂, u₃, u₄} {Λ : Type u₃} {R : Type u₄}
    [Ring R] {A : Type u₂} [Ring A] (eval : Λ → R →+* A) (k : Λ) :
    AddCommGroup (Ring.CoordModule.{u₁, u₂, u₃, u₄} A eval k) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := Ring.CoordModule.ext (add_assoc _ _ _)
  zero_add _ := Ring.CoordModule.ext (zero_add _)
  add_zero _ := Ring.CoordModule.ext (add_zero _)
  nsmul_zero _ := Ring.CoordModule.ext (zero_nsmul _)
  nsmul_succ _ _ := Ring.CoordModule.ext (succ_nsmul _ _)
  zsmul_zero' _ := Ring.CoordModule.ext (zero_zsmul _)
  zsmul_succ' _ _ := Ring.CoordModule.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Ring.CoordModule.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Ring.CoordModule.ext (neg_add_cancel _)
  add_comm _ _ := Ring.CoordModule.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Ring.CoordModule.ext (sub_eq_add_neg _ _)

/-- Right $R$-module structure on `Ring.CoordModule A eval k` via `eval k`. -/
scoped instance Ring.CoordModule.instModule.{u₁, u₂, u₃, u₄} {Λ : Type u₃} {R : Type u₄}
    [Ring R] {A : Type u₂} [Ring A] (eval : Λ → R →+* A) (k : Λ) :
    Module Rᵐᵒᵖ (Ring.CoordModule.{u₁, u₂, u₃, u₄} A eval k) where
  smul r x := ⟨x.val * eval k r.unop⟩
  one_smul x := Ring.CoordModule.ext (by
    change x.val * eval k (MulOpposite.unop (1 : Rᵐᵒᵖ)) = x.val
    rw [MulOpposite.unop_one, map_one, mul_one])
  mul_smul r s x := Ring.CoordModule.ext (by
    change x.val * eval k (s.unop * r.unop) = x.val * eval k s.unop * eval k r.unop
    rw [map_mul, mul_assoc])
  smul_zero _ := Ring.CoordModule.ext (zero_mul _)
  smul_add _ x y := Ring.CoordModule.ext (add_mul x.val y.val _)
  add_smul r s x := Ring.CoordModule.ext (by
    change x.val * eval k (r.unop + s.unop) = x.val * eval k r.unop + x.val * eval k s.unop
    rw [map_add, mul_add])
  zero_smul x := Ring.CoordModule.ext (by
    change x.val * eval k (MulOpposite.unop (0 : Rᵐᵒᵖ)) = 0
    rw [MulOpposite.unop_zero, map_zero, mul_zero])

open scoped Ring.CoordModule

@[simp, grind =]
theorem Ring.CoordModule.val_zero.{u₁, u₂, u₃, u₄} {Λ : Type u₃} {R : Type u₄} [Ring R]
    {A : Type u₂} [Ring A] {eval : Λ → R →+* A} {k : Λ} :
    (0 : Ring.CoordModule.{u₁, u₂} A eval k).val = 0 := rfl

@[simp, grind =]
theorem Ring.CoordModule.val_add.{u₁, u₂, u₃, u₄} {Λ : Type u₃} {R : Type u₄} [Ring R]
    {A : Type u₂} [Ring A] {eval : Λ → R →+* A} {k : Λ}
    (x y : Ring.CoordModule.{u₁, u₂} A eval k) : (x + y).val = x.val + y.val := rfl

@[simp, grind =]
theorem Ring.CoordModule.val_op_smul.{u₁, u₂, u₃, u₄} {Λ : Type u₃} {R : Type u₄} [Ring R]
    {A : Type u₂} [Ring A] {eval : Λ → R →+* A} {k : Λ} (r : R)
    (x : Ring.CoordModule.{u₁, u₂} A eval k) : (MulOpposite.op r • x).val = x.val * eval k r := rfl

/-- The subring $\langle \bigoplus_{k \in \Lambda} \mathbb{Z}_2, 1 \rangle \le
\prod_{k \in \Lambda} \mathbb{Z}_2$ of functions constant outside a finite subset of $\Lambda$. -/
@[expose]
def Ring.cofiniteConstSubring (Λ : Type u) : Subring (Λ → ZMod 2) where
  carrier := {a : Λ → ZMod 2 | ∃ c : ZMod 2, {k : Λ | a k ≠ c}.Finite}
  mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, (h₁.union h₂).subset fun k hk ↦ by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hk (by simp [Pi.mul_apply, not_ne_iff.mp h.1, not_ne_iff.mp h.2])⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, (h₁.union h₂).subset fun k hk ↦ by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hk (by simp [Pi.add_apply, not_ne_iff.mp h.1, not_ne_iff.mp h.2])⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨c, h⟩ ↦ ⟨-c, h.subset fun k hk ha ↦ hk (by simp [Pi.neg_apply, ha])⟩

/-- Carrier unfolding of `Ring.cofiniteConstSubring`. -/
theorem Ring.cofiniteConstSubring_def (Λ : Type u) :
    (Ring.cofiniteConstSubring Λ : Set (Λ → ZMod 2)) =
      {a : Λ → ZMod 2 | ∃ c : ZMod 2, {k : Λ | a k ≠ c}.Finite} := rfl

@[simp, grind =]
theorem Ring.mem_cofiniteConstSubring_iff {Λ : Type u} {a : Λ → ZMod 2} :
    a ∈ Ring.cofiniteConstSubring Λ ↔ ∃ c : ZMod 2, {k : Λ | a k ≠ c}.Finite := Iff.rfl

private def singleCofiniteConst {Λ : Type u} [DecidableEq Λ] (k : Λ) (x : ZMod 2) :
    Ring.cofiniteConstSubring Λ :=
  ⟨Pi.single k x, 0, (Set.finite_singleton k).subset fun j hj ↦ by
    by_contra hjk
    exact hj (Pi.single_eq_of_ne (M := fun _ : Λ ↦ ZMod 2) hjk x)⟩

/-- When $\Lambda$ is infinite, `Ring.cofiniteConstSubring Λ` is not right Noetherian. -/
theorem Ring.not_isRightNoetherianRing_cofiniteConstSubring (Λ : Type u) [Infinite Λ] :
    ¬ IsRightNoetherianRing ↥(Ring.cofiniteConstSubring Λ) := by
  classical
  let emb : ℕ ↪ Λ := Infinite.natEmbedding Λ
  rw [isRightNoetherianRing_iff]
  intro hN
  let I : ℕ →o Submodule (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ ↥(Ring.cofiniteConstSubring Λ) :=
    { toFun := fun n ↦
        { carrier := {r | ∀ m ≥ n, r.1 (emb m) = 0}
          add_mem' := fun ha hb m hm ↦ by simp [ha m hm, hb m hm]
          zero_mem' := fun _ _ ↦ rfl
          smul_mem' := fun c r hr m hm ↦ by change (r * c.unop).1 (emb m) = 0; simp [hr m hm] }
      monotone' := fun _ _ hmn _ hr m hm ↦ hr m (le_trans hmn hm) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN I
  let g := singleCofiniteConst (emb n) 1
  have hg1 : g ∈ I (n + 1) := fun m hm ↦ Pi.single_eq_of_ne (M := fun _ : Λ ↦ ZMod 2)
    (fun heq ↦ by have := emb.injective heq; omega) 1
  have hgn : g ∈ I n := (hn (n + 1) (Nat.le_succ n)).symm ▸ hg1
  exact one_ne_zero (by simpa [g, singleCofiniteConst] using hgn n le_rfl : (1 : ZMod 2) = 0)

/-- Coordinate factor $M_k = \mathbb{Z}_2$ ($k \in \Lambda$) over `Ring.cofiniteConstSubring Λ`. -/
abbrev Ring.CofiniteZModTwoCoord (Λ : Type u) (k : Λ) : Type u :=
  Ring.CoordModule.{u, 0} (ZMod 2)
    (fun j ↦ (Pi.evalRingHom (fun _ : Λ ↦ ZMod 2) j).comp (Ring.cofiniteConstSubring Λ).subtype) k

/-- Each coordinate factor `Ring.CofiniteZModTwoCoord Λ k` is injective over
`Ring.cofiniteConstSubring Λ`. -/
theorem Ring.injective_cofiniteZModTwoCoord (Λ : Type u) (k : Λ) :
    Module.Injective (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ (Ring.CofiniteZModTwoCoord Λ k) := by
  classical
  rw [Module.injective_iff_forall_isBaerMultiplier]
  intro I α
  let ek := singleCofiniteConst k 1
  have hann : ∀ y : Ring.CofiniteZModTwoCoord Λ k, MulOpposite.op (1 - ek) • y = 0 := fun y ↦ by
    ext
    change y.val * ((1 - ek).1 k) = 0
    simp [ek, singleCofiniteConst]
  by_cases hmem : MulOpposite.op ek ∈ I
  · refine ⟨α ⟨MulOpposite.op ek, hmem⟩, Ideal.isBaerMultiplier_iff.mpr fun a ↦ ?_⟩
    obtain ⟨r, hr⟩ := MulOpposite.op_surjective a.1
    let d : I := a - (MulOpposite.op r) • ⟨MulOpposite.op ek, hmem⟩
    have hd : MulOpposite.op (1 - ek) • d = d := by
      apply Subtype.ext
      change MulOpposite.op (1 - ek) * (a.1 - MulOpposite.op r * MulOpposite.op ek) =
        a.1 - MulOpposite.op r * MulOpposite.op ek
      rw [← hr, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_mul]
      congr 1; ext j
      by_cases hj : j = k <;> simp [ek, singleCofiniteConst, hj]
    have ha_lhs : α a = MulOpposite.op r • α ⟨MulOpposite.op ek, hmem⟩ := by
      rw [← sub_add_cancel a ((MulOpposite.op r) • ⟨MulOpposite.op ek, hmem⟩), map_add,
        show α d = 0 from by rw [← hd, map_smul, hann], zero_add, map_smul]
    rw [ha_lhs]
    exact congrArg (· • α ⟨MulOpposite.op ek, hmem⟩) hr
  · refine ⟨0, Ideal.isBaerMultiplier_iff.mpr fun a ↦ ?_⟩
    obtain ⟨r, hr⟩ := MulOpposite.op_surjective a.1
    have hrk : r.1 k = 0 := by
      by_contra hne
      have hrk1 : r.1 k = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (r.1 k) hne
      have hrek : r * ek = ek := by
        ext j; by_cases hj : j = k
        · subst hj; simp [ek, singleCofiniteConst, hrk1]
        · simp [ek, singleCofiniteConst, hj]
      have hmem' := I.smul_mem (MulOpposite.op ek) a.2
      rw [← hr, smul_eq_mul, ← MulOpposite.op_mul, hrek] at hmem'
      exact hmem hmem'
    have ha : MulOpposite.op (1 - ek) • a = a := by
      apply Subtype.ext
      change MulOpposite.op (1 - ek) * a.1 = a.1
      rw [← hr, ← MulOpposite.op_mul]
      congr 1; ext j; by_cases hj : j = k
      · subst hj; simp [ek, singleCofiniteConst, hrk]
      · simp [ek, singleCofiniteConst, hj]
    rw [smul_zero, ← ha, map_smul, hann]

/-- Typeclass instance registering `Ring.injective_cofiniteZModTwoCoord`. -/
scoped instance Ring.instInjectiveCofiniteZModTwoCoord (Λ : Type u) (k : Λ) :
    Module.Injective (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ (Ring.CofiniteZModTwoCoord Λ k) :=
  Ring.injective_cofiniteZModTwoCoord Λ k

open scoped Papers.arxiv_2309_12621.Ring

/-- Each `Ring.CofiniteZModTwoCoord Λ k` is rationally complete over `Ring.cofiniteConstSubring Λ`.
-/
theorem Ring.isRationallyComplete_cofiniteZModTwoCoord (Λ : Type u) (k : Λ) :
    Module.IsRationallyComplete (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ (Ring.CofiniteZModTwoCoord Λ k) :=
  inferInstance

/-- Pairwise relative density condition for `Ring.CofiniteZModTwoCoord Λ`. -/
theorem Ring.isRelDense_range_rationalHullEmbed_cofiniteZModTwoCoord (Λ : Type u) (i j : Λ) :
    (LinearMap.range (Module.rationalHullEmbed (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ
      (Ring.CofiniteZModTwoCoord Λ i))).IsRelDense (Ring.CofiniteZModTwoCoord Λ j) := by
  have htop : LinearMap.range (Module.rationalHullEmbed (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ
      (Ring.CofiniteZModTwoCoord Λ i)) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp inferInstance).2
  rw [htop]
  exact Submodule.isRelDense_top _

/-- Right `Ring.cofiniteConstSubring Λ`-module structure on `Λ → ZMod 2`. -/
scoped instance Ring.instModuleCofiniteConstSubringOpPi (Λ : Type u) :
    Module (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ (Λ → ZMod 2) :=
  Module.compHom (Λ → ZMod 2) (Ring.cofiniteConstSubring Λ).subtype.op

open scoped Papers.arxiv_2309_12621.Ring

/-- `Λ → ZMod 2` is injective as a right `Ring.cofiniteConstSubring Λ`-module. -/
theorem Ring.injective_pi_zmod_two_cofiniteConstSubring (Λ : Type u) :
    Module.Injective (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ (Λ → ZMod 2) := by
  let e : (Λ → ZMod 2) ≃ₗ[(Ring.cofiniteConstSubring Λ)ᵐᵒᵖ] ∀ k, Ring.CofiniteZModTwoCoord Λ k :=
    { toFun := fun f k ↦ ⟨f k⟩
      invFun := fun g k ↦ (g k).val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r f ↦ by
        obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
        ext k; rfl }
  exact Module.Injective.of_leftInverse inferInstance e.toLinearMap e.symm.toLinearMap e.left_inv

/-- Typeclass instance registering `Ring.injective_pi_zmod_two_cofiniteConstSubring`. -/
scoped instance Ring.instInjectiveCofiniteConstSubringOpPi (Λ : Type u) :
    Module.Injective (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ (Λ → ZMod 2) :=
  Ring.injective_pi_zmod_two_cofiniteConstSubring Λ

open scoped Papers.arxiv_2309_12621.Ring

/-- Canonical right-linear inclusion $\bigoplus_{k \in \Lambda} \mathbb{Z}_2 \to
\prod_{k \in \Lambda} \mathbb{Z}_2$ over `Ring.cofiniteConstSubring Λ`. -/
@[expose]
def Ring.cofiniteZModTwoSumToPi (Λ : Type u) :
    (Π₀ k : Λ, Ring.CofiniteZModTwoCoord Λ k) →ₗ[(Ring.cofiniteConstSubring Λ)ᵐᵒᵖ] (Λ → ZMod 2) :=
  { toFun := fun x k ↦ (x k).val
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun r x ↦ by
      obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
      ext k; rfl }

/-- Definitional unfolding of `Ring.cofiniteZModTwoSumToPi`. -/
theorem Ring.cofiniteZModTwoSumToPi_def (Λ : Type u)
    (x : Π₀ k : Λ, Ring.CofiniteZModTwoCoord Λ k) (k : Λ) :
    Ring.cofiniteZModTwoSumToPi Λ x k = (x k).val := rfl

@[simp, grind =]
theorem Ring.cofiniteZModTwoSumToPi_apply (Λ : Type u)
    (x : Π₀ k : Λ, Ring.CofiniteZModTwoCoord Λ k) (k : Λ) :
    Ring.cofiniteZModTwoSumToPi Λ x k = (x k).val := rfl

/-- `Ring.cofiniteZModTwoSumToPi Λ` is injective. -/
theorem Ring.cofiniteZModTwoSumToPi_injective (Λ : Type u) :
    Function.Injective (Ring.cofiniteZModTwoSumToPi Λ) :=
  fun _ _ h ↦ DFinsupp.ext fun k ↦ Ring.CoordModule.ext (congr_fun h k)

/-- The image of `Ring.cofiniteZModTwoSumToPi Λ` is dense in `Λ → ZMod 2`. -/
theorem Ring.isDenseSubmodule_range_cofiniteZModTwoSumToPi (Λ : Type u) :
    (LinearMap.range (Ring.cofiniteZModTwoSumToPi Λ)).IsDenseSubmodule := by
  classical
  rw [Submodule.isDenseSubmodule_iff]
  intro f g hg
  obtain ⟨k₀, hgk₀⟩ := Function.ne_iff.mp hg
  let ek := singleCofiniteConst k₀ 1
  refine ⟨MulOpposite.op ek, ⟨DFinsupp.single k₀ ⟨f k₀⟩, ?_⟩, fun h0 ↦ ?_⟩
  · ext j
    change (DFinsupp.single k₀ (⟨f k₀⟩ : Ring.CofiniteZModTwoCoord Λ k₀) j).val = f j * ek.1 j
    by_cases hj : j = k₀
    · subst hj; simp [ek, singleCofiniteConst]
    · simp [ek, singleCofiniteConst, hj, Ne.symm hj]
  · have hk₀ : (MulOpposite.op ek • g) k₀ = 0 := congr_fun h0 k₀
    change g k₀ * ek.1 k₀ = 0 at hk₀
    exact hgk₀ (by simpa [ek, singleCofiniteConst] using hk₀)

/-- Canonical isomorphism $\widetilde{E}\!\left(\bigoplus_{k \in \Lambda} \mathbb{Z}_2\right)
\simeq \prod_{k \in \Lambda} \mathbb{Z}_2$ over `Ring.cofiniteConstSubring Λ`. -/
noncomputable def Ring.rationalHullCofiniteZModTwoSumEquivPi (Λ : Type u) :
    Module.RationalHull (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ
      (Π₀ k : Λ, Ring.CofiniteZModTwoCoord Λ k) ≃ₗ[(Ring.cofiniteConstSubring Λ)ᵐᵒᵖ] (Λ → ZMod 2) :=
  rationalHullEquivOfDense (Ring.cofiniteZModTwoSumToPi_injective Λ)
    (Ring.isDenseSubmodule_range_cofiniteZModTwoSumToPi Λ)

@[simp]
theorem Ring.rationalHullCofiniteZModTwoSumEquivPi_apply_rationalHullEmbed (Λ : Type u)
    (x : Π₀ k : Λ, Ring.CofiniteZModTwoCoord Λ k) :
    Ring.rationalHullCofiniteZModTwoSumEquivPi Λ
      (Module.rationalHullEmbed (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ _ x) =
      Ring.cofiniteZModTwoSumToPi Λ x :=
  rationalHullEquivOfDense_apply_rationalHullEmbed (Ring.cofiniteZModTwoSumToPi_injective Λ)
    (Ring.isDenseSubmodule_range_cofiniteZModTwoSumToPi Λ) x

/-- When $\Lambda$ is infinite, `Ring.cofiniteZModTwoSumToPi Λ` is not surjective. -/
theorem Ring.not_surjective_cofiniteZModTwoSumToPi (Λ : Type u) [Infinite Λ] :
    ¬ Function.Surjective (Ring.cofiniteZModTwoSumToPi Λ) := by
  classical
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj 1
  refine Set.infinite_univ (x.support.finite_toSet.subset fun k _ ↦ ?_)
  exact (DFinsupp.mem_support_toFun x k).mpr fun hk0 ↦
    zero_ne_one (by simpa [hk0] using congr_fun hx k : (0 : ZMod 2) = 1)

/-- When $\Lambda$ is infinite, $\bigoplus_{k \in \Lambda} \mathbb{Z}_2$ is not rationally complete
over `Ring.cofiniteConstSubring Λ`. -/
theorem Ring.not_isRationallyComplete_dfinsupp_cofiniteZModTwoCoord (Λ : Type u) [Infinite Λ] :
    ¬ Module.IsRationallyComplete (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ
      (Π₀ k : Λ, Ring.CofiniteZModTwoCoord Λ k) :=
  fun h ↦ Ring.not_surjective_cofiniteZModTwoSumToPi Λ <|
    h.surjective_of_isDenseSubmodule_range (Ring.cofiniteZModTwoSumToPi Λ)
      (Ring.cofiniteZModTwoSumToPi_injective Λ)
      (Ring.isDenseSubmodule_range_cofiniteZModTwoSumToPi Λ)

/-- When $\Lambda$ is infinite, $\widetilde{E}\!\left(\bigoplus_{k \in \Lambda} \mathbb{Z}_2\right)$
and $\bigoplus_{k \in \Lambda} \widetilde{E}(\mathbb{Z}_2)$ are not isomorphic over
`Ring.cofiniteConstSubring Λ`. -/
theorem Ring.isEmpty_rationalHull_dfinsupp_cofiniteZModTwoCoord_equiv (Λ : Type u) [Infinite Λ] :
    IsEmpty
      (Module.RationalHull (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ
        (Π₀ k : Λ, Ring.CofiniteZModTwoCoord Λ k) ≃ₗ[(Ring.cofiniteConstSubring Λ)ᵐᵒᵖ]
        Π₀ k : Λ, Module.RationalHull (Ring.cofiniteConstSubring Λ)ᵐᵒᵖ
          (Ring.CofiniteZModTwoCoord Λ k)) := by
  refine ⟨fun e ↦ Ring.not_isRationallyComplete_dfinsupp_cofiniteZModTwoCoord Λ ?_⟩
  let eSum : (Π₀ k : Λ, Ring.CofiniteZModTwoCoord Λ k) ≃ₗ[(Ring.cofiniteConstSubring Λ)ᵐᵒᵖ] _ :=
    DFinsupp.mapRange.linearEquiv fun k ↦
      LinearEquiv.ofBijective (Module.rationalHullEmbed _ (Ring.CofiniteZModTwoCoord Λ k))
        (Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp inferInstance)
  exact (e.trans eSum.symm).isRationallyComplete_iff.mp inferInstance

/-- The subring $\{(a_k) \in \prod_{k \in \Lambda} \mathbb{Z} \mid a_k\text{ is constant outside a
finite subset of }\Lambda\} \le \prod_{k \in \Lambda} \mathbb{Z}$. -/
@[expose]
def Ring.eventuallyConstIntSubring (Λ : Type u) : Subring (Λ → ℤ) where
  carrier := {a : Λ → ℤ | ∃ c : ℤ, {k : Λ | a k ≠ c}.Finite}
  mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, (h₁.union h₂).subset fun k hk ↦ by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hk (by simp [Pi.mul_apply, not_ne_iff.mp h.1, not_ne_iff.mp h.2])⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, (h₁.union h₂).subset fun k hk ↦ by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hk (by simp [Pi.add_apply, not_ne_iff.mp h.1, not_ne_iff.mp h.2])⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨c, h⟩ ↦ ⟨-c, h.subset fun k hk ha ↦ hk (by simp [Pi.neg_apply, ha])⟩

/-- Carrier unfolding of `Ring.eventuallyConstIntSubring`. -/
theorem Ring.eventuallyConstIntSubring_def (Λ : Type u) :
    (Ring.eventuallyConstIntSubring Λ : Set (Λ → ℤ)) =
      {a : Λ → ℤ | ∃ c : ℤ, {k : Λ | a k ≠ c}.Finite} := rfl

@[simp, grind =]
theorem Ring.mem_eventuallyConstIntSubring_iff {Λ : Type u} {a : Λ → ℤ} :
    a ∈ Ring.eventuallyConstIntSubring Λ ↔ ∃ c : ℤ, {k : Λ | a k ≠ c}.Finite := Iff.rfl

private def singleEventuallyConst {Λ : Type u} [DecidableEq Λ] (k : Λ) (c : ℤ) :
    Ring.eventuallyConstIntSubring Λ :=
  ⟨Pi.single k c, 0, (Set.finite_singleton k).subset fun j hj ↦ by
    by_contra hjk
    exact hj (Pi.single_eq_of_ne (M := fun _ : Λ ↦ ℤ) hjk c)⟩

private def constEventuallyConst {Λ : Type u} (c : ℤ) :
    Ring.eventuallyConstIntSubring Λ :=
  ⟨fun _ ↦ c, c, by simp⟩

/-- When $\Lambda$ is infinite, `Ring.eventuallyConstIntSubring Λ` is not right Noetherian. -/
theorem Ring.not_isRightNoetherianRing_eventuallyConstIntSubring (Λ : Type u) [Infinite Λ] :
    ¬ IsRightNoetherianRing ↥(Ring.eventuallyConstIntSubring Λ) := by
  classical
  let emb : ℕ ↪ Λ := Infinite.natEmbedding Λ
  rw [isRightNoetherianRing_iff]
  intro hN
  let I : ℕ →o
      Submodule (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ ↥(Ring.eventuallyConstIntSubring Λ) :=
    { toFun := fun n ↦
        { carrier := {r | ∀ m ≥ n, r.1 (emb m) = 0}
          add_mem' := fun ha hb m hm ↦ by simp [ha m hm, hb m hm]
          zero_mem' := fun _ _ ↦ rfl
          smul_mem' := fun c r hr m hm ↦ by change (r * c.unop).1 (emb m) = 0; simp [hr m hm] }
      monotone' := fun _ _ hmn _ hr m hm ↦ hr m (le_trans hmn hm) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN I
  let g := singleEventuallyConst (emb n) 1
  have hg1 : g ∈ I (n + 1) := fun m hm ↦ Pi.single_eq_of_ne (M := fun _ : Λ ↦ ℤ)
    (fun heq ↦ by have := emb.injective heq; omega) 1
  have hgn : g ∈ I n := (hn (n + 1) (Nat.le_succ n)).symm ▸ hg1
  exact one_ne_zero (by simpa [g, singleEventuallyConst] using hgn n le_rfl : (1 : ℤ) = 0)

/-- Coordinate factor $M_k = \mathbb{Z}$ ($k \in \Lambda$) over
`Ring.eventuallyConstIntSubring Λ`. -/
abbrev Ring.EventuallyConstIntCoord (Λ : Type u) (k : Λ) : Type u :=
  Ring.CoordModule.{u, 0} ℤ
    (fun j ↦ (Pi.evalRingHom (fun _ : Λ ↦ ℤ) j).comp (Ring.eventuallyConstIntSubring Λ).subtype) k

/-- Coordinate factor $Q_k = \mathbb{Q}$ ($k \in \Lambda$) over
`Ring.eventuallyConstIntSubring Λ`. -/
abbrev Ring.EventuallyConstRatCoord (Λ : Type u) (k : Λ) : Type u :=
  Ring.CoordModule.{u, 0} ℚ
    (fun j ↦ (Int.castRingHom ℚ).comp
      ((Pi.evalRingHom (fun _ : Λ ↦ ℤ) j).comp (Ring.eventuallyConstIntSubring Λ).subtype)) k

/-- Each rational coordinate factor `Ring.EventuallyConstRatCoord Λ k` is injective over
`Ring.eventuallyConstIntSubring Λ`. -/
theorem Ring.injective_eventuallyConstRatCoord (Λ : Type u) (k : Λ) :
    Module.Injective (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ (Ring.EventuallyConstRatCoord Λ k) := by
  classical
  rw [Module.injective_iff_forall_isBaerMultiplier]
  intro I α
  let ek := singleEventuallyConst k 1
  have hann : ∀ y : Ring.EventuallyConstRatCoord Λ k, MulOpposite.op (1 - ek) • y = 0 := fun y ↦ by
    ext
    change y.val * (((1 - ek).1 k : ℤ) : ℚ) = 0
    simp [ek, singleEventuallyConst]
  let J : Ideal ℤ :=
    { carrier := {n : ℤ | MulOpposite.op (singleEventuallyConst k n) ∈ I}
      add_mem' := fun {a b} ha hb ↦ by
        have hsum : singleEventuallyConst k (a + b) =
            singleEventuallyConst k a + singleEventuallyConst k b := by
          ext j; simp [singleEventuallyConst, Pi.single_add]
        change MulOpposite.op (singleEventuallyConst k (a + b)) ∈ I
        rw [hsum, MulOpposite.op_add]; exact I.add_mem ha hb
      zero_mem' := by
        have h0 : singleEventuallyConst k 0 = 0 := by ext j; simp [singleEventuallyConst]
        change MulOpposite.op (singleEventuallyConst k 0) ∈ I
        rw [h0, MulOpposite.op_zero]; exact I.zero_mem
      smul_mem' := fun m {n} hn ↦ by
        have hmul : singleEventuallyConst k n * constEventuallyConst m =
            singleEventuallyConst k (m * n) := by
          ext j; by_cases hj : j = k
          · subst hj; simp [singleEventuallyConst, constEventuallyConst, mul_comm]
          · simp [singleEventuallyConst, constEventuallyConst, hj]
        have hmem := I.smul_mem (MulOpposite.op (constEventuallyConst m)) hn
        change MulOpposite.op (singleEventuallyConst k (m * n)) ∈ I
        rwa [smul_eq_mul, ← MulOpposite.op_mul, hmul] at hmem }
  let αZ : J →ₗ[ℤ] ℚ :=
    { toFun := fun n ↦ (α ⟨MulOpposite.op (singleEventuallyConst k n.1), n.2⟩).val
      map_add' := fun n₁ n₂ ↦ by
        have hsum : (⟨MulOpposite.op (singleEventuallyConst k (n₁ + n₂).1),
            (n₁ + n₂).2⟩ : I) = ⟨MulOpposite.op (singleEventuallyConst k n₁.1), n₁.2⟩ +
            ⟨MulOpposite.op (singleEventuallyConst k n₂.1), n₂.2⟩ := by
          apply Subtype.ext
          change MulOpposite.op (singleEventuallyConst k (n₁.1 + n₂.1)) =
            MulOpposite.op (singleEventuallyConst k n₁.1) +
            MulOpposite.op (singleEventuallyConst k n₂.1)
          rw [← MulOpposite.op_add]; congr 1; ext j; simp [singleEventuallyConst, Pi.single_add]
        exact congrArg Ring.CoordModule.val (congrArg α hsum |>.trans (map_add α _ _))
      map_smul' := fun m n ↦ by
        have hsmul : (⟨MulOpposite.op (singleEventuallyConst k (m • n).1), (m • n).2⟩ : I) =
            MulOpposite.op (constEventuallyConst (Λ := Λ) m) •
              (⟨MulOpposite.op (singleEventuallyConst k n.1), n.2⟩ : I) := by
          apply Subtype.ext
          change MulOpposite.op (singleEventuallyConst k (m * n.1)) =
            MulOpposite.op (constEventuallyConst m) * MulOpposite.op (singleEventuallyConst k n.1)
          rw [← MulOpposite.op_mul]; congr 1; ext j; by_cases hj : j = k
          · subst hj; simp [singleEventuallyConst, constEventuallyConst, mul_comm]
          · simp [singleEventuallyConst, constEventuallyConst, hj]
        have hval := congrArg Ring.CoordModule.val (congrArg α hsmul |>.trans (map_smul α _ _))
        simpa [constEventuallyConst, RingHom.id_apply, zsmul_eq_mul, mul_comm] using hval }
  obtain ⟨β, hβ⟩ := Module.Baer.of_divisible ℚ J αZ
  refine ⟨⟨β 1⟩, Ideal.isBaerMultiplier_iff.mpr fun a ↦ ?_⟩
  obtain ⟨r, hr⟩ := MulOpposite.op_surjective a.1
  have hrk : r * ek = singleEventuallyConst k (r.1 k) := by
    ext j; by_cases hj : j = k
    · subst hj; simp [ek, singleEventuallyConst]
    · simp [ek, singleEventuallyConst, hj]
  have hmemJ : r.1 k ∈ J := by
    have hmem := I.smul_mem (MulOpposite.op ek) a.2
    rw [← hr, smul_eq_mul, ← MulOpposite.op_mul, hrk] at hmem; exact hmem
  let a' : I := ⟨MulOpposite.op (singleEventuallyConst k (r.1 k)), hmemJ⟩
  have hd : MulOpposite.op (1 - ek) • (a - a') = a - a' := by
    apply Subtype.ext; change MulOpposite.op (1 - ek) * (a.1 - a'.1) = a.1 - a'.1
    rw [← hr, ← MulOpposite.op_sub, ← MulOpposite.op_mul]; congr 1; ext j
    by_cases hj : j = k <;> simp [ek, singleEventuallyConst, hj]
  have hαeq : α a = α a' := sub_eq_zero.mp (by rw [← map_sub, ← hd, map_smul, hann])
  ext; rw [hαeq]
  change αZ ⟨r.1 k, hmemJ⟩ = (a.1 • ({ val := β 1 } : Ring.EventuallyConstRatCoord Λ k)).val
  rw [← hr, Ring.CoordModule.val_op_smul, ← hβ (r.1 k) hmemJ]
  have hβmul : β (r.1 k) = β 1 * (r.1 k : ℚ) := by
    conv_lhs => rw [← mul_one (r.1 k), ← smul_eq_mul]
    rw [β.map_smul, zsmul_eq_mul, mul_comm]
  rw [hβmul]; rfl

/-- Typeclass instance registering `Ring.injective_eventuallyConstRatCoord`. -/
scoped instance Ring.instInjectiveEventuallyConstRatCoord (Λ : Type u) (k : Λ) :
    Module.Injective (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ (Ring.EventuallyConstRatCoord Λ k) :=
  Ring.injective_eventuallyConstRatCoord Λ k

open scoped Papers.arxiv_2309_12621.Ring

/-- Canonical right-linear inclusion $M_k = \mathbb{Z} \to \mathbb{Q} = Q_k$ over
`Ring.eventuallyConstIntSubring Λ`. -/
@[expose]
def Ring.eventuallyConstIntToRatCoord (Λ : Type u) (k : Λ) :
    Ring.EventuallyConstIntCoord Λ k →ₗ[(Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ]
      Ring.EventuallyConstRatCoord Λ k where
  toFun m := ⟨(m.val : ℚ)⟩
  map_add' x y := Ring.CoordModule.ext (Int.cast_add x.val y.val)
  map_smul' r x := by
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
    exact Ring.CoordModule.ext (Int.cast_mul x.val (s.1 k))

/-- Definitional unfolding of `Ring.eventuallyConstIntToRatCoord`. -/
theorem Ring.eventuallyConstIntToRatCoord_def (Λ : Type u) (k : Λ)
    (m : Ring.EventuallyConstIntCoord Λ k) :
    (Ring.eventuallyConstIntToRatCoord Λ k m).val = (m.val : ℚ) := rfl

@[simp, grind =]
theorem Ring.eventuallyConstIntToRatCoord_apply (Λ : Type u) (k : Λ)
    (m : Ring.EventuallyConstIntCoord Λ k) :
    (Ring.eventuallyConstIntToRatCoord Λ k m).val = (m.val : ℚ) := rfl

/-- `Ring.eventuallyConstIntToRatCoord Λ k` is injective. -/
theorem Ring.eventuallyConstIntToRatCoord_injective (Λ : Type u) (k : Λ) :
    Function.Injective (Ring.eventuallyConstIntToRatCoord Λ k) :=
  fun _ _ h ↦ Ring.CoordModule.ext (Int.cast_injective (congrArg Ring.CoordModule.val h))

/-- The image of `Ring.eventuallyConstIntToRatCoord Λ k` is dense in
`Ring.EventuallyConstRatCoord Λ k`. -/
theorem Ring.isDenseSubmodule_range_eventuallyConstIntToRatCoord (Λ : Type u) (k : Λ) :
    (LinearMap.range (Ring.eventuallyConstIntToRatCoord Λ k)).IsDenseSubmodule := by
  rw [Submodule.isDenseSubmodule_iff]
  intro q₁ q₂ hq₂
  have hden0 : (q₁.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.val.pos.ne'
  refine ⟨MulOpposite.op (constEventuallyConst (q₁.val.den : ℤ)), ⟨⟨q₁.val.num⟩, ?_⟩, fun h0 ↦ ?_⟩
  · ext; change (q₁.val.num : ℚ) = q₁.val * ((q₁.val.den : ℤ) : ℚ); simp [Rat.mul_den_eq_num]
  · have hq20 : q₂.val ≠ 0 := fun hv ↦ hq₂ (Ring.CoordModule.ext hv)
    have hmul : q₂.val * ((q₁.val.den : ℤ) : ℚ) = 0 := congrArg Ring.CoordModule.val h0
    exact mul_ne_zero hq20 hden0 (by simpa using hmul)

/-- Canonical right-linear isomorphism $\widetilde{E}(\mathbb{Z}) \simeq \mathbb{Q}$ at coordinate
$k \in \Lambda$ over `Ring.eventuallyConstIntSubring Λ`. -/
noncomputable def Ring.rationalHullEventuallyConstIntCoordEquiv (Λ : Type u) (k : Λ) :
    Module.RationalHull (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ (Ring.EventuallyConstIntCoord Λ k)
      ≃ₗ[(Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ] Ring.EventuallyConstRatCoord Λ k :=
  rationalHullEquivOfDense (Ring.eventuallyConstIntToRatCoord_injective Λ k)
    (Ring.isDenseSubmodule_range_eventuallyConstIntToRatCoord Λ k)

@[simp]
theorem Ring.rationalHullEventuallyConstIntCoordEquiv_apply_rationalHullEmbed (Λ : Type u) (k : Λ)
    (m : Ring.EventuallyConstIntCoord Λ k) :
    Ring.rationalHullEventuallyConstIntCoordEquiv Λ k
      (Module.rationalHullEmbed (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ _ m) =
      Ring.eventuallyConstIntToRatCoord Λ k m :=
  rationalHullEquivOfDense_apply_rationalHullEmbed (Ring.eventuallyConstIntToRatCoord_injective Λ k)
    (Ring.isDenseSubmodule_range_eventuallyConstIntToRatCoord Λ k) m

/-- For all $i, j \in \Lambda$, $M_i = \mathbb{Z}$ is $M_j$-dense in $\widetilde{E}(M_i) \simeq
\mathbb{Q}$ over `Ring.eventuallyConstIntSubring Λ`. -/
theorem Ring.isRelDense_range_rationalHullEmbed_eventuallyConstIntCoord (Λ : Type u) (i j : Λ) :
    (LinearMap.range (Module.rationalHullEmbed (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ
      (Ring.EventuallyConstIntCoord Λ i))).IsRelDense (Ring.EventuallyConstIntCoord Λ j) := by
  have hrel : (LinearMap.range (Ring.eventuallyConstIntToRatCoord Λ i)).IsRelDense
      (Ring.EventuallyConstIntCoord Λ j) := by
    rw [Submodule.isRelDense_iff]; intro q x hx
    have hden0 : (q.val.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.val.pos.ne'
    refine ⟨MulOpposite.op (constEventuallyConst (q.val.den : ℤ)), ⟨⟨q.val.num⟩, ?_⟩, fun h0 ↦ ?_⟩
    · ext; change (q.val.num : ℚ) = q.val * ((q.val.den : ℤ) : ℚ); simp [Rat.mul_den_eq_num]
    · exact mul_ne_zero (fun hv ↦ hx (Ring.CoordModule.ext hv)) hden0
        (congrArg Ring.CoordModule.val h0)
  let e := Ring.rationalHullEventuallyConstIntCoordEquiv Λ i
  have hmap : (LinearMap.range (Module.rationalHullEmbed (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ
      (Ring.EventuallyConstIntCoord Λ i))).map (e : _ →ₗ[_] _) =
      LinearMap.range (Ring.eventuallyConstIntToRatCoord Λ i) := by
    ext q; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, ⟨m, rfl⟩, h⟩ ↦ ⟨m,
        (Ring.rationalHullEventuallyConstIntCoordEquiv_apply_rationalHullEmbed Λ i m).symm.trans h⟩,
      fun ⟨m, hm⟩ ↦ ⟨Module.rationalHullEmbed _ _ m, ⟨m, rfl⟩,
        (Ring.rationalHullEventuallyConstIntCoordEquiv_apply_rationalHullEmbed Λ i m).trans hm⟩⟩
  rwa [← Submodule.isRelDense_map_equiv_iff e, hmap]

/-- Coordinatewise cast ring homomorphism `Ring.eventuallyConstIntSubring Λ →+* (Λ → ℚ)`. -/
@[expose]
def Ring.eventuallyConstIntSubringToPiRat (Λ : Type u) :
    Ring.eventuallyConstIntSubring Λ →+* (Λ → ℚ) where
  toFun r k := (r.1 k : ℚ)
  map_one' := rfl
  map_mul' _ _ := funext fun _ ↦ Int.cast_mul _ _
  map_zero' := rfl
  map_add' _ _ := funext fun _ ↦ Int.cast_add _ _

/-- Right `Ring.eventuallyConstIntSubring Λ`-module structure on `Λ → ℚ`. -/
scoped instance Ring.instModuleEventuallyConstIntSubringOpPiRat (Λ : Type u) :
    Module (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ (Λ → ℚ) :=
  Module.compHom (Λ → ℚ) (Ring.eventuallyConstIntSubringToPiRat Λ).op

open scoped Papers.arxiv_2309_12621.Ring

/-- `Λ → ℚ` is injective as a right `Ring.eventuallyConstIntSubring Λ`-module. -/
theorem Ring.injective_pi_rat_eventuallyConstIntSubring (Λ : Type u) :
    Module.Injective (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ (Λ → ℚ) := by
  let e : (Λ → ℚ) ≃ₗ[(Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ]
      ∀ k, Ring.EventuallyConstRatCoord Λ k :=
    { toFun := fun f k ↦ ⟨f k⟩
      invFun := fun g k ↦ (g k).val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r f ↦ by
        obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
        ext k; rfl }
  exact Module.Injective.of_leftInverse inferInstance e.toLinearMap e.symm.toLinearMap e.left_inv

/-- Typeclass instance registering `Ring.injective_pi_rat_eventuallyConstIntSubring`. -/
scoped instance Ring.instInjectiveEventuallyConstIntSubringOpPiRat (Λ : Type u) :
    Module.Injective (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ (Λ → ℚ) :=
  Ring.injective_pi_rat_eventuallyConstIntSubring Λ

open scoped Papers.arxiv_2309_12621.Ring

/-- Canonical right-linear inclusion $\bigoplus_{k \in \Lambda} \mathbb{Z} \to
\prod_{k \in \Lambda} \mathbb{Q}$ over `Ring.eventuallyConstIntSubring Λ`. -/
@[expose]
def Ring.eventuallyConstIntSumToPiRat (Λ : Type u) :
    (Π₀ k : Λ, Ring.EventuallyConstIntCoord Λ k) →ₗ[(Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ]
      (Λ → ℚ) where
  toFun x k := ((x k).val : ℚ)
  map_add' x y := funext fun k ↦ Int.cast_add (x k).val (y k).val
  map_smul' r x := by
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
    ext k; exact Int.cast_mul (x k).val (s.1 k)

/-- Definitional unfolding of `Ring.eventuallyConstIntSumToPiRat`. -/
theorem Ring.eventuallyConstIntSumToPiRat_def (Λ : Type u)
    (x : Π₀ k : Λ, Ring.EventuallyConstIntCoord Λ k) (k : Λ) :
    Ring.eventuallyConstIntSumToPiRat Λ x k = ((x k).val : ℚ) := rfl

@[simp, grind =]
theorem Ring.eventuallyConstIntSumToPiRat_apply (Λ : Type u)
    (x : Π₀ k : Λ, Ring.EventuallyConstIntCoord Λ k) (k : Λ) :
    Ring.eventuallyConstIntSumToPiRat Λ x k = ((x k).val : ℚ) := rfl

/-- `Ring.eventuallyConstIntSumToPiRat Λ` is injective. -/
theorem Ring.eventuallyConstIntSumToPiRat_injective (Λ : Type u) :
    Function.Injective (Ring.eventuallyConstIntSumToPiRat Λ) :=
  fun _ _ h ↦ DFinsupp.ext fun k ↦ Ring.CoordModule.ext (Int.cast_injective (congr_fun h k))

/-- The image of `Ring.eventuallyConstIntSumToPiRat Λ` is dense in `Λ → ℚ`. -/
theorem Ring.isDenseSubmodule_range_eventuallyConstIntSumToPiRat (Λ : Type u) :
    (LinearMap.range (Ring.eventuallyConstIntSumToPiRat Λ)).IsDenseSubmodule := by
  classical
  rw [Submodule.isDenseSubmodule_iff]
  intro f g hg
  obtain ⟨k₀, hgk₀⟩ := Function.ne_iff.mp hg
  let rk := singleEventuallyConst k₀ ((f k₀).den : ℤ)
  refine ⟨MulOpposite.op rk, ⟨DFinsupp.single k₀ ⟨(f k₀).num⟩, ?_⟩, fun h0 ↦ ?_⟩
  · ext j
    change (((DFinsupp.single k₀ (⟨(f k₀).num⟩ : Ring.EventuallyConstIntCoord Λ k₀) j).val : ℚ)) =
      f j * (rk.1 j : ℚ)
    by_cases hj : j = k₀
    · subst hj; simp only [DFinsupp.single_eq_same, rk, singleEventuallyConst, Pi.single_eq_same,
        Int.cast_natCast, Rat.mul_den_eq_num]
    · simp [rk, singleEventuallyConst, hj, Ne.symm hj]
  · have hk₀ : g k₀ * ((f k₀).den : ℚ) = 0 := by
      have h0' : (MulOpposite.op rk • g) k₀ = 0 := congr_fun h0 k₀
      change g k₀ * (rk.1 k₀ : ℚ) = 0 at h0'
      simpa [rk, singleEventuallyConst] using h0'
    exact mul_ne_zero hgk₀ (Nat.cast_ne_zero.mpr (f k₀).pos.ne') hk₀

/-- Canonical right-linear isomorphism $\widetilde{E}\!\left(\bigoplus_{k \in \Lambda}
\mathbb{Z}\right) \simeq \prod_{k \in \Lambda} \mathbb{Q}$ over
`Ring.eventuallyConstIntSubring Λ`. -/
noncomputable def Ring.rationalHullEventuallyConstIntSumEquivPiRat (Λ : Type u) :
    Module.RationalHull (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ
      (Π₀ k : Λ, Ring.EventuallyConstIntCoord Λ k) ≃ₗ[(Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ]
      (Λ → ℚ) :=
  rationalHullEquivOfDense (Ring.eventuallyConstIntSumToPiRat_injective Λ)
    (Ring.isDenseSubmodule_range_eventuallyConstIntSumToPiRat Λ)

@[simp]
theorem Ring.rationalHullEventuallyConstIntSumEquivPiRat_apply_rationalHullEmbed (Λ : Type u)
    (x : Π₀ k : Λ, Ring.EventuallyConstIntCoord Λ k) :
    Ring.rationalHullEventuallyConstIntSumEquivPiRat Λ
      (Module.rationalHullEmbed (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ _ x) =
      Ring.eventuallyConstIntSumToPiRat Λ x :=
  rationalHullEquivOfDense_apply_rationalHullEmbed (Ring.eventuallyConstIntSumToPiRat_injective Λ)
    (Ring.isDenseSubmodule_range_eventuallyConstIntSumToPiRat Λ) x

/-- Canonical right-linear inclusion $\bigoplus_{k \in \Lambda} \mathbb{Q} \to
\prod_{k \in \Lambda} \mathbb{Q}$ over `Ring.eventuallyConstIntSubring Λ`. -/
@[expose]
def Ring.eventuallyConstRatSumToPiRat (Λ : Type u) :
    (Π₀ k : Λ, Ring.EventuallyConstRatCoord Λ k) →ₗ[(Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ]
      (Λ → ℚ) where
  toFun z k := (z k).val
  map_add' _ _ := rfl
  map_smul' r z := by
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
    ext k; rfl

/-- Definitional unfolding of `Ring.eventuallyConstRatSumToPiRat`. -/
theorem Ring.eventuallyConstRatSumToPiRat_def (Λ : Type u)
    (z : Π₀ k : Λ, Ring.EventuallyConstRatCoord Λ k) (k : Λ) :
    Ring.eventuallyConstRatSumToPiRat Λ z k = (z k).val := rfl

@[simp, grind =]
theorem Ring.eventuallyConstRatSumToPiRat_apply (Λ : Type u)
    (z : Π₀ k : Λ, Ring.EventuallyConstRatCoord Λ k) (k : Λ) :
    Ring.eventuallyConstRatSumToPiRat Λ z k = (z k).val := rfl

/-- `Ring.eventuallyConstRatSumToPiRat Λ` is injective. -/
theorem Ring.eventuallyConstRatSumToPiRat_injective (Λ : Type u) :
    Function.Injective (Ring.eventuallyConstRatSumToPiRat Λ) :=
  fun _ _ h ↦ DFinsupp.ext fun k ↦ Ring.CoordModule.ext (congr_fun h k)

/-- When $\Lambda$ is infinite, `Ring.eventuallyConstRatSumToPiRat Λ` is not surjective. -/
theorem Ring.not_surjective_eventuallyConstRatSumToPiRat (Λ : Type u) [Infinite Λ] :
    ¬ Function.Surjective (Ring.eventuallyConstRatSumToPiRat Λ) := by
  classical
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj 1
  refine Set.infinite_univ (z.support.finite_toSet.subset fun k _ ↦ ?_)
  exact (DFinsupp.mem_support_toFun z k).mpr fun hk0 ↦
    zero_ne_one (by simpa [hk0] using congr_fun hz k : (0 : ℚ) = 1)

/-- When $\Lambda$ is infinite, $\bigoplus_{k \in \Lambda} \mathbb{Q}$ is not rationally complete
over `Ring.eventuallyConstIntSubring Λ`. -/
theorem Ring.not_isRationallyComplete_dfinsupp_eventuallyConstRatCoord (Λ : Type u) [Infinite Λ] :
    ¬ Module.IsRationallyComplete (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ
      (Π₀ k : Λ, Ring.EventuallyConstRatCoord Λ k) := fun hRC ↦ by
  have hle : LinearMap.range (Ring.eventuallyConstIntSumToPiRat Λ) ≤
      LinearMap.range (Ring.eventuallyConstRatSumToPiRat Λ) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨DFinsupp.mapRange.linearMap (fun k ↦ Ring.eventuallyConstIntToRatCoord Λ k) x, rfl⟩
  exact Ring.not_surjective_eventuallyConstRatSumToPiRat Λ <|
    hRC.surjective_of_isDenseSubmodule_range (Ring.eventuallyConstRatSumToPiRat Λ)
      (Ring.eventuallyConstRatSumToPiRat_injective Λ)
      ((Ring.isDenseSubmodule_range_eventuallyConstIntSumToPiRat Λ).mono hle)

/-- When $\Lambda$ is infinite, $\widetilde{E}\!\left(\bigoplus_{k \in \Lambda} \mathbb{Z}\right)$
and $\bigoplus_{k \in \Lambda} \widetilde{E}(\mathbb{Z})$ are not isomorphic over
`Ring.eventuallyConstIntSubring Λ`. -/
theorem Ring.isEmpty_rationalHull_dfinsupp_eventuallyConstIntCoord_equiv (Λ : Type u) [Infinite Λ] :
    IsEmpty
      (Module.RationalHull (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ
        (Π₀ k : Λ, Ring.EventuallyConstIntCoord Λ k) ≃ₗ[(Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ]
        Π₀ k : Λ, Module.RationalHull (Ring.eventuallyConstIntSubring Λ)ᵐᵒᵖ
          (Ring.EventuallyConstIntCoord Λ k)) := by
  refine ⟨fun e ↦ Ring.not_isRationallyComplete_dfinsupp_eventuallyConstRatCoord Λ ?_⟩
  let eSum := DFinsupp.mapRange.linearEquiv (Ring.rationalHullEventuallyConstIntCoordEquiv Λ)
  exact (e.trans eSum).isRationallyComplete_iff.mp inferInstance

end NonNoetherianCounterexamples

end Papers.arxiv_2309_12621
