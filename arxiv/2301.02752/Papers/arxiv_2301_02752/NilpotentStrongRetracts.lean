module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, "Finite normal
   subgroups of strongly verbally closed groups", arXiv:2301.02752,
   https://arxiv.org/abs/2301.02752, DOI: https://doi.org/10.1515/jgth-2023-0015. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Torsion.DivisionSubgroup
public import PaperLib.GroupTheory.Torsion.Homocyclic
public import Papers.arxiv_2301_02752.HeisenbergExamples
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Torsion.DivisibleStructure
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Nilpotent Strong Retracts

This module formalizes Section 2 of Filipp D. Denissov, *Finite normal subgroups of strongly
verbally closed groups* (`arXiv:2301.02752`, submitted 2023-01-06; explicit `vN` version suffix
absent in `NOTICE`; `main.tex`, lines 194–308), classifying abelian
strong retracts of unbounded and bounded period, showing that the center of any strong retract is a
direct factor, proving that every nilpotent strong retract is abelian, and combining these results
into the complete characterization of nilpotent strong retracts.

## Main declarations

All declarations live inside `namespace Papers.arxiv_2301_02752`:

* `unbounded_abelian_isStrongRetract_iff_addDivisible`,
  `unbounded_abelian_isStrongRetract_iff_divisible`: an abelian group of unbounded period
  (`Monoid.exponent G = 0`) is a strong retract if and only if it is divisible.
* `bounded_abelian_isStrongRetract_iff_homocyclic`: an abelian group of bounded period
  (`Monoid.exponent G ≠ 0`) is a strong retract if and only if it decomposes as a finite primary
  direct sum of homocyclic groups with pairwise distinct prime bases and positive exponents.
* `center_isRetract_of_isStrongRetract`, `center_isDirectFactor_of_isStrongRetract`: the center
  of any strong retract is a retract and a direct factor.
* `abelian_of_isNilpotent_of_isStrongRetract`: every nilpotent strong retract is abelian.
* `nilpotent_isStrongRetract_iff`: complete classification of nilpotent strong retracts.
* `nilpotentStrongRetract_witness_rat`,
  `nilpotentStrongRetract_witness_zmod_four_prod_zmod_nine`,
  `not_nilpotentStrongRetract_witness_zmod_four_prod_zmod_two`,
  `not_nilpotentStrongRetract_witness_int`,
  `not_nilpotentStrongRetract_witness_dihedralGroup_four`: concrete intended-domain positive and
  negative witnesses.

## Source correspondence

* `main.tex`, Section 2 (lines 194–308):
  - Proposition 1 (lines 212–214):
    `Papers.arxiv_2301_02752.unbounded_abelian_isStrongRetract_iff_divisible`,
    `Papers.arxiv_2301_02752.unbounded_abelian_isStrongRetract_iff_addDivisible`.
  - Proposition 2 (lines 233–240):
    `Papers.arxiv_2301_02752.bounded_abelian_isStrongRetract_iff_homocyclic`.
  - Proposition 3 (lines 280–282):
    `Papers.arxiv_2301_02752.center_isDirectFactor_of_isStrongRetract`,
    `Papers.arxiv_2301_02752.center_isRetract_of_isStrongRetract`.
  - Proposition 4 (lines 294–296):
    `Papers.arxiv_2301_02752.abelian_of_isNilpotent_of_isStrongRetract`.
  - Nilpotent-strong-retract theorem (`RetrTh`, lines 304–307):
    `Papers.arxiv_2301_02752.nilpotent_isStrongRetract_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02752

open PaperLib
open scoped DirectSum

universe u

/-! ### 1. Unbounded-Period Abelian Strong Retracts (Proposition 1) -/

section UnboundedAbelian

private lemma exists_injective_divisible (A : Type u) [AddCommGroup A] :
    ∃ (D : Type u) (_ : AddCommGroup D),
      AddCommGroup.IsDivisible D ∧ ∃ ι : A →+ D, Function.Injective ι := by
  let ev : (A →₀ ℤ) →+ A := (Finsupp.linearCombination ℤ (id : A → A)).toAddMonoidHom
  have hev_surj : Function.Surjective ev := fun a ↦
    ⟨Finsupp.single a (1 : ℤ), by simp [ev]⟩
  let j : (A →₀ ℤ) →+ (A →₀ ℚ) := Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
  have hj_inj : Function.Injective j :=
    Finsupp.mapRange_injective (Int.castAddHom ℚ) (map_zero _) Int.cast_injective
  let K : AddSubgroup (A →₀ ℤ) := ev.ker
  let D : Type u := (A →₀ ℚ) ⧸ K.map j
  have hVdiv : AddCommGroup.IsDivisible (A →₀ ℚ) :=
    ⟨fun x n hn ↦ ⟨(n : ℚ)⁻¹ • x, by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
        one_smul]⟩⟩
  have hDdiv : AddCommGroup.IsDivisible D :=
    _root_.AddCommGroup.instIsDivisibleQuotient (A →₀ ℚ) (K.map j)
  let φ : ((A →₀ ℤ) ⧸ K) →+ D :=
    QuotientAddGroup.lift K ((QuotientAddGroup.mk' (K.map j)).comp j) fun x hx ↦ by
      change QuotientAddGroup.mk' (K.map j) (j x) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, hx, rfl⟩
  have hφ_inj : Function.Injective φ := by
    rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    have hmem : j x ∈ K.map j := (QuotientAddGroup.eq_zero_iff _).mp hq
    obtain ⟨y, hy, hyx⟩ := hmem
    have hxy : x = y := hj_inj hyx.symm
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hxy ▸ hy)
  let e : ((A →₀ ℤ) ⧸ K) ≃+ A := QuotientAddGroup.quotientKerEquivOfSurjective ev hev_surj
  exact ⟨D, inferInstance, hDdiv, φ.comp e.symm.toAddMonoidHom, hφ_inj.comp e.symm.injective⟩

/-- Additive-divisibility formulation of Proposition 1: an abelian group `G : Type u` of unbounded
period (`Monoid.exponent G = 0`) is a strong retract if and only if `Additive G` is divisible
(`AddCommGroup.IsDivisible (Additive G)`). -/
theorem unbounded_abelian_isStrongRetract_iff_addDivisible {G : Type u} [CommGroup G]
    (hexp : Monoid.exponent G = 0) :
    Group.IsStrongRetract G ↔ AddCommGroup.IsDivisible (Additive G) := by
  constructor
  · intro hG
    obtain ⟨D, _, hDdiv, ιA, hιA⟩ := exists_injective_divisible (Additive G)
    let H : Type u := Multiplicative D
    have hHmem : (Group.Variety.generated G).Mem H :=
      (Group.Variety.mem_generated_iff_isMulCommutative_of_exponent_eq_zero hexp).mpr inferInstance
    let ι : G →* H :=
      { toFun := fun g ↦ Multiplicative.ofAdd (ιA (Additive.ofMul g))
        map_one' := by simp
        map_mul' := fun x y ↦ by simp }
    have hι : Function.Injective ι := fun a b hab ↦
      Additive.ofMul.injective (hιA (Multiplicative.ofAdd.injective hab))
    obtain ⟨r, hr⟩ := hG H hHmem ι hι
    rw [AddCommGroup.isDivisible_iff]
    intro x n hn
    obtain ⟨d, hd⟩ := hDdiv.exists_nsmul_eq (ιA x) n hn
    refine ⟨Additive.ofMul (r (Multiplicative.ofAdd d)), ?_⟩
    have hpow : (Multiplicative.ofAdd d : H) ^ n = ι (Additive.toMul x) := by
      change Multiplicative.ofAdd (n • d) = Multiplicative.ofAdd (ιA x)
      rw [hd]
    have hrmap := congrArg r hpow
    rw [map_pow] at hrmap
    have hfix : r (ι (Additive.toMul x)) = Additive.toMul x :=
      DFunLike.congr_fun hr (Additive.toMul x)
    rw [hfix] at hrmap
    exact congrArg Additive.ofMul hrmap
  · intro hdiv H gH hH ι hι
    have hHcomm : IsMulCommutative H :=
      (Group.Variety.mem_generated_iff_isMulCommutative_of_exponent_eq_zero hexp).mp hH
    let _ : CommGroup H := { gH with mul_comm := hHcomm.is_comm.comm }
    let ιA : Additive G →+ Additive H :=
      { toFun := fun x ↦ Additive.ofMul (ι (Additive.toMul x))
        map_zero' := by simp
        map_add' := fun x y ↦ by simp }
    have hιA_inj : Function.Injective ιA := fun a b hab ↦
      Additive.toMul.injective (hι (Additive.ofMul.injective hab))
    let eR : Additive G ≃+ ιA.range := AddMonoidHom.ofInjective hιA_inj
    have hRdiv : AddCommGroup.IsDivisible ιA.range :=
      (AddCommGroup.isDivisible_congr eR).mp hdiv
    let rA : Additive H →+ ιA.range := AddSubgroup.divisibleRetraction ιA.range
    let rG : H →* G :=
      { toFun := fun h ↦ Additive.toMul (eR.symm (rA (Additive.ofMul h)))
        map_one' := by simp
        map_mul' := fun x y ↦ by simp }
    refine ⟨rG, ?_⟩
    ext g
    change Additive.toMul (eR.symm (rA (ιA (Additive.ofMul g)))) = g
    have hmem : rA (ιA (Additive.ofMul g)) = eR (Additive.ofMul g) :=
      AddSubgroup.divisibleRetraction_coe ιA.range (eR (Additive.ofMul g))
    rw [hmem, eR.symm_apply_apply]
    rfl

/-- An abelian group `G : Type u` of unbounded period (`Monoid.exponent G = 0`) is a strong retract
if and only if it is divisible (`∀ g : G, ∀ n : ℕ, n ≠ 0 → ∃ x : G, x ^ n = g`). -/
theorem unbounded_abelian_isStrongRetract_iff_divisible {G : Type u} [CommGroup G]
    (hexp : Monoid.exponent G = 0) :
    Group.IsStrongRetract G ↔ ∀ g : G, ∀ n : ℕ, n ≠ 0 → ∃ x : G, x ^ n = g := by
  rw [unbounded_abelian_isStrongRetract_iff_addDivisible hexp, AddCommGroup.isDivisible_iff]
  constructor
  · intro h g n hn
    obtain ⟨y, hy⟩ := h (Additive.ofMul g) n (Nat.pos_of_ne_zero hn)
    exact ⟨Additive.toMul y, hy⟩
  · intro h x n hn
    obtain ⟨y, hy⟩ := h (Additive.toMul x) n hn.ne'
    exact ⟨Additive.ofMul y, hy⟩

end UnboundedAbelian

/-! ### 2. Bounded-Period Abelian Strong Retracts (Proposition 2) -/

section BoundedAbelian

private lemma directSum_zmod_homocyclic_retraction {I : Type u} {p k : ℕ} (hp : p.Prime)
    {A : Type u} [AddCommGroup A] (hA : ∀ a : A, p ^ k • a = 0)
    (ι : (⨁ _ : I, ZMod (p ^ k)) →+ A) (hι : Function.Injective ι) :
    ∃ r : A →+ ⨁ _ : I, ZMod (p ^ k), r.comp ι = AddMonoidHom.id _ := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  let _ : Module (ZMod (p ^ k)) A := AddCommGroup.zmodModule hA
  obtain ⟨rLin, hrLin⟩ :=
    (Module.Baer.directSum_zmod I (p ^ k)).extension_property
      (ι.toZModLinearMap (p ^ k)) hι LinearMap.id
  exact ⟨rLin.toAddMonoidHom, AddMonoidHom.ext fun x ↦ LinearMap.congr_fun hrLin x⟩

private def primaryCast {A : Type*} [AddCommGroup A] {p q : ℕ} (h : p = q) :
    AddCommGroup.primaryComponent A p →+ AddCommGroup.primaryComponent A q where
  toFun y := ⟨y.1, h ▸ y.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma primaryComponent_pow_eq_zero_of_nsmul_eq_zero {A : Type*} [AddCommGroup A]
    {N : ℕ} (hN : N ≠ 0) (hA : ∀ a : A, N • a = 0) {p : ℕ} (hp : p.Prime)
    (x : AddCommGroup.primaryComponent A p) :
    (p ^ N.factorization p) • x = 0 := by
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]
  obtain ⟨r, hr⟩ := x.2
  have h1 : (p ^ N.factorization p * (N / p ^ N.factorization p)) • x.1 = 0 := by
    rw [Nat.ordProj_mul_ordCompl_eq_self N p]
    exact hA x.1
  have h2 : (p ^ r) • x.1 = 0 := hr
  have hcop : Nat.Coprime (N / p ^ N.factorization p) (p ^ r) :=
    ((Nat.coprime_ordCompl hp hN).symm).pow_right r
  have hmem1 : (N / p ^ N.factorization p) • ((p ^ N.factorization p) • x.1) ∈
      (⊥ : AddSubgroup A) := by
    rw [AddSubgroup.mem_bot, ← mul_nsmul', mul_comm]
    exact h1
  have hmem2 : (p ^ r) • ((p ^ N.factorization p) • x.1) ∈ (⊥ : AddSubgroup A) := by
    rw [AddSubgroup.mem_bot, ← mul_nsmul', mul_comm, mul_nsmul', h2, nsmul_zero]
  exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime hmem1 hmem2 hcop)

private lemma isStrongRetract_homocyclic_directSum {m : ℕ} {p k : Fin m → ℕ} {I : Fin m → Type u}
    (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) :
    Group.IsStrongRetract (Multiplicative (⨁ i : Fin m, ⨁ _ : I i, ZMod (p i ^ k i))) := by
  classical
  let A := ⨁ i : Fin m, ⨁ _ : I i, ZMod (p i ^ k i)
  let M : ℕ := ∏ i : Fin m, p i ^ k i
  have hMpos : 0 < M := Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos (k i)
  have hMkill : ∀ a : A, M • a = 0 := fun a ↦ by
    ext i j
    rw [DFinsupp.nsmul_apply, DFinsupp.nsmul_apply, DFinsupp.zero_apply, DFinsupp.zero_apply]
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r : Fin m ↦ p r ^ k r) (Finset.mem_univ i)
    dsimp only [M]
    rw [hc, mul_comm, mul_nsmul']
    have h0 : (p i ^ k i) • (a i j : ZMod (p i ^ k i)) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (p i ^ k i)), ZMod.natCast_self, zero_smul]
    rw [h0, nsmul_zero]
  have hexp_dvd_M : Monoid.exponent (Multiplicative A) ∣ M :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun a ↦ hMkill (Multiplicative.toAdd a)
  intro H gH hH ι hι
  obtain ⟨hHcomm, hHpow⟩ :=
    Group.Variety.mem_generated_iff_isMulCommutative_and_pow_eq_one.mp hH
  let _ : CommGroup H := { gH with mul_comm := hHcomm.is_comm.comm }
  let B := Additive H
  have hBkill : ∀ b : B, Monoid.exponent (Multiplicative A) • b = 0 := fun b ↦
    hHpow (Additive.toMul b)
  have hBMkill : ∀ b : B, M • b = 0 := fun b ↦ by
    obtain ⟨c, hc⟩ := hexp_dvd_M
    rw [hc, mul_comm, mul_nsmul', hBkill b, nsmul_zero]
  have hBtor : IsAddTorsion B := fun b ↦
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, hMpos, hBMkill b⟩
  let ιA : A →+ B :=
    { toFun := fun a ↦ Additive.ofMul (ι (Multiplicative.ofAdd a))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have hιA_inj : Function.Injective ιA := fun x y hxy ↦
    Multiplicative.ofAdd.injective (hι (Additive.ofMul.injective hxy))
  have hret_i : ∀ i : Fin m,
      ∃ rᵢ : AddCommGroup.primaryComponent B (p i) →+ (⨁ _ : I i, ZMod (p i ^ k i)),
        ∀ x : ⨁ _ : I i, ZMod (p i ^ k i),
          ∃ hx : ιA (DirectSum.of (fun r : Fin m ↦ ⨁ _ : I r, ZMod (p r ^ k r)) i x) ∈
            AddCommGroup.primaryComponent B (p i),
            rᵢ ⟨_, hx⟩ = x := by
    intro i
    let inclᵢ : (⨁ _ : I i, ZMod (p i ^ k i)) →+ AddCommGroup.primaryComponent B (p i) :=
      (ιA.comp (DirectSum.of (fun r : Fin m ↦ ⨁ _ : I r, ZMod (p r ^ k r)) i)).codRestrict
        (AddCommGroup.primaryComponent B (p i)) fun x ↦ by
          refine ⟨k i, ?_⟩
          change (p i ^ k i) •
            ιA (DirectSum.of (fun r : Fin m ↦ ⨁ _ : I r, ZMod (p r ^ k r)) i x) = 0
          rw [← map_nsmul, ← map_nsmul, DirectSum.nsmul_zmod_eq_zero, map_zero, map_zero]
    have hincl_inj : Function.Injective inclᵢ := fun x y hxy ↦
      DirectSum.of_injective i (hιA_inj (congrArg Subtype.val hxy))
    have hcomp_kill : ∀ y : AddCommGroup.primaryComponent B (p i), (p i ^ k i) • y = 0 := by
      intro y
      have hfac_M : M.factorization (p i) = k i := by
        dsimp only [M]
        rw [Nat.factorization_prod fun r _ ↦ (pow_pos (hp r).pos (k r)).ne']
        rw [Finset.sum_apply']
        rw [Finset.sum_eq_single i]
        · rw [(hp i).factorization_pow, Finsupp.single_eq_same]
        · intro r _ hri
          rw [(hp r).factorization_pow, Finsupp.single_eq_of_ne (fun heq ↦ hri (hinj heq.symm))]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hkill_M := primaryComponent_pow_eq_zero_of_nsmul_eq_zero hMpos.ne' hBMkill (hp i) y
      rwa [hfac_M] at hkill_M
    obtain ⟨rᵢ, hrᵢ⟩ := directSum_zmod_homocyclic_retraction (hp i) hcomp_kill inclᵢ hincl_inj
    refine ⟨rᵢ, fun x ↦ ?_⟩
    have hx : ιA (DirectSum.of (fun r : Fin m ↦ ⨁ _ : I r, ZMod (p r ^ k r)) i x) ∈
        AddCommGroup.primaryComponent B (p i) := (inclᵢ x).2
    exact ⟨hx, DFunLike.congr_fun hrᵢ x⟩
  choose r_comp hr_comp using hret_i
  let primEquiv := hBtor.primaryDirectSumEquiv
  let toA : (⨁ q : Nat.Primes, AddCommGroup.primaryComponent B q.1) →+ A :=
    DirectSum.toAddMonoid fun q : Nat.Primes ↦
      if hq : ∃ i : Fin m, p i = q.1 then
        let i := hq.choose
        let hi : p i = q.1 := hq.choose_spec
        (DirectSum.of (fun r : Fin m ↦ ⨁ _ : I r, ZMod (p r ^ k r)) i).comp
          ((r_comp i).comp (primaryCast hi.symm))
      else 0
  let rAdd : B →+ A := toA.comp primEquiv.symm.toAddMonoidHom
  have hrAdd : rAdd.comp ιA = AddMonoidHom.id A := by
    apply DirectSum.addHom_ext
    intro i x
    simp only [AddMonoidHom.comp_apply, rAdd, AddEquiv.coe_toAddMonoidHom]
    obtain ⟨hx, hrx⟩ := hr_comp i x
    let q : Nat.Primes := ⟨p i, hp i⟩
    have hsymm : primEquiv.symm
        (ιA (DirectSum.of (fun r : Fin m ↦ ⨁ _ : I r, ZMod (p r ^ k r)) i x)) =
        DirectSum.of (fun q' : Nat.Primes ↦ AddCommGroup.primaryComponent B q'.1) q ⟨_, hx⟩ :=
      hBtor.primaryDirectSumEquiv_symm_coe q ⟨_, hx⟩
    rw [hsymm]
    dsimp only [toA]
    rw [DirectSum.toAddMonoid_of]
    have hqex : ∃ j : Fin m, p j = q.1 := ⟨i, rfl⟩
    rw [dite_eq_left hqex]
    have hval : ∀ (j : Fin m) (hj : p j = p i),
        DirectSum.of (fun r : Fin m ↦ ⨁ _ : I r, ZMod (p r ^ k r)) j
          (r_comp j (primaryCast hj.symm ⟨_, hx⟩)) =
        DirectSum.of (fun r : Fin m ↦ ⨁ _ : I r, ZMod (p r ^ k r)) i (r_comp i ⟨_, hx⟩) := by
      intro j hj
      have hji : j = i := hinj hj
      subst hji
      rfl
    exact (hval hqex.choose hqex.choose_spec).trans
      (congrArg (DirectSum.of (fun r : Fin m ↦ ⨁ _ : I r, ZMod (p r ^ k r)) i) hrx)
  refine ⟨
    { toFun := fun h ↦ Multiplicative.ofAdd (rAdd (Additive.ofMul h))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }, ?_⟩
  refine MonoidHom.ext fun a ↦ ?_
  change Multiplicative.ofAdd ((rAdd.comp ιA) (Multiplicative.toAdd a)) = a
  rw [hrAdd, AddMonoidHom.id_apply]
  rfl

private def zmodPowEmbed {p k s : ℕ} (hk : k ≤ s) : ZMod (p ^ k) →+ ZMod (p ^ s) :=
  ZMod.lift (p ^ k)
    ⟨zmultiplesHom (ZMod (p ^ s)) ((p ^ (s - k) : ℕ) : ZMod (p ^ s)), by
      rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_add,
        Nat.add_sub_of_le hk, ZMod.natCast_self]⟩

private lemma zmodPowEmbed_natCast {p k s : ℕ} (hk : k ≤ s) (n : ℕ) :
    zmodPowEmbed hk (n : ZMod (p ^ k)) = ((n * p ^ (s - k) : ℕ) : ZMod (p ^ s)) := by
  have h1 : (n : ZMod (p ^ k)) = ((n : ℤ) : ZMod (p ^ k)) := by norm_cast
  rw [h1, zmodPowEmbed, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul,
    ← Nat.cast_mul]

private lemma zmodPowEmbed_injective {p k s : ℕ} (hp : p.Prime) (hk : k ≤ s) :
    Function.Injective (zmodPowEmbed (p := p) hk) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have : NeZero (p ^ s) := ⟨(pow_pos hp.pos s).ne'⟩
  intro x y hxy
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, zmodPowEmbed_natCast,
    zmodPowEmbed_natCast] at hxy
  have h1 : x.val * p ^ (s - k) < p ^ s := by
    calc x.val * p ^ (s - k) < p ^ k * p ^ (s - k) :=
          Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) (pow_pos hp.pos (s - k))
      _ = p ^ s := by rw [← pow_add, Nat.add_sub_of_le hk]
  have h2 : y.val * p ^ (s - k) < p ^ s := by
    calc y.val * p ^ (s - k) < p ^ k * p ^ (s - k) :=
          Nat.mul_lt_mul_of_pos_right (ZMod.val_lt y) (pow_pos hp.pos (s - k))
      _ = p ^ s := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hval := congrArg ZMod.val hxy
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at hval
  exact ZMod.val_injective (p ^ k) (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (s - k)) hval)

private lemma primary_directSum_exponent_eq_of_isStrongRetract {G : Type u} [CommGroup G]
    (hexp : Monoid.exponent G ≠ 0) (hG : Group.IsStrongRetract G)
    {p : ℕ} (hp : p.Prime) {κ : Type u} {e : κ → ℕ}
    (he : ∀ j, 1 ≤ e j ∧ e j ≤ (Monoid.exponent G).factorization p)
    (eP : AddCommGroup.primaryComponent (Additive G) p ≃+ ⨁ j : κ, ZMod (p ^ e j)) :
    ∀ j : κ, e j = (Monoid.exponent G).factorization p := by
  classical
  let N := Monoid.exponent G
  let s := N.factorization p
  have hNpos : 0 < N := Nat.pos_of_ne_zero hexp
  have hAtor : IsAddTorsion (Additive G) := fun a ↦
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hNpos, Monoid.pow_exponent_eq_one (Additive.toMul a)⟩
  let primEquiv := hAtor.primaryDirectSumEquiv
  let q₀ : Nat.Primes := ⟨p, hp⟩
  let Rest := ⨁ q : {q : Nat.Primes // q ≠ q₀}, AddCommGroup.primaryComponent (Additive G) q.1.1
  let H_add : Type u := (⨁ _ : κ, ZMod (p ^ s)) × Rest
  have hHkill : ∀ x : H_add, N • x = 0 := by
    rintro ⟨u, v⟩
    refine Prod.ext ?_ ?_
    · obtain ⟨c, hc⟩ := Nat.ordProj_dvd N p
      change N • u = 0
      rw [hc, mul_comm, mul_nsmul', DirectSum.nsmul_zmod_eq_zero, nsmul_zero]
    · change N • v = 0
      refine DFinsupp.ext fun q ↦ ?_
      rw [DFinsupp.nsmul_apply, DFinsupp.zero_apply]
      apply Subtype.ext
      rw [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]
      exact Monoid.pow_exponent_eq_one (Additive.toMul (v q).1)
  let H : Type u := Multiplicative H_add
  have hHmem : (Group.Variety.generated G).Mem H :=
    Group.Variety.mem_generated_iff_isMulCommutative_and_pow_eq_one.mpr
      ⟨inferInstance, fun h ↦ hHkill (Multiplicative.toAdd h)⟩
  let embedP : (⨁ j : κ, ZMod (p ^ e j)) →+ (⨁ _ : κ, ZMod (p ^ s)) :=
    DirectSum.map fun j ↦ zmodPowEmbed (he j).2
  have hembedP_inj : Function.Injective embedP := fun x y hxy ↦ by
    refine DFinsupp.ext fun j ↦ ?_
    have hj := congrArg (fun z : ⨁ _ : κ, ZMod (p ^ s) ↦ z j) hxy
    rw [DirectSum.map_apply, DirectSum.map_apply] at hj
    exact zmodPowEmbed_injective hp (he j).2 hj
  let toH : (⨁ q : Nat.Primes, AddCommGroup.primaryComponent (Additive G) q.1) →+ H_add :=
    DirectSum.toAddMonoid fun q : Nat.Primes ↦
      if hq : q = q₀ then
        (AddMonoidHom.inl (⨁ _ : κ, ZMod (p ^ s)) Rest).comp
          (embedP.comp (eP.toAddMonoidHom.comp (primaryCast (congrArg Subtype.val hq))))
      else
        (AddMonoidHom.inr (⨁ _ : κ, ZMod (p ^ s)) Rest).comp
          (DirectSum.of (fun r : {r : Nat.Primes // r ≠ q₀} ↦
            AddCommGroup.primaryComponent (Additive G) r.1.1) ⟨q, hq⟩)
  have htoH_inj : Function.Injective toH := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_sum : x = ∑ q ∈ x.support, DirectSum.of
        (fun r : Nat.Primes ↦ AddCommGroup.primaryComponent (Additive G) r.1) q (x q) :=
      (DFinsupp.sum_single (f := x)).symm
    have htoH_fst : (toH x).1 = embedP (eP (x q₀)) := by
      conv_lhs => rw [hx_sum, map_sum]
      rw [Prod.fst_sum]
      by_cases hq0 : q₀ ∈ x.support
      · rw [Finset.sum_eq_single q₀]
        · dsimp only [toH]
          rw [DirectSum.toAddMonoid_of, dite_eq_left rfl]
          rfl
        · intro q _ hqne
          dsimp only [toH]
          rw [DirectSum.toAddMonoid_of, dite_eq_right hqne]
          rfl
        · intro h; exact absurd hq0 h
      · have hx0 : x q₀ = 0 := DFinsupp.notMem_support_iff.mp hq0
        rw [hx0, map_zero, map_zero]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hqne : q ≠ q₀ := fun heq ↦ hq0 (heq ▸ hq)
        dsimp only [toH]
        rw [DirectSum.toAddMonoid_of, dite_eq_right hqne]
        rfl
    have htoH_snd : ∀ (q : Nat.Primes) (hq : q ≠ q₀), (toH x).2 ⟨q, hq⟩ = x q := by
      intro q hq
      let evalQ : Rest →+ AddCommGroup.primaryComponent (Additive G) q.1 :=
        DFinsupp.evalAddMonoidHom (⟨q, hq⟩ : {r : Nat.Primes // r ≠ q₀})
      change evalQ (toH x).2 = x q
      conv_lhs => rw [hx_sum, map_sum, Prod.snd_sum, map_sum]
      let βR : {r : Nat.Primes // r ≠ q₀} → Type u :=
        fun r ↦ AddCommGroup.primaryComponent (Additive G) r.1.1
      by_cases hqmem : q ∈ x.support
      · rw [Finset.sum_eq_single q]
        · dsimp only [toH, evalQ]
          rw [DirectSum.toAddMonoid_of, dite_eq_right hq]
          exact DirectSum.of_eq_same (β := βR) ⟨q, hq⟩ (x q)
        · intro r _ hrq
          dsimp only [toH, evalQ]
          rw [DirectSum.toAddMonoid_of]
          by_cases hr0 : r = q₀
          · rw [dite_eq_left hr0]; rfl
          · rw [dite_eq_right hr0]
            exact DFinsupp.single_eq_of_ne
              (fun heq : (⟨q, hq⟩ : {r : Nat.Primes // r ≠ q₀}) = ⟨r, hr0⟩ ↦
                hrq (congrArg Subtype.val heq).symm)
        · intro h; exact absurd hqmem h
      · have hx0 : x q = 0 := DFinsupp.notMem_support_iff.mp hqmem
        rw [hx0]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrq : r ≠ q := fun heq ↦ hqmem (heq ▸ hr)
        dsimp only [toH, evalQ]
        rw [DirectSum.toAddMonoid_of]
        by_cases hr0 : r = q₀
        · rw [dite_eq_left hr0]; rfl
        · rw [dite_eq_right hr0]
          exact DFinsupp.single_eq_of_ne
            (fun heq : (⟨q, hq⟩ : {r : Nat.Primes // r ≠ q₀}) = ⟨r, hr0⟩ ↦
              hrq (congrArg Subtype.val heq).symm)
    refine DFinsupp.ext fun q ↦ ?_
    by_cases hq : q = q₀
    · subst hq
      have h1 : embedP (eP (x q₀)) = 0 := htoH_fst.symm.trans (congrArg Prod.fst hx)
      exact eP.injective (hembedP_inj (h1.trans (map_zero embedP).symm) |>.trans (map_zero eP).symm)
    · have h2 : (toH x).2 ⟨q, hq⟩ = 0 := congrArg (fun p : H_add ↦ p.2 ⟨q, hq⟩) hx
      exact (htoH_snd q hq).symm.trans h2
  let ιAdd : Additive G →+ H_add := toH.comp primEquiv.symm.toAddMonoidHom
  have hιAdd_inj : Function.Injective ιAdd := htoH_inj.comp primEquiv.symm.injective
  let ι : G →* H :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ιAdd (Additive.ofMul g))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Additive.ofMul.injective (hιAdd_inj (Multiplicative.ofAdd.injective hab))
  obtain ⟨r, hr⟩ := hG H hHmem ι hι_inj
  let rAdd : H_add →+ Additive G :=
    { toFun := fun x ↦ Additive.ofMul (r (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have hrAdd : ∀ a : Additive G, rAdd (ιAdd a) = a := fun a ↦
    congrArg Additive.ofMul (DFunLike.congr_fun hr (Additive.toMul a))
  intro j₀
  by_contra hne
  have hlt : e j₀ < s := Nat.lt_of_le_of_ne (he j₀).2 hne
  have hj1 : 1 ≤ e j₀ := (he j₀).1
  have : NeZero (p ^ e j₀) := ⟨(pow_pos hp.pos (e j₀)).ne'⟩
  have : NeZero (p ^ s) := ⟨(pow_pos hp.pos s).ne'⟩
  let yS : ⨁ _ : κ, ZMod (p ^ s) := DirectSum.of (fun _ : κ ↦ ZMod (p ^ s)) j₀ 1
  let yH : H_add := (yS, 0)
  let xE : ⨁ j : κ, ZMod (p ^ e j) :=
    DirectSum.of (fun j : κ ↦ ZMod (p ^ e j)) j₀ ((p ^ (e j₀ - 1) : ℕ) : ZMod (p ^ e j₀))
  let aG : Additive G := (eP.symm xE).1
  have hι_aG : ιAdd aG = (p ^ (s - 1)) • yH := by
    have hsymm : primEquiv.symm aG =
        DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent (Additive G) q.1) q₀
          (eP.symm xE) := hAtor.primaryDirectSumEquiv_symm_coe q₀ (eP.symm xE)
    dsimp only [ιAdd]
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hsymm]
    dsimp only [toH]
    rw [DirectSum.toAddMonoid_of, dite_eq_left rfl]
    refine Prod.ext ?_ (by change (0 : Rest) = (p ^ (s - 1)) • (0 : Rest); rw [nsmul_zero])
    change embedP (eP (eP.symm xE)) = (p ^ (s - 1)) • yS
    rw [eP.apply_symm_apply]
    dsimp only [embedP, xE, yS]
    rw [DirectSum.map_of, ← map_nsmul]
    congr 1
    rw [zmodPowEmbed_natCast, ← pow_add, nsmul_eq_mul, mul_one]
    have hexp_eq : e j₀ - 1 + (s - e j₀) = s - 1 := by omega
    rw [hexp_eq]
  have hr_eq : (p ^ (s - 1)) • rAdd yH = aG := by
    rw [← map_nsmul, ← hι_aG, hrAdd]
  have hr_mem : rAdd yH ∈ AddCommGroup.primaryComponent (Additive G) p := by
    refine ⟨s, ?_⟩
    rw [← map_nsmul]
    have hps_yH : (p ^ s) • yH = 0 :=
      Prod.ext (DirectSum.nsmul_zmod_eq_zero (p ^ s) yS) (nsmul_zero _)
    rw [hps_yH, map_zero]
  let zE : ⨁ j : κ, ZMod (p ^ e j) := eP ⟨rAdd yH, hr_mem⟩
  have hz_eq : (p ^ (s - 1)) • zE = xE := by
    apply eP.symm.injective
    apply Subtype.ext
    rw [map_nsmul, AddSubgroup.coe_nsmul]
    change (p ^ (s - 1)) • (eP.symm (eP ⟨rAdd yH, hr_mem⟩)).1 = aG
    rw [eP.symm_apply_apply]
    exact hr_eq
  have hcoord := DFunLike.congr_fun hz_eq j₀
  rw [DFinsupp.nsmul_apply] at hcoord
  have hle_pred : e j₀ ≤ s - 1 := by omega
  obtain ⟨c, hc⟩ := pow_dvd_pow p hle_pred
  have hzero : (p ^ (s - 1)) • zE j₀ = 0 := by
    rw [hc, mul_comm, mul_nsmul']
    have hkill : (p ^ e j₀) • zE j₀ = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ e j₀)), ZMod.natCast_self, zero_smul]
    rw [hkill, nsmul_zero]
  have hxj0 : xE j₀ = ((p ^ (e j₀ - 1) : ℕ) : ZMod (p ^ e j₀)) := by
    dsimp only [xE]
    exact DirectSum.of_eq_same j₀ _
  rw [hzero, hxj0] at hcoord
  have hlt_pow : p ^ (e j₀ - 1) < p ^ e j₀ :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hval := congrArg ZMod.val hcoord.symm
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_pow, ZMod.val_zero] at hval
  exact (pow_pos hp.pos (e j₀ - 1)).ne' hval

private noncomputable def primaryFinDirectSumEquiv {A : Type u} [AddCommGroup A]
    {m : ℕ} {Pset : Finset ℕ} (eFin : Pset ≃ Fin m)
    {p k : Fin m → ℕ} {I : Fin m → Type u}
    (hp_eq : ∀ i, p i = (eFin.symm i).1)
    (hp_prime : ∀ i, (p i).Prime)
    (hzero : ∀ q : Nat.Primes, q.1 ∉ Pset → ∀ y : AddCommGroup.primaryComponent A q.1, y = 0)
    (eI : ∀ i : Fin m,
      AddCommGroup.primaryComponent A (p i) ≃+ ⨁ _ : I i, ZMod (p i ^ k i)) :
    (⨁ q : Nat.Primes, AddCommGroup.primaryComponent A q.1) ≃+
      (⨁ i : Fin m, ⨁ _ : I i, ZMod (p i ^ k i)) := by
  classical
  let P : Nat.Primes → Type u := fun q ↦ AddCommGroup.primaryComponent A q.1
  let Q : Fin m → Type u := fun r ↦ ⨁ _ : I r, ZMod (p r ^ k r)
  let fwdMap : ∀ q : Nat.Primes, P q →+ (⨁ r : Fin m, Q r) := fun q ↦
    if hq : q.1 ∈ Pset then
      let i : Fin m := eFin ⟨q.1, hq⟩
      have hpi : q.1 = p i := by rw [hp_eq i]; simp [i]
      (DirectSum.of Q i).comp ((eI i).toAddMonoidHom.comp (primaryCast hpi))
    else 0
  let fwd : (⨁ q : Nat.Primes, P q) →+ (⨁ i : Fin m, Q i) :=
    DirectSum.toAddMonoid fwdMap
  let bwdMap : ∀ i : Fin m, Q i →+ (⨁ q : Nat.Primes, P q) := fun i ↦
    (DirectSum.of P (⟨p i, hp_prime i⟩ : Nat.Primes)).comp (eI i).symm.toAddMonoidHom
  let bwd : (⨁ i : Fin m, Q i) →+ (⨁ q : Nat.Primes, P q) :=
    DirectSum.toAddMonoid bwdMap
  have hbf : ∀ x, bwd (fwd x) = x := fun x ↦ by
    change (bwd.comp fwd) x = AddMonoidHom.id _ x
    congr 1
    apply DirectSum.addHom_ext
    intro q y
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, fwd, DirectSum.toAddMonoid_of]
    dsimp only [fwdMap]
    by_cases hq : q.1 ∈ Pset
    · rw [dite_eq_left hq]
      simp only [AddMonoidHom.comp_apply, bwd, DirectSum.toAddMonoid_of, bwdMap,
        AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      have hpi : q.1 = p (eFin ⟨q.1, hq⟩) := by rw [hp_eq]; simp
      have hqeq : (⟨p (eFin ⟨q.1, hq⟩), hp_prime (eFin ⟨q.1, hq⟩)⟩ : Nat.Primes) = q :=
        Subtype.ext hpi.symm
      refine DFinsupp.ext fun r ↦ ?_
      by_cases hr : r = q
      · subst hr
        rw [DirectSum.of_eq_same]
        have hcast : ∀ (q' : Nat.Primes) (hq' : q' = r) (y' : P q'),
            y'.1 = y.1 → (DirectSum.of P q' y') r = y := by
          intro q' hq' y' hy'
          subst hq'
          rw [DirectSum.of_eq_same]
          exact Subtype.ext hy'
        exact hcast _ hqeq (primaryCast hpi y) rfl
      · have hr' : r ≠ ⟨p (eFin ⟨q.1, hq⟩), hp_prime (eFin ⟨q.1, hq⟩)⟩ := fun heq ↦
          hr (heq.trans hqeq)
        rw [DirectSum.of_eq_of_ne (β := P) _ r _ hr',
          DirectSum.of_eq_of_ne (β := P) q r _ hr]
    · rw [dite_eq_right hq]
      simp only [AddMonoidHom.zero_apply, map_zero]
      rw [hzero q hq y, map_zero]
  have hfb : ∀ z, fwd (bwd z) = z := fun z ↦ by
    change (fwd.comp bwd) z = AddMonoidHom.id _ z
    congr 1
    apply DirectSum.addHom_ext
    intro i x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    have hbwd_of : bwd (DirectSum.of Q i x) =
        DirectSum.of P (⟨p i, hp_prime i⟩ : Nat.Primes) ((eI i).symm x) :=
      DirectSum.toAddMonoid_of bwdMap i x
    rw [hbwd_of]
    have hfwd_of : fwd (DirectSum.of P (⟨p i, hp_prime i⟩ : Nat.Primes) ((eI i).symm x)) =
        fwdMap (⟨p i, hp_prime i⟩ : Nat.Primes) ((eI i).symm x) :=
      DirectSum.toAddMonoid_of fwdMap (⟨p i, hp_prime i⟩ : Nat.Primes) ((eI i).symm x)
    rw [hfwd_of]
    have hmem : p i ∈ Pset := by rw [hp_eq i]; exact (eFin.symm i).2
    have hieq : eFin ⟨p i, hmem⟩ = i := by
      have hsub : (⟨p i, hmem⟩ : Pset) = eFin.symm i := Subtype.ext (hp_eq i)
      rw [hsub, eFin.apply_symm_apply]
    have hfwd_mem : fwdMap (⟨p i, hp_prime i⟩ : Nat.Primes) ((eI i).symm x) =
        DirectSum.of Q (eFin ⟨p i, hmem⟩)
          (eI (eFin ⟨p i, hmem⟩) (primaryCast (congrArg p hieq.symm) ((eI i).symm x))) := by
      dsimp only [fwdMap]
      rw [dite_eq_left hmem]
      rfl
    rw [hfwd_mem]
    have hval : ∀ (j : Fin m) (hj : j = i) (y : AddCommGroup.primaryComponent A (p j)),
        y.1 = ((eI i).symm x).1 → DirectSum.of Q j (eI j y) = DirectSum.of Q i x := by
      intro j hj y hy
      subst hj
      have hy' : y = (eI j).symm x := Subtype.ext hy
      rw [hy', (eI j).apply_symm_apply]
    exact hval (eFin ⟨p i, hmem⟩) hieq _ rfl
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hbf
      right_inv := hfb
      map_add' := fwd.map_add }

/-- An abelian group `G : Type u` of bounded period (`Monoid.exponent G ≠ 0`) is a strong retract
if and only if it is isomorphic to a finite primary direct sum of homocyclic cyclic groups
`Multiplicative (⨁ i : Fin m, ⨁ _ : I i, ZMod (p i ^ k i))` with pairwise distinct primes `p i`
and positive exponents `k i`. -/
theorem bounded_abelian_isStrongRetract_iff_homocyclic {G : Type u} [CommGroup G]
    (hexp : Monoid.exponent G ≠ 0) :
    Group.IsStrongRetract G ↔
      ∃ (m : ℕ) (p : Fin m → ℕ) (k : Fin m → ℕ) (I : Fin m → Type u),
        Function.Injective p ∧ (∀ i, Nat.Prime (p i)) ∧ (∀ i, 0 < k i) ∧
        Nonempty (G ≃* Multiplicative (⨁ i : Fin m, ⨁ _ : I i, ZMod (p i ^ k i))) := by
  classical
  constructor
  · intro hG
    let N := Monoid.exponent G
    have hNpos : 0 < N := Nat.pos_of_ne_zero hexp
    let Pset : Finset ℕ := N.primeFactors
    let eFin : Pset ≃ Fin Pset.card := Pset.equivFin
    let m : ℕ := Pset.card
    let p : Fin m → ℕ := fun i ↦ (eFin.symm i).1
    let k : Fin m → ℕ := fun i ↦ N.factorization (p i)
    have hp_prime : ∀ i : Fin m, (p i).Prime := fun i ↦
      Nat.prime_of_mem_primeFactors (eFin.symm i).2
    have hp_inj : Function.Injective p := fun i j hij ↦
      eFin.symm.injective (Subtype.ext hij)
    have hk_pos : ∀ i : Fin m, 0 < k i := fun i ↦
      Nat.Prime.factorization_pos_of_dvd (hp_prime i) hexp
        (Nat.dvd_of_mem_primeFactors (eFin.symm i).2)
    have hdecomp : ∀ i : Fin m,
        ∃ (Iᵢ : Type u), Nonempty (AddCommGroup.primaryComponent (Additive G) (p i) ≃+
          ⨁ _ : Iᵢ, ZMod (p i ^ k i)) := by
      intro i
      have hbound : ∀ x : AddCommGroup.primaryComponent (Additive G) (p i),
          (p i ^ k i) • x = 0 :=
        primaryComponent_pow_eq_zero_of_nsmul_eq_zero hexp
          (fun a ↦ Monoid.pow_exponent_eq_one (Additive.toMul a)) (hp_prime i)
      obtain ⟨κ, e, he, ⟨eP⟩⟩ :=
        AddCommGroup.exists_addEquiv_directSum_zmod_prime_pow_of_pow_nsmul_eq_zero
          (hp_prime i) (k i) hbound
      have he_const : ∀ j : κ, e j = k i :=
        primary_directSum_exponent_eq_of_isStrongRetract hexp hG (hp_prime i) he eP
      let castEquiv : (⨁ j : κ, ZMod (p i ^ e j)) ≃+ (⨁ _ : κ, ZMod (p i ^ k i)) :=
        DFinsupp.mapRange.addEquiv fun j ↦ AddEquiv.cast (by rw [he_const j])
      exact ⟨κ, ⟨eP.trans castEquiv⟩⟩
    choose I hI using hdecomp
    let eI : ∀ i : Fin m,
        AddCommGroup.primaryComponent (Additive G) (p i) ≃+ ⨁ _ : I i, ZMod (p i ^ k i) :=
      fun i ↦ Classical.choice (hI i)
    have hAtor : IsAddTorsion (Additive G) := fun a ↦
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨N, hNpos, Monoid.pow_exponent_eq_one (Additive.toMul a)⟩
    have hzero : ∀ q : Nat.Primes, q.1 ∉ Pset →
        ∀ y : AddCommGroup.primaryComponent (Additive G) q.1, y = 0 := by
      intro q hq y
      have hndvd : ¬ q.1 ∣ N := fun hdvd ↦ hq (Nat.mem_primeFactors.mpr ⟨q.2, hdvd, hexp⟩)
      have hfac0 : (Monoid.exponent G).factorization q.1 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      have hk0 := primaryComponent_pow_eq_zero_of_nsmul_eq_zero hexp
        (fun a ↦ Monoid.pow_exponent_eq_one (Additive.toMul a)) q.2 y
      rw [hfac0, pow_zero, one_nsmul] at hk0
      exact hk0
    let sumEquiv : Additive G ≃+ (⨁ i : Fin m, ⨁ _ : I i, ZMod (p i ^ k i)) :=
      hAtor.primaryDirectSumEquiv.symm.trans
        (primaryFinDirectSumEquiv eFin (fun _ ↦ rfl) hp_prime hzero eI)
    let mulEquiv : G ≃* Multiplicative (⨁ i : Fin m, ⨁ _ : I i, ZMod (p i ^ k i)) :=
      { toFun := fun g ↦ Multiplicative.ofAdd (sumEquiv (Additive.ofMul g))
        invFun := fun y ↦ Additive.toMul (sumEquiv.symm (Multiplicative.toAdd y))
        left_inv := fun g ↦ by simp
        right_inv := fun y ↦ by simp
        map_mul' := fun x y ↦ by simp }
    exact ⟨m, p, k, I, hp_inj, hp_prime, hk_pos, ⟨mulEquiv⟩⟩
  · rintro ⟨m, p, k, I, hinj, hp, _, ⟨e⟩⟩
    exact (isStrongRetract_homocyclic_directSum hinj hp).of_mulEquiv e.symm

end BoundedAbelian

/-! ### 3. Center Splitting and Nilpotent Strong Retract Classification (Props. 3–4, `RetrTh`) -/

section NilpotentAndWitnesses

/-- The center `Subgroup.center G` of a strong retract `G : Type u` is a retract of `G`. -/
theorem center_isRetract_of_isStrongRetract {G : Type u} [Group G]
    (hG : Group.IsStrongRetract G) :
    (Subgroup.center G).IsRetract := by
  let Z := Subgroup.center G
  have hZ : Z ≤ Subgroup.center G := le_rfl
  have hmem : (Group.Variety.generated G).Mem (Group.SelfCentralProduct Z hZ) :=
    Group.Variety.mem_generated_selfCentralProduct Z hZ
  obtain ⟨r, hr⟩ := hG (Group.SelfCentralProduct Z hZ) hmem
    (Group.SelfCentralProduct.inl (Z := Z) (hZ := hZ)) Group.SelfCentralProduct.inl_injective
  have hrmul : ∀ g : G, r (Group.SelfCentralProduct.inl (Z := Z) (hZ := hZ) g) = g :=
    DFunLike.congr_fun hr
  have hr_inr_mem : ∀ g : G, r (Group.SelfCentralProduct.inr (Z := Z) (hZ := hZ) g) ∈ Z := by
    intro g
    rw [Subgroup.mem_center_iff]
    intro x
    have hc := Group.SelfCentralProduct.commute_inl_inr (Z := Z) (hZ := hZ) x g
    have hrc := congrArg r hc.eq
    simp only [map_mul, hrmul] at hrc
    exact hrc
  refine ⟨(r.comp (Group.SelfCentralProduct.inr (Z := Z) (hZ := hZ))).codRestrict Z hr_inr_mem, ?_⟩
  ext ⟨z, hz⟩
  change r (Group.SelfCentralProduct.inr (Z := Z) (hZ := hZ) z) = z
  rw [← Group.SelfCentralProduct.inl_eq_inr_of_mem hz, hrmul]

/-- The center `Subgroup.center G` of a strong retract `G : Type u` is a direct factor of `G`,
admitting a normal complement `K` with `IsCompl (Subgroup.center G) K`. -/
theorem center_isDirectFactor_of_isStrongRetract {G : Type u} [Group G]
    (hG : Group.IsStrongRetract G) :
    ∃ K : Subgroup G, K.Normal ∧ IsCompl (Subgroup.center G) K :=
  Subgroup.isRetract_iff_exists_isCompl_normal.mp (center_isRetract_of_isStrongRetract hG)

/-- Every nilpotent strong retract `G : Type u` is abelian (`IsMulCommutative G`). -/
theorem abelian_of_isNilpotent_of_isStrongRetract {G : Type u} [Group G] [Group.IsNilpotent G]
    (hG : Group.IsStrongRetract G) : IsMulCommutative G := by
  obtain ⟨K, hKnorm, hcompl⟩ := center_isDirectFactor_of_isStrongRetract hG
  have hKbot : K = ⊥ := by
    by_contra hKne
    have hinf := Group.IsNilpotent.inf_center_ne_bot_of_normal hKne
    rw [inf_comm, hcompl.inf_eq_bot] at hinf
    exact hinf rfl
  have hZtop : Subgroup.center G = ⊤ := by
    have hsup := hcompl.sup_eq_top
    rwa [hKbot, sup_bot_eq] at hsup
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  have hy : y ∈ Subgroup.center G := hZtop ▸ Subgroup.mem_top y
  exact Subgroup.mem_center_iff.mp hy x

/-- **Complete characterization of nilpotent strong retracts**: a nilpotent group `G : Type u` is
a strong retract if and only if `G` is abelian and is either divisible or of bounded period
decomposing as a finite primary direct sum of homocyclic groups with distinct prime bases and
positive exponents. -/
theorem nilpotent_isStrongRetract_iff {G : Type u} [gG : Group G] [Group.IsNilpotent G] :
    Group.IsStrongRetract G ↔
      IsMulCommutative G ∧
        ((∀ g : G, ∀ n : ℕ, n ≠ 0 → ∃ x : G, x ^ n = g) ∨
          (Monoid.exponent G ≠ 0 ∧
            ∃ (m : ℕ) (p : Fin m → ℕ) (k : Fin m → ℕ) (I : Fin m → Type u),
              Function.Injective p ∧ (∀ i, Nat.Prime (p i)) ∧ (∀ i, 0 < k i) ∧
              Nonempty (G ≃* Multiplicative (⨁ i : Fin m, ⨁ _ : I i, ZMod (p i ^ k i))))) := by
  constructor
  · intro hG
    have hcomm : IsMulCommutative G := abelian_of_isNilpotent_of_isStrongRetract hG
    let _ : CommGroup G := { gG with mul_comm := hcomm.is_comm.comm }
    refine ⟨hcomm, ?_⟩
    by_cases hexp : Monoid.exponent G = 0
    · exact Or.inl ((unbounded_abelian_isStrongRetract_iff_divisible hexp).mp hG)
    · exact Or.inr ⟨hexp, (bounded_abelian_isStrongRetract_iff_homocyclic hexp).mp hG⟩
  · rintro ⟨hcomm, hdiv | ⟨hexp, hhom⟩⟩
    · let _ : CommGroup G := { gG with mul_comm := hcomm.is_comm.comm }
      by_cases hexp : Monoid.exponent G = 0
      · exact (unbounded_abelian_isStrongRetract_iff_divisible hexp).mpr hdiv
      · have hsub : Subsingleton G := by
          refine subsingleton_of_forall_eq 1 fun g ↦ ?_
          obtain ⟨x, hx⟩ := hdiv g (Monoid.exponent G) hexp
          rw [← hx, Monoid.pow_exponent_eq_one]
        intro H _ _ ι _
        refine ⟨1, ?_⟩
        ext g
        exact Subsingleton.elim _ _
    · let _ : CommGroup G := { gG with mul_comm := hcomm.is_comm.comm }
      exact (bounded_abelian_isStrongRetract_iff_homocyclic hexp).mpr hhom

/-- Concrete positive witness (unbounded period, divisible): `Multiplicative ℚ` is nontrivial,
nilpotent, of unbounded period, divisible, and a strong retract. -/
theorem nilpotentStrongRetract_witness_rat :
    Nontrivial (Multiplicative ℚ) ∧ Group.IsNilpotent (Multiplicative ℚ) ∧
      Monoid.exponent (Multiplicative ℚ) = 0 ∧
      AddCommGroup.IsDivisible (Additive (Multiplicative ℚ)) ∧
      Group.IsStrongRetract (Multiplicative ℚ) := by
  have hexp : Monoid.exponent (Multiplicative ℚ) = 0 := by
    rw [Monoid.exponent_eq_zero_iff_forall]
    intro n hn
    refine ⟨Multiplicative.ofAdd (1 : ℚ), fun h ↦ ?_⟩
    have h0 : n • (1 : ℚ) = 0 := h
    rw [nsmul_eq_mul, mul_one] at h0
    exact (Nat.cast_ne_zero.mpr hn.ne') h0
  have hdiv : AddCommGroup.IsDivisible (Additive (Multiplicative ℚ)) :=
    (AddCommGroup.isDivisible_congr (AddEquiv.refl ℚ)).mp inferInstance
  exact ⟨inferInstance, inferInstance, hexp, hdiv,
    (unbounded_abelian_isStrongRetract_iff_addDivisible hexp).mpr hdiv⟩

/-- Concrete positive witness (bounded period, homocyclic primary components):
`Multiplicative (ZMod 4 × ZMod 9)` is nontrivial, of bounded period, and a strong retract. -/
theorem nilpotentStrongRetract_witness_zmod_four_prod_zmod_nine :
    Nontrivial (Multiplicative (ZMod 4 × ZMod 9)) ∧
      Monoid.exponent (Multiplicative (ZMod 4 × ZMod 9)) ≠ 0 ∧
      Group.IsStrongRetract (Multiplicative (ZMod 4 × ZMod 9)) := by
  have hexp : Monoid.exponent (Multiplicative (ZMod 4 × ZMod 9)) ≠ 0 :=
    Monoid.exponent_ne_zero_of_finite
  have hnt : Nontrivial (Multiplicative (ZMod 4 × ZMod 9)) :=
    ⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩
  refine ⟨hnt, hexp, ?_⟩
  rw [bounded_abelian_isStrongRetract_iff_homocyclic hexp]
  let p : Fin 2 → ℕ := ![2, 3]
  let k : Fin 2 → ℕ := ![2, 2]
  let I : Fin 2 → Type := fun _ ↦ PUnit
  have hinj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  have hp : ∀ i : Fin 2, (p i).Prime := by
    intro i; fin_cases i
    · exact Nat.prime_two
    · exact Nat.prime_three
  have hk : ∀ i : Fin 2, 0 < k i := by
    intro i; fin_cases i <;> decide
  let mkUnitEquiv (n : ℕ) : ZMod n ≃+ (⨁ _ : PUnit, ZMod n) :=
    { toFun := fun x ↦ DirectSum.of (fun _ : PUnit ↦ ZMod n) PUnit.unit x
      invFun := fun f ↦ f PUnit.unit
      left_inv := fun x ↦ DirectSum.of_eq_same (β := fun _ : PUnit ↦ ZMod n) PUnit.unit x
      right_inv := fun f ↦ by
        ext ⟨⟩; exact DirectSum.of_eq_same (β := fun _ : PUnit ↦ ZMod n) PUnit.unit (f PUnit.unit)
      map_add' := fun x y ↦ map_add _ x y }
  let e0 : ZMod 4 ≃+ (⨁ _ : PUnit, ZMod (p 0 ^ k 0)) := mkUnitEquiv 4
  let e1 : ZMod 9 ≃+ (⨁ _ : PUnit, ZMod (p 1 ^ k 1)) := mkUnitEquiv 9
  let eAdd : (ZMod 4 × ZMod 9) ≃+ (⨁ i : Fin 2, ⨁ _ : I i, ZMod (p i ^ k i)) :=
    let β : Fin 2 → Type := fun i ↦ ⨁ _ : I i, ZMod (p i ^ k i)
    { toFun := fun x ↦ DirectSum.of β 0 (e0 x.1) + DirectSum.of β 1 (e1 x.2)
      invFun := fun f ↦ (e0.symm (f 0), e1.symm (f 1))
      left_inv := fun ⟨a, b⟩ ↦ by
        ext
        · change e0.symm ((DirectSum.of β 0 (e0 a) + DirectSum.of β 1 (e1 b)) 0) = a
          rw [DFinsupp.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne 1 0 _ (by decide),
            add_zero, e0.symm_apply_apply]
        · change e1.symm ((DirectSum.of β 0 (e0 a) + DirectSum.of β 1 (e1 b)) 1) = b
          rw [DFinsupp.add_apply, DirectSum.of_eq_of_ne 0 1 _ (by decide), DirectSum.of_eq_same,
            zero_add, e1.symm_apply_apply]
      right_inv := fun f ↦ by
        ext i j; fin_cases i
        · change ((DirectSum.of β 0 (e0 (e0.symm (f 0))) +
            DirectSum.of β 1 (e1 (e1.symm (f 1)))) 0) j = f 0 j
          rw [DFinsupp.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne 1 0 _ (by decide),
            add_zero, e0.apply_symm_apply]
        · change ((DirectSum.of β 0 (e0 (e0.symm (f 0))) +
            DirectSum.of β 1 (e1 (e1.symm (f 1)))) 1) j = f 1 j
          rw [DFinsupp.add_apply, DirectSum.of_eq_of_ne 0 1 _ (by decide), DirectSum.of_eq_same,
            zero_add, e1.apply_symm_apply]
      map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  let eMul : Multiplicative (ZMod 4 × ZMod 9) ≃*
      Multiplicative (⨁ i : Fin 2, ⨁ _ : I i, ZMod (p i ^ k i)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (eAdd (Multiplicative.toAdd x))
      invFun := fun y ↦ Multiplicative.ofAdd (eAdd.symm (Multiplicative.toAdd y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x y ↦ by simp }
  exact ⟨2, p, k, I, hinj, hp, hk, ⟨eMul⟩⟩

/-- Concrete negative witness (bounded period, mixed primary exponents):
`Multiplicative (ZMod 4 × ZMod 2)` is nontrivial, of bounded period, and not a strong retract. -/
theorem not_nilpotentStrongRetract_witness_zmod_four_prod_zmod_two :
    Nontrivial (Multiplicative (ZMod 4 × ZMod 2)) ∧
      Monoid.exponent (Multiplicative (ZMod 4 × ZMod 2)) ≠ 0 ∧
      ¬ Group.IsStrongRetract (Multiplicative (ZMod 4 × ZMod 2)) := by
  have hnt : Nontrivial (Multiplicative (ZMod 4 × ZMod 2)) :=
    ⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩
  refine ⟨hnt, Monoid.exponent_ne_zero_of_finite, fun hSR ↦ ?_⟩
  have hexp : Monoid.exponent (Multiplicative (ZMod 4 × ZMod 2)) = 4 := by
    apply Nat.dvd_antisymm
    · exact Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
    · have hord : orderOf (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2))) = 4 := by
        change addOrderOf ((1 : ZMod 4), (0 : ZMod 2)) = 4
        rw [Prod.addOrderOf_mk, ZMod.addOrderOf_one, addOrderOf_zero, Nat.lcm_one_right]
      have hdvd := Monoid.order_dvd_exponent (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)))
      rwa [hord] at hdvd
  let H := Multiplicative (ZMod 4 × ZMod 4)
  have hHmem : (Group.Variety.generated (Multiplicative (ZMod 4 × ZMod 2))).Mem H := by
    rw [Group.Variety.mem_generated_iff_isMulCommutative_and_pow_eq_one]
    exact ⟨inferInstance, by rw [hexp]; decide⟩
  let ιAdd : (ZMod 4 × ZMod 2) →+ (ZMod 4 × ZMod 4) :=
    AddMonoidHom.prodMap (AddMonoidHom.id (ZMod 4))
      (zmodPowEmbed (p := 2) (k := 1) (s := 2) (by omega))
  have hιAdd_inj : Function.Injective ιAdd :=
    Function.Injective.prodMap Function.injective_id
      (zmodPowEmbed_injective (p := 2) (k := 1) (s := 2) Nat.prime_two (by omega))
  let ι : Multiplicative (ZMod 4 × ZMod 2) →* H :=
    { toFun := fun x ↦ Multiplicative.ofAdd (ιAdd (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Multiplicative.ofAdd.injective (hιAdd_inj (Multiplicative.ofAdd.injective hab))
  obtain ⟨r, hr⟩ := hSR H hHmem ι hι_inj
  have h2 : (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 4)) : H) ^ 2 =
      ι (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2))) := by
    change Multiplicative.ofAdd ((2 : ℕ) • ((0 : ZMod 4), (1 : ZMod 4))) =
      Multiplicative.ofAdd (ιAdd ((0 : ZMod 4), (1 : ZMod 2)))
    apply congrArg Multiplicative.ofAdd
    refine Prod.ext (by simp [ιAdd]) ?_
    change (2 : ℕ) • (1 : ZMod 4) = zmodPowEmbed (p := 2) (k := 1) (s := 2) (by omega) 1
    have h1 : (1 : ZMod (2 ^ 1)) = ((1 : ℕ) : ZMod (2 ^ 1)) := by norm_cast
    rw [h1, zmodPowEmbed_natCast]
    decide
  have hrmap := congrArg r h2
  rw [map_pow] at hrmap
  have hfix := DFunLike.congr_fun hr (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)))
  change r (ι (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)))) = _ at hfix
  rw [hfix] at hrmap
  have hsnd := congrArg
    (fun x : Multiplicative (ZMod 4 × ZMod 2) ↦ (Multiplicative.toAdd x).2) hrmap
  have hzero :
      (2 : ℕ) • (Multiplicative.toAdd (r (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 4))))).2 =
        (0 : ZMod 2) := by
    generalize (Multiplicative.toAdd (r (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 4))))).2 = z
    revert z; decide
  exact (by decide : (0 : ZMod 2) ≠ 1) (hzero.symm.trans hsnd)

/-- Concrete negative witness (unbounded non-divisible): `Multiplicative ℤ` is nontrivial and not a
strong retract. -/
theorem not_nilpotentStrongRetract_witness_int :
    Nontrivial (Multiplicative ℤ) ∧ ¬ Group.IsStrongRetract (Multiplicative ℤ) := by
  have hexp : Monoid.exponent (Multiplicative ℤ) = 0 := by
    rw [Monoid.exponent_eq_zero_iff_forall]
    intro n hn
    refine ⟨Multiplicative.ofAdd (1 : ℤ), fun h ↦ ?_⟩
    have h0 : n • (1 : ℤ) = 0 := h
    rw [nsmul_eq_mul, mul_one] at h0
    exact (Nat.cast_ne_zero.mpr hn.ne') h0
  refine ⟨inferInstance, fun hSR ↦ AddCommGroup.not_isDivisible_int ?_⟩
  exact (unbounded_abelian_isStrongRetract_iff_addDivisible hexp).mp hSR

/-- Concrete negative witness (nonabelian nilpotent): `DihedralGroup 4` is nontrivial, nilpotent,
nonabelian, and not a strong retract. -/
theorem not_nilpotentStrongRetract_witness_dihedralGroup_four :
    Nontrivial (DihedralGroup 4) ∧ Group.IsNilpotent (DihedralGroup 4) ∧
      ¬ IsMulCommutative (DihedralGroup 4) ∧ ¬ Group.IsStrongRetract (DihedralGroup 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2grp : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)
  have hnil : Group.IsNilpotent (DihedralGroup 4) := h2grp.isNilpotent
  refine ⟨inferInstance, hnil, DihedralGroup.not_commutative (by decide) (by decide), fun hSR ↦ ?_⟩
  exact DihedralGroup.not_commutative (by decide) (by decide)
    (abelian_of_isNilpotent_of_isStrongRetract hSR)

end NilpotentAndWitnesses

end Papers.arxiv_2301_02752
