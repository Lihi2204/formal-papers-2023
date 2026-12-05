module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11049.RestrictionIndexP2Setup

import PaperLib.RepresentationTheory.ProjectiveRepresentation.AbelianClifford
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank

/-!
# Repaired Index-`p^2` Subgroup Classification (`arXiv:2311.11049`, §4)

This module proves the repaired classification of index-`p^2` subgroups of `AbelianPProd p r s`
from Section 4 of Sumana Hatui, *On Projective representations of direct product of groups*
(`arXiv:2311.11049`, `lines 1029–1037`), including both cyclic and elementary abelian quotients
of order `p^2` and covering Forms `(A)`, `(B)` (with `2 ≤ r i`), `(C)`, and the omitted Form `(D)`.

## Main declarations

* `Papers.arxiv_2311_11049.index_p_sq_subgroup_classification`: every subgroup `H` of
  `AbelianPProd p r s` of index `p ^ 2` is isomorphic to a Form `(A)`, `(B)`, `(C)`, or `(D)`
  subgroup.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 4 (`lines 1029–1037`): classification of index-`p^2` subgroups (repaired with
    `2 ≤ r i` for Form `(B)` and the omitted Form `(D)`).
-/

public section

namespace Papers.arxiv_2311_11049

open TauCeti ProjectiveRep groupCohomology

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-! ### Repaired Index-`p^2` Subgroup Classification -/

section IndexPSqClassification

private theorem castToZModPSq_mul (p : ℕ) {m : ℕ} (hm : 2 ≤ m) (x y : ZMod (p ^ m)) :
    castToZModPSq p hm (x * y) = castToZModPSq p hm x * castToZModPSq p hm y := by
  rw [castToZModPSq_def]
  exact map_mul (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 2))) x y

private theorem toAdd_finset_prod {M ι : Type*} [AddCommMonoid M] (u : Finset ι)
    (f : ι → Multiplicative M) :
    (∏ i ∈ u, f i).toAdd = ∑ i ∈ u, (f i).toAdd := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, toAdd_mul, ih]

private def g₁AutOfAddEquiv (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (eT : (∀ k : Fin t, ZMod (p ^ r k)) ≃+ (∀ k : Fin t, ZMod (p ^ r k))) :
    AbelianPProd p r s ≃* AbelianPProd p r s where
  toFun g := (fun k ↦ Multiplicative.ofAdd (eT (fun k' ↦ (g.1 k').toAdd) k), g.2)
  invFun g := (fun k ↦ Multiplicative.ofAdd (eT.symm (fun k' ↦ (g.1 k').toAdd) k), g.2)
  left_inv g := by ext k <;> simp [eT.symm_apply_apply]
  right_inv g := by ext k <;> simp [eT.apply_symm_apply]
  map_mul' g₁ g₂ := by
    ext k
    · change Multiplicative.ofAdd (eT (fun k' ↦ ((g₁.1 * g₂.1) k').toAdd) k) =
        Multiplicative.ofAdd (eT (fun k' ↦ (g₁.1 k').toAdd) k) *
        Multiplicative.ofAdd (eT (fun k' ↦ (g₂.1 k').toAdd) k)
      rw [← ofAdd_add, ← Pi.add_apply, ← map_add]; rfl
    · rfl

private theorem g₁AutOfAddEquiv_symm_fst_apply (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (eT : (∀ k : Fin t, ZMod (p ^ r k)) ≃+ (∀ k : Fin t, ZMod (p ^ r k)))
    (x' : G₁ p r) (y' : G₂ p s) (k : Fin t) :
    (x' k).toAdd =
      eT (fun k' ↦ (((g₁AutOfAddEquiv p (s := s) eT).symm (x', y')).1 k').toAdd) k := by
  simp [g₁AutOfAddEquiv]

private theorem mem_subgroupMap_g₁Aut (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (eT : (∀ k : Fin t, ZMod (p ^ r k)) ≃+ (∀ k : Fin t, ZMod (p ^ r k)))
    (H : Subgroup (AbelianPProd p r s)) (x' : G₁ p r) (y' : G₂ p s) :
    (x', y') ∈ Subgroup.map (g₁AutOfAddEquiv p (s := s) eT).toMonoidHom H ↔
      (g₁AutOfAddEquiv p (s := s) eT).symm (x', y') ∈ H := by
  let e := g₁AutOfAddEquiv p (s := s) eT
  rw [Subgroup.mem_map]
  exact ⟨fun ⟨g, hg, hge⟩ ↦ by rw [← hge]; change e.symm (e g) ∈ H; rwa [e.symm_apply_apply],
    fun h ↦ ⟨e.symm (x', y'), h, e.apply_symm_apply (x', y')⟩⟩

private theorem exists_mulEquiv_prime_sq {Q : Type*} [CommGroup Q] {p : ℕ} (hp : p.Prime)
    (hQ : Nat.card Q = p ^ 2) :
    Nonempty (Q ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (Q ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have : Finite Q := Nat.finite_of_card_ne_zero (hQ ▸ pow_ne_zero 2 hp.ne_zero)
  by_cases hcyc : IsCyclic Q
  · obtain ⟨q₀, hq₀⟩ := hcyc.exists_generator; exact Or.inl ⟨(zmodMulEquivOfGenerator hq₀ hQ).symm⟩
  · have hpow_mul : ∀ q : Q, q ^ p = 1 := fun q ↦ by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (hQ ▸ orderOf_dvd_natCard q)
      have hk_ne : k ≠ 2 := fun hk2 ↦
        hcyc (isCyclic_of_orderOf_eq_card q ((hk2 ▸ hk).trans hQ.symm))
      exact orderOf_dvd_iff_pow_eq_one.mp
        (hk ▸ by simpa using pow_dvd_pow p (show k ≤ 1 by omega))
    have hpow : ∀ x : Additive Q, p ^ 1 • x = 0 := fun x ↦ by
      rw [pow_one]; exact congrArg Additive.ofMul (hpow_mul x.toMul)
    have hcard : Nat.card (Additive Q) = p ^ (2 * 1) := by
      simpa [Nat.card_congr Additive.toMul] using hQ
    have htor : AddSubgroup.torsionBy (Additive Q) (p : ℤ) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by simpa using hpow x)
    have hcardp : Nat.card (AddSubgroup.torsionBy (Additive Q) (p : ℤ)) = p ^ 2 := by
      rw [htor, AddSubgroup.card_top]; simpa [Nat.card_congr Additive.toMul] using hQ
    obtain ⟨e⟩ := TauCeti.AddCommGroup.nonempty_addEquiv_prod_zmod_primePow hp hpow hcard hcardp
    let e' : Additive Q ≃+ ZMod p × ZMod p :=
      e.trans (AddEquiv.prodCongr (ZMod.ringEquivCongr (pow_one p)).toAddEquiv
        (ZMod.ringEquivCongr (pow_one p)).toAddEquiv)
    exact Or.inr ⟨(AddEquiv.toMultiplicativeRight e').trans
      (MulEquiv.prodMultiplicative (ZMod p) (ZMod p))⟩

private def mulP (p : ℕ) [NeZero p] : ZMod p →+ ZMod (p ^ 2) where
  toFun u := (p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2))
  map_zero' := by simp
  map_add' u v := by
    have hmod := Nat.div_add_mod (u.val + v.val) p
    have hmul : p * (u.val + v.val) = p ^ 2 * ((u.val + v.val) / p) + p * (u + v).val := by
      rw [ZMod.val_add]
      calc p * (u.val + v.val)
          = p * (p * ((u.val + v.val) / p) + (u.val + v.val) % p) := by rw [hmod]
        _ = p ^ 2 * ((u.val + v.val) / p) + p * ((u.val + v.val) % p) := by ring
    have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ 2))) hmul
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hcast
    exact hcast.symm.trans (mul_add _ _ _)

private theorem mulP_natCast (p : ℕ) [NeZero p] (m : ℕ) :
    mulP p (m : ZMod p) = (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) := by
  have hmod := Nat.div_add_mod m p
  have hmul : p * m = p ^ 2 * (m / p) + p * (m : ZMod p).val := by
    rw [ZMod.val_natCast]; calc p * m = p * (p * (m / p) + m % p) := by rw [hmod]
      _ = p ^ 2 * (m / p) + p * (m % p) := by ring
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ 2))) hmul
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hcast
  exact hcast.symm

private theorem natCast_mul_mulP (p : ℕ) [NeZero p] (n : ℕ) (c : ZMod p) :
    (n : ZMod (p ^ 2)) * mulP p c = mulP p ((n : ZMod p) * c) := by
  have hc : (n : ZMod p) * c = ((n * c.val : ℕ) : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hc, mulP_natCast]
  change (n : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * c.val) = _
  push_cast; ring

private theorem mulP_injective (p : ℕ) [Fact p.Prime] : Function.Injective (mulP p) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have h0 : ((p * u.val : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; exact hu
  have hdvd : p ∣ u.val := (Nat.mul_dvd_mul_iff_left (Nat.Prime.pos Fact.out)).mp
    (sq p ▸ (ZMod.natCast_eq_zero_iff (p * u.val) (p ^ 2)).mp h0)
  exact (ZMod.val_eq_zero u).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt u))

private theorem castToZModP_mulP (p : ℕ) [NeZero p] (u : ZMod p) :
    castToZModP p (show 1 ≤ 2 by decide) (mulP p u) = 0 := by
  change castToZModP p (show 1 ≤ 2 by decide) ((p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2))) = 0
  rw [map_mul, castToZModP_natCast, ZMod.natCast_self, zero_mul]

private theorem isUnit_or_exists_mulP (p : ℕ) [Fact p.Prime] (x : ZMod (p ^ 2)) :
    IsUnit x ∨ ∃ c : ZMod p, x = mulP p c := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  by_cases hdvd : p ∣ x.val
  · right; obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ZMod p), ?_⟩; rw [mulP_natCast, ← ZMod.natCast_zmod_val x, hq]; push_cast; rfl
  · left; rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime x.val (p ^ 2)).mpr
      (((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hdvd).symm.pow_right 2)

private theorem isUnit_zmod_primePow_of_isUnit_sq {p m : ℕ} [Fact p.Prime]
    {x : ZMod (p ^ 2)} (hx : IsUnit x) : IsUnit (x.val : ZMod (p ^ m)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  have hndvd : ¬ p ∣ x.val := fun ⟨q, hq⟩ ↦ by
    have hp0 : (p : ZMod (p ^ 2)) * x = 0 := by
      have hc := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ 2))) (show p * (p * q) = p ^ 2 * q by ring)
      simp only [Nat.cast_mul, ZMod.natCast_self, zero_mul] at hc
      conv_lhs => rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]
      exact hc
    have hd1 : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp (hx.mul_left_eq_zero.mp hp0)
    have hlt : p < p ^ 2 := by rw [sq]; exact lt_mul_self (Nat.Prime.one_lt Fact.out)
    have hle := Nat.le_of_dvd (Nat.Prime.pos Fact.out) hd1
    omega
  exact (ZMod.isUnit_iff_coprime x.val (p ^ m)).mpr
    (((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hndvd).symm.pow_right m)

private theorem isUnit_val_zmod_primePow {p m : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) :
    IsUnit (c.val : ZMod (p ^ m)) := by
  have hpos : 0 < c.val := Nat.pos_of_ne_zero fun h0 ↦ hc ((ZMod.val_eq_zero _).mp h0)
  have hndvd : ¬ p ∣ c.val := fun hd ↦ by
    have := Nat.le_of_dvd hpos hd; have := ZMod.val_lt c; omega
  exact (ZMod.isUnit_iff_coprime _ _).mpr
    (((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hndvd).symm.pow_right m)

private theorem exists_mulP_of_pow_prime_eq_zero {p : ℕ} [Fact p.Prime] {x : ZMod (p ^ 2)}
    (hx : (p : ZMod (p ^ 2)) * x = 0) : ∃ c : ZMod p, x = mulP p c := by
  rcases isUnit_or_exists_mulP p x with hu | hc
  · exfalso
    have hd1 : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp (hu.mul_left_eq_zero.mp hx)
    have hlt : p < p ^ 2 := by rw [sq]; exact lt_mul_self (Nat.Prime.one_lt Fact.out)
    have hle := Nat.le_of_dvd (Nat.Prime.pos Fact.out) hd1
    omega
  · exact hc

private theorem castToZModPSq_of_cast_eq_zero (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m)
    {x : ZMod (p ^ m)} (hx : castToZModP p (by omega : 1 ≤ m) x = 0) :
    castToZModPSq p hm x = mulP p ((x.val / p : ℕ) : ZMod p) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  have hval0 : (x.val : ZMod p) = 0 := by rwa [← ZMod.natCast_zmod_val x, castToZModP_natCast] at hx
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hval0
  rw [mulP_natCast]
  conv_lhs => rw [← ZMod.natCast_zmod_val x, castToZModPSq_natCast, ← Nat.mul_div_cancel' hdvd]
  push_cast; rfl

private theorem divPVal_add {p m n : ℕ} (hp : 0 < p) (hm : 1 ≤ m) (hn : n ≤ m - 1)
    {x y : ZMod (p ^ m)} (hx : castToZModP p hm x = 0) (hy : castToZModP p hm y = 0) :
    (((x + y).val / p : ℕ) : ZMod (p ^ n)) =
      ((x.val / p : ℕ) : ZMod (p ^ n)) + ((y.val / p : ℕ) : ZMod (p ^ n)) := by
  have : NeZero p := ⟨hp.ne'⟩; have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne'⟩
  have hdx : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp
    (by rwa [← ZMod.natCast_zmod_val x, castToZModP_natCast] at hx)
  have hdy : p ∣ y.val := (ZMod.natCast_eq_zero_iff y.val p).mp
    (by rwa [← ZMod.natCast_zmod_val y, castToZModP_natCast] at hy)
  have hpm : p ^ m = p * p ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one, mul_comm]
  have hmod : (x.val + y.val) % p ^ m = p * ((x.val / p + y.val / p) % p ^ (m - 1)) := by
    have h1 : x.val + y.val = p * (x.val / p + y.val / p) := by
      rw [mul_add, Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy]
    simpa only [← hpm, ← h1] using Nat.mul_mod_mul_left p (x.val / p + y.val / p) (p ^ (m - 1))
  rw [ZMod.val_add, hmod, Nat.mul_div_right _ hp]
  have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (p ^ n)))
    (Nat.div_add_mod (x.val / p + y.val / p) (p ^ (m - 1)))
  push_cast at hcast
  have hp0 : ((p ^ (m - 1) : ℕ) : ZMod (p ^ n)) = 0 :=
    (ZMod.natCast_eq_zero_iff (p ^ (m - 1)) (p ^ n)).mpr (pow_dvd_pow p hn)
  rwa [← Nat.cast_pow, hp0, zero_mul, zero_add] at hcast

private theorem pair_prod_xGen_yGen (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (x : G₁ p r) (y : G₂ p s) :
    (x, y) = (∏ k : Fin t, (xGen p r k, (1 : G₂ p s)) ^ (x k).toAdd.val) *
      ∏ l : Fin s, ((1 : G₁ p r), yGen p s l) ^ (y l).toAdd.val := by
  have hx : (x, (1 : G₂ p s)) = ∏ k : Fin t, (xGen p r k, (1 : G₂ p s)) ^ (x k).toAdd.val :=
    Prod.ext (by change x = MonoidHom.fst (G₁ p r) (G₂ p s) _; rw [map_prod]
                 exact (prod_xGen_pow p r x).symm)
      (by change (1 : G₂ p s) = MonoidHom.snd (G₁ p r) (G₂ p s) _; rw [map_prod]; simp)
  have hy : ((1 : G₁ p r), y) = ∏ l : Fin s, ((1 : G₁ p r), yGen p s l) ^ (y l).toAdd.val :=
    Prod.ext (by change (1 : G₁ p r) = MonoidHom.fst (G₁ p r) (G₂ p s) _; rw [map_prod]; simp)
      (by change y = MonoidHom.snd (G₁ p r) (G₂ p s) _; rw [map_prod]
          exact (prod_yGen_pow p s y).symm)
  rw [← hx, ← hy]; ext <;> simp

private theorem pi_eval_zmodSq (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (π : AbelianPProd p r s →* Multiplicative (ZMod (p ^ 2)))
    (a : Fin t → ZMod (p ^ 2)) (ha : ∀ k, a k = (π (xGen p r k, 1)).toAdd)
    (b : Fin s → ZMod (p ^ 2)) (hb : ∀ l, b l = (π (1, yGen p s l)).toAdd)
    (x : G₁ p r) (y : G₂ p s) :
    (π (x, y)).toAdd =
      (∑ k : Fin t, ((x k).toAdd.val : ZMod (p ^ 2)) * a k) +
        ∑ l : Fin s, ((y l).toAdd.val : ZMod (p ^ 2)) * b l := by
  rw [pair_prod_xGen_yGen p x y, map_mul, toAdd_mul, map_prod π, map_prod π,
    toAdd_finset_prod, toAdd_finset_prod]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.sum_congr rfl fun l _ ↦ ?_)
  · rw [map_pow, toAdd_pow, nsmul_eq_mul, ha k]
  · rw [map_pow, toAdd_pow, nsmul_eq_mul, hb l]

private theorem pi_eval_zmodP_vec (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (π : AbelianPProd p r s →* Multiplicative (Fin 2 → ZMod p))
    (a : Fin t → Fin 2 → ZMod p) (ha : ∀ k, a k = (π (xGen p r k, 1)).toAdd)
    (b : Fin s → Fin 2 → ZMod p) (hb : ∀ l, b l = (π (1, yGen p s l)).toAdd)
    (x : G₁ p r) (y : G₂ p s) :
    (π (x, y)).toAdd =
      (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd • a k) +
        ∑ l : Fin s, (y l).toAdd • b l := by
  rw [pair_prod_xGen_yGen p x y, map_mul, toAdd_mul, map_prod π, map_prod π,
    toAdd_finset_prod, toAdd_finset_prod]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.sum_congr rfl fun l _ ↦ ?_)
  · rw [map_pow, toAdd_pow, ha k, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ← castToZModP_natCast p (hr k), ZMod.natCast_zmod_val]
  · rw [map_pow, toAdd_pow, hb l, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

private theorem two_vec_span_top {F : Type*} [Field F] {v₁ v₂ : Fin 2 → F}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ∉ F ∙ v₁) :
    Submodule.span F ({v₁, v₂} : Set (Fin 2 → F)) = ⊤ ∧ LinearIndependent F ![v₁, v₂] := by
  have hli : LinearIndependent F ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    rw [Fin.sum_univ_two] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1; apply hv₂; rw [Submodule.mem_span_singleton]
      refine ⟨-((c 1)⁻¹ * c 0), ?_⟩
      have h' := congrArg (fun z : Fin 2 → F ↦ (c 1)⁻¹ • z) hc
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at h'
      rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h')).symm
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc; exact hc.resolve_right hv₁
    fin_cases k <;> assumption
  have hrange : Set.range ![v₁, v₂] = ({v₁, v₂} : Set (Fin 2 → F)) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hdim : Module.finrank F (Submodule.span F ({v₁, v₂} : Set (Fin 2 → F))) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun]), hli⟩

private theorem linComb_two_vec_eq_zero {F : Type*} [Field F] {v₁ v₂ : Fin 2 → F}
    (hli : LinearIndependent F ![v₁, v₂]) {c₁ c₂ : F} (h : c₁ • v₁ + c₂ • v₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hc := linearIndependent_iff'.mp hli Finset.univ ![c₁, c₂]
    (by rw [Fin.sum_univ_two]; simpa using h)
  exact ⟨hc 0 (Finset.mem_univ 0), hc 1 (Finset.mem_univ 1)⟩

private theorem exists_linComb_two_vec {F : Type*} [Field F] {v₁ v₂ : Fin 2 → F}
    (htop : Submodule.span F ({v₁, v₂} : Set (Fin 2 → F)) = ⊤) (w : Fin 2 → F) :
    ∃ c₁ c₂ : F, c₁ • v₁ + c₂ • v₂ = w := by
  have hw := Submodule.mem_span_insert.mp (htop ▸ Submodule.mem_top : w ∈ _)
  obtain ⟨c₁, z, hz, hw_eq⟩ := hw
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨c₁, c₂, by rw [hw_eq, add_comm]⟩

private noncomputable def linCombCoeff {F : Type*} [Field F] {v₁ v₂ : Fin 2 → F}
    (htop : Submodule.span F ({v₁, v₂} : Set (Fin 2 → F)) = ⊤) (w : Fin 2 → F) : F × F :=
  (Classical.choose (exists_linComb_two_vec htop w),
    Classical.choose (Classical.choose_spec (exists_linComb_two_vec htop w)))

private theorem linCombCoeff_spec {F : Type*} [Field F] {v₁ v₂ : Fin 2 → F}
    (htop : Submodule.span F ({v₁, v₂} : Set (Fin 2 → F)) = ⊤) (w : Fin 2 → F) :
    (linCombCoeff htop w).1 • v₁ + (linCombCoeff htop w).2 • v₂ = w :=
  Classical.choose_spec (Classical.choose_spec (exists_linComb_two_vec htop w))

private theorem linCombCoeff_left {F : Type*} [Field F] {v₁ v₂ : Fin 2 → F}
    (htop : Submodule.span F ({v₁, v₂} : Set (Fin 2 → F)) = ⊤)
    (hli : LinearIndependent F ![v₁, v₂]) : linCombCoeff htop v₁ = (1, 0) := by
  have hs := linCombCoeff_spec htop v₁
  have h0 := linComb_two_vec_eq_zero hli (show ((linCombCoeff htop v₁).1 - 1) • v₁ +
    (linCombCoeff htop v₁).2 • v₂ = 0 by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, hs, sub_self])
  exact Prod.ext (sub_eq_zero.mp h0.1) h0.2

private theorem linCombCoeff_right {F : Type*} [Field F] {v₁ v₂ : Fin 2 → F}
    (htop : Submodule.span F ({v₁, v₂} : Set (Fin 2 → F)) = ⊤)
    (hli : LinearIndependent F ![v₁, v₂]) : linCombCoeff htop v₂ = (0, 1) := by
  have hs := linCombCoeff_spec htop v₂
  have h0 := linComb_two_vec_eq_zero hli (show (linCombCoeff htop v₂).1 • v₁ +
    ((linCombCoeff htop v₂).2 - 1) • v₂ = 0 by
      rw [sub_smul, one_smul, ← add_sub_assoc, hs, sub_self])
  exact Prod.ext h0.1 (sub_eq_zero.mp h0.2)

private theorem linCombCoeff_mem_left {F : Type*} [Field F] {v₁ v₂ : Fin 2 → F}
    (htop : Submodule.span F ({v₁, v₂} : Set (Fin 2 → F)) = ⊤)
    (hli : LinearIndependent F ![v₁, v₂]) {w : Fin 2 → F} (hw : w ∈ F ∙ v₁) :
    (linCombCoeff htop w).2 = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hs := linCombCoeff_spec htop (c • v₁)
  exact (linComb_two_vec_eq_zero hli (show ((linCombCoeff htop (c • v₁)).1 - c) • v₁ +
    (linCombCoeff htop (c • v₁)).2 • v₂ = 0 by
      rw [sub_smul, sub_add_eq_add_sub, hs, sub_self])).2

private def castRowLin (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (p0 : Fin t) (c : Fin t → ℕ)
    (hc : ∀ k, c k ≠ 0 → r p0 ≤ r k) :
    (∀ k : Fin t, ZMod (p ^ r k)) →+ ZMod (p ^ r p0) where
  toFun v := (c p0 : ZMod (p ^ r p0)) * v p0 +
    ∑ k' : Fin t, if hk' : k' ≠ p0 ∧ c k' ≠ 0 then
      (c k' : ZMod (p ^ r p0)) *
        ZMod.castHom (pow_dvd_pow p (hc k' hk'.2)) (ZMod (p ^ r p0)) (v k')
    else (0 : ZMod (p ^ r p0))
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, map_add]
    have hsum : (∑ x : Fin t,
        if hk' : x ≠ p0 ∧ c x ≠ 0 then
          (c x : ZMod (p ^ r p0)) *
            ZMod.castHom (pow_dvd_pow p (hc x hk'.2)) (ZMod (p ^ r p0)) (u x) +
          (c x : ZMod (p ^ r p0)) *
            ZMod.castHom (pow_dvd_pow p (hc x hk'.2)) (ZMod (p ^ r p0)) (v x)
        else (0 : ZMod (p ^ r p0))) =
      (∑ x : Fin t,
        if hk' : x ≠ p0 ∧ c x ≠ 0 then
          (c x : ZMod (p ^ r p0)) *
            ZMod.castHom (pow_dvd_pow p (hc x hk'.2)) (ZMod (p ^ r p0)) (u x)
        else (0 : ZMod (p ^ r p0))) +
      ∑ x : Fin t,
        if hk' : x ≠ p0 ∧ c x ≠ 0 then
          (c x : ZMod (p ^ r p0)) *
            ZMod.castHom (pow_dvd_pow p (hc x hk'.2)) (ZMod (p ^ r p0)) (v x)
        else (0 : ZMod (p ^ r p0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      split_ifs <;> simp
    rw [hsum]; ring

private theorem castToZModP_castRowLin (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (p0 : Fin t) (c : Fin t → ℕ) (hc : ∀ k, c k ≠ 0 → r p0 ≤ r k)
    (v : ∀ k : Fin t, ZMod (p ^ r k)) :
    castToZModP p (hr p0) (castRowLin p r p0 c hc v) =
      ∑ k : Fin t, (c k : ZMod p) * castToZModP p (hr k) (v k) := by
  have : ∀ k : Fin t, NeZero (p ^ r k) := fun k ↦ ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
  dsimp only [castRowLin, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_add, map_mul, map_natCast, map_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)]
  have hp0 : castToZModP p (hr p0)
      (if hk' : p0 ≠ p0 ∧ c p0 ≠ 0 then
        (c p0 : ZMod (p ^ r p0)) *
          ZMod.castHom (pow_dvd_pow p (hc p0 hk'.2)) (ZMod (p ^ r p0)) (v p0)
      else (0 : ZMod (p ^ r p0))) = (0 : ZMod p) := by
    simp
  rw [hp0, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkp : k ≠ p0 := (Finset.mem_erase.mp hk).1
  split_ifs with hk'
  · have hv : ZMod.castHom (pow_dvd_pow p (hc k hk'.2)) (ZMod (p ^ r p0)) (v k) =
        ((v k).val : ZMod (p ^ r p0)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (v k)]
      exact map_natCast (ZMod.castHom (pow_dvd_pow p (hc k hk'.2)) (ZMod (p ^ r p0))) (v k).val
    rw [map_mul, map_natCast, hv, castToZModP_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val (v k), castToZModP_natCast]
  · push Not at hk'; rw [hk' hkp, Nat.cast_zero, zero_mul, map_zero]

private theorem castToZModPSq_castRowLin (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ}
    (p0 : Fin t) (hp0 : 2 ≤ r p0) (c : Fin t → ℕ) (hc : ∀ k, c k ≠ 0 → r p0 ≤ r k)
    (v : ∀ k : Fin t, ZMod (p ^ r k)) :
    castToZModPSq p hp0 (castRowLin p r p0 c hc v) =
      ((v p0).val : ZMod (p ^ 2)) * (c p0 : ZMod (p ^ 2)) +
        ∑ k ∈ Finset.univ.erase p0,
          if c k ≠ 0 then ((v k).val : ZMod (p ^ 2)) * (c k : ZMod (p ^ 2))
          else (0 : ZMod (p ^ 2)) := by
  have : ∀ k : Fin t, NeZero (p ^ r k) := fun k ↦ ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
  dsimp only [castRowLin, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_add, castToZModPSq_mul, ← ZMod.natCast_zmod_val (v p0), castToZModPSq_natCast,
    castToZModPSq_natCast, ZMod.natCast_zmod_val, mul_comm ((v p0).val : ZMod (p ^ 2)),
    map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)]
  have h0 : castToZModPSq p hp0
      (if hk' : p0 ≠ p0 ∧ c p0 ≠ 0 then
        (c p0 : ZMod (p ^ r p0)) *
          ZMod.castHom (pow_dvd_pow p (hc p0 hk'.2)) (ZMod (p ^ r p0)) (v p0)
      else (0 : ZMod (p ^ r p0))) = (0 : ZMod (p ^ 2)) := by
    simp
  rw [h0, zero_add]; congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkp : k ≠ p0 := (Finset.mem_erase.mp hk).1
  by_cases hck : c k = 0
  · simp [hck]
  · conv_rhs => simp only [hck, ne_eq, not_false_eq_true, ↓reduceIte]
    split_ifs with h1
    · have hv : ZMod.castHom (pow_dvd_pow p (hc k h1.2)) (ZMod (p ^ r p0)) (v k) =
          ((v k).val : ZMod (p ^ r p0)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (v k)]
        exact map_natCast (ZMod.castHom (pow_dvd_pow p (hc k h1.2)) (ZMod (p ^ r p0))) (v k).val
      rw [castToZModPSq_mul, hv, castToZModPSq_natCast, castToZModPSq_natCast, mul_comm]
    · exact absurd ⟨hkp, hck⟩ h1

private noncomputable def singlePivotAddEquiv (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ)
    (p0 : Fin t) (c : Fin t → ℕ) (hc : ∀ k, c k ≠ 0 → r p0 ≤ r k)
    (hu : IsUnit (c p0 : ZMod (p ^ r p0))) :
    (∀ k : Fin t, ZMod (p ^ r k)) ≃+ (∀ k : Fin t, ZMod (p ^ r k)) :=
  have : ∀ k : Fin t, NeZero (p ^ r k) := fun k ↦ ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
  let T : (∀ k : Fin t, ZMod (p ^ r k)) →+ (∀ k : Fin t, ZMod (p ^ r k)) :=
    { toFun v k := if hk : k = p0 then hk.symm ▸ castRowLin p r p0 c hc v else v k
      map_zero' := by
        ext k; by_cases hk : k = p0
        · subst hk; simp
        · simp [hk]
      map_add' u v := by
        ext k; by_cases hk : k = p0
        · subst hk; simp [map_add]
        · simp [hk] }
  AddEquiv.ofBijective T (Finite.injective_iff_bijective.mp <| by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hvk (k : Fin t) (hk : k ≠ p0) : v k = 0 := by simpa [T, hk] using congrFun hv k
    have hT0 : castRowLin p r p0 c hc v = 0 := by simpa [T] using congrFun hv p0
    have hsum0 : (∑ k' : Fin t, if hk' : k' ≠ p0 ∧ c k' ≠ 0 then
        (c k' : ZMod (p ^ r p0)) *
          ZMod.castHom (pow_dvd_pow p (hc k' hk'.2)) (ZMod (p ^ r p0)) (v k')
        else (0 : ZMod (p ^ r p0))) = 0 :=
      Finset.sum_eq_zero fun k' _ ↦ by
        split_ifs with hk'
        · rw [hvk k' hk'.1, map_zero, mul_zero]
        · rfl
    have hv0 : v p0 = 0 := by
      dsimp only [castRowLin, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hT0
      rw [hsum0, add_zero] at hT0; exact hu.mul_right_eq_zero.mp hT0
    ext k; by_cases hk : k = p0
    · subst hk; exact hv0
    · exact hvk k hk)

private theorem singlePivotAddEquiv_apply_self (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ)
    (p0 : Fin t) (c : Fin t → ℕ) (hc : ∀ k, c k ≠ 0 → r p0 ≤ r k)
    (hu : IsUnit (c p0 : ZMod (p ^ r p0))) (v : ∀ k : Fin t, ZMod (p ^ r k)) :
    singlePivotAddEquiv p r p0 c hc hu v p0 = castRowLin p r p0 c hc v := by
  simp [singlePivotAddEquiv]

private theorem singlePivotAddEquiv_apply_ne (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ)
    (p0 : Fin t) (c : Fin t → ℕ) (hc : ∀ k, c k ≠ 0 → r p0 ≤ r k)
    (hu : IsUnit (c p0 : ZMod (p ^ r p0))) (v : ∀ k : Fin t, ZMod (p ^ r k))
    {k : Fin t} (hk : k ≠ p0) :
    singlePivotAddEquiv p r p0 c hc hu v k = v k := by
  simp [singlePivotAddEquiv, hk]

private noncomputable def doublePivotAddEquiv (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ)
    (i j : Fin t) (hij : i ≠ j) (c₁ c₂ : Fin t → ℕ)
    (hc₁ : ∀ k, c₁ k ≠ 0 → r i ≤ r k) (hc₂ : ∀ k, c₂ k ≠ 0 → r j ≤ r k)
    (hc₁j : c₁ j = 0) (hc₂i : c₂ i = 0)
    (hu₁ : IsUnit (c₁ i : ZMod (p ^ r i))) (hu₂ : IsUnit (c₂ j : ZMod (p ^ r j))) :
    (∀ k : Fin t, ZMod (p ^ r k)) ≃+ (∀ k : Fin t, ZMod (p ^ r k)) :=
  have : ∀ k : Fin t, NeZero (p ^ r k) := fun k ↦ ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
  let T : (∀ k : Fin t, ZMod (p ^ r k)) →+ (∀ k : Fin t, ZMod (p ^ r k)) :=
    { toFun v k := if hk : k = i then hk.symm ▸ castRowLin p r i c₁ hc₁ v
        else if hk' : k = j then hk'.symm ▸ castRowLin p r j c₂ hc₂ v else v k
      map_zero' := by
        ext k; by_cases hki : k = i
        · subst hki; simp
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      map_add' u v := by
        ext k; by_cases hki : k = i
        · subst hki; simp [map_add]
        · by_cases hkj : k = j
          · subst hkj; simp [hki, map_add]
          · simp [hki, hkj] }
  AddEquiv.ofBijective T (Finite.injective_iff_bijective.mp <| by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hvk (k : Fin t) (hki : k ≠ i) (hkj : k ≠ j) : v k = 0 := by
      simpa [T, hki, hkj] using congrFun hv k
    have hTi0 : castRowLin p r i c₁ hc₁ v = 0 := by simpa [T] using congrFun hv i
    have hTj0 : castRowLin p r j c₂ hc₂ v = 0 := by
      simpa [T, hij.symm] using congrFun hv j
    have hsum_i : (∑ k' : Fin t, if hk' : k' ≠ i ∧ c₁ k' ≠ 0 then
        (c₁ k' : ZMod (p ^ r i)) *
          ZMod.castHom (pow_dvd_pow p (hc₁ k' hk'.2)) (ZMod (p ^ r i)) (v k')
        else (0 : ZMod (p ^ r i))) = 0 :=
      Finset.sum_eq_zero fun k' _ ↦ by
        split_ifs with hk'
        · by_cases hkj : k' = j
          · subst hkj; exact absurd hc₁j hk'.2
          · rw [hvk k' hk'.1 hkj, map_zero, mul_zero]
        · rfl
    have hsum_j : (∑ k' : Fin t, if hk' : k' ≠ j ∧ c₂ k' ≠ 0 then
        (c₂ k' : ZMod (p ^ r j)) *
          ZMod.castHom (pow_dvd_pow p (hc₂ k' hk'.2)) (ZMod (p ^ r j)) (v k')
        else (0 : ZMod (p ^ r j))) = 0 :=
      Finset.sum_eq_zero fun k' _ ↦ by
        split_ifs with hk'
        · by_cases hki : k' = i
          · subst hki; exact absurd hc₂i hk'.2
          · rw [hvk k' hki hk'.1, map_zero, mul_zero]
        · rfl
    have hvi : v i = 0 := by
      dsimp only [castRowLin, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hTi0
      rw [hsum_i, add_zero] at hTi0; exact hu₁.mul_right_eq_zero.mp hTi0
    have hvj : v j = 0 := by
      dsimp only [castRowLin, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hTj0
      rw [hsum_j, add_zero] at hTj0; exact hu₂.mul_right_eq_zero.mp hTj0
    ext k; by_cases hki : k = i
    · subst hki; exact hvi
    · by_cases hkj : k = j
      · subst hkj; exact hvj
      · exact hvk k hki hkj)

private theorem doublePivotAddEquiv_apply_left (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ)
    (i j : Fin t) (hij : i ≠ j) (c₁ c₂ : Fin t → ℕ)
    (hc₁ : ∀ k, c₁ k ≠ 0 → r i ≤ r k) (hc₂ : ∀ k, c₂ k ≠ 0 → r j ≤ r k)
    (hc₁j : c₁ j = 0) (hc₂i : c₂ i = 0)
    (hu₁ : IsUnit (c₁ i : ZMod (p ^ r i))) (hu₂ : IsUnit (c₂ j : ZMod (p ^ r j)))
    (v : ∀ k : Fin t, ZMod (p ^ r k)) :
    doublePivotAddEquiv p r i j hij c₁ c₂ hc₁ hc₂ hc₁j hc₂i hu₁ hu₂ v i =
      castRowLin p r i c₁ hc₁ v := by
  simp [doublePivotAddEquiv]

private theorem doublePivotAddEquiv_apply_right (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ)
    (i j : Fin t) (hij : i ≠ j) (c₁ c₂ : Fin t → ℕ)
    (hc₁ : ∀ k, c₁ k ≠ 0 → r i ≤ r k) (hc₂ : ∀ k, c₂ k ≠ 0 → r j ≤ r k)
    (hc₁j : c₁ j = 0) (hc₂i : c₂ i = 0)
    (hu₁ : IsUnit (c₁ i : ZMod (p ^ r i))) (hu₂ : IsUnit (c₂ j : ZMod (p ^ r j)))
    (v : ∀ k : Fin t, ZMod (p ^ r k)) :
    doublePivotAddEquiv p r i j hij c₁ c₂ hc₁ hc₂ hc₁j hc₂i hu₁ hu₂ v j =
      castRowLin p r j c₂ hc₂ v := by
  simp [doublePivotAddEquiv, hij.symm]

private theorem mulEquiv_formCSubgroup_of_lin (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (H₁ : Subgroup (AbelianPProd p r s))
    (i : Fin t) (j : Fin s) (d : Fin s → ZMod p) (hdj : d j ≠ 0) (q : G₁ p r → ZMod p)
    (hmem : ∀ x' : G₁ p r, ∀ y' : G₂ p s, (x', y') ∈ H₁ ↔
      castToZModP p (hr i) (x' i).toAdd = 0 ∧ q x' + ∑ l : Fin s, (y' l).toAdd * d l = 0) :
    Nonempty (↥H₁ ≃* ↥(formCSubgroup p hr s i j)) := by
  let ψ : AbelianPProd p r s →* AbelianPProd p r s :=
    { toFun g := (g.1, Function.update g.2 j 1)
      map_one' := by ext <;> simp
      map_mul' g₁ g₂ := Prod.ext rfl (funext fun l ↦ by by_cases hl : l = j <;> simp [hl]) }
  let φ : ↥H₁ →* ↥(formCSubgroup p hr s i j) :=
    { toFun g := ⟨ψ g.1, (mem_formCSubgroup_iff p hr s i j).mpr
        ⟨((hmem g.1.1 g.1.2).mp g.2).1, by simp [ψ]⟩⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' g₁ g₂ := Subtype.ext (map_mul ψ g₁.1 g₂.1) }
  refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
    have hψ := congrArg Subtype.val heq
    have hx : x₁ = x₂ := congrArg Prod.fst hψ
    have hy_ne (l : Fin s) (hl : l ≠ j) : y₁ l = y₂ l := by
      simpa [φ, ψ, Function.update_of_ne hl] using congrFun (congrArg Prod.snd hψ) l
    have hsum1 := ((hmem x₁ y₁).mp h₁).2; have hsum2 := ((hmem x₂ y₂).mp h₂).2
    rw [hx] at hsum1
    have hsum_y : (∑ l : Fin s, (y₁ l).toAdd * d l) = ∑ l : Fin s, (y₂ l).toAdd * d l :=
      add_left_cancel (hsum1.trans hsum2.symm)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hsum_y
    have htail : (∑ l ∈ Finset.univ.erase j, (y₁ l).toAdd * d l) =
        ∑ l ∈ Finset.univ.erase j, (y₂ l).toAdd * d l :=
      Finset.sum_congr rfl fun l hl ↦ by rw [hy_ne l (Finset.mem_erase.mp hl).1]
    rw [htail] at hsum_y
    have hyj : y₁ j = y₂ j :=
      Multiplicative.toAdd.injective (mul_right_cancel₀ hdj (add_right_cancel hsum_y))
    refine Subtype.ext (Prod.ext hx (funext fun l ↦ ?_))
    by_cases hl : l = j
    · subst hl; exact hyj
    · exact hy_ne l hl
  · rintro ⟨⟨x', y''⟩, hy''⟩
    obtain ⟨hx'i, hy''j⟩ := (mem_formCSubgroup_iff p hr s i j).mp hy''
    dsimp only at hx'i hy''j
    let u : ZMod p := -(d j)⁻¹ * (q x' + ∑ l : Fin s, (y'' l).toAdd * d l)
    let y' : G₂ p s := y'' * yGen p s j ^ u.val
    have hy'_mem : (x', y') ∈ H₁ := (hmem x' y').mpr ⟨hx'i, by
      have hsum_y : (∑ l : Fin s, (y' l).toAdd * d l) =
          (∑ l : Fin s, (y'' l).toAdd * d l) + u * d j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have htail : (∑ l ∈ Finset.univ.erase j, (y' l).toAdd * d l) =
            ∑ l ∈ Finset.univ.erase j, (y'' l).toAdd * d l :=
          Finset.sum_congr rfl fun l hl ↦ by simp [y', yGen_apply, (Finset.mem_erase.mp hl).1]
        have hj_eq : (y' j).toAdd * d j = (y'' j).toAdd * d j + u * d j := by
          simp [y', yGen_apply, ← ofAdd_nsmul, add_mul]
        rw [htail, hj_eq]; ring
      rw [hsum_y]; dsimp only [u]
      calc q x' + ((∑ l : Fin s, (y'' l).toAdd * d l) +
              -(d j)⁻¹ * (q x' + ∑ l : Fin s, (y'' l).toAdd * d l) * d j)
          = (q x' + ∑ l : Fin s, (y'' l).toAdd * d l) -
              ((d j)⁻¹ * d j) * (q x' + ∑ l : Fin s, (y'' l).toAdd * d l) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hdj, one_mul, sub_self]⟩
    refine ⟨⟨(x', y'), hy'_mem⟩, Subtype.ext (Prod.ext rfl (funext fun l ↦ ?_))⟩
    change Function.update y' j 1 l = y'' l
    by_cases hl : l = j
    · subst hl; rw [Function.update_self]; exact Multiplicative.toAdd.injective hy''j.symm
    · rw [Function.update_of_ne hl]; simp [y', yGen_apply, hl]

private theorem index_p_sq_cyclic_case (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s))
    (eQ : AbelianPProd p r s ⧸ H ≃* Multiplicative (ZMod (p ^ 2))) :
    (∃ (i j : Fin t), i ≠ j ∧ Nonempty (↥H ≃* ↥(formASubgroup (s := s) p hr i j))) ∨
    (∃ (i : Fin t) (hi : 2 ≤ r i), Nonempty (↥H ≃* ↥(formBSubgroup (s := s) p i hi))) ∨
    (∃ (i : Fin t) (j : Fin s), Nonempty (↥H ≃* ↥(formCSubgroup p hr s i j))) := by
  classical
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  let π : AbelianPProd p r s →* Multiplicative (ZMod (p ^ 2)) :=
    eQ.toMonoidHom.comp (QuotientGroup.mk' H)
  have hker : π.ker = H := by ext g; simp [π]
  have hsurj : Function.Surjective π := eQ.surjective.comp (QuotientGroup.mk'_surjective H)
  let a : Fin t → ZMod (p ^ 2) := fun k ↦ (π (xGen p r k, 1)).toAdd
  let b : Fin s → ZMod (p ^ 2) := fun l ↦ (π (1, yGen p s l)).toAdd
  have hπ_eval := pi_eval_zmodSq p π a (fun _ ↦ rfl) b (fun _ ↦ rfl)
  have hb_mulP : ∀ l : Fin s, ∃ d : ZMod p, b l = mulP p d := fun l ↦ by
    refine exists_mulP_of_pow_prime_eq_zero ?_
    have hy_pow : ((1 : G₁ p r), yGen p s l) ^ p = 1 := by
      ext k
      · simp
      · simp only [Prod.pow_snd, Prod.snd_one, Pi.pow_apply, Pi.one_apply, yGen_apply]
        split_ifs
        · rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
        · simp
    simpa [b, nsmul_eq_mul] using congrArg (fun z : Multiplicative (ZMod (p ^ 2)) ↦ z.toAdd)
      (by rw [← map_pow, hy_pow, map_one] : π ((1 : G₁ p r), yGen p s l) ^ p = 1)
  let d : Fin s → ZMod p := fun l ↦ Classical.choose (hb_mulP l)
  have hd_spec (l : Fin s) : b l = mulP p (d l) := Classical.choose_spec (hb_mulP l)
  have ha_ge2 : ∀ k : Fin t, IsUnit (a k) → 2 ≤ r k := fun k hk ↦ by
    by_contra! hlt; have hrk : r k = 1 := by have := hr k; omega
    have hx_pow : (xGen p r k, (1 : G₂ p s)) ^ p = 1 := by
      ext m
      · simp only [Prod.pow_fst, Prod.fst_one, Pi.pow_apply, Pi.one_apply, xGen_apply]
        split_ifs with hmk
        · subst hmk; rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, hrk, pow_one, ZMod.natCast_self,
            ofAdd_zero]
        · simp
      · simp
    have hpa : (p : ZMod (p ^ 2)) * a k = 0 := by
      simpa [a, nsmul_eq_mul] using congrArg (fun z : Multiplicative (ZMod (p ^ 2)) ↦ z.toAdd)
        (by rw [← map_pow, hx_pow, map_one] : π (xGen p r k, (1 : G₂ p s)) ^ p = 1)
    have hd1 : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp (hk.mul_left_eq_zero.mp hpa)
    have hlt2 : p < p ^ 2 := by rw [sq]; exact lt_mul_self (Nat.Prime.one_lt Fact.out)
    have hle := Nat.le_of_dvd (Nat.Prime.pos Fact.out) hd1
    omega
  have ha_unit : ∃ k : Fin t, IsUnit (a k) := by
    by_contra! hno; obtain ⟨⟨x, y⟩, hxy⟩ := hsurj (Multiplicative.ofAdd 1)
    have h1 : (π (x, y)).toAdd = 1 := by rw [hxy]; rfl
    have hcast0 : castToZModP p (show 1 ≤ 2 by decide) (π (x, y)).toAdd = 0 := by
      rw [hπ_eval, map_add, map_sum, map_sum]
      have h1_0 : ∑ k : Fin t, castToZModP p (show 1 ≤ 2 by decide)
          (((x k).toAdd.val : ZMod (p ^ 2)) * a k) = 0 := Finset.sum_eq_zero fun k _ ↦ by
        rcases isUnit_or_exists_mulP p (a k) with hu | ⟨c, hc⟩
        · exact absurd hu (hno k)
        · rw [hc, map_mul, castToZModP_mulP, mul_zero]
      have h2_0 : ∑ l : Fin s, castToZModP p (show 1 ≤ 2 by decide)
          (((y l).toAdd.val : ZMod (p ^ 2)) * b l) = 0 := Finset.sum_eq_zero fun l _ ↦ by
        rw [hd_spec l, map_mul, castToZModP_mulP, mul_zero]
      rw [h1_0, h2_0, add_zero]
    rw [h1, map_one] at hcast0; exact one_ne_zero hcast0
  let S₁ : Finset (Fin t) := Finset.univ.filter fun k ↦ IsUnit (a k)
  obtain ⟨i, hiS₁, hmin_i⟩ := Finset.exists_min_image S₁ r <| by
    obtain ⟨k, hk⟩ := ha_unit; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hai : IsUnit (a i) := (Finset.mem_filter.mp hiS₁).2
  have hi : 2 ≤ r i := ha_ge2 i hai
  have hlt_mulP : ∀ k : Fin t, r k < r i → ∃ c : ZMod p, a k = mulP p c := fun k hlt ↦ by
    rcases isUnit_or_exists_mulP p (a k) with hu | hc
    · exfalso; have hle := hmin_i k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hu⟩); omega
    · exact hc
  let c_hi : Fin t → ℕ := fun k ↦ if r i ≤ r k then (a k).val else 0
  have hc_hi (k : Fin t) (hk : c_hi k ≠ 0) : r i ≤ r k := by
    by_contra hlt; simp [c_hi, hlt] at hk
  have hu_i : IsUnit (c_hi i : ZMod (p ^ r i)) := by
    simpa [c_hi] using isUnit_zmod_primePow_of_isUnit_sq (m := r i) hai
  let eT₁ := singlePivotAddEquiv p r i c_hi hc_hi hu_i
  let e₁ := g₁AutOfAddEquiv p (s := s) eT₁
  let H₁ : Subgroup (AbelianPProd p r s) := Subgroup.map e₁.toMonoidHom H
  have hH_equiv_H₁ : ↥H ≃* ↥H₁ := e₁.subgroupMap H
  let S_lt : Finset (Fin t) := Finset.univ.filter fun k ↦ k ≠ i ∧ r k < r i
  let c_lt : Fin t → ZMod p :=
    fun k ↦ if hk : r k < r i then Classical.choose (hlt_mulP k hk) else 0
  have hc_lt (k : Fin t) (hk : k ∈ S_lt) : a k = mulP p (c_lt k) := by
    have hlt : r k < r i := (Finset.mem_filter.mp hk).2.2
    simp only [c_lt, hlt, ↓reduceDIte]; exact Classical.choose_spec (hlt_mulP k hlt)
  have hmem_H₁ (x' : G₁ p r) (y' : G₂ p s) :
      (x', y') ∈ H₁ ↔ castToZModPSq p hi (x' i).toAdd +
        mulP p ((∑ k ∈ S_lt, castToZModP p (hr k) (x' k).toAdd * c_lt k) +
          ∑ l : Fin s, (y' l).toAdd * d l) = 0 := by
    rw [mem_subgroupMap_g₁Aut, ← hker, MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff,
      toAdd_one]
    let x := (e₁.symm (x', y')).1
    have hx'i : (x' i).toAdd = eT₁ (fun k' ↦ (x k').toAdd) i :=
      g₁AutOfAddEquiv_symm_fst_apply p eT₁ x' y' i
    have hx'k (k : Fin t) (hk : k ≠ i) : (x' k).toAdd = (x k).toAdd := by
      rw [g₁AutOfAddEquiv_symm_fst_apply p eT₁ x' y' k,
        singlePivotAddEquiv_apply_ne _ _ _ _ _ _ _ hk]
    change (π (x, y')).toAdd = 0 ↔ _; rw [hπ_eval, hx'i, singlePivotAddEquiv_apply_self,
      castToZModPSq_castRowLin p i hi c_hi hc_hi]
    have hsplit : (∑ k : Fin t, ((x k).toAdd.val : ZMod (p ^ 2)) * a k) =
        (((x i).toAdd.val : ZMod (p ^ 2)) * (c_hi i : ZMod (p ^ 2)) +
          ∑ k ∈ Finset.univ.erase i, if c_hi k ≠ 0 then
            ((x k).toAdd.val : ZMod (p ^ 2)) * (c_hi k : ZMod (p ^ 2)) else 0) +
        ∑ k ∈ S_lt, ((x' k).toAdd.val : ZMod (p ^ 2)) * a k := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hci : (c_hi i : ZMod (p ^ 2)) = a i := by simp [c_hi]
      rw [hci, add_assoc]; congr 1
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun k ↦ r i ≤ r k)
        (f := fun k ↦ ((x k).toAdd.val : ZMod (p ^ 2)) * a k)).symm
      rw [hpart]; refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hle : r i ≤ r k
        · by_cases ha0 : (a k).val = 0
          · have ha_k : a k = 0 := (ZMod.val_eq_zero (a k)).mp ha0
            simp [c_hi, hle, ha_k]
          · simp [c_hi, hle, ha0]
        · simp [c_hi, hle]
      · have hS : S_lt = (Finset.univ.erase i).filter (fun k ↦ ¬ r i ≤ r k) := by
          ext k; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, not_le]; tauto
        rw [hS]; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [hx'k k (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1]
    have hmulP_eq : (∑ k ∈ S_lt, ((x' k).toAdd.val : ZMod (p ^ 2)) * a k) +
          (∑ l : Fin s, ((y' l).toAdd.val : ZMod (p ^ 2)) * b l) =
        mulP p ((∑ k ∈ S_lt, castToZModP p (hr k) (x' k).toAdd * c_lt k) +
          ∑ l : Fin s, (y' l).toAdd * d l) := by
      rw [map_add, map_sum, map_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
        (Finset.sum_congr rfl fun l _ ↦ ?_)
      · rw [hc_lt k hk, natCast_mul_mulP, ← castToZModP_natCast p (hr k), ZMod.natCast_zmod_val]
      · rw [hd_spec l, natCast_mul_mulP, ZMod.natCast_zmod_val]
    rw [hsplit, add_assoc, hmulP_eq]
  by_cases hb : ∃ j : Fin s, d j ≠ 0
  · obtain ⟨j, hdj⟩ := hb
    have hmemC (x' : G₁ p r) (y' : G₂ p s) : (x', y') ∈ H₁ ↔
        castToZModP p (hr i) (x' i).toAdd = 0 ∧
          ((((x' i).toAdd.val / p : ℕ) : ZMod p) +
            ∑ k ∈ S_lt, castToZModP p (hr k) (x' k).toAdd * c_lt k) +
            ∑ l : Fin s, (y' l).toAdd * d l = 0 := by
      rw [hmem_H₁]; constructor
      · intro h0
        have hi0 : castToZModP p (hr i) (x' i).toAdd = 0 := by
          have hc := congrArg (castToZModP p (show 1 ≤ 2 by decide)) h0
          rwa [map_add, castToZModP_mulP, add_zero, map_zero,
            castToZModP_castToZModPSq p hi (hr i)] at hc
        refine ⟨hi0, mulP_injective p ?_⟩
        rw [castToZModPSq_of_cast_eq_zero p hi hi0, ← map_add] at h0
        simpa [add_assoc] using h0
      · rintro ⟨hi0, hsum⟩
        rw [castToZModPSq_of_cast_eq_zero p hi hi0, ← map_add,
          show (((x' i).toAdd.val / p : ℕ) : ZMod p) +
            (∑ k ∈ S_lt, castToZModP p (hr k) (x' k).toAdd * c_lt k +
              ∑ l : Fin s, (y' l).toAdd * d l) = 0 by simpa [add_assoc] using hsum, map_zero]
    obtain ⟨eC⟩ := mulEquiv_formCSubgroup_of_lin p hr H₁ i j d hdj _ hmemC
    exact Or.inr (Or.inr ⟨i, j, ⟨hH_equiv_H₁.trans eC⟩⟩)
  · push Not at hb
    let S₂ : Finset (Fin t) := S_lt.filter fun k ↦ c_lt k ≠ 0
    by_cases hS₂ : S₂.Nonempty
    · obtain ⟨j, hjS₂, hmin_j⟩ := Finset.exists_min_image S₂ r hS₂
      have hj_lt : j ∈ S_lt := (Finset.mem_filter.mp hjS₂).1
      have hcj : c_lt j ≠ 0 := (Finset.mem_filter.mp hjS₂).2
      have hji : j ≠ i := (Finset.mem_filter.mp hj_lt).2.1
      have hrji : r j < r i := (Finset.mem_filter.mp hj_lt).2.2
      let c_p : Fin t → ℕ := fun k ↦ if k ∈ S₂ then (c_lt k).val else 0
      have hc_le (k : Fin t) (hk : c_p k ≠ 0) : r j ≤ r k := by
        apply hmin_j; by_contra hn; simp [c_p, hn] at hk
      have hu_j : IsUnit (c_p j : ZMod (p ^ r j)) := by
        simpa [c_p, hjS₂] using isUnit_val_zmod_primePow (m := r j) hcj
      let eT₂ := singlePivotAddEquiv p r j c_p hc_le hu_j
      let e₂ := g₁AutOfAddEquiv p (s := s) eT₂
      let H₂ : Subgroup (AbelianPProd p r s) := Subgroup.map e₂.toMonoidHom H₁
      have hH₁_equiv_H₂ : ↥H₁ ≃* ↥H₂ := e₂.subgroupMap H₁
      have hT₂_cast (v : ∀ k : Fin t, ZMod (p ^ r k)) :
          castToZModP p (hr j) (eT₂ v j) =
            ∑ k ∈ S_lt, castToZModP p (hr k) (v k) * c_lt k := by
        rw [singlePivotAddEquiv_apply_self, castToZModP_castRowLin,
          ← Finset.sum_subset (Finset.subset_univ S_lt)]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          by_cases hk2 : k ∈ S₂
          · simp [c_p, hk2, mul_comm]
          · have hc0 : c_lt k = 0 := by
              by_contra hn; exact hk2 (Finset.mem_filter.mpr ⟨hk, hn⟩)
            simp [c_p, hk2, hc0]
        · intro k _ hkS
          have hk2 : k ∉ S₂ := fun h ↦ hkS (Finset.mem_filter.mp h).1
          simp [c_p, hk2]
      have hmem_H₂ (x'' : G₁ p r) (y'' : G₂ p s) : (x'', y'') ∈ H₂ ↔
          castToZModPSq p hi (x'' i).toAdd + mulP p (castToZModP p (hr j) (x'' j).toAdd) = 0 := by
        rw [mem_subgroupMap_g₁Aut]
        let x' := (e₂.symm (x'', y'')).1
        have hx''i : (x'' i).toAdd = (x' i).toAdd := by
          rw [g₁AutOfAddEquiv_symm_fst_apply p eT₂ x'' y'' i,
            singlePivotAddEquiv_apply_ne _ _ _ _ _ _ _ hji.symm]
        have hx''j : (x'' j).toAdd = eT₂ (fun k' ↦ (x' k').toAdd) j :=
          g₁AutOfAddEquiv_symm_fst_apply p eT₂ x'' y'' j
        change (x', y'') ∈ H₁ ↔ _; rw [hmem_H₁ x' y'']
        simp only [hb, mul_zero, Finset.sum_const_zero, add_zero, hx''i, hx''j, hT₂_cast]
      let divP (u : ZMod (p ^ r i)) : ZMod (p ^ r j) := ((u.val / p : ℕ) : ZMod (p ^ r j))
      let ψ_A : ↥H₂ → ↥(formASubgroup (s := s) p hr i j) := fun ⟨⟨x'', y''⟩, h⟩ ↦
        ⟨(Function.update x'' j (x'' j * Multiplicative.ofAdd (divP (x'' i).toAdd)), y''), by
          have h0 := (hmem_H₂ x'' y'').mp h
          have hi_mod : castToZModP p (hr i) (x'' i).toAdd = 0 := by
            have hc := congrArg (castToZModP p (show 1 ≤ 2 by decide)) h0
            rwa [map_add, castToZModP_mulP, add_zero, map_zero,
              castToZModP_castToZModPSq p hi (hr i)] at hc
          have hj_mod : castToZModP p (hr j)
              ((x'' j * Multiplicative.ofAdd (divP (x'' i).toAdd)).toAdd) = 0 := by
            rw [toAdd_mul, toAdd_ofAdd, map_add]; dsimp only [divP]; rw [castToZModP_natCast]
            apply mulP_injective p
            rw [map_add, map_zero, ← castToZModPSq_of_cast_eq_zero p hi hi_mod, add_comm]
            exact h0
          exact (mem_formASubgroup_iff p hr i j).mpr
            ⟨by dsimp only; rw [Function.update_of_ne hji.symm]; exact hi_mod,
             by dsimp only; rw [Function.update_self]; exact hj_mod⟩⟩
      let φ : ↥H₂ →* ↥(formASubgroup (s := s) p hr i j) :=
        { toFun := ψ_A
          map_one' := Subtype.ext (Prod.ext (funext fun k ↦ by
            by_cases hkj : k = j
            · subst hkj; simp [ψ_A, Function.update_self, divP]
            · simp [ψ_A, Function.update_of_ne hkj]) rfl)
          map_mul' g₁ g₂ := by
            have hi_mod : ∀ g : ↥H₂, castToZModP p (hr i) (g.1.1 i).toAdd = 0 := fun g ↦ by
              have hc := congrArg (castToZModP p (show 1 ≤ 2 by decide))
                ((hmem_H₂ g.1.1 g.1.2).mp g.2)
              rwa [map_add, castToZModP_mulP, add_zero, map_zero,
                castToZModP_castToZModPSq p hi (hr i)] at hc
            apply Subtype.ext; refine Prod.ext (funext fun k ↦ ?_) rfl
            change Function.update (g₁.1.1 * g₂.1.1) j _ k =
              (Function.update g₁.1.1 j _ * Function.update g₂.1.1 j _) k
            by_cases hkj : k = j
            · subst hkj; simp only [Pi.mul_apply, Function.update_self]
              apply Multiplicative.toAdd.injective
              simp only [toAdd_mul, toAdd_ofAdd]
              dsimp only [divP]
              rw [divPVal_add (Nat.Prime.pos Fact.out) (hr i) (by omega) (hi_mod g₁) (hi_mod g₂)]
              ring
            · simp only [Pi.mul_apply, Function.update_of_ne hkj] }
      left; refine ⟨i, j, hji.symm, ⟨hH_equiv_H₁.trans (hH₁_equiv_H₂.trans (MulEquiv.ofBijective φ
        ⟨?_, ?_⟩))⟩⟩
      · rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
        have hψ := congrArg Subtype.val heq
        have hy : y₁ = y₂ := congrArg Prod.snd hψ
        have hx_ne (k : Fin t) (hk : k ≠ j) : x₁ k = x₂ k := by
          simpa [φ, ψ_A, Function.update_of_ne hk] using congrFun (congrArg Prod.fst hψ) k
        have hxi : x₁ i = x₂ i := hx_ne i hji.symm
        have hxj : x₁ j = x₂ j := by
          have hj_eq : x₁ j * Multiplicative.ofAdd (divP (x₁ i).toAdd) =
              x₂ j * Multiplicative.ofAdd (divP (x₂ i).toAdd) := by
            simpa [φ, ψ_A, Function.update_self] using congrFun (congrArg Prod.fst hψ) j
          rw [hxi] at hj_eq; exact mul_right_cancel hj_eq
        refine Subtype.ext (Prod.ext (funext fun k ↦ ?_) hy)
        by_cases hk : k = j
        · subst hk; exact hxj
        · exact hx_ne k hk
      · rintro ⟨⟨x', y'⟩, hx'⟩
        obtain ⟨hx'i, hx'j⟩ := (mem_formASubgroup_iff p hr i j).mp hx'
        dsimp only at hx'i hx'j
        let x'' : G₁ p r :=
          Function.update x' j (x' j * (Multiplicative.ofAdd (divP (x' i).toAdd))⁻¹)
        have hxi : x'' i = x' i := Function.update_of_ne hji.symm _ x'
        have hxj_eq : x'' j = x' j * (Multiplicative.ofAdd (divP (x' i).toAdd))⁻¹ :=
          Function.update_self j _ x'
        have hx''_mem : (x'', y') ∈ H₂ := (hmem_H₂ x'' y').mpr (by
          have hxj : castToZModP p (hr j) (x'' j).toAdd =
              -(((x' i).toAdd.val / p : ℕ) : ZMod p) := by
            rw [hxj_eq, toAdd_mul, toAdd_inv, toAdd_ofAdd, map_add, map_neg, hx'j, zero_add]
            dsimp only [divP]; rw [castToZModP_natCast]
          rw [hxi, hxj, castToZModPSq_of_cast_eq_zero p hi hx'i, map_neg, add_neg_cancel])
        refine ⟨⟨(x'', y'), hx''_mem⟩, Subtype.ext (Prod.ext (funext fun k ↦ ?_) rfl)⟩
        change Function.update x'' j (x'' j * Multiplicative.ofAdd (divP (x'' i).toAdd)) k = x' k
        by_cases hkj : k = j
        · subst hkj; rw [Function.update_self, hxj_eq, hxi, mul_assoc, inv_mul_cancel, mul_one]
        · rw [Function.update_of_ne hkj]; dsimp only [x'']; rw [Function.update_of_ne hkj]
    · right; left; refine ⟨i, hi, ⟨hH_equiv_H₁.trans (MulEquiv.subgroupCongr ?_)⟩⟩
      ext ⟨x', y'⟩
      have hc0 : ∀ k ∈ S_lt, c_lt k = 0 := fun k hk ↦ by
        by_contra hne; exact hS₂ ⟨k, Finset.mem_filter.mpr ⟨hk, hne⟩⟩
      rw [mem_formBSubgroup_iff, hmem_H₁ x' y']
      simp only [hb, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_zero fun k hk ↦ by rw [hc0 k hk, mul_zero], map_zero, add_zero]

private theorem index_p_sq_elem_case (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s))
    (eQ : AbelianPProd p r s ⧸ H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
    (∃ (i j : Fin t), i ≠ j ∧ Nonempty (↥H ≃* ↥(formASubgroup (s := s) p hr i j))) ∨
    (∃ (i : Fin t) (j : Fin s), Nonempty (↥H ≃* ↥(formCSubgroup p hr s i j))) ∨
    (∃ (j₁ j₂ : Fin s), j₁ ≠ j₂ ∧ Nonempty (↥H ≃* ↥(formDSubgroup p r s j₁ j₂))) := by
  classical
  let eProd : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃*
      Multiplicative (Fin 2 → ZMod p) :=
    { toFun c := Multiplicative.ofAdd ![c.1.toAdd, c.2.toAdd]
      invFun v := (Multiplicative.ofAdd (v.toAdd 0), Multiplicative.ofAdd (v.toAdd 1))
      left_inv c := by ext <;> simp
      right_inv v := by apply Multiplicative.toAdd.injective; ext k; fin_cases k <;> simp
      map_mul' c₁ c₂ := by
        rw [← ofAdd_add]; apply Multiplicative.toAdd.injective; ext k; fin_cases k <;> simp }
  let π : AbelianPProd p r s →* Multiplicative (Fin 2 → ZMod p) :=
    (eProd.toMonoidHom.comp eQ.toMonoidHom).comp (QuotientGroup.mk' H)
  have hker : π.ker = H := by ext g; simp [π]
  have hsurj : Function.Surjective π :=
    (eProd.surjective.comp eQ.surjective).comp (QuotientGroup.mk'_surjective H)
  let a : Fin t → Fin 2 → ZMod p := fun k ↦ (π (xGen p r k, 1)).toAdd
  let b : Fin s → Fin 2 → ZMod p := fun l ↦ (π (1, yGen p s l)).toAdd
  have hπ_eval := pi_eval_zmodP_vec p hr π a (fun _ ↦ rfl) b (fun _ ↦ rfl)
  let V_B : Submodule (ZMod p) (Fin 2 → ZMod p) := Submodule.span (ZMod p) (Set.range b)
  have hdim_le : Module.finrank (ZMod p) V_B ≤ 2 :=
    (Submodule.finrank_le V_B).trans_eq (Module.finrank_fin_fun (ZMod p))
  by_cases hdim2 : Module.finrank (ZMod p) V_B = 2
  · have hb1 : ∃ j₁ : Fin s, b j₁ ≠ 0 := by
      by_contra! h0
      have hbot : V_B = ⊥ := Submodule.span_eq_bot.mpr fun v ⟨l, hl⟩ ↦ hl ▸ h0 l
      rw [hbot, finrank_bot] at hdim2; omega
    obtain ⟨j₁, hbj₁⟩ := hb1
    have hb2 : ∃ j₂ : Fin s, b j₂ ∉ (ZMod p) ∙ b j₁ := by
      by_contra! hsub
      have hle_dim : Module.finrank (ZMod p) V_B ≤ Module.finrank (ZMod p) ((ZMod p) ∙ b j₁) :=
        Submodule.finrank_mono (Submodule.span_le.mpr fun v hv ↦ by
          obtain ⟨l, rfl⟩ := hv; exact hsub l)
      have hdim1 : Module.finrank (ZMod p) ((ZMod p) ∙ b j₁) = 1 := finrank_span_singleton hbj₁
      omega
    obtain ⟨j₂, hbj₂⟩ := hb2
    have hne : j₁ ≠ j₂ := fun h ↦ hbj₂ (h ▸ Submodule.subset_span (Set.mem_singleton (b j₁)))
    obtain ⟨htop, hli⟩ := two_vec_span_top hbj₁ hbj₂
    right; right; refine ⟨j₁, j₂, hne, ⟨?_⟩⟩
    let ψ : AbelianPProd p r s →* AbelianPProd p r s :=
      { toFun g := (g.1, Function.update (Function.update g.2 j₁ 1) j₂ 1)
        map_one' := by ext <;> simp [Function.update_apply]
        map_mul' g₁ g₂ := Prod.ext rfl (funext fun l ↦ by
          by_cases hl2 : l = j₂
          · subst hl2; simp
          · by_cases hl1 : l = j₁
            · subst hl1; simp [hl2]
            · simp [hl1, hl2]) }
    let φ : ↥H →* ↥(formDSubgroup p r s j₁ j₂) :=
      { toFun g := ⟨ψ g.1, (mem_formDSubgroup_iff p r s j₁ j₂).mpr
          ⟨by simp [ψ, Function.update_of_ne hne], by simp [ψ]⟩⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' g₁ g₂ := Subtype.ext (map_mul ψ g₁.1 g₂.1) }
    refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
    · rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
      have hψ := congrArg Subtype.val heq
      have hx : x₁ = x₂ := congrArg Prod.fst hψ
      have hy_ne (l : Fin s) (hl1 : l ≠ j₁) (hl2 : l ≠ j₂) : y₁ l = y₂ l := by
        simpa [φ, ψ, hl1, hl2] using congrFun (congrArg Prod.snd hψ) l
      have hπ_eq : (π (x₁, y₁)).toAdd = (π (x₂, y₂)).toAdd := by
        have hm₁ : (x₁, y₁) ∈ π.ker := hker ▸ h₁
        have hm₂ : (x₂, y₂) ∈ π.ker := hker ▸ h₂
        rw [MonoidHom.mem_ker] at hm₁ hm₂; rw [hm₁, hm₂]
      rw [hπ_eval, hπ_eval, hx] at hπ_eq
      have hsum_eq := add_left_cancel hπ_eq
      have hsplit : ∀ y : G₂ p s, (∑ l : Fin s, (y l).toAdd • b l) =
          (y j₁).toAdd • b j₁ + (y j₂).toAdd • b j₂ +
            ∑ l ∈ (Finset.univ.erase j₁).erase j₂, (y l).toAdd • b l := fun y ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
          ← Finset.add_sum_erase (Finset.univ.erase j₁) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩), add_assoc]
      rw [hsplit y₁, hsplit y₂] at hsum_eq
      have htail : (∑ l ∈ (Finset.univ.erase j₁).erase j₂, (y₁ l).toAdd • b l) =
          ∑ l ∈ (Finset.univ.erase j₁).erase j₂, (y₂ l).toAdd • b l :=
        Finset.sum_congr rfl fun l hl ↦ by
          have hl' := Finset.mem_erase.mp hl; rw [hy_ne l (Finset.mem_erase.mp hl'.2).1 hl'.1]
      rw [htail] at hsum_eq
      have hlin : ((y₁ j₁).toAdd - (y₂ j₁).toAdd) • b j₁ +
          ((y₁ j₂).toAdd - (y₂ j₂).toAdd) • b j₂ = 0 := by
        simpa only [sub_smul, add_sub_add_comm] using sub_eq_zero.mpr (add_right_cancel hsum_eq)
      obtain ⟨hc₁, hc₂⟩ := linComb_two_vec_eq_zero hli hlin
      have hy1 : y₁ j₁ = y₂ j₁ := Multiplicative.toAdd.injective (sub_eq_zero.mp hc₁)
      have hy2 : y₁ j₂ = y₂ j₂ := Multiplicative.toAdd.injective (sub_eq_zero.mp hc₂)
      refine Subtype.ext (Prod.ext hx (funext fun l ↦ ?_))
      by_cases hl1 : l = j₁
      · subst hl1; exact hy1
      · by_cases hl2 : l = j₂
        · subst hl2; exact hy2
        · exact hy_ne l hl1 hl2
    · rintro ⟨⟨x, y'⟩, hy'⟩
      obtain ⟨hy'1, hy'2⟩ := (mem_formDSubgroup_iff p r s j₁ j₂).mp hy'
      dsimp only at hy'1 hy'2
      let c := linCombCoeff htop (-(π (x, y')).toAdd)
      let y : G₂ p s := y' * yGen p s j₁ ^ c.1.val * yGen p s j₂ ^ c.2.val
      have hy_mem : (x, y) ∈ H := by
        rw [← hker, MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective; rw [toAdd_one]
        have hmul : (x, y) = ((x, y') * ((1 : G₁ p r), yGen p s j₁) ^ c.1.val) *
            ((1 : G₁ p r), yGen p s j₂) ^ c.2.val := by ext <;> simp [y, mul_assoc]
        rw [hmul, map_mul, toAdd_mul, map_mul, toAdd_mul, map_pow, toAdd_pow, map_pow, toAdd_pow,
          ← Nat.cast_smul_eq_nsmul (ZMod p), ← Nat.cast_smul_eq_nsmul (ZMod p),
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        change (π (x, y')).toAdd + c.1 • b j₁ + c.2 • b j₂ = 0
        rw [add_assoc, linCombCoeff_spec htop, add_neg_cancel]
      refine ⟨⟨(x, y), hy_mem⟩, Subtype.ext (Prod.ext rfl (funext fun l ↦ ?_))⟩
      change Function.update (Function.update y j₁ 1) j₂ 1 l = y' l
      by_cases hl2 : l = j₂
      · subst hl2; rw [Function.update_self]; exact Multiplicative.toAdd.injective hy'2.symm
      · by_cases hl1 : l = j₁
        · subst hl1; rw [Function.update_of_ne hl2, Function.update_self]
          exact Multiplicative.toAdd.injective hy'1.symm
        · rw [Function.update_of_ne hl2, Function.update_of_ne hl1]; simp [y, yGen_apply, hl1, hl2]
  · by_cases hdim1 : Module.finrank (ZMod p) V_B = 1
    · have hb1 : ∃ j : Fin s, b j ≠ 0 := by
        by_contra! h0
        have hbot : V_B = ⊥ := Submodule.span_eq_bot.mpr fun v ⟨l, hl⟩ ↦ hl ▸ h0 l
        rw [hbot, finrank_bot] at hdim1; omega
      obtain ⟨j, hbj⟩ := hb1
      have hV_B_eq : (ZMod p) ∙ b j = V_B :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨j, rfl⟩)))
          (by rw [finrank_span_singleton hbj, hdim1])
      have ha_out : ∃ k : Fin t, a k ∉ V_B := by
        by_contra! hall
        have hne_top : V_B ≠ ⊤ := fun htop ↦ by
          have := htop ▸ hdim1; rw [finrank_top, Module.finrank_fin_fun] at this; omega
        obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ZMod p, w ∉ V_B := by
          by_contra! h0; exact hne_top (Submodule.eq_top_iff'.mpr h0)
        obtain ⟨⟨x, y⟩, hxy⟩ := hsurj (Multiplicative.ofAdd w)
        have hw_eq : w = (π (x, y)).toAdd := by rw [hxy]; rfl
        rw [hπ_eval] at hw_eq; apply hw; rw [hw_eq]
        exact V_B.add_mem (V_B.sum_mem fun k _ ↦ V_B.smul_mem _ (hall k))
          (V_B.sum_mem fun l _ ↦ V_B.smul_mem _ (Submodule.subset_span ⟨l, rfl⟩))
      let S_A : Finset (Fin t) := Finset.univ.filter fun k ↦ a k ∉ V_B
      obtain ⟨i, hiS_A, hmin_i⟩ := Finset.exists_min_image S_A r <| by
        obtain ⟨k, hk⟩ := ha_out; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      have hai : a i ∉ V_B := (Finset.mem_filter.mp hiS_A).2
      obtain ⟨htop, hli⟩ := two_vec_span_top hbj (by rwa [hV_B_eq])
      let α : Fin t → ZMod p := fun k ↦ (linCombCoeff htop (a k)).2
      let β : Fin t → ZMod p := fun k ↦ (linCombCoeff htop (a k)).1
      have hα_i : α i = 1 := congrArg Prod.snd (linCombCoeff_right htop hli)
      have hβ_i : β i = 0 := congrArg Prod.fst (linCombCoeff_right htop hli)
      have hα_le : ∀ k : Fin t, (α k).val ≠ 0 → r i ≤ r k := fun k hk ↦ by
        apply hmin_i; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ k, fun hmem ↦ hk ?_⟩
        dsimp only [α]
        rw [linCombCoeff_mem_left htop hli (hV_B_eq.symm ▸ hmem), ZMod.val_zero]
      have hu_i : IsUnit ((α i).val : ZMod (p ^ r i)) := by
        rw [hα_i]
        exact isUnit_val_zmod_primePow (m := r i) (c := (1 : ZMod p)) one_ne_zero
      let eT₁ := singlePivotAddEquiv p r i (fun k ↦ (α k).val) hα_le hu_i
      let e₁ := g₁AutOfAddEquiv p (s := s) eT₁
      let H₁ : Subgroup (AbelianPProd p r s) := Subgroup.map e₁.toMonoidHom H
      have hbl_mem (l : Fin s) : b l ∈ (ZMod p) ∙ b j :=
        hV_B_eq.symm ▸ Submodule.subset_span ⟨l, rfl⟩
      let d_y : Fin s → ZMod p :=
        fun l ↦ Classical.choose (Submodule.mem_span_singleton.mp (hbl_mem l))
      have hd_y (l : Fin s) : b l = d_y l • b j :=
        (Classical.choose_spec (Submodule.mem_span_singleton.mp (hbl_mem l))).symm
      have hd_jj : d_y j = 1 := by
        have h0 : (d_y j - 1) • b j = 0 := by rw [sub_smul, one_smul, ← hd_y j, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hbj)
      have hmem_H₁ (x' : G₁ p r) (y' : G₂ p s) :
          (x', y') ∈ H₁ ↔ castToZModP p (hr i) (x' i).toAdd = 0 ∧
            (∑ k : Fin t, castToZModP p (hr k) (x' k).toAdd * β k) +
              ∑ l : Fin s, (y' l).toAdd * d_y l = 0 := by
        rw [mem_subgroupMap_g₁Aut, ← hker, MonoidHom.mem_ker,
          ← Multiplicative.toAdd.injective.eq_iff, toAdd_one]
        let x := (e₁.symm (x', y')).1
        have hx'i : (x' i).toAdd = eT₁ (fun k' ↦ (x k').toAdd) i :=
          g₁AutOfAddEquiv_symm_fst_apply p eT₁ x' y' i
        have hx'k (k : Fin t) (hk : k ≠ i) : (x' k).toAdd = (x k).toAdd := by
          rw [g₁AutOfAddEquiv_symm_fst_apply p eT₁ x' y' k,
            singlePivotAddEquiv_apply_ne _ _ _ _ _ _ _ hk]
        change (π (x, y')).toAdd = 0 ↔ _; rw [hπ_eval]
        have ha_decomp : (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd • a k) =
            (∑ k : Fin t, castToZModP p (hr k) (x' k).toAdd * β k) • b j +
              castToZModP p (hr i) (x' i).toAdd • a i := by
          calc (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd • a k)
              = ∑ k : Fin t, castToZModP p (hr k) (x k).toAdd • (β k • b j + α k • a i) :=
                Finset.sum_congr rfl fun k _ ↦ by rw [(linCombCoeff_spec htop (a k)).symm]
            _ = (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd * β k) • b j +
                  (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd * α k) • a i := by
                simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
            _ = (∑ k : Fin t, castToZModP p (hr k) (x' k).toAdd * β k) • b j +
                  castToZModP p (hr i) (x' i).toAdd • a i := by
                refine congrArg₂ (· + ·) (congrArg (· • b j) (Finset.sum_congr rfl fun k _ ↦ ?_))
                  (congrArg (· • a i) ?_)
                · by_cases hk : k = i
                  · subst hk; simp [hβ_i]
                  · rw [hx'k k hk]
                · rw [hx'i, singlePivotAddEquiv_apply_self, castToZModP_castRowLin]
                  exact Finset.sum_congr rfl fun k _ ↦ by rw [ZMod.natCast_zmod_val, mul_comm]
        have hb_decomp : (∑ l : Fin s, (y' l).toAdd • b l) =
            (∑ l : Fin s, (y' l).toAdd * d_y l) • b j := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hd_y l, smul_smul]
        rw [ha_decomp, hb_decomp, add_right_comm, ← add_smul]
        exact ⟨fun h ↦ let ⟨h1, h2⟩ := linComb_two_vec_eq_zero hli h; ⟨h2, h1⟩,
          fun ⟨h1, h2⟩ ↦ by rw [h1, h2, zero_smul, zero_smul, add_zero]⟩
      obtain ⟨eC⟩ := mulEquiv_formCSubgroup_of_lin p hr H₁ i j d_y (hd_jj ▸ one_ne_zero) _ hmem_H₁
      exact Or.inr (Or.inl ⟨i, j, ⟨(e₁.subgroupMap H).trans eC⟩⟩)
    · have hdim0 : Module.finrank (ZMod p) V_B = 0 := by omega
      have hb0 : ∀ l : Fin s, b l = 0 := fun l ↦ by
        have hbot : V_B = ⊥ := Submodule.finrank_eq_zero.mp hdim0
        exact (Submodule.mem_bot (ZMod p)).mp (hbot ▸ Submodule.subset_span ⟨l, rfl⟩)
      have hspan_a : Submodule.span (ZMod p) (Set.range a) = ⊤ := by
        rw [Submodule.eq_top_iff']; intro w
        obtain ⟨⟨x, y⟩, hxy⟩ := hsurj (Multiplicative.ofAdd w)
        have hw : w = (π (x, y)).toAdd := by rw [hxy]; rfl
        rw [hπ_eval] at hw; simp only [hb0, smul_zero, Finset.sum_const_zero, add_zero] at hw
        rw [hw]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨k, rfl⟩)
      have ha1 : ∃ k : Fin t, a k ≠ 0 := by
        by_contra! h0
        have hbot : Submodule.span (ZMod p) (Set.range a) = ⊥ :=
          Submodule.span_eq_bot.mpr fun v ⟨k, hk⟩ ↦ hk ▸ h0 k
        rw [hspan_a] at hbot; exact top_ne_bot hbot
      let S₁ : Finset (Fin t) := Finset.univ.filter fun k ↦ a k ≠ 0
      obtain ⟨i, hiS₁, hmin_i⟩ := Finset.exists_min_image S₁ r <| by
        obtain ⟨k, hk⟩ := ha1; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      have hai : a i ≠ 0 := (Finset.mem_filter.mp hiS₁).2
      have ha2 : ∃ k : Fin t, a k ∉ (ZMod p) ∙ a i := by
        by_contra! hsub
        have hle_dim := Submodule.finrank_mono (show (⊤ : Submodule (ZMod p) (Fin 2 → ZMod p)) ≤
          (ZMod p) ∙ a i from hspan_a ▸ Submodule.span_le.mpr fun v ⟨k, hk⟩ ↦ hk ▸ hsub k)
        rw [finrank_top, Module.finrank_fin_fun, finrank_span_singleton hai] at hle_dim; omega
      let S₂ : Finset (Fin t) := Finset.univ.filter fun k ↦ a k ∉ (ZMod p) ∙ a i
      obtain ⟨j, hjS₂, hmin_j⟩ := Finset.exists_min_image S₂ r <| by
        obtain ⟨k, hk⟩ := ha2; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      have haj : a j ∉ (ZMod p) ∙ a i := (Finset.mem_filter.mp hjS₂).2
      have hij : i ≠ j := fun h ↦ haj (h ▸ Submodule.subset_span (Set.mem_singleton (a i)))
      obtain ⟨htop, hli⟩ := two_vec_span_top hai haj
      let α : Fin t → ZMod p := fun k ↦ (linCombCoeff htop (a k)).1
      let β : Fin t → ZMod p := fun k ↦ (linCombCoeff htop (a k)).2
      have hα_i : α i = 1 := congrArg Prod.fst (linCombCoeff_left htop hli)
      have hβ_i : β i = 0 := congrArg Prod.snd (linCombCoeff_left htop hli)
      have hα_j : α j = 0 := congrArg Prod.fst (linCombCoeff_right htop hli)
      have hβ_j : β j = 1 := congrArg Prod.snd (linCombCoeff_right htop hli)
      have hα_le : ∀ k : Fin t, (α k).val ≠ 0 → r i ≤ r k := fun k hk ↦ by
        apply hmin_i; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ k, fun h0 ↦ hk ?_⟩
        have hs := linCombCoeff_spec htop (a k); change α k • a i + β k • a j = a k at hs
        rw [h0] at hs; rw [(linComb_two_vec_eq_zero hli hs).1, ZMod.val_zero]
      have hβ_le : ∀ k : Fin t, (β k).val ≠ 0 → r j ≤ r k := fun k hk ↦ by
        apply hmin_j; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ k, fun hmem ↦ hk ?_⟩
        dsimp only [β]
        rw [linCombCoeff_mem_left htop hli hmem, ZMod.val_zero]
      have hu_i : IsUnit ((α i).val : ZMod (p ^ r i)) := by
        rw [hα_i]
        exact isUnit_val_zmod_primePow (m := r i) (c := (1 : ZMod p)) one_ne_zero
      have hu_j : IsUnit ((β j).val : ZMod (p ^ r j)) := by
        rw [hβ_j]
        exact isUnit_val_zmod_primePow (m := r j) (c := (1 : ZMod p)) one_ne_zero
      let eT := doublePivotAddEquiv p r i j hij (fun k ↦ (α k).val) (fun k ↦ (β k).val)
        hα_le hβ_le (by simp [hα_j]) (by simp [hβ_i]) hu_i hu_j
      let e := g₁AutOfAddEquiv p (s := s) eT
      have hMapEq : Subgroup.map e.toMonoidHom H = formASubgroup (s := s) p hr i j := by
        ext ⟨x', y'⟩; rw [mem_subgroupMap_g₁Aut, mem_formASubgroup_iff, ← hker, MonoidHom.mem_ker,
          ← Multiplicative.toAdd.injective.eq_iff, toAdd_one]
        let x := (e.symm (x', y')).1
        have hx'i : (x' i).toAdd =
            castRowLin p r i (fun k ↦ (α k).val) hα_le (fun k ↦ (x k).toAdd) := by
          rw [g₁AutOfAddEquiv_symm_fst_apply p eT x' y' i, doublePivotAddEquiv_apply_left]
        have hx'j : (x' j).toAdd =
            castRowLin p r j (fun k ↦ (β k).val) hβ_le (fun k ↦ (x k).toAdd) := by
          rw [g₁AutOfAddEquiv_symm_fst_apply p eT x' y' j, doublePivotAddEquiv_apply_right]
        change (π (x, y')).toAdd = 0 ↔ _
        rw [hπ_eval]; simp only [hb0, smul_zero, Finset.sum_const_zero, add_zero]
        have hsum_eq : (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd • a k) =
            castToZModP p (hr i) (x' i).toAdd • a i + castToZModP p (hr j) (x' j).toAdd • a j := by
          calc (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd • a k)
              = ∑ k : Fin t, castToZModP p (hr k) (x k).toAdd • (α k • a i + β k • a j) :=
                Finset.sum_congr rfl fun k _ ↦ by rw [(linCombCoeff_spec htop (a k)).symm]
            _ = (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd * α k) • a i +
                  (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd * β k) • a j := by
                simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
            _ = castToZModP p (hr i) (x' i).toAdd • a i +
                  castToZModP p (hr j) (x' j).toAdd • a j := by
                rw [hx'i, hx'j, castToZModP_castRowLin, castToZModP_castRowLin]
                refine congrArg₂ (· + ·)
                  (congrArg (· • a i) (Finset.sum_congr rfl fun k _ ↦ ?_))
                  (congrArg (· • a j) (Finset.sum_congr rfl fun k _ ↦ ?_))
                · rw [ZMod.natCast_zmod_val, mul_comm]
                · rw [ZMod.natCast_zmod_val, mul_comm]
        rw [hsum_eq]; exact ⟨fun h ↦ linComb_two_vec_eq_zero hli h,
          fun ⟨hi0, hj0⟩ ↦ by rw [hi0, hj0, zero_smul, zero_smul, add_zero]⟩
      left; exact ⟨i, j, hij, ⟨(e.subgroupMap H).trans (MulEquiv.subgroupCongr hMapEq)⟩⟩

/-- **Repaired classification of index-`p^2` subgroups** (`Proj_Abelian.tex`, lines 1029–1037):
every subgroup `H ≤ AbelianPProd p r s` of index `p ^ 2` is group-isomorphic to one of
`formASubgroup` (`i ≠ j`), `formBSubgroup` (with `2 ≤ r i`), `formCSubgroup` (`i, j`), or
`formDSubgroup` (`j₁ ≠ j₂`). -/
theorem index_p_sq_subgroup_classification (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s)) (hH : H.index = p ^ 2) :
    (∃ (i j : Fin t), i ≠ j ∧ Nonempty (↥H ≃* ↥(formASubgroup (s := s) p hr i j))) ∨
    (∃ (i : Fin t) (hi : 2 ≤ r i), Nonempty (↥H ≃* ↥(formBSubgroup (s := s) p i hi))) ∨
    (∃ (i : Fin t) (j : Fin s), Nonempty (↥H ≃* ↥(formCSubgroup p hr s i j))) ∨
    (∃ (j₁ j₂ : Fin s), j₁ ≠ j₂ ∧ Nonempty (↥H ≃* ↥(formDSubgroup p r s j₁ j₂))) := by
  have hcardQ : Nat.card (AbelianPProd p r s ⧸ H) = p ^ 2 := H.index_eq_card.symm.trans hH
  rcases exists_mulEquiv_prime_sq (Fact.out : Nat.Prime p) hcardQ with hCyc | hElem
  · obtain ⟨eQ⟩ := hCyc
    rcases index_p_sq_cyclic_case p hr H eQ with hA | hB | hC
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hC))
  · obtain ⟨eQ⟩ := hElem
    rcases index_p_sq_elem_case p hr H eQ with hA | hC | hD
    · exact Or.inl hA
    · exact Or.inr (Or.inr (Or.inl hC))
    · exact Or.inr (Or.inr (Or.inr hD))

end IndexPSqClassification

end Papers.arxiv_2311_11049
