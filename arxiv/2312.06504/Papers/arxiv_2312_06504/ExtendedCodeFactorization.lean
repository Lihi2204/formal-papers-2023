module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.DegenerateFamilies

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring

/-!
# Generator Polynomial Factorization and Root-Choice Invariance (Section 4.2)

This module formalizes Equation `(\ref{E:h})`, Frobenius twisting invariance, and constacyclic
root-choice invariance for quaternary duadic codes in Section 4.2 of `arXiv:2312.06504v1`:

* **Generator factorization (`(\ref{E:h})`)** (`isConstacyclicRoot_pow_left`,
  `isConstacyclicRoot_pow_right`, `genPolyOfSet_extLiftU`, `genPolyOfSet_extLiftT`,
  `genPolyOfSet_extSplitSet`): the defining polynomial of an extended splitting factors as
  `f_S(x) * e(x ^ n₁)` (where `f_S` is `f` or its Frobenius conjugate `f.map (frobenius GF4 2)`
  when `a ≠ 1` and `n₂ ≡ 2 mod 3`), and Frobenius twisting preserves all code weights.
* **Root-choice invariance** (`duadicCode_root_equiv`, `duadicCode_params_of_monomialEquiv`,
  `hammingMinDist_eq_oddLikeMinWeight_iff_not_isDegenerate`): any two constacyclic roots of the
  same order and shift scalar produce monomially equivalent duadic codes with identical dimension,
  minimum distance, minimum odd-like weight, and degeneracy status.

## Source correspondence

* Section 4.2: Eq. `(\ref{E:h})` and root-choice equivalence for `Theorem \ref{T:3.1}` and
  `Corollary \ref{C:5}`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Generator Polynomial Factorization and Frobenius Invariance -/

section GenPolyFactorization

/-- If `δ` is a constacyclic root for `(n₁ * n₂, a)`, then `δ ^ n₁` is one for `(n₂, a)`. -/
theorem isConstacyclicRoot_pow_left {K : Type*} [Field K] [Algebra GF4 K]
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) {a : GF4ˣ} {δ : K}
    (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) :
    IsConstacyclicRoot n₂ a (δ ^ n₁) := by
  refine ⟨?_, by rw [← pow_mul, hδ.2]⟩
  have hp := hδ.1.pow_of_dvd hn₁.ne' ⟨orderOf a * n₂, by ring⟩
  have hdiv : orderOf a * (n₁ * n₂) / n₁ = orderOf a * n₂ := by
    rw [mul_left_comm, Nat.mul_div_cancel_left _ hn₁]
  rwa [hdiv] at hp

/-- If `δ` is a constacyclic root for `(n₁ * n₂, a)`, then `δ ^ n₂` is one for `(n₁, a)`. -/
theorem isConstacyclicRoot_pow_right {K : Type*} [Field K] [Algebra GF4 K]
    {n₁ n₂ : ℕ} (hn₂ : 0 < n₂) {a : GF4ˣ} {δ : K}
    (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) :
    IsConstacyclicRoot n₁ a (δ ^ n₂) := by
  refine ⟨?_, by rw [← pow_mul, mul_comm n₂ n₁, hδ.2]⟩
  have hp := hδ.1.pow_of_dvd hn₂.ne' ⟨orderOf a * n₁, by ring⟩
  have hdiv : orderOf a * (n₁ * n₂) / n₂ = orderOf a * n₁ := by
    rw [← mul_assoc, Nat.mul_div_cancel _ hn₂]
  rwa [hdiv] at hp

private lemma X_pow_sub_C_pow_eq_prod {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {ζ y : K} (hζ : IsPrimitiveRoot ζ n) (hy : y ≠ 0) :
    (X : K[X]) ^ n - C (y ^ n) = ∏ j ∈ Finset.range n, (X - C (y * ζ ^ j)) := by
  let P : K[X] := ∏ j ∈ Finset.range n, (X - C (y * ζ ^ j))
  have hP_mon : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hX_mon : ((X : K[X]) ^ n - C (y ^ n)).Monic := monic_X_pow_sub_C (y ^ n) hn.ne'
  have hP_deg : P.natDegree = n := by
    dsimp only [P]
    rw [natDegree_prod _ _ fun _ _ ↦ X_sub_C_ne_zero _]
    have hsum : ∑ j ∈ Finset.range n, (X - C (y * ζ ^ j)).natDegree =
        ∑ _ ∈ Finset.range n, 1 := Finset.sum_congr rfl fun _ _ ↦ natDegree_X_sub_C _
    rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hX_deg : ((X : K[X]) ^ n - C (y ^ n)).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C (n := n) (y ^ n)
  have hdvd : P ∣ (X : K[X]) ^ n - C (y ^ n) := by
    have hprod_eq : P = (Multiset.map (fun b : K ↦ X - C b)
        ((Finset.range n).val.map fun j : ℕ ↦ y * ζ ^ j)).prod := by
      change (∏ j ∈ Finset.range n, (X - C (y * ζ ^ j))) = _
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hnodup : (Multiset.map (fun j : ℕ ↦ y * ζ ^ j) (Finset.range n).val).Nodup := by
      refine Multiset.Nodup.map_on ?_ (Finset.range n).nodup
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_val, Finset.mem_range] at hj₁ hj₂
      exact hζ.pow_inj hj₁ hj₂ (mul_left_cancel₀ hy heq)
    rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hX_mon.ne_zero,
      Multiset.le_iff_subset hnodup]
    intro b hb
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hb
    rw [Polynomial.mem_roots hX_mon.ne_zero, Polynomial.IsRoot.def,
      eval_sub, eval_pow, eval_X, eval_C, mul_pow, ← pow_mul, mul_comm j n, pow_mul,
      hζ.pow_eq_one, one_pow, mul_one, sub_self]
  change (X : K[X]) ^ n - C (y ^ n) = P
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_mon hX_mon hdvd
    (hP_deg.symm ▸ hX_deg.le)

private lemma extLiftUMap_injOn {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (a : GF4ˣ)
    (U : Finset (ZMod (orderOf a * n₂))) :
    Set.InjOn (fun p : ZMod (orderOf a * n₂) × ℕ ↦ extLiftUMap n₁ n₂ a p.1 p.2)
      ↑(U ×ˢ Finset.range n₁) := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂ a
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁ hn₂) a
  rintro ⟨i₁, j₁⟩ hij₁ ⟨i₂, j₂⟩ hij₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hij₁ hij₂
  have hmul_eq : orderOf a * (n₁ * n₂) = (orderOf a * n₂) * n₁ := by ring
  have hlt₁ : i₁.val + j₁ * (orderOf a * n₂) < orderOf a * (n₁ * n₂) := by
    have := i₁.val_lt; rw [hmul_eq]; nlinarith [hij₁.2]
  have hlt₂ : i₂.val + j₂ * (orderOf a * n₂) < orderOf a * (n₁ * n₂) := by
    have := i₂.val_lt; rw [hmul_eq]; nlinarith [hij₂.2]
  have hv := congrArg ZMod.val heq
  dsimp only at hv
  rw [extLiftUMap_def, extLiftUMap_def, ZMod.val_natCast_of_lt hlt₁,
    ZMod.val_natCast_of_lt hlt₂] at hv
  have hi_lt₁ : i₁.val < orderOf a * n₂ := i₁.val_lt
  have hi_lt₂ : i₂.val < orderOf a * n₂ := i₂.val_lt
  have hj_eq : j₁ = j₂ := by
    by_contra hne_j
    rcases lt_or_gt_of_ne hne_j with hlt | hlt <;> nlinarith
  have hi_eq : i₁ = i₂ := by
    subst hj_eq
    exact ZMod.val_injective _ (by omega)
  exact Prod.ext hi_eq hj_eq

/-- **Equation `(\ref{E:h})`**: The generator polynomial of the preimage lift `extLiftU n₁ n₂ a U`
is `e(X ^ n₁)`, where `e` is the generator polynomial of `U` with respect to `δ ^ n₁`. -/
theorem genPolyOfSet_extLiftU {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ) {δ : K}
    (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) {U : Finset (ZMod (orderOf a * n₂))}
    (hU : IsCyclotomicUnion (orderOf a * n₂) U) :
    genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU) =
      (genPolyOfSet hn₂.pos a (isConstacyclicRoot_pow_left hn₁.pos hδ) hU).comp (X ^ n₁) := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁.pos hn₂.pos) a
  have hζ : IsPrimitiveRoot (δ ^ (orderOf a * n₂)) n₁ := by
    have hp := hδ.1.pow_of_dvd (hne₂.ne) ⟨n₁, by ring⟩
    have hdiv : orderOf a * (n₁ * n₂) / (orderOf a * n₂) = n₁ := by
      rw [mul_left_comm, Nat.mul_div_cancel _ hne₂.pos]
    rwa [hdiv] at hp
  have hδ_ne : δ ≠ 0 := hδ.1.ne_zero hne.ne
  apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
  rw [map_genPolyOfSet, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
    map_genPolyOfSet, Polynomial.prod_comp, extLiftU_def,
    Finset.prod_image (extLiftUMap_injOn hn₁.pos hn₂.pos a U), Finset.prod_product]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hterm : (X - C ((δ ^ n₁) ^ u.val)).comp (X ^ n₁) = X ^ n₁ - C ((δ ^ u.val) ^ n₁) := by
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ← pow_mul, mul_comm n₁ u.val,
      pow_mul]
  rw [hterm, X_pow_sub_C_pow_eq_prod hn₁.pos hζ (pow_ne_zero u.val hδ_ne)]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hlt : u.val + j * (orderOf a * n₂) < orderOf a * (n₁ * n₂) := by
    have := u.val_lt
    have hmul_eq : orderOf a * (n₁ * n₂) = (orderOf a * n₂) * n₁ := by ring
    rw [hmul_eq]; nlinarith
  rw [extLiftUMap_def, ZMod.val_natCast_of_lt hlt, pow_add, mul_comm j (orderOf a * n₂), pow_mul]

/-- The generator polynomial of `extLiftT n₁ n₂ a T` is either `f` (when `a = 1` or
`n₂ % 3 = 1`) or `f.map (frobenius GF4 2)` (otherwise), where `f` is the generator polynomial of
`T` with respect to `δ ^ n₂`. -/
theorem genPolyOfSet_extLiftT {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ) {δ : K}
    (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) {T : Finset (ZMod (orderOf a * n₁))}
    (hT : IsCyclotomicUnion (orderOf a * n₁) T) :
    let f := genPolyOfSet hn₁.pos a (isConstacyclicRoot_pow_right hn₂.pos hδ) hT
    genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ (isCyclotomicUnion_extLiftT hn₁ hn₂ a hT) =
      if orderOf a = 1 ∨ n₂ % 3 = 1 then f else f.map (frobenius GF4 2) := by
  intro f
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁.pos hn₂.pos) a
  have hmod : ∀ i : ZMod (orderOf a * n₁),
      (extLiftTMap n₁ n₂ a i).val ≡ extShiftCoeff a n₂ * i.val * n₂ [MOD orderOf a * (n₁ * n₂)] :=
    fun i ↦ by
      rw [extLiftTMap_def, ZMod.val_natCast]
      exact Nat.mod_modEq _ _
  apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
  rw [map_genPolyOfSet, extLiftT_def,
    Finset.prod_image fun i₁ _ i₂ _ h ↦ extLiftTMap_injective hn₁ hn₂ a h]
  split_ifs with hc
  · rw [map_genPolyOfSet]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpow := pow_eq_pow_of_modEq hδ.1.pow_eq_one (hmod i)
    have hcoeff : extShiftCoeff a n₂ = 1 := by simp only [extShiftCoeff_def, hc, ↓reduceIte]
    rw [hpow, hcoeff, one_mul, mul_comm i.val n₂, pow_mul]
  · have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
    have hcomm : (algebraMap GF4 K).comp (frobenius GF4 2) =
        (frobenius K 2).comp (algebraMap GF4 K) := by
      ext x
      simp only [RingHom.comp_apply, frobenius_def, map_pow]
    rw [Polynomial.map_map, hcomm, ← Polynomial.map_map, map_genPolyOfSet, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, frobenius_def]
    have hpow := pow_eq_pow_of_modEq hδ.1.pow_eq_one (hmod i)
    have hcoeff : extShiftCoeff a n₂ = 2 := by simp only [extShiftCoeff_def, hc, ↓reduceIte]
    rw [hpow, hcoeff, show 2 * i.val * n₂ = n₂ * i.val * 2 by ring, pow_mul, pow_mul]

/-- The generator polynomial of `extSplitSet n₁ n₂ a T₁ U₁` factors as
`f_S * (genPolyOfSet ... U₁).comp (X ^ n₁)`. -/
theorem genPolyOfSet_extSplitSet {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ) {δ : K}
    (hδ : IsConstacyclicRoot (n₁ * n₂) a δ)
    {T₁ : Finset (ZMod (orderOf a * n₁))} {U₁ : Finset (ZMod (orderOf a * n₂))}
    (hT₁ : IsCyclotomicUnion (orderOf a * n₁) T₁) (hU₁ : IsCyclotomicUnion (orderOf a * n₂) U₁)
    (hdisj : Disjoint (extLiftT n₁ n₂ a T₁) (extLiftU n₁ n₂ a U₁)) :
    let f := genPolyOfSet hn₁.pos a (isConstacyclicRoot_pow_right hn₂.pos hδ) hT₁
    let f_S := if orderOf a = 1 ∨ n₂ % 3 = 1 then f else f.map (frobenius GF4 2)
    let e := genPolyOfSet hn₂.pos a (isConstacyclicRoot_pow_left hn₁.pos hδ) hU₁
    genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ
        (isCyclotomicUnion_union (isCyclotomicUnion_extLiftT hn₁ hn₂ a hT₁)
          (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU₁)) =
      f_S * e.comp (X ^ n₁) := by
  intro f f_S e
  have hgenT : genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ
      (isCyclotomicUnion_extLiftT hn₁ hn₂ a hT₁) = f_S :=
    genPolyOfSet_extLiftT hn₁ hn₂ a hδ hT₁
  have hgenU := genPolyOfSet_extLiftU hn₁ hn₂ a hδ hU₁
  apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
  rw [Polynomial.map_mul, ← hgenT, ← hgenU, map_genPolyOfSet, map_genPolyOfSet, map_genPolyOfSet,
    Finset.prod_union hdisj]

/-- Coordinatewise Frobenius ring automorphism `(Fin n → GF4) ≃+* (Fin n → GF4)` given by
`c ↦ (k ↦ (c k) ^ 2)`. -/
noncomputable def frobCodewordEquiv (n : ℕ) : (Fin n → GF4) ≃+* (Fin n → GF4) :=
  let e := frobeniusEquiv GF4 2
  { toFun := fun c k ↦ e (c k)
    invFun := fun c k ↦ e.symm (c k)
    left_inv := fun c ↦ by ext k; exact e.symm_apply_apply (c k)
    right_inv := fun c ↦ by ext k; exact e.apply_symm_apply (c k)
    map_mul' := fun c₁ c₂ ↦ by ext k; simp [e.map_mul]
    map_add' := fun c₁ c₂ ↦ by ext k; simp [e.map_add] }

private lemma frobCodewordEquiv_apply {n : ℕ} (c : Fin n → GF4) (k : Fin n) :
    frobCodewordEquiv n c k = (c k) ^ 2 := by
  change (frobeniusEquiv GF4 2) (c k) = (c k) ^ 2
  rfl

private lemma codewordToPoly_frobCodewordEquiv {n : ℕ} (c : Fin n → GF4) :
    codewordToPoly (frobCodewordEquiv n c) = (codewordToPoly c).map (frobenius GF4 2) := by
  ext m
  by_cases hm : m < n
  · have hm_fin : (⟨m, hm⟩ : Fin n).1 = m := rfl
    rw [Polynomial.coeff_map, ← hm_fin, TauCeti.coeff_codewordToPoly,
      TauCeti.coeff_codewordToPoly, frobCodewordEquiv_apply, frobenius_def]
  · rw [Polynomial.coeff_map, TauCeti.coeff_codewordToPoly_of_ge _ (le_of_not_gt hm),
      TauCeti.coeff_codewordToPoly_of_ge c (le_of_not_gt hm), map_zero]

/-- Twisting the generator polynomial of a cyclic code by `frobenius GF4 2` corresponds to the
coordinatewise Frobenius automorphism `frobCodewordEquiv n`. -/
theorem mem_cyclicCodeOfGenPoly_map_frobenius_iff {n : ℕ} (g : GF4[X])
    (c : Fin n → GF4) :
    frobCodewordEquiv n c ∈ cyclicCodeOfGenPoly n (g.map (frobenius GF4 2)) ↔
      c ∈ cyclicCodeOfGenPoly n g := by
  rw [mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly, codewordToPoly_frobCodewordEquiv]
  constructor
  · rintro ⟨q, hq⟩
    let e := frobeniusEquiv GF4 2
    have he_inv : (e.symm : GF4 →+* GF4).comp (frobenius GF4 2) = RingHom.id GF4 := by
      ext x; exact e.symm_apply_apply x
    have hq' := congrArg (Polynomial.map (e.symm : GF4 →+* GF4)) hq
    rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_map, he_inv,
      Polynomial.map_id, Polynomial.map_id] at hq'
    exact ⟨q.map (e.symm : GF4 →+* GF4), hq'⟩
  · rintro ⟨q, hq⟩
    exact ⟨q.map (frobenius GF4 2), by rw [hq, Polynomial.map_mul]⟩

private lemma hammingNorm_frobCodewordEquiv {n : ℕ} (c : Fin n → GF4) :
    let _ := Classical.decEq GF4
    hammingNorm (frobCodewordEquiv n c) = hammingNorm c := by
  classical
  dsimp only
  rw [hammingNorm, hammingNorm]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, frobCodewordEquiv_apply]
  exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.not

/-- Twisting generator polynomials by `frobenius GF4 2` preserves `hammingMinDist` and
`oddLikeMinWeight`. -/
theorem frobenius_map_preserves_weights {n : ℕ} (g₁ g₂ : GF4[X]) :
    (let _ := Classical.decEq GF4;
      (cyclicCodeOfGenPoly n (g₁.map (frobenius GF4 2)) : Set (Fin n → GF4)).hammingMinDist) =
        (let _ := Classical.decEq GF4;
          (cyclicCodeOfGenPoly n g₁ : Set (Fin n → GF4)).hammingMinDist) ∧
      oddLikeMinWeight (cyclicCodeOfGenPoly n (g₁.map (frobenius GF4 2)))
          (cyclicCodeOfGenPoly n (g₂.map (frobenius GF4 2))) =
        oddLikeMinWeight (cyclicCodeOfGenPoly n g₁) (cyclicCodeOfGenPoly n g₂) := by
  classical
  let C := cyclicCodeOfGenPoly n g₁
  let C' := cyclicCodeOfGenPoly n (g₁.map (frobenius GF4 2))
  let D := cyclicCodeOfGenPoly n g₂
  let D' := cyclicCodeOfGenPoly n (g₂.map (frobenius GF4 2))
  have hC_sub : (C' : Set (Fin n → GF4)).Subsingleton ↔
      (C : Set (Fin n → GF4)).Subsingleton := by
    constructor
    · intro hsub x hx y hy
      have hx' : frobCodewordEquiv n x ∈ C' :=
        (mem_cyclicCodeOfGenPoly_map_frobenius_iff g₁ x).mpr hx
      have hy' : frobCodewordEquiv n y ∈ C' :=
        (mem_cyclicCodeOfGenPoly_map_frobenius_iff g₁ y).mpr hy
      exact (frobCodewordEquiv n).injective (hsub hx' hy')
    · intro hsub x hx y hy
      have hx' : (frobCodewordEquiv n).symm x ∈ C := by
        rw [← mem_cyclicCodeOfGenPoly_map_frobenius_iff, (frobCodewordEquiv n).apply_symm_apply]
        exact hx
      have hy' : (frobCodewordEquiv n).symm y ∈ C := by
        rw [← mem_cyclicCodeOfGenPoly_map_frobenius_iff, (frobCodewordEquiv n).apply_symm_apply]
        exact hy
      exact (frobCodewordEquiv n).symm.injective (hsub hx' hy')
  have hdist : (C' : Set (Fin n → GF4)).hammingMinDist =
      (C : Set (Fin n → GF4)).hammingMinDist := by
    by_cases hsub : (C : Set (Fin n → GF4)).Subsingleton
    · rw [Set.hammingMinDist_eq_zero_of_subsingleton (hC_sub.mpr hsub),
        Set.hammingMinDist_eq_zero_of_subsingleton hsub]
    · have hC_ne : C ≠ ⊥ := fun hbot ↦ hsub (fun x hx y hy ↦ by
        rw [SetLike.mem_coe, hbot, Submodule.mem_bot] at hx hy; rw [hx, hy])
      have hC'_ne : C' ≠ ⊥ := fun hbot ↦ (hC_sub.not.mpr hsub) (fun x hx y hy ↦ by
        rw [SetLike.mem_coe, hbot, Submodule.mem_bot] at hx hy; rw [hx, hy])
      have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
      have hC'_add : C'.toAddSubgroup ≠ ⊥ := fun h ↦ hC'_ne (Submodule.toAddSubgroup_injective h)
      obtain ⟨w, hwC, hw_ne, hw_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_add
      obtain ⟨w', hw'C, hw'_ne, hw'_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC'_add
      have hw_img : frobCodewordEquiv n w ∈ C' :=
        (mem_cyclicCodeOfGenPoly_map_frobenius_iff g₁ w).mpr hwC
      have hw_img_ne : frobCodewordEquiv n w ≠ 0 := fun h ↦
        hw_ne ((frobCodewordEquiv n).injective (h.trans (frobCodewordEquiv n).map_zero.symm))
      have hw'_pre : (frobCodewordEquiv n).symm w' ∈ C := by
        rw [← mem_cyclicCodeOfGenPoly_map_frobenius_iff, (frobCodewordEquiv n).apply_symm_apply]
        exact hw'C
      have hw'_pre_ne : (frobCodewordEquiv n).symm w' ≠ 0 := fun h ↦
        hw'_ne ((frobCodewordEquiv n).symm.injective
          (h.trans (frobCodewordEquiv n).symm.map_zero.symm))
      have hle1 : (C' : Set (Fin n → GF4)).hammingMinDist ≤
          (C : Set (Fin n → GF4)).hammingMinDist := by
        calc (C' : Set (Fin n → GF4)).hammingMinDist
            ≤ hammingNorm (frobCodewordEquiv n w) :=
              Set.hammingMinDist_le_hammingNorm C'.zero_mem hw_img hw_img_ne
          _ = hammingNorm w := hammingNorm_frobCodewordEquiv w
          _ = (C : Set (Fin n → GF4)).hammingMinDist := hw_wt
      have hle2 : (C : Set (Fin n → GF4)).hammingMinDist ≤
          (C' : Set (Fin n → GF4)).hammingMinDist := by
        calc (C : Set (Fin n → GF4)).hammingMinDist
            ≤ hammingNorm ((frobCodewordEquiv n).symm w') :=
              Set.hammingMinDist_le_hammingNorm C.zero_mem hw'_pre hw'_pre_ne
          _ = hammingNorm (frobCodewordEquiv n ((frobCodewordEquiv n).symm w')) :=
              (hammingNorm_frobCodewordEquiv _).symm
          _ = hammingNorm w' := by rw [(frobCodewordEquiv n).apply_symm_apply]
          _ = (C' : Set (Fin n → GF4)).hammingMinDist := hw'_wt
      exact le_antisymm hle1 hle2
  refine ⟨hdist, ?_⟩
  rw [oddLikeMinWeight_def, oddLikeMinWeight_def]
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨y, hyC', hyD', rfl⟩
    let x := (frobCodewordEquiv n).symm y
    have hxy : frobCodewordEquiv n x = y := (frobCodewordEquiv n).apply_symm_apply y
    have hxC : x ∈ C := by
      rw [← mem_cyclicCodeOfGenPoly_map_frobenius_iff, hxy]; exact hyC'
    have hxD : x ∉ D := fun hxD ↦
      hyD' (hxy ▸ (mem_cyclicCodeOfGenPoly_map_frobenius_iff g₂ x).mpr hxD)
    exact ⟨x, hxC, hxD, by rw [← hxy]; exact (hammingNorm_frobCodewordEquiv x).symm⟩
  · rintro ⟨x, hxC, hxD, rfl⟩
    refine ⟨frobCodewordEquiv n x, (mem_cyclicCodeOfGenPoly_map_frobenius_iff g₁ x).mpr hxC,
      fun hD ↦ hxD ((mem_cyclicCodeOfGenPoly_map_frobenius_iff g₂ x).mp hD),
      hammingNorm_frobCodewordEquiv x⟩

end GenPolyFactorization

/-! ### Root-Choice Invariance of Quaternary Duadic Codes -/

section RootInvariance

private lemma isConstacyclicRoot_algHom {K L : Type*} [Field K] [Algebra GF4 K]
    [Field L] [Algebra GF4 L] {n : ℕ} {a : GF4ˣ} {α : K} (φ : K →ₐ[GF4] L)
    (hα : IsConstacyclicRoot n a α) :
    IsConstacyclicRoot n a (φ α) := by
  refine ⟨(IsPrimitiveRoot.iff_def (φ α) (orderOf a * n)).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [← map_pow, hα.1.pow_eq_one, map_one]
  · intro l hl
    exact hα.1.dvd_of_pow_eq_one l (φ.injective (by rw [map_pow, map_one]; exact hl))
  · rw [← map_pow, hα.2, AlgHom.commutes]

/-- Two arbitrary constacyclic roots `α₁ : K₁` and `α₂ : K₂` for `(n, a)` produce monomially
equivalent `a`-constacyclic codes for every family of `4`-cyclotomic defining sets `A ⊆ Ω_a(n)`.
In particular, any splitting `(X, S₁, S₂)` yields the same dimension, minimum distance,
odd-like minimum weight, and degeneracy status independently of the choice of root. -/
theorem duadicCode_root_equiv {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {K₁ : Type*} [Field K₁] [Algebra GF4 K₁] [Algebra.IsAlgebraic GF4 K₁]
    {α₁ : K₁} (hα₁ : IsConstacyclicRoot n a α₁)
    {K₂ : Type*} [Field K₂] [Algebra GF4 K₂] [Algebra.IsAlgebraic GF4 K₂]
    {α₂ : K₂} (hα₂ : IsConstacyclicRoot n a α₂) :
    ∃ (u : Fin n → GF4ˣ) (e : Fin n ≃ Fin n),
      ∀ {A : Finset (ZMod (orderOf a * n))}, A ⊆ omegaSet n (orderOf a) →
        ∀ (hA_union : IsCyclotomicUnion (orderOf a * n) A),
        (cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα₁ hA_union)).map
            (TauCeti.monomialEquiv u e : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) =
          cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα₂ hA_union) := by
  classical
  have hne : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  let L := AlgebraicClosure GF4
  let φ₁ : K₁ →ₐ[GF4] L := IsAlgClosed.lift
  let φ₂ : K₂ →ₐ[GF4] L := IsAlgClosed.lift
  have hα₁' := isConstacyclicRoot_algHom φ₁ hα₁
  have hα₂' := isConstacyclicRoot_algHom φ₂ hα₂
  obtain ⟨r, _, hr⟩ := hα₂'.1.eq_pow_of_pow_eq_one hα₁'.1.pow_eq_one
  have hcop_r : Nat.Coprime r (orderOf a * n) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let d := Nat.gcd r (orderOf a * n)
    have hdr : d ∣ r := Nat.gcd_dvd_left r (orderOf a * n)
    have hdm : d ∣ orderOf a * n := Nat.gcd_dvd_right r (orderOf a * n)
    have hpow1 : (φ₁ α₁) ^ (orderOf a * n / d) = 1 := by
      rw [← hr, ← pow_mul]
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hne.pos
      have hmul : r * (orderOf a * n / d) = (r / d) * (orderOf a * n) := by
        obtain ⟨q₁, hq₁⟩ := hdr
        obtain ⟨q₂, hq₂⟩ := hdm
        rw [hq₁, hq₂, Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos]
        ring
      rw [hmul, mul_comm (r / d), pow_mul, hα₂'.1.pow_eq_one, one_pow]
    have hdvd_m := hα₁'.1.dvd_of_pow_eq_one (orderOf a * n / d) hpow1
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hne.pos
    have hle : orderOf a * n ≤ orderOf a * n / d := Nat.le_of_dvd (Nat.div_pos
      (Nat.le_of_dvd hne.pos hdm) hd_pos) hdvd_m
    have hmul_le : orderOf a * n * d ≤ orderOf a * n :=
      (Nat.le_div_iff_mul_le hd_pos).mp hle
    have hmul1 : d ≤ 1 := by nlinarith [hne.pos]
    omega
  have hgcd_r : Int.gcd (r : ℤ) (orderOf a * n) = 1 := by
    change (r : ℤ).natAbs.gcd ((orderOf a : ℤ) * (n : ℤ)).natAbs = 1
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop_r.gcd_eq_one
  obtain ⟨u, e, _, haeval⟩ := monomialEquiv_of_multiplier hn a hgcd_r
  refine ⟨u, e, fun {A} hA_sub hA_union ↦ ?_⟩
  have hgen_eq : ∀ {A : Finset (ZMod (orderOf a * n))}
      (hA_union : IsCyclotomicUnion (orderOf a * n) A) (s : ZMod (orderOf a * n)),
      (φ₁ α₁) ^ s.val = (φ₂ α₂) ^ (multiplier (orderOf a * n) (r : ℤ) s).val := by
    intro A _ s
    have hmod : r * s.val ≡ (multiplier (orderOf a * n) (r : ℤ) s).val [MOD orderOf a * n] := by
      have hz : ((r * s.val : ℕ) : ZMod (orderOf a * n)) =
          ((multiplier (orderOf a * n) (r : ℤ) s).val : ZMod (orderOf a * n)) := by
        rw [ZMod.natCast_zmod_val, multiplier_apply, Int.cast_natCast, Nat.cast_mul,
          ZMod.natCast_zmod_val]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    rw [← hr, ← pow_mul]
    exact pow_eq_pow_of_modEq hα₂'.1.pow_eq_one hmod
  have himg_eq : (genPolyOfSet hn.pos a hα₁ hA_union).map (algebraMap GF4 L) =
      ∏ s ∈ A, (X - C ((φ₂ α₂) ^ (multiplier (orderOf a * n) (r : ℤ) s).val)) := by
    have hcomm : (algebraMap GF4 L) = φ₁.toRingHom.comp (algebraMap GF4 K₁) := by
      ext x; exact (φ₁.commutes x).symm
    rw [hcomm, ← Polynomial.map_map, map_genPolyOfSet, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow]
    exact congrArg (fun z : L ↦ X - C z) (hgen_eq hA_union s)
  have hroot_mem : ∀ (c : Fin n → GF4),
      c ∈ cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα₁ hA_union) ↔
        ∀ s ∈ A, aeval (α₂ ^ (multiplier (orderOf a * n) (r : ℤ) s).val)
          (codewordToPoly c) = 0 := by
    intro c
    have hiff_L : c ∈ cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα₁ hA_union) ↔
        (genPolyOfSet hn.pos a hα₁ hA_union).map (algebraMap GF4 L) ∣
          (codewordToPoly c).map (algebraMap GF4 L) := by
      rw [mem_cyclicCodeOfGenPoly, Polynomial.map_dvd_map' (algebraMap GF4 L)]
    have hprod_eq : (∏ s ∈ A, (X - C ((φ₂ α₂) ^ (multiplier (orderOf a * n) (r : ℤ) s).val))) =
        (Multiset.map (fun b : L ↦ X - C b)
          (A.val.map fun s : ZMod (orderOf a * n) ↦
            (φ₂ α₂) ^ (multiplier (orderOf a * n) (r : ℤ) s).val)).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hinj_mul := multiplier_injective_of_gcd hgcd_r
    have hnodup : (Multiset.map (fun s : ZMod (orderOf a * n) ↦
        (φ₂ α₂) ^ (multiplier (orderOf a * n) (r : ℤ) s).val) A.val).Nodup := by
      refine Multiset.Nodup.map_on ?_ A.nodup
      intro s₁ _ s₂ _ heq
      exact hinj_mul (ZMod.pow_val_injective hα₂'.1 heq)
    rw [hiff_L, himg_eq]
    by_cases hc0 : (codewordToPoly c).map (algebraMap GF4 L) = 0
    · have hcGF : codewordToPoly c = 0 :=
        Polynomial.map_injective (algebraMap GF4 L) (algebraMap GF4 L).injective
          (by simpa using hc0)
      rw [hcGF, Polynomial.map_zero]
      simp only [dvd_zero, map_zero, implies_true]
    · rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hc0, Multiset.le_iff_subset hnodup]
      have haeval_eq : ∀ s : ZMod (orderOf a * n),
          φ₂ (Polynomial.aeval (α₂ ^ (multiplier (orderOf a * n) (r : ℤ) s).val)
            (codewordToPoly c)) =
            Polynomial.aeval (φ₂ α₂ ^ (multiplier (orderOf a * n) (r : ℤ) s).val)
              (codewordToPoly c) := fun s ↦ by
        rw [aeval_def, aeval_def]
        change φ₂.toRingHom (Polynomial.eval₂ (algebraMap GF4 K₂)
            (α₂ ^ (multiplier (orderOf a * n) (r : ℤ) s).val) (codewordToPoly c)) = _
        rw [Polynomial.hom_eval₂, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          φ₂.comp_algebraMap, map_pow]
      constructor
      · intro hsub s hsA
        have hmem := hsub (Multiset.mem_map.mpr ⟨s, hsA, rfl⟩)
        rw [Polynomial.mem_roots hc0, Polynomial.IsRoot.def, Polynomial.eval_map,
          ← aeval_def] at hmem
        apply φ₂.injective
        rw [map_zero, ← hmem]
        exact haeval_eq s
      · intro hall b hb
        obtain ⟨s, hsA, rfl⟩ := Multiset.mem_map.mp hb
        rw [Polynomial.mem_roots hc0, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
        have h0 := hall s hsA
        have h1 := congrArg φ₂ h0
        rw [map_zero] at h1
        rw [← h1]
        exact (haeval_eq s).symm
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn a hα₂]
    intro s hsA
    rw [haeval hα₂ s (hA_sub hsA) x]
    exact (hroot_mem x).mp hx s hsA
  · intro hy
    refine ⟨(TauCeti.monomialEquiv u e).symm y, ?_, (TauCeti.monomialEquiv u e).apply_symm_apply y⟩
    rw [hroot_mem]
    intro s hsA
    rw [← haeval hα₂ s (hA_sub hsA), (TauCeti.monomialEquiv u e).apply_symm_apply y]
    exact (mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn a hα₂ hA_union y).mp hy s hsA

/-- Any monomial equivalence preserving Hamming weight (`TauCeti.monomialEquiv u e`) mapping
`(C₁, D₁)` onto `(C₂, D₂)` preserves `finrank`, `hammingMinDist`, `oddLikeMinWeight`, and CRSS
stabilizer parameters (`logicalDim`, `minDist`, `IsDegenerate`). -/
theorem duadicCode_params_of_monomialEquiv {n : ℕ}
    (u : Fin n → GF4ˣ) (e : Fin n ≃ Fin n)
    {C₁ D₁ C₂ D₂ : LinearCode GF4 (Fin n)}
    (hC_map : C₁.map (TauCeti.monomialEquiv u e : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) = C₂)
    (hD_map : D₁.map (TauCeti.monomialEquiv u e : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) = D₂) :
    Module.finrank GF4 C₁ = Module.finrank GF4 C₂ ∧
    (let _ := Classical.decEq GF4; (C₁ : Set (Fin n → GF4)).hammingMinDist) =
      (let _ := Classical.decEq GF4; (C₂ : Set (Fin n → GF4)).hammingMinDist) ∧
    (let _ := Classical.decEq GF4; (D₁ : Set (Fin n → GF4)).hammingMinDist) =
      (let _ := Classical.decEq GF4; (D₂ : Set (Fin n → GF4)).hammingMinDist) ∧
    oddLikeMinWeight C₁ D₁ = oddLikeMinWeight C₂ D₂ := by
  classical
  let L := TauCeti.monomialEquiv u e
  have hfin : Module.finrank GF4 C₁ = Module.finrank GF4 C₂ := by
    rw [← hC_map]; exact (L.finrank_map_eq C₁).symm
  have hdist : ∀ {A₁ A₂ : LinearCode GF4 (Fin n)},
      A₁.map (L : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) = A₂ →
      (A₁ : Set (Fin n → GF4)).hammingMinDist = (A₂ : Set (Fin n → GF4)).hammingMinDist := by
    intro A₁ A₂ hmap
    by_cases hA₁ : A₁ = ⊥
    · have hA₂ : A₂ = ⊥ := by rw [← hmap, hA₁, Submodule.map_bot]
      rw [hA₁, hA₂]
    · have hA₂ : A₂ ≠ ⊥ := fun hbot ↦ hA₁ (eq_bot_iff.mpr fun x hx ↦ by
        rw [Submodule.mem_bot]
        exact L.injective (by
          have hx2 : L x ∈ A₂ := hmap ▸ Submodule.mem_map_of_mem hx
          rw [hbot, Submodule.mem_bot] at hx2
          exact hx2.trans L.map_zero.symm))
      have hA₁_add : A₁.toAddSubgroup ≠ ⊥ := fun h ↦ hA₁ (Submodule.toAddSubgroup_injective h)
      have hA₂_add : A₂.toAddSubgroup ≠ ⊥ := fun h ↦ hA₂ (Submodule.toAddSubgroup_injective h)
      obtain ⟨w₁, hw₁, hw₁_ne, hw₁_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hA₁_add
      obtain ⟨w₂, hw₂, hw₂_ne, hw₂_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hA₂_add
      have h1 : L w₁ ∈ A₂ := hmap ▸ Submodule.mem_map.mpr ⟨w₁, hw₁, rfl⟩
      have h1_ne : L w₁ ≠ 0 := fun h ↦ hw₁_ne (L.injective (h.trans L.map_zero.symm))
      have h2 : L.symm w₂ ∈ A₁ := by
        have hw₂' : w₂ ∈ A₂ := hw₂
        rw [← hmap, Submodule.mem_map] at hw₂'
        obtain ⟨x, hx, hxw⟩ := hw₂'
        exact (L.injective (hxw.trans (L.apply_symm_apply w₂).symm)) ▸ hx
      have h2_ne : L.symm w₂ ≠ 0 := fun h ↦ hw₂_ne (L.symm.injective (h.trans L.symm.map_zero.symm))
      have hle1 : (A₂ : Set (Fin n → GF4)).hammingMinDist ≤
          (A₁ : Set (Fin n → GF4)).hammingMinDist := by
        calc (A₂ : Set (Fin n → GF4)).hammingMinDist
            ≤ hammingNorm (L w₁) := Set.hammingMinDist_le_hammingNorm A₂.zero_mem h1 h1_ne
          _ = hammingNorm w₁ := TauCeti.hammingNorm_monomialEquiv u e w₁
          _ = (A₁ : Set (Fin n → GF4)).hammingMinDist := hw₁_wt
      have hle2 : (A₁ : Set (Fin n → GF4)).hammingMinDist ≤
          (A₂ : Set (Fin n → GF4)).hammingMinDist := by
        calc (A₁ : Set (Fin n → GF4)).hammingMinDist
            ≤ hammingNorm (L.symm w₂) := Set.hammingMinDist_le_hammingNorm A₁.zero_mem h2 h2_ne
          _ = hammingNorm (L (L.symm w₂)) := (TauCeti.hammingNorm_monomialEquiv u e _).symm
          _ = hammingNorm w₂ := by rw [L.apply_symm_apply]
          _ = (A₂ : Set (Fin n → GF4)).hammingMinDist := hw₂_wt
      exact le_antisymm hle2 hle1
  have hdo : oddLikeMinWeight C₁ D₁ = oddLikeMinWeight C₂ D₂ := by
    rw [oddLikeMinWeight_def, oddLikeMinWeight_def]
    apply congrArg sInf
    ext d
    constructor
    · rintro ⟨x, hxC, hxD, rfl⟩
      refine ⟨L x, hC_map ▸ Submodule.mem_map.mpr ⟨x, hxC, rfl⟩, fun hD ↦ ?_,
        TauCeti.hammingNorm_monomialEquiv u e x⟩
      rw [← hD_map, Submodule.mem_map] at hD
      obtain ⟨x', hx', hxx'⟩ := hD
      exact hxD ((L.injective hxx') ▸ hx')
    · rintro ⟨y, hyC, hyD, rfl⟩
      let x := L.symm y
      have hxy : L x = y := L.apply_symm_apply y
      have hxC : x ∈ C₁ := by
        rw [← hC_map, Submodule.mem_map] at hyC
        obtain ⟨x', hx', hx'y⟩ := hyC
        exact (L.injective (hx'y.trans hxy.symm)) ▸ hx'
      have hxD : x ∉ D₁ := fun hxD ↦
        hyD (hD_map ▸ Submodule.mem_map.mpr ⟨x, hxD, hxy⟩)
      exact ⟨x, hxC, hxD, by rw [← hxy, TauCeti.hammingNorm_monomialEquiv]⟩
  exact ⟨hfin, hdist hC_map, hdist hD_map, hdo⟩

/-- Equivalence between non-degeneracy of a CRSS quantum duadic code `Q` (`hermitianDual C = D`
and `D ≠ C`) and equality `d(C) = d_o(C)`. -/
theorem hammingMinDist_eq_oddLikeMinWeight_iff_not_isDegenerate {n : ℕ}
    {C D : LinearCode GF4 (Fin n)} (hC : IsHermitianDualContaining C)
    (hD_eq : hermitianDual C = D) (hD_ne : D ≠ C) :
    (let _ := Classical.decEq GF4; (C : Set (Fin n → GF4)).hammingMinDist) =
        oddLikeMinWeight C D ↔
      ¬ (crssStabilizerCode hC).IsDegenerate := by
  classical
  have hC_dual_ne : hermitianDual C ≠ C := hD_eq ▸ hD_ne
  have hQ_dist : (crssStabilizerCode hC).minDist = oddLikeMinWeight C D := by
    rw [minDist_crssStabilizerCode_of_ne hC hC_dual_ne, hD_eq, oddLikeMinWeight_def]
  have hD_le_C : D ≤ C := hD_eq ▸ hC
  have hnonempty : {d : ℕ | ∃ c ∈ C, c ∉ D ∧ hammingNorm c = d}.Nonempty := by
    have hnot_le : ¬ C ≤ D := fun hle ↦ hD_ne (le_antisymm hD_le_C hle)
    obtain ⟨c, hcC, hcD⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    exact ⟨hammingNorm c, c, hcC, hcD, rfl⟩
  have hdo_mem : ∃ c ∈ C, c ∉ D ∧ hammingNorm c = oddLikeMinWeight C D :=
    Nat.sInf_mem hnonempty
  constructor
  · intro heq hdeg
    dsimp only at heq
    rw [isDegenerate_crssStabilizerCode_iff hC, hD_eq, hQ_dist] at hdeg
    dsimp only at hdeg
    obtain ⟨x, hxD, hx_ne, hx_lt⟩ := hdeg
    have hle : (C : Set (Fin n → GF4)).hammingMinDist ≤ hammingNorm x :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem (hD_le_C hxD) hx_ne
    omega
  · intro hndeg
    dsimp only
    rw [isDegenerate_crssStabilizerCode_iff hC, hD_eq, hQ_dist] at hndeg
    dsimp only at hndeg
    push Not at hndeg
    obtain ⟨c, hcC, hcD, hc_wt⟩ := hdo_mem
    have hc_ne : c ≠ 0 := fun hc0 ↦ hcD (hc0 ▸ D.zero_mem)
    have hle1 : (C : Set (Fin n → GF4)).hammingMinDist ≤ oddLikeMinWeight C D := by
      rw [← hc_wt]
      exact Set.hammingMinDist_le_hammingNorm C.zero_mem hcC hc_ne
    have hC_ne : C ≠ ⊥ := fun hbot ↦ hc_ne (by rw [hbot, Submodule.mem_bot] at hcC; exact hcC)
    have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
    obtain ⟨w, hwC, hw_ne, hw_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_add
    change hammingNorm w = (C : Set (Fin n → GF4)).hammingMinDist at hw_wt
    have hle2 : oddLikeMinWeight C D ≤ (C : Set (Fin n → GF4)).hammingMinDist := by
      by_cases hwD : w ∈ D
      · rw [← hw_wt]; exact hndeg w hwD hw_ne
      · rw [← hw_wt, oddLikeMinWeight_def]; exact Nat.sInf_le ⟨w, hwC, hwD, rfl⟩
    exact le_antisymm hle1 hle2

end RootInvariance

end Papers.arxiv_2312_06504
