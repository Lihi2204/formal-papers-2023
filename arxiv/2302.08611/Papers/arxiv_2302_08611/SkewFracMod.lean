module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossef Musleh, Éric Schost, "Computing the
   Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline
   Cohomology", arXiv:2302.08611, https://arxiv.org/abs/2302.08611. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08611.SkewFrac
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Algebra.Group.TransferInstance

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Function Field `L(y)` and the `L(y)`-Basis `(τ, …, τ^r)` of `L(τ)`

This module constructs the degree-`n` function field extension `LKField F L ≃ L(y)` over
`RatFunc F` and equips `SkewFracMod φ` (a wrapper around `L(τ)` avoiding scalar-action diamonds)
with its `L(y)`-vector space structure `(l ⊗ k) • z = l * z * φ(k)`.

## Main results

* `lkBasis`: canonical `RatFunc F`-basis `{C(b_i)}` of `LKField F L` of size `n = [L : F]`.
* `skewFracLKBasis`: explicit `LKField F L`-basis `(τ, …, τ^r)` of `SkewFracMod φ`.
* `toMatrix_endoSkewFracMod`: right multiplication by `u ∈ End_L(φ)` on `SkewFracMod φ` has matrix
  `(endoMatrix φ u).map (embedLPolyToLK F L)` in `skewFracLKBasis`.
-/

public section

noncomputable section

open Polynomial TauCeti

namespace Papers.arxiv_2302_08611

section LKFieldAndModule

/-- Wrapper around `RatFunc L` carrying its `RatFunc F`-algebra structure of degree `n = [L : F]`
without orphan instances on `RatFunc`. -/
@[ext]
structure LKField (F L : Type*) [Field F] [Field L] [Algebra F L] where
  /-- The underlying rational function over `L`. -/
  val : RatFunc L

instance instFieldLKField (F L : Type*) [Field F] [Field L] [Algebra F L] : Field (LKField F L) :=
  let e : LKField F L ≃ RatFunc L := ⟨LKField.val, LKField.mk, fun _ => rfl, fun _ => rfl⟩
  e.field

/-- Ring isomorphism `LKField F L ≃+* RatFunc L`. -/
def lkFieldRingEquiv (F L : Type*) [Field F] [Field L] [Algebra F L] :
    LKField F L ≃+* RatFunc L where
  toFun := LKField.val
  invFun := LKField.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Embedding `L[y] ↪ LKField F L`. -/
def embedLPolyToLK (F L : Type*) [Field F] [Field L] [Algebra F L] : L[X] →+* LKField F L :=
  (lkFieldRingEquiv F L).symm.toRingHom.comp (algebraMap L[X] (RatFunc L))

theorem embedLPolyToLK_injective (F L : Type*) [Field F] [Field L] [Algebra F L] :
    Function.Injective (embedLPolyToLK F L) :=
  (lkFieldRingEquiv F L).symm.injective.comp (RatFunc.algebraMap_injective L)

/-- Embedding `RatFunc F ↪ LKField F L` induced by `embedAtoLPoly F L : F[X] ↪ L[X]`. -/
def embedKtoLK (F L : Type*) [Field F] [Field L] [Algebra F L] : RatFunc F →+* LKField F L where
  toFun k := embedLPolyToLK F L (embedAtoLPoly F L k.num) /
    embedLPolyToLK F L (embedAtoLPoly F L k.denom)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    let g := (embedLPolyToLK F L).comp (embedAtoLPoly F L).toRingHom
    have hginj : Function.Injective g :=
      (embedLPolyToLK_injective F L).comp (embedAtoLPoly_injective (F := F) (L := L))
    have hdx : g x.denom ≠ 0 := (map_ne_zero_iff g hginj).mpr (RatFunc.denom_ne_zero x)
    have hdy : g y.denom ≠ 0 := (map_ne_zero_iff g hginj).mpr (RatFunc.denom_ne_zero y)
    have hdxy : g (x + y).denom ≠ 0 := (map_ne_zero_iff g hginj).mpr (RatFunc.denom_ne_zero (x + y))
    change g (x + y).num / g (x + y).denom = g x.num / g x.denom + g y.num / g y.denom
    rw [div_add_div _ _ hdx hdy, div_eq_div_iff hdxy (mul_ne_zero hdx hdy)]
    have h := congrArg g (RatFunc.num_denom_add x y)
    simpa only [map_mul, map_add] using h
  map_mul' x y := by
    let g := (embedLPolyToLK F L).comp (embedAtoLPoly F L).toRingHom
    have hginj : Function.Injective g :=
      (embedLPolyToLK_injective F L).comp (embedAtoLPoly_injective (F := F) (L := L))
    have hdx : g x.denom ≠ 0 := (map_ne_zero_iff g hginj).mpr (RatFunc.denom_ne_zero x)
    have hdy : g y.denom ≠ 0 := (map_ne_zero_iff g hginj).mpr (RatFunc.denom_ne_zero y)
    have hdxy : g (x * y).denom ≠ 0 := (map_ne_zero_iff g hginj).mpr (RatFunc.denom_ne_zero (x * y))
    change g (x * y).num / g (x * y).denom = (g x.num / g x.denom) * (g y.num / g y.denom)
    rw [div_mul_div_comm, div_eq_div_iff hdxy (mul_ne_zero hdx hdy)]
    have h := congrArg g (RatFunc.num_denom_mul x y)
    simpa only [map_mul] using h

instance instAlgebraRatFuncLKField (F L : Type*) [Field F] [Field L] [Algebra F L] :
    Algebra (RatFunc F) (LKField F L) :=
  (embedKtoLK F L).toAlgebra

theorem embedKtoLK_algebraMap (F L : Type*) [Field F] [Field L] [Algebra F L] (p : F[X]) :
    algebraMap (RatFunc F) (LKField F L) (algebraMap F[X] (RatFunc F) p) =
      embedLPolyToLK F L (embedAtoLPoly F L p) := by
  change embedLPolyToLK F L (embedAtoLPoly F L (algebraMap F[X] (RatFunc F) p).num) /
    embedLPolyToLK F L (embedAtoLPoly F L (algebraMap F[X] (RatFunc F) p).denom) = _
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, map_one, div_one]

/-- Every nonzero `q ∈ L[y]` divides a nonzero polynomial in `F[y]`, namely its Frobenius norm
`∏_{j < n} q^{[j]}`. -/
private theorem exists_dvd_embedAtoLPoly (F L : Type*) [Field F] [Finite F] [Field L]
    [Algebra F L] [FiniteDimensional F L] {q : L[X]} (hq : q ≠ 0) :
    ∃ d : F[X], d ≠ 0 ∧ ∃ q' : L[X], embedAtoLPoly F L d = q * q' := by
  let _ : Fintype F := Fintype.ofFinite F
  let n := Module.finrank F L
  have hn : 0 < n := Module.finrank_pos
  let normQ : L[X] := ∏ j ∈ Finset.range n, polyFrob F L (j : ℤ) q
  have hpoly_finrank : polyFrob F L (n : ℤ) q = q := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    change (polyFrob F L (n : ℤ) q).coeff k = q.coeff k
    rw [coeff_polyFrob]
    exact frobZPow_finrank_apply (q.coeff k)
  have hfix : polyFrob F L 1 normQ = normQ := by
    rw [map_prod]
    have hshift : ∀ j ∈ Finset.range n,
        polyFrob F L 1 (polyFrob F L (j : ℤ) q) = polyFrob F L ((j + 1 : ℕ) : ℤ) q := by
      intro j _
      rw [← polyFrob_add_int]
      have hexp : (1 : ℤ) + (j : ℤ) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp]
    rw [Finset.prod_congr rfl hshift]
    have hsplit_lhs : ∏ j ∈ Finset.range n, polyFrob F L ((j + 1 : ℕ) : ℤ) q =
        (∏ j ∈ Finset.range (n - 1), polyFrob F L ((j + 1 : ℕ) : ℤ) q) *
          polyFrob F L (n : ℤ) q := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.prod_range_succ,
        Nat.sub_add_cancel hn]
    have hsplit_rhs : normQ =
        polyFrob F L (0 : ℤ) q *
          ∏ j ∈ Finset.range (n - 1), polyFrob F L ((j + 1 : ℕ) : ℤ) q := by
      dsimp only [normQ]
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.prod_range_succ']
      rw [mul_comm]
      rfl
    rw [hsplit_lhs, hsplit_rhs, hpoly_finrank, polyFrob_zero_int, mul_comm]
  have hcoeff : ∀ k : ℕ, ∃ a : F, algebraMap F L a = normQ.coeff k := by
    intro k
    have hk : frobZPow F L 1 (normQ.coeff k) = normQ.coeff k := by
      have := congrArg (fun p : L[X] => p.coeff k) hfix
      simpa only [coeff_polyFrob] using this
    exact (frobZPow_eq_self_iff (normQ.coeff k)).mp hk
  choose a ha using hcoeff
  let d : F[X] := ∑ k ∈ normQ.support, Polynomial.monomial k (a k)
  have hd_eq : embedAtoLPoly F L d = normQ := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    change (embedAtoLPoly F L d).coeff k = normQ.coeff k
    rw [coeff_embedAtoLPoly]
    have hsum : d.coeff k = ∑ i ∈ normQ.support, (Polynomial.monomial i (a i)).coeff k := by
      simpa only [Polynomial.lcoeff_apply] using
        map_sum (Polynomial.lcoeff F k) (fun i => Polynomial.monomial i (a i)) normQ.support
    rw [hsum]
    by_cases hk : k ∈ normQ.support
    · rw [Finset.sum_eq_single k]
      · simp [ha k]
      · intro i _ hik
        rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hik.symm
      · intro h; exact absurd hk h
    · rw [Polynomial.notMem_support_iff.mp hk]
      have h0 : ∑ i ∈ normQ.support, (Polynomial.monomial i (a i)).coeff k = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne fun h => hk (h ▸ hi)
      rw [h0, map_zero]
  have hnorm_ne : normQ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact (map_ne_zero_iff (polyFrob F L (j : ℤ)) (polyFrob F L (j : ℤ)).injective).mpr hq
  have hd_ne : d ≠ 0 := fun h => hnorm_ne (by rw [← hd_eq, h, map_zero])
  have hdvd : normQ = q * ∏ j ∈ Finset.range (n - 1), polyFrob F L ((j + 1 : ℕ) : ℤ) q := by
    dsimp only [normQ]
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.prod_range_succ']
    rw [mul_comm, show ((0 : ℕ) : ℤ) = 0 from rfl, polyFrob_zero_int]
  exact ⟨d, hd_ne, _, hd_eq.trans hdvd⟩

/-- Canonical `RatFunc F`-basis `{C (b_i)}` of `LKField F L` of size `n = [L : F]`. -/
def lkBasis (F L : Type*) [Field F] [Fintype F] [Field L] [Algebra F L]
    [FiniteDimensional F L] :
    Module.Basis (Fin (Module.finrank F L)) (RatFunc F) (LKField F L) := by
  let b := Module.finBasis F L
  let v : Fin (Module.finrank F L) → LKField F L := fun i => embedLPolyToLK F L (Polynomial.C (b i))
  have hli : LinearIndependent (RatFunc F) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let d : F[X] := ∏ i : Fin (Module.finrank F L), (c i).denom
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (c i)
    have hmul : ∀ i : Fin (Module.finrank F L), ∃ p : F[X],
        algebraMap F[X] (RatFunc F) d * c i = algebraMap F[X] (RatFunc F) p := by
      intro i
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem
        (fun j : Fin (Module.finrank F L) => (c j).denom) (Finset.mem_univ i)
      refine ⟨q * (c i).num, ?_⟩
      change algebraMap F[X] (RatFunc F) (∏ j, (c j).denom) * c i = _
      rw [hq, map_mul, map_mul]
      have hden_ne : algebraMap F[X] (RatFunc F) (c i).denom ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr (RatFunc.denom_ne_zero (c i))
      have hfrac : algebraMap F[X] (RatFunc F) (c i).denom * c i =
          algebraMap F[X] (RatFunc F) (c i).num := by
        conv_lhs => arg 2; rw [← RatFunc.num_div_denom (c i)]
        exact mul_div_cancel₀ _ hden_ne
      calc algebraMap F[X] (RatFunc F) (c i).denom * algebraMap F[X] (RatFunc F) q * c i
          = algebraMap F[X] (RatFunc F) q *
              (algebraMap F[X] (RatFunc F) (c i).denom * c i) := by ring
        _ = algebraMap F[X] (RatFunc F) q * algebraMap F[X] (RatFunc F) (c i).num := by
            rw [hfrac]
    choose p hp using hmul
    have hpoly : (∑ i : Fin (Module.finrank F L),
        embedAtoLPoly F L (p i) * Polynomial.C (b i)) = 0 := by
      have h0 : algebraMap F[X] (RatFunc F) d •
          ∑ i : Fin (Module.finrank F L), c i • v i = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at h0
      have hsum_eq : ∑ i : Fin (Module.finrank F L),
            (algebraMap F[X] (RatFunc F) d) • (c i • v i) =
          embedLPolyToLK F L (∑ i : Fin (Module.finrank F L),
            embedAtoLPoly F L (p i) * Polynomial.C (b i)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, hp i, Algebra.smul_def, embedKtoLK_algebraMap, map_mul]
      rw [hsum_eq] at h0
      exact embedLPolyToLK_injective F L (h0.trans (map_zero (embedLPolyToLK F L)).symm)
    intro i
    have hpi : p i = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      have hk : (∑ j : Fin (Module.finrank F L),
          embedAtoLPoly F L (p j) * Polynomial.C (b j)).coeff k = 0 := by
        rw [hpoly, Polynomial.coeff_zero]
      have hsum : (∑ j : Fin (Module.finrank F L),
            embedAtoLPoly F L (p j) * Polynomial.C (b j)).coeff k =
          ∑ j : Fin (Module.finrank F L), (p j).coeff k • b j := by
        have hs : (∑ j : Fin (Module.finrank F L),
              embedAtoLPoly F L (p j) * Polynomial.C (b j)).coeff k =
            ∑ j : Fin (Module.finrank F L),
              (embedAtoLPoly F L (p j) * Polynomial.C (b j)).coeff k := by
          simpa only [Polynomial.lcoeff_apply] using
            map_sum (Polynomial.lcoeff L k)
              (fun j => embedAtoLPoly F L (p j) * Polynomial.C (b j)) Finset.univ
        rw [hs]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coeff_mul_C, coeff_embedAtoLPoly, Algebra.smul_def]
      rw [hsum] at hk
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun j => (p j).coeff k) hk i
    have hci : algebraMap F[X] (RatFunc F) d * c i = 0 := by rw [hp i, hpi, map_zero]
    have hd' : algebraMap F[X] (RatFunc F) d ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hd
    exact (mul_eq_zero.mp hci).resolve_left hd'
  have hsp : ⊤ ≤ Submodule.span (RatFunc F) (Set.range v) := by
    intro x _
    have hx_div : x = embedLPolyToLK F L x.val.num / embedLPolyToLK F L x.val.denom := by
      apply LKField.ext
      exact (RatFunc.num_div_denom x.val).symm
    obtain ⟨d, hd, q', hq'⟩ := exists_dvd_embedAtoLPoly F L (RatFunc.denom_ne_zero x.val)
    let numL : L[X] := x.val.num * q'
    have hnum_expand : numL = ∑ i : Fin (Module.finrank F L),
        embedAtoLPoly F L (∑ k ∈ numL.support, Polynomial.monomial k (b.repr (numL.coeff k) i)) *
          Polynomial.C (b i) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      have hs : (∑ i : Fin (Module.finrank F L), embedAtoLPoly F L
          (∑ m ∈ numL.support, Polynomial.monomial m (b.repr (numL.coeff m) i)) *
            Polynomial.C (b i)).coeff k =
          ∑ i : Fin (Module.finrank F L), (embedAtoLPoly F L
            (∑ m ∈ numL.support, Polynomial.monomial m (b.repr (numL.coeff m) i)) *
              Polynomial.C (b i)).coeff k := by
        simpa only [Polynomial.lcoeff_apply] using
          map_sum (Polynomial.lcoeff L k)
            (fun i => embedAtoLPoly F L
              (∑ m ∈ numL.support, Polynomial.monomial m (b.repr (numL.coeff m) i)) *
                Polynomial.C (b i)) Finset.univ
      rw [hs]
      have hterm : ∀ i : Fin (Module.finrank F L),
          (embedAtoLPoly F L
            (∑ m ∈ numL.support, Polynomial.monomial m (b.repr (numL.coeff m) i)) *
              Polynomial.C (b i)).coeff k = b.repr (numL.coeff k) i • b i := by
        intro i
        rw [Polynomial.coeff_mul_C, coeff_embedAtoLPoly, ← Algebra.smul_def]
        congr 1
        have hs2 : (∑ m ∈ numL.support, Polynomial.monomial m (b.repr (numL.coeff m) i)).coeff k =
            ∑ m ∈ numL.support, (Polynomial.monomial m (b.repr (numL.coeff m) i)).coeff k := by
          simpa only [Polynomial.lcoeff_apply] using
            map_sum (Polynomial.lcoeff F k)
              (fun m => Polynomial.monomial m (b.repr (numL.coeff m) i)) numL.support
        rw [hs2]
        by_cases hk : k ∈ numL.support
        · rw [Finset.sum_eq_single k]
          · simp
          · intro m _ hm; rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hm.symm
          · intro h; exact absurd hk h
        · rw [Polynomial.notMem_support_iff.mp hk, map_zero, Finsupp.zero_apply]
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne fun h => hk (h ▸ hm)
      simp_rw [hterm]
      exact (b.sum_repr (numL.coeff k)).symm
    have hqx : embedLPolyToLK F L (embedAtoLPoly F L d) * x = embedLPolyToLK F L numL := by
      have hden_ne : embedLPolyToLK F L x.val.denom ≠ 0 :=
        (map_ne_zero_iff (embedLPolyToLK F L) (embedLPolyToLK_injective F L)).mpr
          (RatFunc.denom_ne_zero x.val)
      calc embedLPolyToLK F L (embedAtoLPoly F L d) * x
          = (embedLPolyToLK F L x.val.denom * embedLPolyToLK F L q') *
              (embedLPolyToLK F L x.val.num / embedLPolyToLK F L x.val.denom) := by
            rw [hq', map_mul]; conv_lhs => arg 2; rw [hx_div]
        _ = embedLPolyToLK F L q' *
              (embedLPolyToLK F L x.val.denom *
                (embedLPolyToLK F L x.val.num / embedLPolyToLK F L x.val.denom)) := by ring
        _ = embedLPolyToLK F L q' * embedLPolyToLK F L x.val.num := by
            rw [mul_div_cancel₀ _ hden_ne]
        _ = embedLPolyToLK F L numL := by rw [mul_comm, ← map_mul]
    let pF : Fin (Module.finrank F L) → F[X] := fun i =>
      ∑ m ∈ numL.support, Polynomial.monomial m (b.repr (numL.coeff m) i)
    have hx_eq : x = ∑ i : Fin (Module.finrank F L),
        (algebraMap F[X] (RatFunc F) (pF i) / algebraMap F[X] (RatFunc F) d) • v i := by
      have hd_ne : algebraMap (RatFunc F) (LKField F L) (algebraMap F[X] (RatFunc F) d) ≠ 0 := by
        rw [embedKtoLK_algebraMap]
        exact (map_ne_zero_iff ((embedLPolyToLK F L).comp (embedAtoLPoly F L).toRingHom)
          ((embedLPolyToLK_injective F L).comp (embedAtoLPoly_injective (F := F) (L := L)))).mpr hd
      have hd_ne' : embedLPolyToLK F L (embedAtoLPoly F L d) ≠ 0 := by
        rwa [← embedKtoLK_algebraMap]
      apply mul_left_cancel₀ hd_ne
      rw [embedKtoLK_algebraMap, hqx, hnum_expand, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_div₀, embedKtoLK_algebraMap, embedKtoLK_algebraMap,
        ← mul_assoc, mul_div_cancel₀ _ hd_ne', map_mul]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.Basis.mk hli hsp

instance instFiniteDimensionalLKField (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
    [FiniteDimensional F L] : FiniteDimensional (RatFunc F) (LKField F L) :=
  let _ : Fintype F := Fintype.ofFinite F
  Module.Finite.of_basis (lkBasis F L)

theorem finrank_lkField (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
    [FiniteDimensional F L] :
    Module.finrank (RatFunc F) (LKField F L) = Module.finrank F L := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Module.finrank_eq_card_basis (lkBasis F L), Fintype.card_fin]

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-- Wrapper around `SkewFrac F L` equipped with its `(L(y), K)`-module structure
`(l ⊗ k) • z = l * z * φ(k)`, avoiding any scalar-multiplication diamond on `SkewFrac F L`. -/
@[ext]
structure SkewFracMod (φ : DrinfeldModule F L γ r) where
  /-- The underlying element of `L(τ)`. -/
  val : SkewFrac F L

instance instAddCommGroupSkewFracMod (φ : DrinfeldModule F L γ r) :
    AddCommGroup (SkewFracMod φ) :=
  let e : SkewFracMod φ ≃ SkewFrac F L :=
    ⟨SkewFracMod.val, SkewFracMod.mk, fun _ => rfl, fun _ => rfl⟩
  e.addCommGroup

private theorem skewFracMod_add_val (φ : DrinfeldModule F L γ r) (a b : SkewFracMod φ) :
    (a + b).val = a.val + b.val := rfl

private theorem skewFracMod_zero_val (φ : DrinfeldModule F L γ r) :
    (0 : SkewFracMod φ).val = 0 := rfl

/-- Scalar action of `LKField F L` on `SkewFracMod φ`:
`(∑_i C (b_i) * k_i) • z = ∑_i b_i * z * embedK φ k_i`. -/
def lkSmul (φ : DrinfeldModule F L γ r) (x : LKField F L) (z : SkewFracMod φ) :
    SkewFracMod φ :=
  ⟨∑ i : Fin (Module.finrank F L),
    toSkewFrac F L (OreExtension.C (Module.finBasis F L i)) * z.val *
      embedK φ ((lkBasis F L).repr x i)⟩

private theorem lkSmul_embedLPoly (φ : DrinfeldModule F L γ r) (f : L[X]) (z : SkewFracMod φ) :
    (lkSmul φ (embedLPolyToLK F L f) z).val =
      f.sum fun k c => toSkewFrac F L (OreExtension.C c) * z.val *
        toSkewFrac F L (φ.phiX ^ k) := by
  let b := Module.finBasis F L
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    have hadd : (lkSmul φ (embedLPolyToLK F L (f₁ + f₂)) z).val =
        (lkSmul φ (embedLPolyToLK F L f₁) z).val + (lkSmul φ (embedLPolyToLK F L f₂) z).val := by
      simp only [lkSmul, map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hadd, ih₁, ih₂]
    symm
    exact Polynomial.sum_add_index f₁ f₂ _ (fun _ => by simp)
      (fun _ _ _ => by rw [map_add, map_add, add_mul, add_mul])
  | monomial k c =>
    rw [Polynomial.sum_monomial_index]
    · have hexp : embedLPolyToLK F L (Polynomial.monomial k c) =
          ∑ i : Fin (Module.finrank F L),
            (algebraMap F[X] (RatFunc F) (Polynomial.monomial k (b.repr c i))) •
              lkBasis F L i := by
        have hpoly : Polynomial.monomial k c =
            ∑ i : Fin (Module.finrank F L),
              embedAtoLPoly F L (Polynomial.monomial k (b.repr c i)) *
                Polynomial.C (b i) := by
          have hc : c = ∑ i, b.repr c i • b i := (b.sum_repr c).symm
          conv_lhs => rw [hc]
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [embedAtoLPoly_apply, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            Algebra.smul_def, map_mul]
          ring
        rw [hpoly, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, embedKtoLK_algebraMap, map_mul]
        simp [lkBasis, b]
      have hrepr : ∀ i : Fin (Module.finrank F L),
          (lkBasis F L).repr (embedLPolyToLK F L (Polynomial.monomial k c)) i =
            algebraMap F[X] (RatFunc F) (Polynomial.monomial k (b.repr c i)) := by
        intro i
        rw [hexp, map_sum]
        have hs : (∑ j : Fin (Module.finrank F L),
            (lkBasis F L).repr (algebraMap F[X] (RatFunc F) (Polynomial.monomial k (b.repr c j)) •
              lkBasis F L j)) i =
          ∑ j : Fin (Module.finrank F L),
            ((lkBasis F L).repr (algebraMap F[X] (RatFunc F) (Polynomial.monomial k (b.repr c j)) •
              lkBasis F L j)) i := by
          classical
          induction (Finset.univ : Finset (Fin (Module.finrank F L))) using Finset.induction_on with
          | empty => simp
          | insert x s hx _ => simp [Finset.sum_insert hx]
        rw [hs, Finset.sum_eq_single i]
        · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        · intro j _ hij
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne hij.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [lkSmul, hrepr]
      have hterm : ∀ i : Fin (Module.finrank F L),
          toSkewFrac F L (OreExtension.C (b i)) * z.val *
            embedK φ (algebraMap F[X] (RatFunc F) (Polynomial.monomial k (b.repr c i))) =
          toSkewFrac F L (OreExtension.C (b.repr c i • b i)) * z.val *
            toSkewFrac F L (φ.phiX ^ k) := by
        intro i
        rw [embedK_algebraMap_poly, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          map_mul, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
          ← φ.phiX_eq, Algebra.smul_def, OreExtension.C_mul, map_mul]
        have hcomm : toSkewFrac F L (OreExtension.C (b i)) * z.val *
            algebraMap F (SkewFrac F L) (b.repr c i) =
          algebraMap F (SkewFrac F L) (b.repr c i) *
            (toSkewFrac F L (OreExtension.C (b i)) * z.val) :=
          (Algebra.commutes (b.repr c i) _).symm
        have halg : algebraMap F (SkewFrac F L) (b.repr c i) =
            toSkewFrac F L (OreExtension.C (algebraMap F L (b.repr c i))) := by
          rw [← OreExtension.algebraMap_apply (σ := FiniteField.frobeniusAlgHom F L) (δ := 0),
            AlgHom.commutes]
        calc toSkewFrac F L (OreExtension.C (b i)) * z.val *
              (algebraMap F (SkewFrac F L) (b.repr c i) * toSkewFrac F L (φ.phiX) ^ k)
            = (toSkewFrac F L (OreExtension.C (b i)) * z.val *
                algebraMap F (SkewFrac F L) (b.repr c i)) * toSkewFrac F L (φ.phiX) ^ k := by
              simp only [mul_assoc]
          _ = algebraMap F (SkewFrac F L) (b.repr c i) *
                (toSkewFrac F L (OreExtension.C (b i)) * z.val) * toSkewFrac F L (φ.phiX) ^ k := by
              rw [hcomm]
          _ = toSkewFrac F L (OreExtension.C (algebraMap F L (b.repr c i))) *
                toSkewFrac F L (OreExtension.C (b i)) * z.val * toSkewFrac F L (φ.phiX ^ k) := by
              rw [halg, map_pow]; simp only [mul_assoc]
      refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum, b.sum_repr c]
    · rw [map_zero, map_zero, zero_mul, zero_mul]

/-- Multiplicativity of the `LKField F L` scalar action on `SkewFracMod φ`. -/
theorem lkSmul_mul (φ : DrinfeldModule F L γ r) (x y : LKField F L) (z : SkewFracMod φ) :
    lkSmul φ (x * y) z = lkSmul φ x (lkSmul φ y z) := by
  let b := Module.finBasis F L
  have hbase : ∀ (i j : Fin (Module.finrank F L)) (k₁ k₂ : RatFunc F),
      lkSmul φ ((k₁ • lkBasis F L i) * (k₂ • lkBasis F L j)) z =
        lkSmul φ (k₁ • lkBasis F L i) (lkSmul φ (k₂ • lkBasis F L j) z) := by
    intro i j k₁ k₂
    have hsmul_basis : ∀ (m : Fin (Module.finrank F L)) (k : RatFunc F) (w : SkewFracMod φ),
        (lkSmul φ (k • lkBasis F L m) w).val =
          toSkewFrac F L (OreExtension.C (b m)) * w.val * embedK φ k := by
      intro m k w
      simp only [lkSmul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single m]
      · simp [b]
      · intro l _ hlm
        rw [Finsupp.single_eq_of_ne hlm, mul_zero, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprod_eq : (k₁ • lkBasis F L i) * (k₂ • lkBasis F L j) =
        ∑ m : Fin (Module.finrank F L),
          ((k₁ * k₂) * RatFunc.C (b.repr (b i * b j) m)) • lkBasis F L m := by
      rw [smul_mul_smul_comm]
      have hbibj : lkBasis F L i * lkBasis F L j =
          ∑ m : Fin (Module.finrank F L), RatFunc.C (b.repr (b i * b j) m) • lkBasis F L m := by
        have hL : b i * b j = ∑ m, b.repr (b i * b j) m • b m := (b.sum_repr _).symm
        have hli : ∀ m, lkBasis F L m = embedLPolyToLK F L (Polynomial.C (b m)) := fun m => by
          simp [lkBasis, b]
        rw [hli i, hli j, ← map_mul (embedLPolyToLK F L), ← Polynomial.C_mul]
        conv_lhs => rw [hL]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hli m, Algebra.smul_def, Algebra.smul_def, ← RatFunc.algebraMap_C,
          embedKtoLK_algebraMap, embedAtoLPoly_apply, Polynomial.map_C,
          ← map_mul (embedLPolyToLK F L), ← Polynomial.C_mul]
      rw [hbibj, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul]
    have hadd_smul : ∀ (s : Finset (Fin (Module.finrank F L)))
        (f : Fin (Module.finrank F L) → LKField F L) (w : SkewFracMod φ),
        (lkSmul φ (∑ m ∈ s, f m) w).val = ∑ m ∈ s, (lkSmul φ (f m) w).val := by
      intro s f w
      classical
      induction s using Finset.induction_on with
      | empty => simp [lkSmul]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        simp only [lkSmul, map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
    apply SkewFracMod.ext
    rw [hprod_eq, hadd_smul, hsmul_basis, hsmul_basis]
    have hcomm_C : toSkewFrac F L (OreExtension.C (b i)) *
        (toSkewFrac F L (OreExtension.C (b j)) * z.val * embedK φ k₂) * embedK φ k₁ =
        toSkewFrac F L (OreExtension.C (b i * b j)) * z.val * embedK φ (k₁ * k₂) := by
      rw [OreExtension.C_mul, map_mul, mul_comm k₁ k₂, map_mul]
      simp only [mul_assoc]
    rw [hcomm_C]
    have hL : b i * b j = ∑ m, b.repr (b i * b j) m • b m := (b.sum_repr _).symm
    conv_rhs => rw [hL, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hsmul_basis, map_mul (embedK φ) (k₁ * k₂), ← RatFunc.algebraMap_eq_C,
      AlgHom.commutes (embedK φ), Algebra.smul_def, OreExtension.C_mul,
      map_mul (toSkewFrac F L)]
    have halg : algebraMap F (SkewFrac F L) (b.repr (b i * b j) m) =
        toSkewFrac F L (OreExtension.C (algebraMap F L (b.repr (b i * b j) m))) := by
      rw [← OreExtension.algebraMap_apply (σ := FiniteField.frobeniusAlgHom F L) (δ := 0),
        AlgHom.commutes]
    have hcomm_F : toSkewFrac F L (OreExtension.C (b m)) * z.val *
        (embedK φ (k₁ * k₂) * algebraMap F (SkewFrac F L) (b.repr (b i * b j) m)) =
      algebraMap F (SkewFrac F L) (b.repr (b i * b j) m) *
        (toSkewFrac F L (OreExtension.C (b m)) * z.val * embedK φ (k₁ * k₂)) := by
      rw [← mul_assoc]
      exact (Algebra.commutes (b.repr (b i * b j) m) _).symm
    rw [hcomm_F, halg]
    simp only [mul_assoc]
  have hadd_l : ∀ (a c : LKField F L) (w : SkewFracMod φ),
      lkSmul φ (a + c) w = lkSmul φ a w + lkSmul φ c w := fun a c w => by
    apply SkewFracMod.ext
    rw [skewFracMod_add_val]
    simp only [lkSmul, map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  have hadd_r : ∀ (a : LKField F L) (w₁ w₂ : SkewFracMod φ),
      lkSmul φ a (w₁ + w₂) = lkSmul φ a w₁ + lkSmul φ a w₂ := fun a w₁ w₂ => by
    apply SkewFracMod.ext
    rw [skewFracMod_add_val]
    simp only [lkSmul, skewFracMod_add_val, mul_add, add_mul, Finset.sum_add_distrib]
  have hsum_l : ∀ (s : Finset (Fin (Module.finrank F L)))
      (f : Fin (Module.finrank F L) → LKField F L) (w : SkewFracMod φ),
      lkSmul φ (∑ i ∈ s, f i) w = ∑ i ∈ s, lkSmul φ (f i) w := by
    intro s f w
    classical
    induction s using Finset.induction_on with
    | empty =>
      apply SkewFracMod.ext
      rw [Finset.sum_empty, Finset.sum_empty, skewFracMod_zero_val]
      simp [lkSmul]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_l, ih]
  have hsum_r : ∀ (a : LKField F L) (s : Finset (Fin (Module.finrank F L)))
      (f : Fin (Module.finrank F L) → SkewFracMod φ),
      lkSmul φ a (∑ i ∈ s, f i) = ∑ i ∈ s, lkSmul φ a (f i) := by
    intro a s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      apply SkewFracMod.ext
      rw [Finset.sum_empty, Finset.sum_empty]
      simp only [lkSmul, skewFracMod_zero_val, mul_zero, zero_mul, Finset.sum_const_zero]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd_r, ih]
  rw [← (lkBasis F L).sum_repr x, ← (lkBasis F L).sum_repr y, Finset.sum_mul,
    hsum_l, hsum_l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, hsum_l, hsum_l, hsum_r]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hbase i j ((lkBasis F L).repr x i) ((lkBasis F L).repr y j)

instance instModuleLKFieldSkewFracMod (φ : DrinfeldModule F L γ r) :
    Module (LKField F L) (SkewFracMod φ) where
  smul := lkSmul φ
  one_smul z := by
    apply SkewFracMod.ext
    have h1 : (1 : LKField F L) = embedLPolyToLK F L 1 := (map_one _).symm
    change (lkSmul φ 1 z).val = z.val
    rw [h1, lkSmul_embedLPoly, ← Polynomial.C_1, Polynomial.sum_C_index] <;> simp
  mul_smul := lkSmul_mul φ
  smul_zero x := by
    apply SkewFracMod.ext
    change (lkSmul φ x 0).val = (0 : SkewFracMod φ).val
    simp only [lkSmul, skewFracMod_zero_val, mul_zero, zero_mul, Finset.sum_const_zero]
  smul_add x z₁ z₂ := by
    apply SkewFracMod.ext
    change (lkSmul φ x (z₁ + z₂)).val = (lkSmul φ x z₁ + lkSmul φ x z₂).val
    rw [skewFracMod_add_val]
    simp only [lkSmul, skewFracMod_add_val, mul_add, add_mul, Finset.sum_add_distrib]
  add_smul x y z := by
    apply SkewFracMod.ext
    change (lkSmul φ (x + y) z).val = (lkSmul φ x z + lkSmul φ y z).val
    rw [skewFracMod_add_val]
    simp only [lkSmul, map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  zero_smul z := by
    apply SkewFracMod.ext
    change (lkSmul φ 0 z).val = (0 : SkewFracMod φ).val
    rw [skewFracMod_zero_val]
    simp [lkSmul]

instance instModuleRatFuncSkewFracMod (φ : DrinfeldModule F L γ r) :
    Module (RatFunc F) (SkewFracMod φ) :=
  Module.compHom (SkewFracMod φ) (algebraMap (RatFunc F) (LKField F L))

instance instIsScalarTowerSkewFracMod (φ : DrinfeldModule F L γ r) :
    IsScalarTower (RatFunc F) (LKField F L) (SkewFracMod φ) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

theorem skewFracMod_smul_ratFunc_val (φ : DrinfeldModule F L γ r) (k : RatFunc F)
    (z : SkewFracMod φ) :
    (k • z).val = z.val * embedK φ k := by
  have hsmul : (k • z).val =
      ((algebraMap (RatFunc F) (LKField F L) k) • z).val := rfl
  rw [hsmul]
  have hrepr : ∀ i : Fin (Module.finrank F L),
      (lkBasis F L).repr (algebraMap (RatFunc F) (LKField F L) k) i =
        k * (lkBasis F L).repr 1 i := by
    intro i
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  change (lkSmul φ (algebraMap (RatFunc F) (LKField F L) k) z).val = _
  simp only [lkSmul, hrepr, map_mul, ← mul_assoc]
  have hsum1 : (∑ i : Fin (Module.finrank F L),
      toSkewFrac F L (OreExtension.C (Module.finBasis F L i)) * z.val *
        embedK φ ((lkBasis F L).repr 1 i)) = z.val :=
    congrArg SkewFracMod.val (one_smul (LKField F L) z)
  have hfin : (∑ i : Fin (Module.finrank F L),
      toSkewFrac F L (OreExtension.C (Module.finBasis F L i)) * z.val *
        embedK φ ((lkBasis F L).repr 1 i) * embedK φ k) = z.val * embedK φ k := by
    rw [← Finset.sum_mul, hsum1]
  rw [← hfin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc (toSkewFrac F L _ * z.val), mul_assoc (toSkewFrac F L _ * z.val),
    ← map_mul, mul_comm k, map_mul]

theorem skewFracMod_smul_embedLPoly_val (φ : DrinfeldModule F L γ r) (f : L[X])
    (v : SkewTauMod φ) :
    (embedLPolyToLK F L f • (⟨toSkewFrac F L v.val⟩ : SkewFracMod φ)).val =
      toSkewFrac F L (f • v).val := by
  change (lkSmul φ (embedLPolyToLK F L f) ⟨toSkewFrac F L v.val⟩).val = _
  rw [lkSmul_embedLPoly, SkewTauMod.val_smul, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul]

/-- The `LKField F L`-basis `(τ, τ^2, …, τ^r)` of `SkewFracMod φ`. -/
def skewFracLKBasis (φ : DrinfeldModule F L γ r) :
    Module.Basis (Fin r) (LKField F L) (SkewFracMod φ) := by
  let vec : Fin r → SkewFracMod φ := fun i => ⟨toSkewFrac F L (tau ^ (i.1 + 1))⟩
  have hli : LinearIndependent (LKField F L) vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hclear : ∀ i : Fin r, ∃ d : F[X], d ≠ 0 ∧ ∃ f : L[X],
        embedLPolyToLK F L (embedAtoLPoly F L d) * c i = embedLPolyToLK F L f := by
      intro i
      obtain ⟨d, hd, q', hq'⟩ := exists_dvd_embedAtoLPoly F L (RatFunc.denom_ne_zero (c i).val)
      refine ⟨d, hd, (c i).val.num * q', ?_⟩
      have hdiv : c i = embedLPolyToLK F L (c i).val.num / embedLPolyToLK F L (c i).val.denom := by
        apply LKField.ext
        exact (RatFunc.num_div_denom (c i).val).symm
      have hden_ne : embedLPolyToLK F L (c i).val.denom ≠ 0 :=
        (map_ne_zero_iff (embedLPolyToLK F L) (embedLPolyToLK_injective F L)).mpr
          (RatFunc.denom_ne_zero (c i).val)
      calc embedLPolyToLK F L (embedAtoLPoly F L d) * c i
          = (embedLPolyToLK F L (c i).val.denom * embedLPolyToLK F L q') *
              (embedLPolyToLK F L (c i).val.num / embedLPolyToLK F L (c i).val.denom) := by
            rw [hq', map_mul]; conv_lhs => arg 2; rw [hdiv]
        _ = embedLPolyToLK F L q' *
              (embedLPolyToLK F L (c i).val.denom *
                (embedLPolyToLK F L (c i).val.num / embedLPolyToLK F L (c i).val.denom)) := by ring
        _ = embedLPolyToLK F L q' * embedLPolyToLK F L (c i).val.num := by
            rw [mul_div_cancel₀ _ hden_ne]
        _ = embedLPolyToLK F L ((c i).val.num * q') := by rw [mul_comm, ← map_mul]
    choose di hdi fi hfi using hclear
    let D : F[X] := ∏ i : Fin r, di i
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdi i
    have hDmul : ∀ i : Fin r, ∃ g : L[X],
        embedLPolyToLK F L (embedAtoLPoly F L D) * c i = embedLPolyToLK F L g := by
      intro i
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem di (Finset.mem_univ i)
      refine ⟨embedAtoLPoly F L q * fi i, ?_⟩
      change embedLPolyToLK F L (embedAtoLPoly F L (∏ j, di j)) * c i = _
      rw [hq, map_mul, map_mul]
      calc embedLPolyToLK F L (embedAtoLPoly F L (di i)) *
            embedLPolyToLK F L (embedAtoLPoly F L q) * c i
          = embedLPolyToLK F L (embedAtoLPoly F L q) *
              (embedLPolyToLK F L (embedAtoLPoly F L (di i)) * c i) := by ring
        _ = embedLPolyToLK F L (embedAtoLPoly F L q * fi i) := by rw [hfi i, ← map_mul]
    choose gi hgi using hDmul
    have hsum0 : (∑ i : Fin r, gi i • tauBasisElem φ i) = 0 := by
      have h0 : embedLPolyToLK F L (embedAtoLPoly F L D) • ∑ i : Fin r, c i • vec i = 0 := by
        rw [hc, smul_zero]
      rw [Finset.smul_sum] at h0
      have hval := congrArg SkewFracMod.val h0
      have hsum_val : (∑ i : Fin r, embedLPolyToLK F L (embedAtoLPoly F L D) • (c i • vec i)).val =
          toSkewFrac F L (∑ i : Fin r, gi i • tauBasisElem φ i).val := by
        rw [SkewTauMod.val_finsetSum, map_sum]
        have hs : ∀ (s : Finset (Fin r)) (f : Fin r → SkewFracMod φ),
            (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
          intro s f
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        rw [hs]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, hgi i]
        have hv : vec i = ⟨toSkewFrac F L (tauBasisElem φ i).val⟩ :=
          SkewFracMod.ext (by simp [vec, tauBasisElem_val])
        rw [hv]
        exact skewFracMod_smul_embedLPoly_val φ (gi i) (tauBasisElem φ i)
      rw [hsum_val] at hval
      apply SkewTauMod.ext
      exact toSkewFrac_injective F L (hval.trans (map_zero _).symm)
    intro i
    have hgi0 : gi i = 0 :=
      (Fintype.linearIndependent_iff.mp (linearIndependent_tauBasisElem φ)) gi hsum0 i
    have hci0 : embedLPolyToLK F L (embedAtoLPoly F L D) * c i = 0 := by
      rw [hgi i, hgi0, map_zero]
    have hD_ne : embedLPolyToLK F L (embedAtoLPoly F L D) ≠ 0 :=
      (map_ne_zero_iff ((embedLPolyToLK F L).comp (embedAtoLPoly F L).toRingHom)
        ((embedLPolyToLK_injective F L).comp (embedAtoLPoly_injective (F := F) (L := L)))).mpr hD
    exact (mul_eq_zero.mp hci0).resolve_left hD_ne
  have hsp : ⊤ ≤ Submodule.span (LKField F L) (Set.range vec) := by
    intro z _
    obtain ⟨d, hd, g, hg⟩ := exists_denom_smul_eq_toSkewFrac F L z.val
    let d' : F[X] := Polynomial.X * d
    have hd' : d' ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hd
    obtain ⟨c, hc⟩ := exists_inv_denom_eq_sum_frob_pow φ hd'
    have hz_eq : z.val = ∑ j : Fin r,
        toSkewFrac F L (g * tau ^ ((j.1 + 1) * Module.finrank F L)) * embedK φ (c j) := by
      have hmul : z.val * algebraMap (RatFunc F) (SkewFrac F L)
            (algebraMap F[X] (RatFunc F) d') =
          toSkewFrac F L (g * tau ^ Module.finrank F L) := by
        rw [← Algebra.commutes]
        have hx : algebraMap (RatFunc F) (SkewFrac F L)
              (algebraMap F[X] (RatFunc F) Polynomial.X) =
            toSkewFrac F L (tau ^ Module.finrank F L) := by
          rw [← toSkewFrac_tauPowAlgHom, tauPowAlgHom_X]
        have hdz : algebraMap (RatFunc F) (SkewFrac F L) (algebraMap F[X] (RatFunc F) d) * z.val =
            toSkewFrac F L g := by
          rw [← Algebra.smul_def]; exact hg
        rw [map_mul, map_mul, mul_assoc, hdz, hx, ← map_mul, tau_pow_finrank_comm g]
      have hd'_ne : algebraMap (RatFunc F) (SkewFrac F L) (algebraMap F[X] (RatFunc F) d') ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (RatFunc F) (SkewFrac F L)).injective).mpr
          ((map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hd')
      calc z.val = (z.val * algebraMap (RatFunc F) (SkewFrac F L)
            (algebraMap F[X] (RatFunc F) d')) *
            (algebraMap (RatFunc F) (SkewFrac F L)
              (algebraMap F[X] (RatFunc F) d'))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hd'_ne, mul_one]
        _ = toSkewFrac F L (g * tau ^ Module.finrank F L) *
              ∑ j : Fin r, toSkewFrac F L (tau ^ (j.1 * Module.finrank F L)) * embedK φ (c j) := by
            rw [hmul, hc]
        _ = ∑ j : Fin r, toSkewFrac F L (g * tau ^ ((j.1 + 1) * Module.finrank F L)) *
              embedK φ (c j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hexp : Module.finrank F L + j.1 * Module.finrank F L =
                (j.1 + 1) * Module.finrank F L := by ring
            rw [← mul_assoc, ← map_mul, mul_assoc, ← pow_add, hexp]
    have hz_mod : z = ∑ j : Fin r,
        (c j) • (⟨toSkewFrac F L (g * tau ^ ((j.1 + 1) * Module.finrank F L))⟩ :
          SkewFracMod φ) := by
      apply SkewFracMod.ext
      have hs : ∀ (s : Finset (Fin r)) (f : Fin r → SkewFracMod φ),
          (∑ j ∈ s, f j).val = ∑ j ∈ s, (f j).val := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [hs, hz_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (skewFracMod_smul_ratFunc_val φ (c j) _).symm
    rw [hz_mod]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hcoeff0 : (g * tau ^ ((j.1 + 1) * Module.finrank F L)).coeff 0 = 0 := by
      have hpos : 0 < (j.1 + 1) * Module.finrank F L :=
        Nat.mul_pos (Nat.succ_pos _) Module.finrank_pos
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hm, pow_succ, ← mul_assoc]
      have hmul_tau0 : ∀ h : SkewRing F L, (h * tau).coeff 0 = 0 := by
        intro h
        rw [← OreExtension.sum_monomial_eq h, Finset.sum_mul, OreExtension.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
          OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
        simp
      exact hmul_tau0 _
    let v : SkewTauMod φ := ⟨g * tau ^ ((j.1 + 1) * Module.finrank F L), hcoeff0⟩
    have hv_span : (⟨toSkewFrac F L v.val⟩ : SkewFracMod φ) ∈
        Submodule.span (LKField F L) (Set.range vec) := by
      have hrepr := (canonicalBasisSkew φ).sum_repr v
      have hv_eq : (⟨toSkewFrac F L v.val⟩ : SkewFracMod φ) =
          ∑ i : Fin r, embedLPolyToLK F L ((canonicalBasisSkew φ).repr v i) • vec i := by
        apply SkewFracMod.ext
        have hs : ∀ (s : Finset (Fin r)) (f : Fin r → SkewFracMod φ),
            (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
          intro s f
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        rw [hs]
        dsimp only
        conv_lhs => rw [← hrepr]
        rw [SkewTauMod.val_finsetSum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [canonicalBasisSkew_apply]
        have hv : vec i = ⟨toSkewFrac F L (tauBasisElem φ i).val⟩ :=
          SkewFracMod.ext (by simp [vec, tauBasisElem_val])
        rw [hv]
        exact (skewFracMod_smul_embedLPoly_val φ _ (tauBasisElem φ i)).symm
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    change (algebraMap (RatFunc F) (LKField F L) (c j)) •
      (⟨toSkewFrac F L v.val⟩ : SkewFracMod φ) ∈ _
    exact Submodule.smul_mem _ _ hv_span
  exact Module.Basis.mk hli hsp

instance instFiniteDimensionalSkewFracMod (φ : DrinfeldModule F L γ r) :
    FiniteDimensional (LKField F L) (SkewFracMod φ) :=
  Module.Finite.of_basis (skewFracLKBasis φ)

instance instFiniteDimensionalRatFuncSkewFracMod (φ : DrinfeldModule F L γ r) :
    FiniteDimensional (RatFunc F) (SkewFracMod φ) :=
  Module.Finite.trans (LKField F L) (SkewFracMod φ)

/-- Right multiplication by `u ∈ End_L(φ)` as an `LKField F L`-linear endomorphism of
`SkewFracMod φ`. -/
def endoSkewFracMod (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    SkewFracMod φ →ₗ[LKField F L] SkewFracMod φ where
  toFun z := ⟨z.val * toSkewFrac F L u.1⟩
  map_add' x y := SkewFracMod.ext (add_mul x.val y.val (toSkewFrac F L u.1))
  map_smul' a z := by
    apply SkewFracMod.ext
    simp only [RingHom.id_apply]
    change (lkSmul φ a z).val * toSkewFrac F L u.1 =
      (lkSmul φ a ⟨z.val * toSkewFrac F L u.1⟩).val
    simp only [lkSmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomm : embedK φ ((lkBasis F L).repr a i) * toSkewFrac F L u.1 =
        toSkewFrac F L u.1 * embedK φ ((lkBasis F L).repr a i) := by
      rw [← endToEnd0_val φ u]
      exact (endToEnd0 φ u).2 (embedK φ _) (embedK_mem_fSub φ _)
    calc toSkewFrac F L (OreExtension.C (Module.finBasis F L i)) * z.val *
          embedK φ ((lkBasis F L).repr a i) * toSkewFrac F L u.1
        = toSkewFrac F L (OreExtension.C (Module.finBasis F L i)) * z.val *
            (embedK φ ((lkBasis F L).repr a i) * toSkewFrac F L u.1) := by simp only [mul_assoc]
      _ = toSkewFrac F L (OreExtension.C (Module.finBasis F L i)) * (z.val * toSkewFrac F L u.1) *
            embedK φ ((lkBasis F L).repr a i) := by rw [hcomm]; simp only [mul_assoc]

/-- Action of `endoSkewFracMod φ u` on underlying elements of `L(τ)`. -/
theorem endoSkewFracMod_apply_val (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (z : SkewFracMod φ) :
    (endoSkewFracMod φ u z).val = z.val * toSkewFrac F L u.1 := by rfl

/-- In the `LKField F L`-basis `(τ, …, τ^r)`, the matrix of right multiplication by `u` is
`(endoMatrix φ u).map (embedLPolyToLK F L)`. -/
theorem toMatrix_endoSkewFracMod (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    LinearMap.toMatrix (skewFracLKBasis φ) (skewFracLKBasis φ) (endoSkewFracMod φ u) =
      (endoMatrix φ u).map (embedLPolyToLK F L) := by
  apply Matrix.ext; intro i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply]
  have hrepr := (canonicalBasisSkew φ).sum_repr (endoSkewMod φ u (tauBasisElem φ j))
  have heq : endoSkewFracMod φ u (skewFracLKBasis φ j) =
      ∑ k : Fin r, embedLPolyToLK F L (endoMatrix φ u k j) • skewFracLKBasis φ k := by
    apply SkewFracMod.ext
    have hs : ∀ (s : Finset (Fin r)) (f : Fin r → SkewFracMod φ),
        (∑ k ∈ s, f k).val = ∑ k ∈ s, (f k).val := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [hs]
    have hbas : ∀ k : Fin r, (skewFracLKBasis φ k).val = toSkewFrac F L (tau ^ (k.1 + 1)) := by
      intro k; simp [skewFracLKBasis]
    change (skewFracLKBasis φ j).val * toSkewFrac F L u.1 = _
    rw [hbas j, ← map_mul]
    have hlhs : tau ^ (j.1 + 1) * u.1 = (endoSkewMod φ u (tauBasisElem φ j)).val := by
      rw [endoSkewMod_apply_val, tauBasisElem_val]
    rw [hlhs, ← hrepr, SkewTauMod.val_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [canonicalBasisSkew_apply, ← endoMatrix_apply]
    have hv : skewFracLKBasis φ k = ⟨toSkewFrac F L (tauBasisElem φ k).val⟩ := by
      apply SkewFracMod.ext; rw [hbas k, tauBasisElem_val]
    rw [hv]
    exact (skewFracMod_smul_embedLPoly_val φ _ (tauBasisElem φ k)).symm
  rw [heq, map_sum]
  have hs : ∀ (s : Finset (Fin r)) (f : Fin r → Fin r →₀ LKField F L) (a : Fin r),
      (∑ k ∈ s, f k) a = ∑ k ∈ s, f k a := by
    intro s f a
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx _ => simp [Finset.sum_insert hx]
  rw [hs, Finset.sum_eq_single i]
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro k _ hki
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hki.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end LKFieldAndModule

end Papers.arxiv_2302_08611
