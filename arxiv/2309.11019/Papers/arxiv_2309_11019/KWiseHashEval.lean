module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Jesse Goodman, Mohit
   Gurumukhani, "Extractors for Polynomial Sources over $\mathbb{F}_2$", arXiv:2309.11019,
   https://arxiv.org/abs/2309.11019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.GenericRAM.Native.BooleanSearch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Probability.HashFamily.Polynomial
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Computability.GenericRAM.Native.BooleanFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3 (Part 1): Explicit `t`-Wise Independent Hash Families

This module provides executable polynomial-time evaluators and exact-complexity enumerators for
`t`-wise independent hash families over `{0, 1}^n → {0, 1}^m`, formalizing Lemma 4.11 of
arXiv:2309.11019 (`sections/constructions.tex:316-319`, following Vadhan 2012 Corollary 3.3.4):

## Main definitions

* `hornerFieldEval`, `polyHashModEval`: executable Horner evaluation of degree-`< t` polynomials
  over `𝔽₂[X] / (g)` using a power-basis multiplication table.
* `findIrreducibleModulus`, `kWiseSetup`, `kWiseEval`: exact-width `t`-wise independent hash family
  over `𝔽_{2 ^ max(n, m)}` with seed length `t * max n m`.

## Main results

* `computableInPolyTime_polyHashModEval`, `isKWiseIndependentHash_polyHashModEval`: polynomial-time
  evaluation and `t`-wise independence for any irreducible modulus `g`.
* `lem_k_wise_independence_enumeration` (`lem:k-wise-independence-enumeration`,
  `sections/constructions.tex:316-319`): for every `n, m, t : ℕ`, a `t`-wise independent family
  `{0, 1}^n → {0, 1}^m` of size `2 ^ (t * max n m)` with setup/enumeration time
  `2 ^ (t * max n m) * poly(n, m, t)` and `poly(n, m, t)` evaluation time.
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BinaryField Cslib.BitString Cslib.GenericRAM Cslib.Probability
open Turing.MultiTapeTM Polynomial Module

/-! ### BitString / List conversion helper -/

/-- Convert a raw bit list to a fixed-length `BitString m`, padding missing bits with `false`. -/
@[expose] def bitsToBitString (m : ℕ) (w : List Bool) : BitString m :=
  fun i ↦ w.getD i.1 false

@[simp]
theorem bitsToBitString_apply (m : ℕ) (w : List Bool) (i : Fin m) :
    bitsToBitString m w i = w.getD i.1 false := rfl

theorem bitsToBitString_ofFn {m : ℕ} (x : BitString m) :
    bitsToBitString m (List.ofFn x) = x := by
  funext i
  simp [bitsToBitString]

/-! ### Executable Horner evaluation over a binary extension field -/

/-- Executable Horner evaluation of a coefficient list `coeffs` at `x` using multiplication table
`tab` (of dimension `tab.length`). Computes `∑ c_i x^i` in `coeffPolyHash` order. -/
@[expose] def hornerFieldEval (tab : List (List (List Bool))) (coeffs : List (List Bool))
    (x : List Bool) : List Bool :=
  coeffs.foldl (fun acc c ↦ listXor tab.length [fieldMul tab acc x, c])
    (List.replicate tab.length false)

theorem length_hornerFieldEval (tab : List (List (List Bool))) (coeffs : List (List Bool))
    (x : List Bool) : (hornerFieldEval tab coeffs x).length = tab.length := by
  have hgen (l : List (List Bool)) (init : List Bool) (hinit : init.length = tab.length) :
      (l.foldl (fun acc c ↦ listXor tab.length [fieldMul tab acc x, c]) init).length =
        tab.length := by
    induction l generalizing init with
    | nil => exact hinit
    | cons c l ih =>
      rw [List.foldl_cons]
      exact ih _ (by simp [listXor])
  exact hgen coeffs _ (by simp)

/-- Horner polynomial evaluation in coordinates is polynomial-time uniformly in the table,
evaluation point, and coefficient list. -/
theorem computableInPolyTime_hornerFieldEval :
    ComputableInPolyTime
      (fun p : (List (List (List Bool)) × List Bool) × List (List Bool) ↦
        hornerFieldEval p.1.1 p.2 p.1.2)
      (encPair (encPair encTable encBits) (encList encBits)) encBits := by
  let step : (List (List (List Bool)) × List Bool) → List Bool → List Bool → List Bool :=
    fun par acc c ↦ listXor par.1.length [fieldMul par.1 acc par.2, c]
  have hstep : ComputableInPolyTime
      (fun q : ((List (List (List Bool)) × List Bool) × List Bool) × List Bool ↦
        step q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encTable encBits) encBits) encBits) encBits := by
    dsimp only [step]
    fun_prop
  have hB : PolyBounded
      (fun p : (List (List (List Bool)) × List Bool) × List (List Bool) ↦
        (encPair (encPair encTable encBits) (encList encBits) p).length)
      (fun p ↦ p.1.1.length) := by
    have htab : ComputableInPolyTime
        (fun p : (List (List (List Bool)) × List Bool) × List (List Bool) ↦ p.1.1.length)
        (encPair (encPair encTable encBits) (encList encBits)) encUnary := by
      fun_prop
    exact htab.polyBounded
  refine ComputableInPolyTime.foldlWith (encA := encBits) (encB := encBits)
    (encL := encList encBits) (encP := encPair encTable encBits)
    (par := Prod.fst) (list := Prod.snd) (init := fun p ↦ List.replicate p.1.1.length false)
    (step := step) (by fun_prop) (by fun_prop) (by fun_prop) hstep hB fun p i _ ↦ ?_
  simp only [encBits_apply]
  exact (length_hornerFieldEval p.1.1 (p.2.take i) p.1.2).le

/-- Semantic correctness of `hornerFieldEval`: under any valid multiplication table `tab` for a
basis `B`, `hornerFieldEval` computes `coeffPolyHash` in the field `F`. -/
theorem fieldOfBits_hornerFieldEval {F : Type*} [Field F] [Algebra (ZMod 2) F] {D : ℕ}
    {B : Basis (Fin D) (ZMod 2) F} {tab : List (List (List Bool))} (htab : IsMulTable B tab)
    (coeffs : List (List Bool)) (x : List Bool) :
    fieldOfBits B (hornerFieldEval tab coeffs x) =
      coeffPolyHash (fieldOfBits B x) (fun i : Fin coeffs.length ↦ fieldOfBits B coeffs[i]) := by
  have hgen (l : List (List Bool)) (init : List Bool) :
      fieldOfBits B (l.foldl (fun acc c ↦ listXor tab.length [fieldMul tab acc x, c]) init) =
        Fin.foldl l.length
          (fun acc (i : Fin l.length) ↦ acc * fieldOfBits B x + fieldOfBits B l[i])
          (fieldOfBits B init) := by
    induction l generalizing init with
    | nil => simp
    | cons c l ih =>
      rw [List.foldl_cons, ih]
      change _ = Fin.foldl (l.length + 1)
        (fun acc (i : Fin (l.length + 1)) ↦ acc * fieldOfBits B x + fieldOfBits B (c :: l)[i])
        (fieldOfBits B init)
      rw [Fin.foldl_succ]
      have hstep : fieldOfBits B (listXor tab.length [fieldMul tab init x, c]) =
          fieldOfBits B init * fieldOfBits B x + fieldOfBits B c := by
        rw [htab.1, fieldOfBits_listXor, List.map_cons, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_cons, List.sum_nil, add_zero, fieldOfBits_fieldMul htab]
      rw [hstep]
      rfl
  rw [hornerFieldEval, hgen]
  have hzero : fieldOfBits B (List.replicate tab.length false) = 0 := by
    simp [fieldOfBits, BinaryField.ofBits]
  rw [hzero]
  rfl

/-! ### Polynomial hash evaluator parameterized by a binary modulus -/

/-- Evaluate the degree-`< t` polynomial hash over `𝔽₂[X] / (g)` with seed `seed` (parsed as `t`
rows of `w = g.length - 1` bits) on input `x`, truncating/padding the output to `m` bits. -/
@[expose] def polyHashModEval (m t : ℕ) (g seed x : List Bool) : List Bool :=
  let w := g.length - 1
  let tab := powerMulTable g
  let coeffs := listRows t w seed
  let out := hornerFieldEval tab coeffs x
  (out ++ List.replicate m false).take m

theorem length_polyHashModEval (m t : ℕ) (g seed x : List Bool) :
    (polyHashModEval m t g seed x).length = m := by
  simp only [polyHashModEval, List.length_take, List.length_append, List.length_replicate]
  omega

/-- `polyHashModEval` is polynomial-time in unary `(m, t)` and binary `(g, seed, x)`. -/
theorem computableInPolyTime_polyHashModEval :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) ↦
        polyHashModEval p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encBits encBits))
      encBits := by
  have hp1 := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encBits)
    (encPair encBits encBits)
  have hp2 := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encBits)
    (encPair encBits encBits)
  have hp11 := (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).comp hp1
  have hm := (ComputableInPolyTime.fst encUnary encUnary).comp hp11
  have ht := (ComputableInPolyTime.snd encUnary encUnary).comp hp11
  have hg := (ComputableInPolyTime.snd (encPair encUnary encUnary) encBits).comp hp1
  have hseed := (ComputableInPolyTime.fst encBits encBits).comp hp2
  have hx := (ComputableInPolyTime.snd encBits encBits).comp hp2
  have htab := computableInPolyTime_powerMulTable.comp hg
  have hlen : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) ↦ p.1.2.length)
      (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encBits encBits))
      encUnary :=
    ((ComputableInPolyTime.encoding_length encBits).comp hg).of_enc_eq fun p ↦ by
      simp [encBits_apply]
  have hw := ComputableInPolyTime.unary_sub.comp (hlen.prod (ComputableInPolyTime.const 1))
  have hrows := ComputableInPolyTime.bitsRowsWithInput ht hw hseed
  have hhorner := computableInPolyTime_hornerFieldEval.comp ((htab.prod hx).prod hrows)
  have hrep := (ComputableInPolyTime.bitsReplicate false).comp hm
  have hfinal := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hhorner hrep) hm
  exact hfinal.of_enc_eq fun _ ↦ rfl

/-- For any irreducible binary polynomial `g = l ++ [true]` of degree `w = l.length` (`n, m ≤ w`),
`polyHashModEval` indexed by `seed : BitString (t * w)` is a `t`-wise independent hash family
`BitString n → BitString m`. -/
theorem isKWiseIndependentHash_polyHashModEval {n m t w : ℕ} {l : List Bool}
    (hl : l.length = w) (hn : n ≤ w) (hm : m ≤ w) (hirr : Irreducible (polyOfBits (l ++ [true]))) :
    IsKWiseIndependentHash t
      (fun (seed : BitString (t * w)) (x : BitString n) ↦
        bitsToBitString m (polyHashModEval m t (l ++ [true]) (List.ofFn seed) (List.ofFn x))) := by
  classical
  let g : (ZMod 2)[X] := polyOfBits (l ++ [true])
  have hmonic : g.Monic := by
    have hdeg : g.natDegree = l.length := natDegree_polyOfBits_append_true l
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    have hcoeff : g.coeff l.length = 1 := by
      simp only [g, polyOfBits_append, polyOfBits_cons, polyOfBits_nil, bitEquiv_symm_true,
        map_one, mul_zero, add_zero, mul_one, coeff_add, coeff_X_pow_self]
      have hlt : (polyOfBits l).degree < (l.length : WithBot ℕ) := degree_polyOfBits_lt l
      rw [coeff_eq_zero_of_degree_lt hlt, zero_add]
    exact hcoeff
  have hdeg : g.natDegree = w := (natDegree_polyOfBits_append_true l).trans hl
  have hw : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    have h1 : g.natDegree = 0 := hdeg.trans hw0
    have h2 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic h1
    have hnu : ¬ IsUnit g := hirr.not_isUnit
    exact hnu (h2 ▸ isUnit_one)
  let : Fact (Irreducible g) := ⟨hirr⟩
  let F := AdjoinRoot g
  let : Field F := AdjoinRoot.instField
  let B : Basis (Fin w) (ZMod 2) F :=
    (AdjoinRoot.powerBasisAux' hmonic).reindex (finCongr hdeg)
  let : Fintype F := Fintype.ofEquiv _ B.equivFun.toEquiv.symm
  have hB_apply (i : Fin w) : B i = AdjoinRoot.root g ^ (i : ℕ) := by
    change ((AdjoinRoot.powerBasisAux' hmonic).reindex (finCongr hdeg)) i = _
    rw [Basis.reindex_apply]
    exact (AdjoinRoot.powerBasis' hmonic).basis_eq_pow ((finCongr hdeg).symm i)
  have hα : aeval (AdjoinRoot.root g) (polyOfBits (l ++ [true])) = 0 := by
    change aeval (AdjoinRoot.root g) g = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htab : IsMulTable B (powerMulTable (l ++ [true])) :=
    isMulTable_powerMulTable hl (AdjoinRoot.root g) hα B hB_apply
  -- Equivalence between `BitString w` and `F` via `B`.
  let eBits : BitString w ≃ F :=
    { toFun := fun v ↦ BinaryField.ofBits B v
      invFun := fun z j ↦ bitEquiv (B.repr z j)
      left_inv := fun v ↦ funext fun j ↦ by
        simp [BinaryField.ofBits, map_sum, map_smul, Basis.repr_self, Finsupp.single_apply]
      right_inv := fun z ↦ by
        simp only [BinaryField.ofBits]
        conv_rhs => rw [← B.sum_repr z]
        exact Finset.sum_congr rfl fun j _ ↦ by simp }
  -- Seed equivalence `BitString (t * w) ≃ (Fin t → F)` reversing coefficients for `coeffPolyHash`.
  let eSeed : BitString (t * w) ≃ (Fin t → F) :=
    { toFun := fun s i ↦ eBits (fun j ↦ s ⟨(Fin.rev i).1 * w + j.1, by
        have hi : (Fin.rev i).1 < t := (Fin.rev i).2
        have hj : j.1 < w := j.2
        nlinarith⟩)
      invFun := fun c k ↦
        eBits.symm (c (Fin.rev ⟨k.1 / w, Nat.div_lt_of_lt_mul (by have := k.2; nlinarith)⟩))
          ⟨k.1 % w, Nat.mod_lt _ hw⟩
      left_inv := fun s ↦ funext fun k ↦ by
        simp only [Fin.rev_rev, Equiv.symm_apply_apply]
        congr 1
        exact Fin.ext (Nat.div_add_mod' k.1 w)
      right_inv := fun c ↦ funext fun i ↦ by
        apply eBits.symm.injective
        funext j
        simp only [Equiv.symm_apply_apply]
        have hdiv : ((Fin.rev i).1 * w + j.1) / w = (Fin.rev i).1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt j.2, zero_add]
        have hmod : ((Fin.rev i).1 * w + j.1) % w = j.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        have hfin : (⟨((Fin.rev i).1 * w + j.1) / w,
            Nat.div_lt_of_lt_mul (by
              have hi := (Fin.rev i).2; have hj := j.2; nlinarith)⟩ : Fin t) = Fin.rev i :=
          Fin.ext hdiv
        rw [hfin, Fin.rev_rev]
        exact congrArg (eBits.symm (c i)) (Fin.ext hmod) }
  -- Injective domain embedding `BitString n → F`.
  let embIn : BitString n → F := fun x ↦ fieldOfBits B (List.ofFn x)
  have hemb_inj : Function.Injective embIn := by
    intro x y hxy
    funext j
    have hj : j.1 < w := lt_of_lt_of_le j.2 hn
    have hrep := congrArg (fun z : F ↦ B.repr z ⟨j.1, hj⟩) hxy
    simp only [embIn, repr_fieldOfBits] at hrep
    have hget (u : BitString n) : (List.ofFn u).getD j.1 false = u j := by
      rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_ofFn]
    rw [hget x, hget y] at hrep
    exact bitEquiv.symm.injective hrep
  -- Surjective output projection `F →+ BitString m`.
  let projOut : F →+ BitString m :=
    { toFun := fun z j ↦ bitEquiv (B.repr z ⟨j.1, lt_of_lt_of_le j.2 hm⟩)
      map_zero' := by funext j; simp
      map_add' := fun a b ↦ funext fun j ↦ by
        simp only [map_add, Finsupp.add_apply, Pi.add_apply] }
  have hproj_surj : Function.Surjective projOut := by
    intro y
    refine ⟨eBits (fun j : Fin w ↦ if h : j.1 < m then y ⟨j.1, h⟩ else false), funext fun j ↦ ?_⟩
    change eBits.symm (eBits (fun j : Fin w ↦ if h : j.1 < m then y ⟨j.1, h⟩ else false))
      ⟨j.1, lt_of_lt_of_le j.2 hm⟩ = y j
    rw [Equiv.symm_apply_apply]
    simp [j.2]
  -- Base `t`-wise independent hash on `F` transported via `eSeed`, `embIn`, `projOut`.
  have hbase : IsKWiseIndependentHash t
      (fun (seed : BitString (t * w)) (x : BitString n) ↦
        projOut (polynomialHash (eSeed seed) (embIn x))) := by
    have h1 := ((isKWiseIndependentHash_polynomialHash (F := F) t).comp_seedEquiv eSeed).comp
      hemb_inj
    exact h1.comp_surjective_addMonoidHom projOut hproj_surj
  -- Show pointwise equality with `polyHashModEval`.
  have hpointwise (seed : BitString (t * w)) (x : BitString n) :
      bitsToBitString m (polyHashModEval m t (l ++ [true]) (List.ofFn seed) (List.ofFn x)) =
        projOut (polynomialHash (eSeed seed) (embIn x)) := by
    have hlen_g : (l ++ [true]).length - 1 = w := by simp [hl]
    have hrows_len : (listRows t w (List.ofFn seed)).length = t := by
      simp [listRows]
    have hhorner_eq : fieldOfBits B
        (hornerFieldEval (powerMulTable (l ++ [true]))
          (listRows t w (List.ofFn seed)) (List.ofFn x)) =
        polynomialHash (eSeed seed) (embIn x) := by
      rw [fieldOfBits_hornerFieldEval htab, coeffPolyHash_eq_polynomialHash_rev]
      have hcast : ∀ (k : ℕ) (hk : k = t) (c : Fin k → F),
          polynomialHash (c ∘ Fin.rev) (embIn x) =
            polynomialHash (fun i : Fin t ↦ c (Fin.cast hk.symm (Fin.rev i))) (embIn x) := by
        intro k hk c
        subst hk
        rfl
      rw [hcast _ hrows_len]
      congr 1
      funext i
      simp only [eSeed, eBits, Equiv.coe_fn_mk, fieldOfBits, BinaryField.ofBits]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      have hrow_eq : (listRows t w (List.ofFn seed))[Fin.cast hrows_len.symm (Fin.rev i)] =
          listRow w (Fin.rev i).1 (List.ofFn seed) := by
        change (listRows t w (List.ofFn seed))[(Fin.cast hrows_len.symm (Fin.rev i)).1] = _
        simp only [listRows, List.getElem_map, List.getElem_range]
        rfl
      rw [hrow_eq]
      have hidx : (Fin.rev i).1 * w + j.1 < t * w := by
        have hi := (Fin.rev i).2; have hj := j.2; nlinarith
      rw [listRow, List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_take,
        List.getElem_append_left (by simp only [List.length_drop, List.length_ofFn]; omega),
        List.getElem_drop, List.getElem_ofFn]
    funext j
    have hjw : j.1 < w := lt_of_lt_of_le j.2 hm
    have hout_len : (hornerFieldEval (powerMulTable (l ++ [true]))
        (listRows t w (List.ofFn seed)) (List.ofFn x)).length = w := by
      rw [length_hornerFieldEval, htab.1]
    simp only [bitsToBitString_apply, polyHashModEval, hlen_g, projOut, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    rw [← hhorner_eq, repr_fieldOfBits, RingEquiv.apply_symm_apply]
    rw [List.getD_eq_getElem _ _ (by
      simp only [List.length_take, List.length_append, List.length_replicate, hout_len]; omega),
      List.getElem_take, List.getElem_append_left (by omega),
      List.getD_eq_getElem _ _ (by omega)]
  have hfun_eq : (fun (seed : BitString (t * w)) (x : BitString n) ↦
      bitsToBitString m (polyHashModEval m t (l ++ [true]) (List.ofFn seed) (List.ofFn x))) =
      (fun (seed : BitString (t * w)) (x : BitString n) ↦
        projOut (polynomialHash (eSeed seed) (embIn x))) := by
    funext seed x; exact hpointwise seed x
  rw [hfun_eq]
  exact hbase

/-! ### Exact-width irreducibility search and Lemma 4.11 -/

/-- One plus the index of the last `true` entry in `d` (or `0` if `d` contains no `true`). -/
@[expose] def lastTrueLen (d : List Bool) : ℕ :=
  d.zipIdx.foldl (fun acc p ↦ if p.1 then p.2 + 1 else acc) 0

private theorem lastTrueLen_le (d : List Bool) : lastTrueLen d ≤ d.length := by
  have hgen (l : List (Bool × ℕ)) (init B : ℕ) (hinit : init ≤ B)
      (hl : ∀ p ∈ l, p.2 + 1 ≤ B) :
      l.foldl (fun acc p ↦ if p.1 then p.2 + 1 else acc) init ≤ B := by
    induction l generalizing init with
    | nil => exact hinit
    | cons p l ih =>
      rw [List.foldl_cons]
      refine ih _ ?_ (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
      split_ifs
      · exact hl p (List.mem_cons_self ..)
      · exact hinit
  refine hgen d.zipIdx 0 d.length (Nat.zero_le _) fun p hp ↦ ?_
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
  simp only [List.length_zipIdx] at hi
  rw [List.getElem_zipIdx] at heq
  cases heq
  omega

private theorem lastTrueLen_spec (d : List Bool) :
    (∀ j, lastTrueLen d ≤ j → d.getD j false = false) ∧
    (0 < lastTrueLen d → d.getD (lastTrueLen d - 1) false = true) := by
  have hgen (n : ℕ) (l : List Bool) (h : l.length = n) :
      (∀ j, lastTrueLen l ≤ j → l.getD j false = false) ∧
      (0 < lastTrueLen l → l.getD (lastTrueLen l - 1) false = true) := by
    induction n generalizing l with
    | zero =>
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero h
      simp [lastTrueLen]
    | succ n ih =>
      obtain ⟨l', b, hconcat⟩ := l.eq_nil_or_concat.resolve_left (by
        intro hnil; simp [hnil] at h)
      rw [List.concat_eq_append] at hconcat
      subst hconcat
      have hl' : l'.length = n := by simpa using h
      have hzip : (l' ++ [b]).zipIdx = l'.zipIdx ++ [(b, l'.length)] := by
        simp [List.zipIdx_append]
      have hfold : lastTrueLen (l' ++ [b]) =
          if b then l'.length + 1 else lastTrueLen l' := by
        simp [lastTrueLen, hzip, List.foldl_append]
      obtain ⟨ih1, ih2⟩ := ih l' hl'
      rw [hfold]
      cases b with
      | true =>
        simp only [↓reduceIte, Nat.add_sub_cancel]
        refine ⟨fun j hj ↦ ?_, fun _ ↦ ?_⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hle := lastTrueLen_le l'
        refine ⟨fun j hj ↦ ?_, fun hpos ↦ ?_⟩
        · by_cases hlt : j < l'.length
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
              ← List.getD_eq_getElem _ _ hlt]
            exact ih1 j hj
          · by_cases heq : j = l'.length
            · subst heq
              rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
              simp
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
                Option.getD_none]
        · have hlt : lastTrueLen l' - 1 < l'.length := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
            ← List.getD_eq_getElem _ _ hlt]
          exact ih2 hpos
  exact hgen d.length d rfl

private theorem polyOfBits_take_lastTrueLen (d : List Bool) :
    polyOfBits (d.take (lastTrueLen d)) = polyOfBits d := by
  have hdrop : polyOfBits (d.drop (lastTrueLen d)) = 0 := by
    rw [polyOfBits_eq_zero_iff]
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hj_lt : lastTrueLen d + j < d.length := by
      simp only [List.length_drop] at hj; omega
    have := (lastTrueLen_spec d).1 (lastTrueLen d + j) (Nat.le_add_right _ _)
    rw [List.getD_eq_getElem _ _ hj_lt] at this
    simpa [List.getElem_drop] using this
  conv_rhs => rw [← List.take_append_drop (lastTrueLen d) d, polyOfBits_append, hdrop,
    mul_zero, add_zero]

private theorem take_lastTrueLen_eq_append_true {d : List Bool} (hpos : 0 < lastTrueLen d) :
    ∃ pre : List Bool, d.take (lastTrueLen d) = pre ++ [true] ∧ pre.length = lastTrueLen d - 1 := by
  have hle := lastTrueLen_le d
  have hlen : (d.take (lastTrueLen d)).length = lastTrueLen d := List.length_take_of_le hle
  obtain ⟨pre, b, hEq⟩ := (d.take (lastTrueLen d)).eq_nil_or_concat.resolve_left (by
    intro h0; rw [h0] at hlen; simp at hlen; omega)
  rw [List.concat_eq_append] at hEq
  have hpre_len : pre.length = lastTrueLen d - 1 := by
    have := congrArg List.length hEq; simp [hlen] at this; omega
  have hb : b = true := by
    have h1 := (lastTrueLen_spec d).2 hpos
    rw [List.getD_eq_getElem _ _ (by omega)] at h1
    have h2 : (d.take (lastTrueLen d))[lastTrueLen d - 1]'(by omega) = true := by
      rw [List.getElem_take]; exact h1
    have h3 : (pre ++ [b])[lastTrueLen d - 1]'(by simp [hpre_len]) = b := by
      rw [List.getElem_append_right (by omega)]
      simp [hpre_len]
    simpa [hEq] using h3.symm.trans (by simpa [hEq] using h2)
  exact ⟨pre, hb ▸ hEq, hpre_len⟩

private theorem computableInPolyTime_lastTrueLen :
    ComputableInPolyTime lastTrueLen encBits encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × (Bool × ℕ) ↦ if p.2.1 then p.2.2 + 1 else p.1)
      (encPair encUnary (encPair encBool encUnary)) encUnary := by
    fun_prop
  have hB : PolyBounded (fun d : List Bool ↦ (encBits d).length) (fun d ↦ d.length) :=
    PolyBounded.self.mono fun d ↦ by simp
  refine ComputableInPolyTime.foldl' (encA := encPair encBool encUnary) (encB := encUnary)
    (encL := encList (encPair encBool encUnary))
    (list := fun d : List Bool ↦ d.zipIdx) (init := fun _ ↦ 0)
    (step := fun acc p ↦ if p.1 then p.2 + 1 else acc)
    ((ComputableInPolyTime.zipIdx encBool).comp ComputableInPolyTime.bitsToList)
    (by fun_prop) hstep hB fun d i _ ↦ ?_
  simp only [encUnary_apply, List.length_replicate]
  have hle : ((d.zipIdx.take i).foldl (fun acc p ↦ if p.1 then p.2 + 1 else acc) 0) ≤ d.length := by
    have hgen (l : List (Bool × ℕ)) (init B : ℕ) (hinit : init ≤ B)
        (hl : ∀ p ∈ l, p.2 + 1 ≤ B) :
        l.foldl (fun acc p ↦ if p.1 then p.2 + 1 else acc) init ≤ B := by
      induction l generalizing init with
      | nil => exact hinit
      | cons p l ih =>
        rw [List.foldl_cons]
        refine ih _ ?_ (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
        split_ifs
        · exact hl p (List.mem_cons_self ..)
        · exact hinit
    refine hgen _ 0 d.length (Nat.zero_le _) fun p hp ↦ ?_
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hp)
    simp only [List.length_zipIdx] at hj
    rw [List.getElem_zipIdx] at heq
    cases heq
    omega
  exact hle

/-- Trial-division test: checks whether `p.2` represents a binary polynomial of degree between `1`
and `p.1.length - 1` dividing `polyOfBits (p.1 ++ [true])`. -/
@[expose] def hasProperDivisorTest (p : List Bool × List Bool) : Bool :=
  let k := lastTrueLen p.2
  decide (2 ≤ k) && !(modBits (p.2.take k) (p.1 ++ [true])).any id

theorem computableInPolyTime_hasProperDivisorTest :
    ComputableInPolyTime hasProperDivisorTest
      (BooleanSearch.encTestInput encBits) encBool := by
  have hconv : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p)
      (BooleanSearch.encTestInput encBits) (encPair encBits encBits) :=
    (ComputableInPolyTime.fst encBits (encList encBool)).prod
      (ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.snd encBits (encList encBool)))
  have hcore : ComputableInPolyTime hasProperDivisorTest (encPair encBits encBits) encBool := by
    unfold hasProperDivisorTest
    have hlast : ComputableInPolyTime (fun p : List Bool × List Bool ↦ lastTrueLen p.2)
        (encPair encBits encBits) encUnary :=
      computableInPolyTime_lastTrueLen.comp (ComputableInPolyTime.snd encBits encBits)
    have htake : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.2.take (lastTrueLen p.2))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd encBits encBits) hlast
    have hdiv : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.1 ++ [true])
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst encBits encBits)
        (ComputableInPolyTime.const [true])
    have hmod : ComputableInPolyTime
        (fun p : List Bool × List Bool ↦ modBits (p.2.take (lastTrueLen p.2)) (p.1 ++ [true]))
        (encPair encBits encBits) encBits :=
      computableInPolyTime_modBits.comp (htake.prod hdiv)
    have hany : ComputableInPolyTime
        (fun p : List Bool × List Bool ↦
          (modBits (p.2.take (lastTrueLen p.2)) (p.1 ++ [true])).any id)
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.bitsAnyWithInput hmod (by fun_prop)
    have hdec : ComputableInPolyTime (fun p : List Bool × List Bool ↦ decide (2 ≤ lastTrueLen p.2))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 2).prod hlast)
    have hnot : ComputableInPolyTime
        (fun p : List Bool × List Bool ↦
          !(modBits (p.2.take (lastTrueLen p.2)) (p.1 ++ [true])).any id)
        (encPair encBits encBits) encBool :=
      (ComputableInPolyTime.of_finite (fun b : Bool ↦ !b)).comp hany
    exact (ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && q.2)).comp
      (hdec.prod hnot)
  exact hcore.comp hconv

/-- `BooleanSearch.run hasProperDivisorTest (l, l.length) = none` iff `polyOfBits (l ++ [true])`
is irreducible (for `l.length ≥ 1`). -/
theorem booleanSearch_hasProperDivisorTest_eq_none_iff {l : List Bool} (hl : 1 ≤ l.length) :
    BooleanSearch.run hasProperDivisorTest (l, l.length) = none ↔
      Irreducible (polyOfBits (l ++ [true])) := by
  rw [BooleanSearch.run_eq_none_iff]
  set f : (ZMod 2)[X] := polyOfBits (l ++ [true])
  have hf_ne : f ≠ 0 := polyOfBits_ne_zero_of_mem (by simp)
  have hf_deg : f.natDegree = l.length := natDegree_polyOfBits_append_true l
  have hf_nunit : ¬ IsUnit f := not_isUnit_of_natDegree_pos f (by omega)
  constructor
  · intro hnone
    rw [irreducible_iff_lt_natDegree_lt hf_ne hf_nunit]
    intro q hq hqdeg hdvd
    obtain ⟨c, rfl⟩ := polyOfCode_surjective q
    have hc0 : c ≠ 0 := fun h0 ↦ hq.ne_zero (h0 ▸ polyOfCode_zero)
    obtain ⟨pre, hpre⟩ := exists_bits_eq_append_true hc0
    have hpre_deg : pre.length = (polyOfCode c).natDegree := by
      rw [← polyOfBits_bits, hpre, natDegree_polyOfBits_append_true]
    rw [Finset.mem_Ioc, hf_deg] at hqdeg
    have hpre_lt : pre.length + 1 ≤ l.length := by omega
    let d : List Bool := (pre ++ [true]) ++ List.replicate (l.length - (pre.length + 1)) false
    have hd_len : d.length = l.length := by
      simp only [d, List.length_append, List.length_singleton, List.length_replicate]; omega
    have hfalse := hnone d hd_len
    -- Compute `lastTrueLen d = pre.length + 1 ≥ 2`.
    have hlast : lastTrueLen d = pre.length + 1 := by
      have hspec := lastTrueLen_spec d
      have hle : lastTrueLen d ≤ pre.length + 1 := by
        by_contra hgt
        push Not at hgt
        have hpos : 0 < lastTrueLen d := by omega
        have ht := hspec.2 hpos
        have hidx : pre.length + 1 ≤ lastTrueLen d - 1 := by omega
        have hlt : lastTrueLen d - 1 < d.length := by have := lastTrueLen_le d; omega
        rw [List.getD_eq_getElem _ _ hlt] at ht
        have hright : (pre ++ [true]).length ≤ lastTrueLen d - 1 := by simp; omega
        have hval : d[lastTrueLen d - 1] = false := by
          dsimp only [d]
          rw [List.getElem_append_right hright, List.getElem_replicate]
        exact Bool.false_ne_true (hval.symm.trans ht)
      have hge : pre.length + 1 ≤ lastTrueLen d := by
        by_contra hlt
        push Not at hlt
        have hf := hspec.1 pre.length (by omega)
        have hlt' : pre.length < d.length := by omega
        rw [List.getD_eq_getElem _ _ hlt'] at hf
        have hval : d[pre.length] = true := by
          dsimp only [d]
          rw [List.getElem_append_left (by simp : pre.length < (pre ++ [true]).length),
            List.getElem_append_right le_rfl]
          simp
        exact Bool.false_ne_true (hf.symm.trans hval)
      omega
    have htake : d.take (lastTrueLen d) = pre ++ [true] := by
      rw [hlast]
      dsimp only [d]
      rw [List.take_append_of_le_length (by simp)]
      simp
    have hdiv_all : ∀ b ∈ modBits (pre ++ [true]) (l ++ [true]), b = false := by
      rw [modBits_all_false_iff, ← hpre, polyOfBits_bits]
      exact hdvd
    have htrue : hasProperDivisorTest (l, d) = true := by
      rw [hasProperDivisorTest, htake, hlast]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false, id_eq]
      exact ⟨by omega, fun b hb ↦ by simp [hdiv_all b hb]⟩
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  · intro hirr d hd_len
    dsimp only at hd_len
    by_contra hne
    have htrue : hasProperDivisorTest (l, d) = true := Bool.eq_true_of_not_eq_false hne
    simp only [hasProperDivisorTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, id_eq] at htrue
    obtain ⟨hk2, hall⟩ := htrue
    obtain ⟨pre, htake, hpre_len⟩ := take_lastTrueLen_eq_append_true (d := d) (by omega)
    have hall' : ∀ b ∈ modBits (pre ++ [true]) (l ++ [true]), b = false := by
      intro b hb
      have := hall b (htake ▸ hb)
      exact Bool.eq_false_iff.mpr this
    have hdvd : polyOfBits (pre ++ [true]) ∣ f := (modBits_all_false_iff pre (l ++ [true])).mp hall'
    have hdeg_q : (polyOfBits (pre ++ [true])).natDegree = pre.length :=
      natDegree_polyOfBits_append_true pre
    have hle_last : lastTrueLen d ≤ l.length := by have := lastTrueLen_le d; omega
    have h1 : 1 ≤ (polyOfBits (pre ++ [true])).natDegree := by omega
    have h2 : (polyOfBits (pre ++ [true])).natDegree < f.natDegree := by omega
    obtain ⟨r, hr⟩ := hdvd
    have hq_nu : ¬ IsUnit (polyOfBits (pre ++ [true])) := not_isUnit_of_natDegree_pos _ (by omega)
    have hr_ne : r ≠ 0 := fun h0 ↦ hf_ne (by rw [hr, h0, mul_zero])
    have hq_ne : polyOfBits (pre ++ [true]) ≠ 0 := polyOfBits_ne_zero_of_mem (by simp)
    have hr_deg : r.natDegree = f.natDegree - (polyOfBits (pre ++ [true])).natDegree := by
      have := congrArg Polynomial.natDegree hr
      rw [natDegree_mul hq_ne hr_ne] at this
      omega
    have hr_nu : ¬ IsUnit r := not_isUnit_of_natDegree_pos r (by omega)
    rcases hirr.isUnit_or_isUnit hr with hu | hu
    · exact hq_nu hu
    · exact hr_nu hu

/-- Outer test for finding an irreducible binary polynomial of degree `w`: succeeds on `l` iff
`hasProperDivisorTest` finds no proper divisor of `l ++ [true]`. -/
@[expose] def isIrreducibleLowerBits (p : ℕ × List Bool) : Bool :=
  (BooleanSearch.run hasProperDivisorTest (p.2, p.1)).isNone

/-- Find a monic irreducible binary polynomial of exact degree `w` (for `w ≥ 1`) by two nested
streamed `BooleanSearch` scans, returning its `(w + 1)`-bit coefficient list `l ++ [true]`. -/
@[expose] def findIrreducibleModulus (w : ℕ) : List Bool :=
  if w = 0 then [true]
  else (BooleanSearch.run isIrreducibleLowerBits (w, w)).getD (List.replicate w false) ++ [true]

theorem exists_findIrreducibleModulus {w : ℕ} (hw : 1 ≤ w) :
    ∃ l : List Bool, findIrreducibleModulus w = l ++ [true] ∧ l.length = w ∧
      Irreducible (polyOfBits (l ++ [true])) := by
  have hw0 : w ≠ 0 := by omega
  obtain ⟨l₀, hl₀_eq, hl₀_len⟩ := exists_modulusBits_eq hw0
  have hl₀_irr : Irreducible (polyOfBits (l₀ ++ [true])) := by
    rw [← hl₀_eq, polyOfBits_modulusBits hw0]
    exact irreducible_leastIrreducible w
  have hex : BooleanSearch.run isIrreducibleLowerBits (w, w) ≠ none := by
    rw [BooleanSearch.run_ne_none_iff]
    refine ⟨l₀, hl₀_len, ?_⟩
    simp only [isIrreducibleLowerBits, Option.isNone_iff_eq_none]
    rw [← hl₀_len]
    exact (booleanSearch_hasProperDivisorTest_eq_none_iff (by omega)).mpr hl₀_irr
  obtain ⟨l, hl_some⟩ := Option.ne_none_iff_exists'.mp hex
  obtain ⟨hl_len, hl_test⟩ := BooleanSearch.run_some isIrreducibleLowerBits (w, w) hl_some
  simp only [isIrreducibleLowerBits, Option.isNone_iff_eq_none] at hl_test
  refine ⟨l, ?_, hl_len, (booleanSearch_hasProperDivisorTest_eq_none_iff (by omega)).mp
    (hl_len ▸ hl_test)⟩
  simp [findIrreducibleModulus, hw0, hl_some]

/-- `findIrreducibleModulus` runs in time `(2 ^ (2 * w) + 1) * poly(w)` and `poly(w)` space. -/
theorem computableInO_findIrreducibleModulus :
    ∃ overhead : ℕ → ℕ,
      PolyBounded (fun w : ℕ ↦ (encUnary w).length) overhead ∧
      ComputableInO findIrreducibleModulus encUnary encBits
        (fun w ↦ (2 ^ (2 * w) + 1) * overhead w) overhead := by
  -- Inner search: `BooleanSearch.run hasProperDivisorTest (l, w)` in time `(2^w + 1) * poly`.
  let cInner :
      NativeCertificate hasProperDivisorTest (BooleanSearch.encTestInput encBits) encBool :=
    NativeCertificate.ofPolyTime computableInPolyTime_hasProperDivisorTest
  have hcInner : cInner.IsPolynomial :=
    NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_hasProperDivisorTest
  obtain ⟨ov1, ws1, hov1, hws1, hrun1⟩ := BooleanSearch.exists_computableInO cInner hcInner
  -- Build `NativeCertificate` for `isIrreducibleLowerBits` on `encPair encUnary (encList encBool)`.
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool ↦ (p.2, p.1))
      (BooleanSearch.encTestInput encUnary) (encPair encBits encUnary) :=
    (ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.snd encUnary (encList encBool))).prod
      (ComputableInPolyTime.fst encUnary (encList encBool))
  obtain ⟨Tp, Sp, hTp, hSp, hpO⟩ := hprep.exists_computableInO
  have hisNone : ComputableInPolyTime (fun o : Option (List Bool) ↦ o.isNone)
      BooleanSearch.encResult encBool := by
    have hnot : ComputableInPolyTime (fun o : Option (List Bool) ↦ !o.isSome)
        BooleanSearch.encResult encBool :=
      (ComputableInPolyTime.of_finite (fun b : Bool ↦ !b)).comp
        (ComputableInPolyTime.optionIsSome
          (ComputableInPolyTime.id' (encIn := BooleanSearch.encResult)))
    exact hnot.of_enc_eq fun o ↦ by cases o <;> rfl
  obtain ⟨Tn, Sn, hTn, hSn, hnO⟩ := hisNone.exists_computableInO
  have hcomp1 : ComputableInO isIrreducibleLowerBits (BooleanSearch.encTestInput encUnary) encBool
      (fun p ↦ (Tp p + (2 ^ p.1 + 1) * ov1 (p.2, p.1)) +
        Tn (BooleanSearch.run hasProperDivisorTest (p.2, p.1)))
      (fun p ↦ (Sp p + ws1 (p.2, p.1)) +
        Sn (BooleanSearch.run hasProperDivisorTest (p.2, p.1))) :=
    hnO.comp (hrun1.comp hpO)
  -- Bound the inner `Tn`/`Sn` using polynomiality of `BooleanSearch.run`'s output length.
  obtain ⟨an, bn, hTn_le⟩ := hTn.exists_le
  obtain ⟨cn, dn, hSn_le⟩ := hSn.exists_le
  obtain ⟨a1, b1, hov1_le⟩ := hov1.exists_le
  obtain ⟨c1, d1, hws1_le⟩ := hws1.exists_le
  obtain ⟨ap, bp, hTp_le⟩ := hTp.exists_le
  obtain ⟨cp, dp, hSp_le⟩ := hSp.exists_le
  obtain ⟨cOut, hOut_le⟩ := hrun1.length_le
  let cOuter :
      NativeCertificate isIrreducibleLowerBits (BooleanSearch.encTestInput encUnary) encBool :=
    ⟨_, _, hcomp1⟩
  -- For `w.length = p.2` and `p = (w, w)`, all encodings have length `≤ poly(p.1, p.2)`.
  let B : ℕ × ℕ → ℕ := fun p ↦ 2 * p.1 + 3 * p.2 + 10
  have hB : PolyBounded (fun p : ℕ × ℕ ↦ (encPair encUnary encUnary p).length) B :=
    (PolyBounded.self.mul (.const 4)).add (.const 10) |>.mono fun p ↦ by
      simp [B, encUnary_apply]; omega
  let outB : ℕ × ℕ → ℕ := fun p ↦ cOut * (c1 * (B p + 1) ^ d1 + 1)
  have houtB : PolyBounded (fun p : ℕ × ℕ ↦ (encPair encUnary encUnary p).length) outB :=
    (PolyBounded.const cOut).mul
      ((NativeCertificate.polyBounded_pow_of_polyBounded hB c1 d1).add (.const 1))
  let Touter : ℕ × ℕ → ℕ := fun p ↦
    ap * (B p + 1) ^ bp + (2 ^ p.1 + 1) * (a1 * (B p + 1) ^ b1) + an * (outB p + 1) ^ bn
  let Souter : ℕ × ℕ → ℕ := fun p ↦
    cp * (B p + 1) ^ dp + c1 * (B p + 1) ^ d1 + cn * (outB p + 1) ^ dn
  have hlen1 (p : ℕ × ℕ) (w : List Bool) (hw : w.length = p.2) :
      (BooleanSearch.encTestInput encUnary (p.1, w)).length ≤ B p := by
    have hlw : (encList encBool w).length ≤ w.length * 3 := by
      simpa using length_encList_le encBool w (b := 1) (fun b _ ↦ by simp)
    simp only [BooleanSearch.encTestInput, length_encPair, encUnary_apply, List.length_replicate, B]
    omega
  have hlen2 (p : ℕ × ℕ) (w : List Bool) (hw : w.length = p.2) :
      (encPair encBits encUnary (w, p.1)).length ≤ B p := by
    simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate, hw, B]
    omega
  have hTouter (p : ℕ × ℕ) (w : List Bool) (hw : w.length = p.2) :
      cOuter.time (p.1, w) ≤ Touter p := by
    dsimp only [cOuter, Touter]
    have h1 : Tp (p.1, w) ≤ ap * (B p + 1) ^ bp :=
      (hTp_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen1 p w hw; omega) _))
    have h2 : ov1 (w, p.1) ≤ a1 * (B p + 1) ^ b1 :=
      (hov1_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen2 p w hw; omega) _))
    have hws_b : ws1 (w, p.1) ≤ c1 * (B p + 1) ^ d1 :=
      (hws1_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen2 p w hw; omega) _))
    have h3 : Tn (BooleanSearch.run hasProperDivisorTest (w, p.1)) ≤ an * (outB p + 1) ^ bn :=
      (hTn_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right ((hOut_le (w, p.1)).trans (Nat.mul_le_mul_left _ (by omega))) 1) _))
    have h4 : (2 ^ p.1 + 1) * ov1 (w, p.1) ≤ (2 ^ p.1 + 1) * (a1 * (B p + 1) ^ b1) :=
      Nat.mul_le_mul_left _ h2
    omega
  have hSouter (p : ℕ × ℕ) (w : List Bool) (hw : w.length = p.2) :
      cOuter.space (p.1, w) ≤ Souter p := by
    dsimp only [cOuter, Souter]
    have h1 : Sp (p.1, w) ≤ cp * (B p + 1) ^ dp :=
      (hSp_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen1 p w hw; omega) _))
    have h2 : ws1 (w, p.1) ≤ c1 * (B p + 1) ^ d1 :=
      (hws1_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen2 p w hw; omega) _))
    have h3 : Sn (BooleanSearch.run hasProperDivisorTest (w, p.1)) ≤ cn * (outB p + 1) ^ dn :=
      (hSn_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right ((hOut_le (w, p.1)).trans (Nat.mul_le_mul_left _ (by omega))) 1) _))
    omega
  obtain ⟨ov2, hov2, hrun2⟩ := BooleanSearch.exists_computableInO_of_bounds cOuter hTouter hSouter
  -- Compose with `w ↦ (w, w)` and post-process `Option (List Bool) ↦ List Bool`.
  have hdiag : ComputableInPolyTime (fun w : ℕ ↦ (w, w)) encUnary (encPair encUnary encUnary) := by
    fun_prop
  obtain ⟨Td, Sd, hTd, hSd, hdO⟩ := hdiag.exists_computableInO
  have hrun_diag := hrun2.comp hdO
  have hpair : ComputableInO (fun w : ℕ ↦ (w, BooleanSearch.run isIrreducibleLowerBits (w, w)))
      encUnary (encPair encUnary BooleanSearch.encResult) _ _ :=
    (ComputableInPolyTime.id'.exists_computableInO.choose_spec.choose_spec.2.2 |> fun h ↦
      h.prod hrun_diag)
  have hpost : ComputableInPolyTime
      (fun p : ℕ × Option (List Bool) ↦
        if p.1 = 0 then [true] else p.2.getD (List.replicate p.1 false) ++ [true])
      (encPair encUnary BooleanSearch.encResult) encBits := by
    have hget : ComputableInPolyTime
        (fun p : ℕ × Option (List Bool) ↦ p.2.getD (List.replicate p.1 false))
        (encPair encUnary BooleanSearch.encResult) (encList encBool) :=
      ComputableInPolyTime.optionGetDWithInput (by fun_prop)
        (ComputableInPolyTime.bitsToList.comp (by fun_prop))
    have hbits : ComputableInPolyTime
        (fun p : ℕ × Option (List Bool) ↦ p.2.getD (List.replicate p.1 false))
        (encPair encUnary BooleanSearch.encResult) encBits :=
      ComputableInPolyTime.listToBits.comp hget
    fun_prop
  obtain ⟨Tpo, Spo, hTpo, hSpo, hpoO⟩ := hpost.exists_computableInO
  have hfull := hpoO.comp hpair
  have hfull_eq : (fun w ↦ (if w = 0 then [true]
      else (BooleanSearch.run isIrreducibleLowerBits (w, w)).getD (List.replicate w false) ++
        [true])) = findIrreducibleModulus := rfl
  -- Bound the combined time by `(2 ^ (2 * w) + 1) * ov w` and space by `ov w`.
  have hlen_diag : PolyBounded (fun w : ℕ ↦ (encUnary w).length)
      (fun w ↦ (encPair encUnary encUnary (w, w)).length) :=
    hdiag.polyBounded_length
  have hS_poly : PolyBounded (fun w : ℕ ↦ (encUnary w).length)
      (fun w ↦ Sd w + (ov2 (w, w) + Souter (w, w))) := by
    have hSouter_pb : PolyBounded (fun p : ℕ × ℕ ↦ (encPair encUnary encUnary p).length) Souter :=
      ((NativeCertificate.polyBounded_pow_of_polyBounded hB cp dp).add
        (NativeCertificate.polyBounded_pow_of_polyBounded hB c1 d1)).add
        (NativeCertificate.polyBounded_pow_of_polyBounded houtB cn dn)
    exact hSd.add ((hov2.comp hlen_diag).add (hSouter_pb.comp hlen_diag))
  have hT1_poly : PolyBounded (fun w : ℕ ↦ (encUnary w).length)
      (fun w ↦ ap * (B (w, w) + 1) ^ bp + a1 * (B (w, w) + 1) ^ b1 +
        an * (outB (w, w) + 1) ^ bn) :=
    (((NativeCertificate.polyBounded_pow_of_polyBounded hB ap bp).add
      (NativeCertificate.polyBounded_pow_of_polyBounded hB a1 b1)).add
      (NativeCertificate.polyBounded_pow_of_polyBounded houtB an bn)).comp hlen_diag
  obtain ⟨cOut2, hOut2⟩ := hrun_diag.length_le
  have hpair_len : PolyBounded (fun w : ℕ ↦ (encUnary w).length)
      (fun w ↦ (encPair encUnary BooleanSearch.encResult
        (w, BooleanSearch.run isIrreducibleLowerBits (w, w))).length) := by
    refine ((PolyBounded.const 2).mul PolyBounded.self).add
      ((PolyBounded.const 1).add ((PolyBounded.const cOut2).mul (hS_poly.add (.const 1))))
      |>.mono fun w ↦ ?_
    simp only [length_encPair]
    have := hOut2 w
    dsimp only [Function.comp_apply] at this
    omega
  have hT_id :=
    (ComputableInPolyTime.id' (encIn := encUnary)).exists_computableInO.choose_spec.choose_spec.1
  have hS_id :=
    (ComputableInPolyTime.id' (encIn := encUnary)).exists_computableInO.choose_spec.choose_spec.2.1
  let T_id := (ComputableInPolyTime.id' (encIn := encUnary)).exists_computableInO.choose
  let S_id := (ComputableInPolyTime.id' (encIn := encUnary)).exists_computableInO.choose_spec.choose
  let ov : ℕ → ℕ := fun w ↦
    4 * (T_id w + S_id w + Td w + Sd w + ov2 (w, w) + Souter (w, w) +
      (ap * (B (w, w) + 1) ^ bp + a1 * (B (w, w) + 1) ^ b1 + an * (outB (w, w) + 1) ^ bn) +
      Tpo (w, BooleanSearch.run isIrreducibleLowerBits (w, w)) +
      Spo (w, BooleanSearch.run isIrreducibleLowerBits (w, w)) + 1)
  have hov : PolyBounded (fun w : ℕ ↦ (encUnary w).length) ov := by
    dsimp only [ov]
    exact (PolyBounded.const 4).mul
      ((((((((hT_id.add hS_id).add hTd).add hSd).add (hov2.comp hlen_diag)).add
        ((((NativeCertificate.polyBounded_pow_of_polyBounded hB cp dp).add
          (NativeCertificate.polyBounded_pow_of_polyBounded hB c1 d1)).add
          (NativeCertificate.polyBounded_pow_of_polyBounded houtB cn dn)).comp hlen_diag)).add
        hT1_poly).add (hTpo.comp hpair_len)).add ((hSpo.comp hpair_len).add (.const 1)))
  refine ⟨ov, hov, (hfull.of_enc_eq fun w ↦ congrArg encBits (congrFun hfull_eq w).symm).mono_le
    (fun w ↦ ?_) (fun w ↦ ?_)⟩
  · dsimp only [Function.comp_apply, Touter, ov, T_id, S_id]
    set P := 2 ^ w + 1
    set Q := 2 ^ (2 * w) + 1
    set M := (ComputableInPolyTime.id' (encIn := encUnary)).exists_computableInO.choose w +
      (ComputableInPolyTime.id' (encIn := encUnary)).exists_computableInO.choose_spec.choose w +
      Td w + Sd w + ov2 (w, w) + Souter (w, w) +
      (ap * (B (w, w) + 1) ^ bp + a1 * (B (w, w) + 1) ^ b1 + an * (outB (w, w) + 1) ^ bn) +
      Tpo (w, BooleanSearch.run isIrreducibleLowerBits (w, w)) +
      Spo (w, BooleanSearch.run isIrreducibleLowerBits (w, w)) + 1
    have h2w : P * P ≤ 4 * Q := by
      have hsq : 2 ^ w * 2 ^ w = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
      have hle : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right two_pos (by omega)
      dsimp only [P, Q]
      nlinarith
    have hP_le : P ≤ 4 * Q := by
      have hle : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right two_pos (by omega)
      dsimp only [P, Q]
      omega
    set R := (ComputableInPolyTime.id' (encIn := encUnary)).exists_computableInO.choose w +
      Td w + Tpo (w, BooleanSearch.run isIrreducibleLowerBits (w, w))
    set S1 := ov2 (w, w) + ap * (B (w, w) + 1) ^ bp + an * (outB (w, w) + 1) ^ bn
    set S2 := a1 * (B (w, w) + 1) ^ b1
    have hA : R + S1 + S2 ≤ M := by
      dsimp only [R, S1, S2, M]
      omega
    have hP0 : R ≤ 4 * Q * R :=
      Nat.le_mul_of_pos_left R (Nat.mul_pos (by decide) (Nat.succ_pos _))
    have hP1 : P * S1 ≤ 4 * Q * S1 := Nat.mul_le_mul_right S1 hP_le
    have hP2 : P * (P * S2) ≤ 4 * Q * S2 := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right S2 h2w
    have hM : 4 * Q * (R + S1 + S2) ≤ 4 * Q * M := Nat.mul_le_mul_left (4 * Q) hA
    have hLHS : (ComputableInPolyTime.id' (encIn := encUnary)).exists_computableInO.choose w +
        (Td w + P * (ov2 (w, w) + (ap * (B (w, w) + 1) ^ bp + P * S2 +
          an * (outB (w, w) + 1) ^ bn))) +
        Tpo (w, BooleanSearch.run isIrreducibleLowerBits (w, w)) =
        R + P * S1 + P * (P * S2) := by
      dsimp only [R, S1]; ring
    have hRHS : Q * (4 * M) = 4 * Q * M := by ring
    rw [hLHS, hRHS]
    linarith
  · dsimp only [Function.comp_apply, ov, T_id, S_id]
    omega

/-- One-time setup for the exact-width `t`-wise independent family on `{0, 1}^n → {0, 1}^m`:
returns the irreducible modulus of degree `max n m` when `2 ≤ t ∧ 1 ≤ max n m`, else `[]`. -/
@[expose] def kWiseSetup (n m t : ℕ) : List Bool :=
  if 2 ≤ t ∧ 1 ≤ max n m then findIrreducibleModulus (max n m) else []

/-- Exact-width evaluator for the `t`-wise independent family on `{0, 1}^n → {0, 1}^m`:
uses constant `0` for `t = 0`, constant `seed` for `t = 1`, and polynomial evaluation over
`𝔽_{2 ^ max(n, m)}` using the precomputed modulus `setup` for `t ≥ 2`. -/
@[expose] def kWiseEval (n m t : ℕ) (setup seed x : List Bool) : List Bool :=
  if t = 0 ∨ max n m = 0 then List.replicate m false
  else if t = 1 then (seed ++ List.replicate m false).take m
  else polyHashModEval m t setup seed x

theorem length_kWiseEval (n m t : ℕ) (setup seed x : List Bool) :
    (kWiseEval n m t setup seed x).length = m := by
  unfold kWiseEval
  split_ifs
  · simp
  · simp
  · exact length_polyHashModEval m t setup seed x

theorem computableInPolyTime_kWiseEval :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × List Bool) ↦
        kWiseEval p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encPair encBits encBits) encBits)) encBits := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encPair (encPair encBits encBits) encBits)
  have hshuf : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × List Bool) ↦
        (((p.1.1.2, p.1.2), p.2.1.1), (p.2.1.2, p.2.2)))
      encIn
      (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encBits encBits)) := by
    fun_prop
  have hpoly : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × List Bool) ↦
        polyHashModEval p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      encIn encBits :=
    computableInPolyTime_polyHashModEval.comp hshuf
  unfold kWiseEval
  fun_prop

/-- **Lemma 4.11** (`lem:k-wise-independence-enumeration`, `sections/constructions.tex:316-319`,
following Vadhan 2012 Corollary 3.3.4):
for every `n, m, t : ℕ`, `kWiseEval n m t (kWiseSetup n m t)` indexed by
`seed : BitString (t * max n m)` is a `t`-wise independent family of `2 ^ (t * max n m)` functions
`{0, 1}^n → {0, 1}^m`, whose setup runs in time `(2 ^ (t * max n m) + 1) * poly(n, m, t)`, whose
streaming index decoder runs in `poly(n, m, t)` time, and whose evaluation runs in `poly(n, m, t)`
time. -/
theorem lem_k_wise_independence_enumeration :
    (∀ n m t : ℕ, IsKWiseIndependentHash t
      (fun (seed : BitString (t * max n m)) (x : BitString n) ↦
        bitsToBitString m (kWiseEval n m t (kWiseSetup n m t) (List.ofFn seed) (List.ofFn x)))) ∧
    (∃ overhead : (ℕ × ℕ) × ℕ → ℕ,
      PolyBounded (fun p ↦ (encPair (encPair encUnary encUnary) encUnary p).length) overhead ∧
      ComputableInO (fun p : (ℕ × ℕ) × ℕ ↦ kWiseSetup p.1.1 p.1.2 p.2)
        (encPair (encPair encUnary encUnary) encUnary) encBits
        (fun p ↦ (2 ^ (p.2 * max p.1.1 p.1.2) + 1) * overhead p) overhead) ∧
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × List Bool) ↦
        kWiseEval p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encPair encBits encBits) encBits)) encBits := by
  refine ⟨?_, ?_, computableInPolyTime_kWiseEval⟩
  · intro n m t
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨fun {T} hT y ↦ ?_⟩
      have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
      subst hTe
      have hall : ({i : BitString (0 * max n m) |
          (∅ : Finset (BitString n)).restrict (fun x ↦
            bitsToBitString m (kWiseEval n m 0 (kWiseSetup n m 0)
              (List.ofFn i) (List.ofFn x))) = y} : Finset _) = Finset.univ := by
        ext i; simp [funext_iff]
      rw [hall, Finset.dens_univ]
      simp
    · by_cases hw0 : max n m = 0
      · have hm0 : m = 0 := by omega
        subst hm0
        refine ⟨fun {T} _ y ↦ ?_⟩
        have hall : ({i : BitString (t * max n 0) |
            T.restrict (fun x ↦
              bitsToBitString 0 (kWiseEval n 0 t (kWiseSetup n 0 t)
                (List.ofFn i) (List.ofFn x))) = y} : Finset _) = Finset.univ := by
          ext i; simp [funext_iff]
        rw [hall, Finset.dens_univ]
        simp
      · by_cases ht1 : t = 1
        · subst ht1
          have hmle : m ≤ 1 * max n m := by omega
          have heq (seed : BitString (1 * max n m)) (x : BitString n) :
              bitsToBitString m (kWiseEval n m 1 (kWiseSetup n m 1)
                (List.ofFn seed) (List.ofFn x)) =
              fun j : Fin m ↦ seed ⟨j.1, lt_of_lt_of_le j.2 hmle⟩ := by
            funext j
            simp only [kWiseEval, hw0, or_false, Nat.one_ne_zero, ↓reduceIte, bitsToBitString_apply]
            have hj : j.1 < 1 * max n m := lt_of_lt_of_le j.2 hmle
            rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_take,
              List.getElem_append_left (by simp), List.getElem_ofFn]
          have hfun : (fun (seed : BitString (1 * max n m)) (x : BitString n) ↦
              bitsToBitString m (kWiseEval n m 1 (kWiseSetup n m 1)
                (List.ofFn seed) (List.ofFn x))) =
              (fun (seed : BitString (1 * max n m)) (_ : BitString n) ↦
                fun j : Fin m ↦ seed ⟨j.1, lt_of_lt_of_le j.2 hmle⟩) := by
            funext s x; exact heq s x
          rw [hfun]
          let π : BitString (1 * max n m) →+ BitString m :=
            { toFun := fun s j ↦ s ⟨j.1, lt_of_lt_of_le j.2 hmle⟩
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl }
          have hπ_surj : Function.Surjective π := fun y ↦
            ⟨fun i ↦ if h : i.1 < m then y ⟨i.1, h⟩ else false, funext fun j ↦ by simp [π, j.2]⟩
          have hid : IsKWiseIndependentHash 1
              (fun (s : BitString (1 * max n m)) (_ : BitString n) ↦ s) := by
            refine ⟨fun {T} hT y ↦ ?_⟩
            rcases Finset.eq_empty_or_nonempty T with rfl | ⟨x₀, hx₀⟩
            · have hall : ({s : BitString (1 * max n m) |
                  (∅ : Finset (BitString n)).restrict (fun _ ↦ s) = y} : Finset _) =
                  Finset.univ := by
                ext s; simp [funext_iff]
              rw [hall, Finset.dens_univ]; simp
            · have hT1 : T = {x₀} := by
                ext x
                simp only [Finset.mem_singleton]
                refine ⟨fun hx ↦ Finset.card_le_one.mp hT x hx x₀ hx₀, fun h ↦ h ▸ hx₀⟩
              have hfilt : ({s : BitString (1 * max n m) |
                  T.restrict (fun _ ↦ s) = y} : Finset _) = {y ⟨x₀, hx₀⟩} := by
                ext s
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  funext_iff, Finset.restrict]
                refine ⟨fun h ↦ h ⟨x₀, hx₀⟩, fun h ⟨x, hx⟩ ↦ ?_⟩
                have : x = x₀ := by rw [hT1] at hx; exact Finset.mem_singleton.mp hx
                subst this; exact h
              rw [hfilt, Finset.dens_singleton, hT1, Finset.card_singleton, pow_one]
          exact hid.comp_surjective_addMonoidHom π hπ_surj
        · have ht2 : 2 ≤ t := by omega
          have hw1 : 1 ≤ max n m := by omega
          obtain ⟨l, hl_eq, hl_len, hl_irr⟩ := exists_findIrreducibleModulus hw1
          have hsetup : kWiseSetup n m t = l ++ [true] := by
            simp [kWiseSetup, ht2, hw1, hl_eq]
          have hfun : (fun (seed : BitString (t * max n m)) (x : BitString n) ↦
              bitsToBitString m (kWiseEval n m t (kWiseSetup n m t)
                (List.ofFn seed) (List.ofFn x))) =
              (fun (seed : BitString (t * max n m)) (x : BitString n) ↦
                bitsToBitString m (polyHashModEval m t (l ++ [true])
                  (List.ofFn seed) (List.ofFn x))) := by
            funext seed x
            simp [kWiseEval, ht0, hw0, ht1, hsetup]
          rw [hfun]
          exact isKWiseIndependentHash_polyHashModEval hl_len (le_max_left n m)
            (le_max_right n m) hl_irr
  · obtain ⟨ov, hov, hfind⟩ := computableInO_findIrreducibleModulus
    let encIn := encPair (encPair encUnary encUnary) encUnary
    have hmax : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ max p.1.1 p.1.2) encIn encUnary := by
      fun_prop
    have hcond : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ decide (2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2))
        encIn encBool := by
      fun_prop
    have hrun_w : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦
        if 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2 then max p.1.1 p.1.2 else 0) encIn encUnary := by
      fun_prop
    obtain ⟨Tw, Sw, hTw, hSw, hwO⟩ := hrun_w.exists_computableInO
    obtain ⟨Tc, Sc, hTc, hSc, hcO⟩ := hcond.exists_computableInO
    have hcomp := hfind.comp hwO
    have hpair := hcO.prod hcomp
    have hpost : ComputableInPolyTime (fun q : Bool × List Bool ↦ if q.1 then q.2 else [])
        (encPair encBool encBits) encBits := by
      fun_prop
    obtain ⟨Tpo, Spo, hTpo, hSpo, hpoO⟩ := hpost.exists_computableInO
    have hfull := hpoO.comp hpair
    have hlen_w : PolyBounded (fun p : (ℕ × ℕ) × ℕ ↦ (encIn p).length)
        (fun p ↦ (encUnary (if 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2
          then max p.1.1 p.1.2 else 0)).length) :=
      hrun_w.polyBounded_length
    obtain ⟨cOut, hOut⟩ := hcomp.length_le
    have hS_mid : PolyBounded (fun p : (ℕ × ℕ) × ℕ ↦ (encIn p).length)
        (fun p ↦ Sw p + ov (if 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2 then max p.1.1 p.1.2 else 0)) :=
      hSw.add (hov.comp hlen_w)
    have hpair_len : PolyBounded (fun p : (ℕ × ℕ) × ℕ ↦ (encIn p).length)
        (fun p ↦ (encPair encBool encBits
          (decide (2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2),
           findIrreducibleModulus (if 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2
             then max p.1.1 p.1.2 else 0))).length) := by
      refine ((PolyBounded.const 3).add ((PolyBounded.const cOut).mul (hS_mid.add (.const 1)))).mono
        fun p ↦ ?_
      simp only [length_encPair, encBool_apply, List.length_singleton]
      have := hOut p
      dsimp only [Function.comp_apply] at this
      omega
    let ovAll : (ℕ × ℕ) × ℕ → ℕ := fun p ↦
      Tc p + Sc p + Tw p + Sw p +
        ov (if 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2 then max p.1.1 p.1.2 else 0) +
        Tpo (decide (2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2),
          findIrreducibleModulus (if 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2 then max p.1.1 p.1.2 else 0)) +
        Spo (decide (2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2),
          findIrreducibleModulus (if 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2 then max p.1.1 p.1.2 else 0)) + 1
    have hovAll : PolyBounded (fun p ↦ (encIn p).length) ovAll :=
      ((((((hTc.add hSc).add hTw).add hSw).add (hov.comp hlen_w)).add
        (hTpo.comp hpair_len)).add (hSpo.comp hpair_len)).add (.const 1)
    have heq_fn : (fun p : (ℕ × ℕ) × ℕ ↦
        if decide (2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2) = true
        then findIrreducibleModulus (if 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2 then max p.1.1 p.1.2 else 0)
        else []) = (fun p : (ℕ × ℕ) × ℕ ↦ kWiseSetup p.1.1 p.1.2 p.2) := by
      funext p
      by_cases h : 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2
      · rw [kWiseSetup, ite_eq_left h, ite_eq_left (decide_eq_true h), ite_eq_left h]
      · rw [kWiseSetup, ite_eq_right (by simpa [decide_eq_true_eq] using h), ite_eq_right h]
    refine ⟨ovAll, hovAll,
      (hfull.of_enc_eq fun p ↦ congrArg encBits (congrFun heq_fn p).symm).mono_le
        (fun p ↦ ?_) (fun p ↦ ?_)⟩
    · dsimp only [Function.comp_apply, ovAll]
      have hexp : 2 ^ (2 * (if 2 ≤ p.2 ∧ 1 ≤ max p.1.1 p.1.2 then max p.1.1 p.1.2 else 0)) ≤
          2 ^ (p.2 * max p.1.1 p.1.2) := by
        split_ifs with h
        · exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h.1)
        · exact Nat.one_le_two_pow
      have h1le : 1 ≤ 2 ^ (p.2 * max p.1.1 p.1.2) + 1 := Nat.le_add_left 1 _
      nlinarith
    · dsimp only [Function.comp_apply, ovAll]
      omega

end Papers.arxiv_2309_11019
