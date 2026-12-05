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

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.GenericRAM.Native.BooleanSearch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.StatisticalDistance
public import Papers.arxiv_2309_11019.Defs
public import Papers.arxiv_2309_11019.KWiseHashEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_11019.ExistentialExtractors

/-!
# Section 4.3 (Part 2a): Executable Algorithm 1 (`algo:t-wise-independent-extractor`)

This module formalizes Algorithm 1 of arXiv:2309.11019 (`sections/constructions.tex:325-348`) as a
genuine executable search over the `t`-wise independent hash family from Lemma 4.11
(`KWiseHashEval`) using two nested streaming `BooleanSearch` passes, together with exact soundness,
completeness, and MultiTape Turing machine `ComputableInO` time/space bounds.

## Main definitions

* `AlgoParams`, `encAlgoParams`: parameter tuple `(((d, ℓ), (n₀, k₀)), ((r, q), t))` and its unary
  encoding.
* `monomialMasks`, `evalMonomialMask`, `evalPolyCoord`, `evalPolyMapBits`: executable enumeration
  and evaluation of all binary degree-`≤ d` polynomial maps `𝔽₂^ℓ → 𝔽₂^{n₀}`.
* `isBadPolyMap`, `hasBadPolyMap`, `algo1Search`: exact integer-arithmetic verifier and two-level
  streaming search implementing Algorithm 1.

## Main results

* `length_monomialMasks`: `(monomialMasks ℓ d).length = #{S : Finset (Fin ℓ) | #S ≤ d}`.
* `isBinaryPolySourceWithInputs_iff_exists_evalPolyMapBits`: exact correspondence between
  bit-encoded coefficient vectors of length `n₀ * (monomialMasks ℓ d).length` and degree-`≤ d`
  binary polynomial sources on `ℓ` inputs.
* `isBadPolyMap_eq_true_iff`: exact equivalence between `isBadPolyMap` and the mathematical
  condition `k₀ ≤ minEntropy Y ∧ 2 ^ (-q) < dist (Y.map f) U_r`.
* `algo1Search_sound`, `algo1Search_complete`: soundness and completeness of Algorithm 1.
* `computableInO_algo1Search`: MultiTapeTM time `(2 ^ (t * max n₀ r) + 1) * (2 ^ (n₀ * M_eff) + 1)
  * poly` and polynomial workspace certificate for Algorithm 1.
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.GenericRAM Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped Finset ENNReal

/-! ### Parameter tuple and executable primitives -/

/-- Parameter tuple `(((d, ℓ), (n₀, k₀)), ((r, q), t))` for Algorithm 1: polynomial degree `d`,
input length `ℓ`, source output length `n₀`, min-entropy threshold `k₀`, extractor output length
`r`, error exponent `q` (target error `2 ^ (-q)`), and `t`-wise independence parameter `t`. -/
abbrev AlgoParams := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)

/-- Unary encoding of `AlgoParams`. -/
abbrev encAlgoParams : AlgoParams ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair (encPair encUnary encUnary) encUnary)

/-- Executable equality test on bit lists of arbitrary length. -/
@[expose] def bitsEq (u v : List Bool) : Bool :=
  decide (u.length = v.length) &&
    (List.range u.length).all fun i ↦ u.getD i false == v.getD i false

theorem bitsEq_eq_true_iff (u v : List Bool) : bitsEq u v = true ↔ u = v := by
  unfold bitsEq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    refine List.ext_getElem hlen fun i hi hi' ↦ ?_
    have h := hall i hi
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
  · rintro rfl
    exact ⟨rfl, fun _ _ ↦ rfl⟩

theorem computableInPolyTime_bitsEq :
    ComputableInPolyTime (fun p : List Bool × List Bool ↦ bitsEq p.1 p.2)
      (encPair encBits encBits) encBool := by
  unfold bitsEq
  fun_prop

/-- Absolute difference `|a - b|` in `ℕ`. -/
@[expose] def natAbsDiff (a b : ℕ) : ℕ :=
  (a - b) + (b - a)

theorem natAbsDiff_cast (a b : ℕ) : (natAbsDiff a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold natAbsDiff
  rcases le_total a b with h | h
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le h
    have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [h1, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have h1 : b - a = 0 := Nat.sub_eq_zero_of_le h
    have hle : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    rw [h1, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

theorem natAbsDiff_le_add (a b : ℕ) : natAbsDiff a b ≤ a + b := by
  unfold natAbsDiff; omega

theorem computableInPolyTime_natAbsDiff :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ natAbsDiff p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold natAbsDiff
  fun_prop

/-- All `ℓ`-bit indicator masks of weight at most `d`, enumerating all degree-`≤ d` multilinear
monomials on `ℓ` binary variables. -/
@[expose] def monomialMasks (ℓ d : ℕ) : List (List Bool) :=
  (enumList ℓ).filter fun m ↦ decide (m.count true ≤ d)

theorem length_monomialMasks (ℓ d : ℕ) :
    (monomialMasks ℓ d).length = #{S : Finset (Fin ℓ) | #S ≤ d} := by
  unfold monomialMasks
  rw [← List.countP_eq_length_filter, countP_enumList]
  let φ : BitString ℓ ≃ Finset (Fin ℓ) :=
    { toFun := fun w ↦ Finset.univ.filter fun i : Fin ℓ ↦ w i = true
      invFun := fun S i ↦ decide (i ∈ S)
      left_inv := fun w ↦ funext fun i ↦ by cases h : w i <;> simp [h]
      right_inv := fun S ↦ by ext i; simp }
  have hcount (w : BitString ℓ) : (List.ofFn w).count true = #(φ w) := by
    rw [List.count_eq_countP, List.countP_ofFn]
    simp [φ]
  refine Finset.card_bij (fun w _ ↦ φ w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hw ⊢
    rwa [← hcount w]
  · intro w₁ _ w₂ _ h
    exact φ.injective h
  · intro S hS
    refine ⟨φ.symm S, ?_, φ.apply_symm_apply S⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hS ⊢
    rwa [hcount, φ.apply_symm_apply]

/-- Capping the degree at `ℓ` does not change `monomialMasks ℓ d`. -/
theorem monomialMasks_min_eq (ℓ d : ℕ) : monomialMasks ℓ (min d ℓ) = monomialMasks ℓ d := by
  unfold monomialMasks
  refine List.filter_congr fun m hm ↦ ?_
  have hlen : m.length = ℓ := length_of_mem_enumList hm
  have hcnt : m.count true ≤ ℓ := List.count_le_length.trans_eq hlen
  simp only [decide_eq_decide]
  omega

/-- Computing `monomialMasks (f a) (g a)` is polynomial-time whenever `2 ^ f a` is polynomially
bounded in the encoded input length. -/
theorem computableInPolyTime_monomialMasks_of_polyBounded {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hpow : PolyBounded (fun a ↦ (enc a).length) (fun a ↦ 2 ^ f a)) :
    ComputableInPolyTime (fun a ↦ monomialMasks (f a) (g a)) enc (encList encBits) := by
  have hxs := ComputableInPolyTime.bitsEnumList_of_polyBounded hf hpow
  have htest : ComputableInPolyTime (fun q : ℕ × List Bool ↦ decide (q.2.count true ≤ q.1))
      (encPair encUnary encBits) encBool := by fun_prop
  exact (ComputableInPolyTime.filterWith htest hg hxs).of_enc_eq fun _ ↦ rfl

/-- Evaluate the binary monomial with indicator mask `mask` at input bit list `x`:
returns `true` iff every coordinate `i` with `mask[i] = true` has `x[i] = true`. -/
@[expose] def evalMonomialMask (mask x : List Bool) : Bool :=
  (List.range mask.length).all fun i ↦ !(mask.getD i false) || x.getD i false

theorem computableInPolyTime_evalMonomialMask :
    ComputableInPolyTime (fun p : List Bool × List Bool ↦ evalMonomialMask p.1 p.2)
      (encPair encBits encBits) encBool := by
  unfold evalMonomialMask
  fun_prop

/-- Evaluate a single degree-`≤ d` binary polynomial given by coefficient bits `row` over `masks`
at input bits `x`. -/
@[expose] def evalPolyCoord (masks : List (List Bool)) (row x : List Bool) : Bool :=
  ((List.range masks.length).countP fun j ↦
    row.getD j false && evalMonomialMask (masks.getD j []) x) % 2 == 1

theorem computableInPolyTime_evalPolyCoord :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × List Bool ↦ evalPolyCoord p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) encBits) encBits) encBool := by
  have harg : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × List Bool) × ℕ ↦
        (q.1.1.1.getD q.2 [], q.1.2))
      (encPair (encPair (encPair (encList encBits) encBits) encBits) encUnary)
      (encPair encBits encBits) := by
    fun_prop
  have hmon : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × List Bool) × ℕ ↦
        evalMonomialMask (q.1.1.1.getD q.2 []) q.1.2)
      (encPair (encPair (encPair (encList encBits) encBits) encBits) encUnary) encBool :=
    computableInPolyTime_evalMonomialMask.comp harg
  unfold evalPolyCoord
  fun_prop

/-- Evaluate a degree-`≤ d` binary polynomial map `𝔽₂^ℓ → 𝔽₂^{n₀}` given by `n₀ * masks.length`
coefficient bits `coeffBits` at input bits `x`. -/
@[expose] def evalPolyMapBits (masks : List (List Bool)) (n₀ : ℕ) (coeffBits x : List Bool) :
    List Bool :=
  (List.range n₀).map fun c ↦ evalPolyCoord masks (listRow masks.length c coeffBits) x

theorem length_evalPolyMapBits (masks : List (List Bool)) (n₀ : ℕ) (coeffBits x : List Bool) :
    (evalPolyMapBits masks n₀ coeffBits x).length = n₀ := by
  simp [evalPolyMapBits]

theorem computableInPolyTime_evalPolyMapBits :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × ℕ) × List Bool) × List Bool ↦
        evalPolyMapBits p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encBits) encUnary) encBits) encBits) encBits := by
  have hp1 := ComputableInPolyTime.fst (encPair (encPair (encList encBits) encUnary) encBits)
    encBits
  have hp2 := ComputableInPolyTime.snd (encPair (encPair (encList encBits) encUnary) encBits)
    encBits
  have hp11 := (ComputableInPolyTime.fst (encPair (encList encBits) encUnary) encBits).comp hp1
  have hmasks := (ComputableInPolyTime.fst (encList encBits) encUnary).comp hp11
  have hn₀ := (ComputableInPolyTime.snd (encList encBits) encUnary).comp hp11
  have hcoeff := (ComputableInPolyTime.snd (encPair (encList encBits) encUnary) encBits).comp hp1
  have hcoord : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × List Bool) × List Bool) × ℕ ↦
        evalPolyCoord q.1.1.1.1 (listRow q.1.1.1.1.length q.2 q.1.1.2) q.1.2)
      (encPair (encPair (encPair (encPair (encList encBits) encUnary) encBits) encBits) encUnary)
      encBool := by
    have hq1 := ComputableInPolyTime.fst
      (encPair (encPair (encPair (encList encBits) encUnary) encBits) encBits) encUnary
    have hq2 := ComputableInPolyTime.snd
      (encPair (encPair (encPair (encList encBits) encUnary) encBits) encBits) encUnary
    have hm := hmasks.comp hq1
    have hc := hcoeff.comp hq1
    have hx := hp2.comp hq1
    have hmlen := (ComputableInPolyTime.length (enc := encBits)).comp hm
    have hrow := ComputableInPolyTime.bitsRowWithInput hmlen hq2 hc
    exact (computableInPolyTime_evalPolyCoord.comp ((hm.prod hrow).prod hx)).of_enc_eq fun _ ↦ rfl
  unfold evalPolyMapBits
  exact ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hn₀) hcoord

/-! ### Exact correspondence between `evalPolyMap` and `IsBinaryPolySourceWithInputs` -/

/-- Set of coordinates selected by a length-`ℓ` indicator mask. -/
private def maskToFinset (ℓ : ℕ) (m : List Bool) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i : Fin ℓ ↦ m.getD i.1 false = true

private theorem evalMonomialMask_eq_monomial {ℓ : ℕ} {m : List Bool} (hm : m.length = ℓ)
    (x : BitString ℓ) :
    bitVal (ZMod 2) (evalMonomialMask m (List.ofFn x)) =
      monomial (ZMod 2) (maskToFinset ℓ m) x := by
  rw [monomial_apply]
  have hiff : evalMonomialMask m (List.ofFn x) = true ↔ ∀ i ∈ maskToFinset ℓ m, x i = true := by
    simp only [evalMonomialMask, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, hm]
    constructor
    · intro h i hi
      rcases h i.1 i.2 with hf | ht
      · exact absurd (hf.symm.trans hi) Bool.false_ne_true
      · rwa [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_ofFn] at ht
    · intro h i hi
      by_cases hm_i : m.getD i false = true
      · right
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
        exact h ⟨i, hi⟩ hm_i
      · left
        exact Bool.eq_false_iff.mpr hm_i
  by_cases h : evalMonomialMask m (List.ofFn x) = true
  · rw [h, ite_eq_left (hiff.mp h)]; rfl
  · have hfalse : evalMonomialMask m (List.ofFn x) = false := Bool.eq_false_iff.mpr h
    rw [hfalse, ite_eq_right (fun hall ↦ h (hiff.mpr hall))]; rfl

private theorem bitEquiv_symm_evalPolyCoord {ℓ d : ℕ} (row : List Bool) (x : BitString ℓ) :
    bitEquiv.symm (evalPolyCoord (monomialMasks ℓ d) row (List.ofFn x)) =
      ∑ j : Fin (monomialMasks ℓ d).length,
        bitVal (ZMod 2) (row.getD j.1 false) *
          monomial (ZMod 2) (maskToFinset ℓ ((monomialMasks ℓ d)[j.1])) x := by
  set masks := monomialMasks ℓ d
  have hlen_m (j : Fin masks.length) : masks[j.1].length = ℓ := by
    have hmem : masks[j.1] ∈ enumList ℓ :=
      (List.mem_filter.mp (List.getElem_mem j.2)).1
    exact length_of_mem_enumList hmem
  have hsum_nat : (∑ j : Fin masks.length,
        bitVal (ZMod 2) (row.getD j.1 false) *
          monomial (ZMod 2) (maskToFinset ℓ masks[j.1]) x) =
      (((List.range masks.length).countP fun j ↦
        row.getD j false && evalMonomialMask (masks.getD j []) (List.ofFn x)) : ZMod 2) := by
    have hcount_eq : ((List.range masks.length).countP fun j ↦
        row.getD j false && evalMonomialMask (masks.getD j []) (List.ofFn x)) =
        ∑ j : Fin masks.length,
          if (row.getD j.1 false && evalMonomialMask (masks.getD j.1 []) (List.ofFn x)) = true
          then 1 else 0 := by
      have h1 : (Finset.univ.filter fun j : Fin masks.length ↦
          (row.getD j.1 false && evalMonomialMask (masks.getD j.1 []) (List.ofFn x)) = true).card =
          (List.finRange masks.length).countP (fun j : Fin masks.length ↦
            row.getD j.1 false && evalMonomialMask (masks.getD j.1 []) (List.ofFn x)) := by
        have hall : (List.finRange masks.length).toFinset = Finset.univ := by ext j; simp
        simpa [hall] using (List.nodup_finRange masks.length).card_eq_countP
          (P := fun j : Fin masks.length ↦
            row.getD j.1 false && evalMonomialMask (masks.getD j.1 []) (List.ofFn x))
      have hmap : List.range masks.length = (List.finRange masks.length).map Fin.val := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [hmap, List.countP_map]
      change List.countP (fun j : Fin masks.length ↦
          row.getD j.1 false && evalMonomialMask (masks.getD j.1 []) (List.ofFn x))
          (List.finRange masks.length) = _
      rw [← h1, Finset.sum_boole]
      simp
    rw [hcount_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.getD_eq_getElem _ _ j.2, ← evalMonomialMask_eq_monomial (hlen_m j)]
    cases row.getD j.1 false <;> cases evalMonomialMask masks[j.1] (List.ofFn x) <;> decide
  rw [hsum_nat, evalPolyCoord]
  set c := (List.range masks.length).countP fun j ↦
    row.getD j false && evalMonomialMask (masks.getD j []) (List.ofFn x)
  have hc : (c : ZMod 2) = ((c % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq c 2).symm
  rw [hc]
  rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-- Exact correspondence between bit-encoded coefficient vectors of length
`n₀ * (monomialMasks ℓ d).length` and degree-`≤ d` binary polynomial sources on `ℓ` inputs. -/
theorem isBinaryPolySourceWithInputs_iff_exists_evalPolyMapBits {ℓ n₀ d : ℕ}
    (Y : PMF (BitString n₀)) :
    IsBinaryPolySourceWithInputs d ℓ Y ↔
      ∃ coeffBits : List Bool, coeffBits.length = n₀ * (monomialMasks ℓ d).length ∧
        Y = (PMF.uniformOfFintype (BitString ℓ)).map fun x ↦
          bitsToBitString n₀ (evalPolyMapBits (monomialMasks ℓ d) n₀ coeffBits (List.ofFn x)) := by
  classical
  set masks := monomialMasks ℓ d
  rw [isBinaryPolySourceWithInputs_iff_lowDegree]
  constructor
  · rintro ⟨f, hlow, rfl⟩
    -- Express each coordinate `c` as a `ZMod 2`-linear combination of `monomial (ZMod 2) S`
    -- for `#S ≤ d`, then read off coefficients in `masks` order.
    have hcoord_ex : ∀ c : Fin n₀, ∃ row : List Bool, row.length = masks.length ∧
        ∀ x : BitString ℓ,
          evalPolyCoord masks row (List.ofFn x) = f x c := by
      intro c
      have hc : (fun x ↦ bitEquiv.symm (f x c)) ∈
          Submodule.span (ZMod 2) (monomial (ZMod 2) '' {S : Finset (Fin ℓ) | #S ≤ d}) := hlow c
      rw [Finsupp.mem_span_image_iff_linearCombination] at hc
      obtain ⟨g, hg_supp, hg_eq⟩ := hc
      let row : List Bool := (List.range masks.length).map fun j ↦
        bitEquiv (g (maskToFinset ℓ (masks.getD j [])))
      refine ⟨row, by simp [row], fun x ↦ ?_⟩
      apply bitEquiv.symm.injective
      rw [bitEquiv_symm_evalPolyCoord]
      have hval := congrFun hg_eq x
      rw [← hval, Finsupp.linearCombination_apply]
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      -- Bijection between `Fin masks.length` and `{S : Finset (Fin ℓ) | #S ≤ d}`.
      have hnodup : masks.Nodup :=
        ((nodup_enum ℓ).map List.ofFn_injective).filter _
      have hbij_mem (j : Fin masks.length) : #(maskToFinset ℓ masks[j.1]) ≤ d := by
        have hmem := List.mem_filter.mp (List.getElem_mem j.2)
        have hlen := length_of_mem_enumList hmem.1
        have hcnt : masks[j.1].count true ≤ d := decide_eq_true_eq.mp hmem.2
        have heq_c : #(maskToFinset ℓ masks[j.1]) = masks[j.1].count true := by
          have hw : masks[j.1] = List.ofFn (bitsToBitString ℓ masks[j.1]) := by
            refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
              simp only [List.getElem_ofFn, bitsToBitString_apply]
              exact (List.getD_eq_getElem _ _ hi).symm
          rw [hw, List.count_eq_countP, List.countP_ofFn]
          simp [maskToFinset, bitsToBitString_apply]
        omega
      have hsum_supp :
          ∑ S ∈ g.support, g S * monomial (ZMod 2) S x =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) ↦ #S ≤ d),
            g S * monomial (ZMod 2) S x := by
        refine Finset.sum_subset (fun S hS ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ S, hg_supp hS⟩) fun S _ hnot ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
      rw [hsum_supp]
      refine (Finset.sum_bij (fun (j : Fin masks.length) _ ↦ maskToFinset ℓ masks[j.1])
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbij_mem j⟩)
        (fun j₁ _ j₂ _ hEq ↦ ?_) (fun S hS ↦ ?_) (fun j _ ↦ ?_))
      · have hlen1 : masks[j₁.1].length = ℓ :=
          length_of_mem_enumList (List.mem_filter.mp (List.getElem_mem j₁.2)).1
        have hlen2 : masks[j₂.1].length = ℓ :=
          length_of_mem_enumList (List.mem_filter.mp (List.getElem_mem j₂.2)).1
        have hlist : masks[j₁.1] = masks[j₂.1] := by
          refine List.ext_getElem (hlen1.trans hlen2.symm) fun i hi₁ hi₂ ↦ ?_
          have hmem_iff := Finset.ext_iff.mp hEq ⟨i, hlen1 ▸ hi₁⟩
          simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hmem_iff
          cases h1 : masks[j₁.1][i] <;> cases h2 : masks[j₂.1][i] <;> simp_all
        exact List.nodup_iff_injective_getElem.mp hnodup hlist
      · have hSd : #S ≤ d := (Finset.mem_filter.mp hS).2
        let w : BitString ℓ := fun i ↦ decide (i ∈ S)
        have hw_mem : List.ofFn w ∈ masks := by
          refine List.mem_filter.mpr ⟨mem_enumList.mpr (by simp), decide_eq_true ?_⟩
          have hcnt : (List.ofFn w).count true = #S := by
            rw [List.count_eq_countP, List.countP_ofFn]
            have hfilt : (Finset.univ.filter fun i : Fin ℓ ↦ (w i == true) = true) = S := by
              ext i; simp [w]
            rw [hfilt]
          omega
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hw_mem
        refine ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
        ext i
        simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, hjeq]
        rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_ofFn]
        simp [w]
      · have hj_lt : j.1 < masks.length := j.2
        have hrow_j : row.getD j.1 false = bitEquiv (g (maskToFinset ℓ masks[j.1])) := by
          rw [List.getD_eq_getElem _ _ (by
            simp only [row, List.length_map, List.length_range]; exact hj_lt)]
          simp only [row, List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ hj_lt]
        rw [hrow_j, ← bitEquiv_symm_apply, RingEquiv.symm_apply_apply]
    choose rows hrows_len hrows_eq using hcoord_ex
    let coeffBits : List Bool := (List.finRange n₀).flatMap rows
    have hcoeff_len : coeffBits.length = n₀ * masks.length := by
      simp [coeffBits, List.length_flatMap, hrows_len]
    refine ⟨coeffBits, hcoeff_len, ?_⟩
    congr 1
    funext x
    funext c
    simp only [bitsToBitString_apply, evalPolyMapBits]
    rw [List.getD_eq_getElem _ _ (by simp [c.2]), List.getElem_map, List.getElem_range]
    have hrow_slice : listRow masks.length c.1 coeffBits = rows c := by
      refine List.ext_getElem (by simp [listRow, hrows_len]) fun j hj₁ hj₂ ↦ ?_
      simp only [listRow, List.length_take] at hj₁
      have hj : j < masks.length := by omega
      simp only [listRow, List.getElem_take]
      rw [List.getElem_append_left (by
          simp only [List.length_drop, hcoeff_len]
          have hlt : c.1 * masks.length + j < n₀ * masks.length := by
            have h1 : (c.1 + 1) * masks.length ≤ n₀ * masks.length :=
              Nat.mul_le_mul_right _ c.2
            linarith
          omega), List.getElem_drop]
      -- Retrieve element `c.1 * masks.length + j` from `(List.finRange n₀).flatMap rows`.
      have hflat : ∀ (k : ℕ) (l : List (Fin n₀)) (idx : ℕ) (hidx : idx < l.length)
          (hpos : idx * masks.length + j < (l.flatMap rows).length),
          (l.flatMap rows)[idx * masks.length + j]'hpos =
            (rows (l[idx]'hidx))[j]'(by rw [hrows_len]; exact hj) := by
        intro _ l
        induction l with
        | nil => intro idx hidx; simp at hidx
        | cons a t ih =>
          intro idx hidx hpos
          cases idx with
          | zero =>
            simp only [zero_mul, zero_add, List.flatMap_cons, List.getElem_cons_zero]
            rw [List.getElem_append_left (by rw [hrows_len]; exact hj)]
          | succ idx' =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hge : (rows a).length ≤ (idx' + 1) * masks.length + j := by
              rw [hrows_len]; nlinarith
            rw [List.getElem_append_right hge]
            have hsub : (idx' + 1) * masks.length + j - (rows a).length =
                idx' * masks.length + j := by
              rw [hrows_len]; ring_nf; omega
            have hpos' : idx' * masks.length + j < (t.flatMap rows).length := by
              simp only [List.flatMap_cons, List.length_append] at hpos; omega
            have hih := ih idx' (by simpa using hidx) hpos'
            simpa only [hsub] using hih
      have hres := hflat 0 (List.finRange n₀) c.1 (by simp [c.2])
        (by simp only [coeffBits] at *; rw [hcoeff_len]; nlinarith [c.2])
      simpa [coeffBits] using hres
    rw [hrow_slice]
    exact (hrows_eq c x).symm
  · rintro ⟨coeffBits, _, rfl⟩
    refine ⟨fun x ↦ bitsToBitString n₀ (evalPolyMapBits masks n₀ coeffBits (List.ofFn x)),
      fun c ↦ ?_, rfl⟩
    have heq : (fun x : BitString ℓ ↦
        bitEquiv.symm (bitsToBitString n₀ (evalPolyMapBits masks n₀ coeffBits (List.ofFn x)) c)) =
        fun x ↦ ∑ j : Fin masks.length,
          bitVal (ZMod 2) ((listRow masks.length c.1 coeffBits).getD j.1 false) *
            monomial (ZMod 2) (maskToFinset ℓ masks[j.1]) x := by
      funext x
      simp only [bitsToBitString_apply, evalPolyMapBits]
      rw [List.getD_eq_getElem _ _ (by simp [c.2]), List.getElem_map, List.getElem_range]
      exact bitEquiv_symm_evalPolyCoord _ x
    rw [heq]
    have hsum : (fun x : BitString ℓ ↦ ∑ j : Fin masks.length,
        bitVal (ZMod 2) ((listRow masks.length c.1 coeffBits).getD j.1 false) *
          monomial (ZMod 2) (maskToFinset ℓ masks[j.1]) x) =
        ∑ j : Fin masks.length,
          bitVal (ZMod 2) ((listRow masks.length c.1 coeffBits).getD j.1 false) •
            monomial (ZMod 2) (maskToFinset ℓ masks[j.1]) := by
      funext x; simp [Finset.sum_apply, smul_eq_mul]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (monomial_mem_lowDegree ?_)
    have hmem := List.mem_filter.mp (List.getElem_mem j.2)
    have hlen := length_of_mem_enumList hmem.1
    have hcnt : masks[j.1].count true ≤ d := decide_eq_true_eq.mp hmem.2
    have heq_c : #(maskToFinset ℓ masks[j.1]) = masks[j.1].count true := by
      have hw : masks[j.1] = List.ofFn (bitsToBitString ℓ masks[j.1]) := by
        refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
          simp only [List.getElem_ofFn, bitsToBitString_apply]
          exact (List.getD_eq_getElem _ _ hi).symm
      rw [hw, List.count_eq_countP, List.countP_ofFn]
      simp [maskToFinset, bitsToBitString_apply]
    omega

/-! ### Exact integer verifier `isBadPolyMap` and its `ComputableInPolyTime` certificate -/

/-- Scaled `L¹` distance sum `∑_{z ∈ rs} |rsLen * count(zs, z) - xsLen|`. -/
@[expose] def l1Scaled (xsLen rsLen : ℕ) (rs zs : List (List Bool)) : ℕ :=
  rs.foldl (fun acc z ↦ acc + natAbsDiff (rsLen * zs.countP (bitsEq z)) xsLen) 0

private theorem l1Scaled_eq_sum (xsLen rsLen : ℕ) (rs zs : List (List Bool)) :
    l1Scaled xsLen rsLen rs zs =
      (rs.map fun z ↦ natAbsDiff (rsLen * zs.countP (bitsEq z)) xsLen).sum := by
  have hgen (l : List (List Bool)) (init : ℕ) :
      l.foldl (fun acc z ↦ acc + natAbsDiff (rsLen * zs.countP (bitsEq z)) xsLen) init =
        init + (l.map fun z ↦ natAbsDiff (rsLen * zs.countP (bitsEq z)) xsLen).sum := by
    induction l generalizing init with
    | nil => simp
    | cons z l ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]
  unfold l1Scaled
  simpa using hgen rs 0

theorem computableInPolyTime_l1Scaled :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List Bool)) × List (List Bool) ↦
        l1Scaled p.1.1.1 p.1.1.2 p.2 p.1.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encBits)) (encList encBits))
      encUnary := by
  let encP := encPair (encPair encUnary encUnary) (encList encBits)
  let encIn := encPair encP (encList encBits)
  let step : ((ℕ × ℕ) × List (List Bool)) → ℕ → List Bool → ℕ :=
    fun par acc z ↦ acc + natAbsDiff (par.1.2 * par.2.countP (bitsEq z)) par.1.1
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List (List Bool)) × ℕ) × List Bool ↦ step q.1.1 q.1.2 q.2)
      (encPair (encPair encP encUnary) encBits) encUnary := by
    have hcnt : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List (List Bool)) × ℕ) × List Bool ↦
          q.1.1.2.countP (bitsEq q.2))
        (encPair (encPair encP encUnary) encBits) encUnary := by
      refine ComputableInPolyTime.countPWithInput (by fun_prop) ?_
      have harg : ComputableInPolyTime
          (fun p : ((((ℕ × ℕ) × List (List Bool)) × ℕ) × List Bool) × List Bool ↦
            (p.1.2, p.2))
          (encPair (encPair (encPair encP encUnary) encBits) encBits)
          (encPair encBits encBits) := by
        fun_prop
      exact computableInPolyTime_bitsEq.comp harg
    have hdiff_arg : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List (List Bool)) × ℕ) × List Bool ↦
          (q.1.1.1.2 * q.1.1.2.countP (bitsEq q.2), q.1.1.1.1))
        (encPair (encPair encP encUnary) encBits) (encPair encUnary encUnary) := by
      fun_prop
    have hdiff : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List (List Bool)) × ℕ) × List Bool ↦
          natAbsDiff (q.1.1.1.2 * q.1.1.2.countP (bitsEq q.2)) q.1.1.1.1)
        (encPair (encPair encP encUnary) encBits) encUnary :=
      computableInPolyTime_natAbsDiff.comp hdiff_arg
    dsimp only [step]
    fun_prop
  have hB : PolyBounded (fun p : ((ℕ × ℕ) × List (List Bool)) × List (List Bool) ↦ (encIn p).length)
      (fun p ↦ p.2.length * (p.1.1.2 * p.1.2.length + p.1.1.1)) := by
    have hr : PolyBounded (fun p ↦ (encIn p).length)
        (fun p : ((ℕ × ℕ) × List (List Bool)) × List (List Bool) ↦ p.2.length) :=
      ((ComputableInPolyTime.length (enc := encBits)).comp
        (ComputableInPolyTime.snd encP (encList encBits))).polyBounded
    have hz : PolyBounded (fun p ↦ (encIn p).length)
        (fun p : ((ℕ × ℕ) × List (List Bool)) × List (List Bool) ↦ p.1.2.length) :=
      ((ComputableInPolyTime.length (enc := encBits)).comp
        ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encBits)).comp
          (ComputableInPolyTime.fst encP (encList encBits)))).polyBounded
    have h1 : PolyBounded (fun p ↦ (encIn p).length)
        (fun p : ((ℕ × ℕ) × List (List Bool)) × List (List Bool) ↦ p.1.1.1) :=
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encBits)).comp
          (ComputableInPolyTime.fst encP (encList encBits)))).polyBounded
    have h2 : PolyBounded (fun p ↦ (encIn p).length)
        (fun p : ((ℕ × ℕ) × List (List Bool)) × List (List Bool) ↦ p.1.1.2) :=
      ((ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encBits)).comp
          (ComputableInPolyTime.fst encP (encList encBits)))).polyBounded
    exact hr.mul ((h2.mul hz).add h1)
  refine ComputableInPolyTime.foldlWith (encA := encBits) (encB := encUnary)
    (encL := encList encBits) (encP := encP)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ ↦ 0) (step := step)
    (ComputableInPolyTime.fst encP (encList encBits))
    (ComputableInPolyTime.snd encP (encList encBits))
    (ComputableInPolyTime.const 0) hstep hB fun p i _ ↦ ?_
  simp only [encUnary_apply, List.length_replicate]
  change l1Scaled p.1.1.1 p.1.1.2 (p.2.take i) p.1.2 ≤ _
  rw [l1Scaled_eq_sum]
  have hle_sum (l : List (List Bool)) :
      (l.map fun z ↦ natAbsDiff (p.1.1.2 * p.1.2.countP (bitsEq z)) p.1.1.1).sum ≤
        l.length * (p.1.1.2 * p.1.2.length + p.1.1.1) := by
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hcnt_le : p.1.2.countP (bitsEq z) ≤ p.1.2.length := List.countP_le_length
      have hstep_le : natAbsDiff (p.1.1.2 * p.1.2.countP (bitsEq z)) p.1.1.1 ≤
          p.1.1.2 * p.1.2.length + p.1.1.1 :=
        (natAbsDiff_le_add _ _).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcnt_le) _)
      omega
  exact (hle_sum (p.2.take i)).trans
    (Nat.mul_le_mul_right _ (by simp only [List.length_take]; exact Nat.min_le_right i p.2.length))

/-- Effective input length capped by `Nat.log 2 (max N 1)` so `2 ^ effLen ℓ N ≤ N + 1` holds
unconditionally (hence `enumList (effLen ℓ N)` is polynomial-time in unary `N`). -/
@[expose] def effLen (ℓ N : ℕ) : ℕ :=
  min ℓ (Nat.log 2 (max N 1))

theorem effLen_eq_of_pow_le {ℓ N : ℕ} (h : 2 ^ ℓ ≤ N) : effLen ℓ N = ℓ := by
  unfold effLen
  exact Nat.min_eq_left (Nat.le_log_of_pow_le (by decide) (h.trans (le_max_left N 1)))

theorem two_pow_effLen_le (ℓ N : ℕ) : 2 ^ effLen ℓ N ≤ N + 1 := by
  have h1 : 2 ^ effLen ℓ N ≤ 2 ^ Nat.log 2 (max N 1) :=
    Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _)
  have h2 : 2 ^ Nat.log 2 (max N 1) ≤ max N 1 :=
    Nat.pow_log_le_self 2 (by omega)
  omega

/-- Polynomial-time computability of `effLen`. -/
theorem computableInPolyTime_effLen :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ effLen p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold effLen
  have hℓ := ComputableInPolyTime.fst encUnary encUnary
  have hN := ComputableInPolyTime.snd encUnary encUnary
  exact ComputableInPolyTime.unary_min.comp
    (hℓ.prod (ComputableInPolyTime.unary_log_two.comp
      (ComputableInPolyTime.unary_max.comp (hN.prod (ComputableInPolyTime.const 1)))))

/-- Context for the inner polynomial-source search of Algorithm 1:
`(((params, N), setup), seed)`. -/
abbrev InnerCtx := ((AlgoParams × ℕ) × List Bool) × List Bool

/-- Encoding of `InnerCtx`. -/
abbrev encInnerCtx : InnerCtx ↪ List Bool :=
  encPair (encPair (encPair encAlgoParams encUnary) encBits) encBits

/-- Inner test of Algorithm 1: checks whether the degree-`≤ d` polynomial map encoded by `coeffBits`
produces a distribution `Y` over `𝔽₂^{n₀}` with `H_∞(Y) ≥ k₀` on which `kWiseEval n₀ r t setup seed`
has statistical distance strictly greater than `2 ^ (-q)` from `U_r`. -/
@[expose] def isBadPolyMap (q : InnerCtx × List Bool) : Bool :=
  let p := q.1.1.1.1
  let N := q.1.1.1.2
  let setup := q.1.1.2
  let seed := q.1.2
  let coeffBits := q.2
  let d := p.1.1.1
  let ℓ := effLen p.1.1.2 N
  let n₀ := p.1.2.1
  let k₀ := min p.1.2.2 ℓ
  let r := min p.2.1.1 ℓ
  let qExp := min p.2.1.2 ℓ
  let t := p.2.2
  let xs := enumList ℓ
  let masks := monomialMasks ℓ d
  let ys := xs.map (evalPolyMapBits masks n₀ coeffBits)
  let kPow := (enumList k₀).length
  let hasMinH := ys.all fun y ↦ decide (ys.countP (bitsEq y) * kPow ≤ xs.length)
  let rs := enumList r
  let qPow := (enumList qExp).length
  let zs := ys.map (kWiseEval n₀ r t setup seed)
  let l1 := l1Scaled xs.length rs.length rs zs
  hasMinH && decide (2 * xs.length * rs.length < qPow * l1)

theorem computableInPolyTime_isBadPolyMap :
    ComputableInPolyTime isBadPolyMap (BooleanSearch.encTestInput encInnerCtx) encBool := by
  have hconv : ComputableInPolyTime (fun q : InnerCtx × List Bool ↦ q)
      (BooleanSearch.encTestInput encInnerCtx) (encPair encInnerCtx encBits) :=
    (ComputableInPolyTime.fst encInnerCtx (encList encBool)).prod
      (ComputableInPolyTime.listToBits.comp
        (ComputableInPolyTime.snd encInnerCtx (encList encBool)))
  have hcore : ComputableInPolyTime isBadPolyMap (encPair encInnerCtx encBits) encBool := by
    have hctx := ComputableInPolyTime.fst encInnerCtx encBits
    have hcoeff := ComputableInPolyTime.snd encInnerCtx encBits
    have hctx1 := (ComputableInPolyTime.fst (encPair (encPair encAlgoParams encUnary) encBits)
      encBits).comp hctx
    have hseed := (ComputableInPolyTime.snd (encPair (encPair encAlgoParams encUnary) encBits)
      encBits).comp hctx
    have hpN := (ComputableInPolyTime.fst (encPair encAlgoParams encUnary) encBits).comp hctx1
    have hsetup := (ComputableInPolyTime.snd (encPair encAlgoParams encUnary) encBits).comp hctx1
    have hp := (ComputableInPolyTime.fst encAlgoParams encUnary).comp hpN
    have hN := (ComputableInPolyTime.snd encAlgoParams encUnary).comp hpN
    have hp1 := (ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary)).comp hp
    have hp2 := (ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary)).comp hp
    have hp11 := (ComputableInPolyTime.fst (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hp1
    have hp12 := (ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hp1
    have hp21 := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hp2
    have hd := (ComputableInPolyTime.fst encUnary encUnary).comp hp11
    have hℓ_raw := (ComputableInPolyTime.snd encUnary encUnary).comp hp11
    have hn₀ := (ComputableInPolyTime.fst encUnary encUnary).comp hp12
    have hk₀_raw := (ComputableInPolyTime.snd encUnary encUnary).comp hp12
    have hr_raw := (ComputableInPolyTime.fst encUnary encUnary).comp hp21
    have hq_raw := (ComputableInPolyTime.snd encUnary encUnary).comp hp21
    have ht := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hp2
    have hℓ : ComputableInPolyTime
        (fun q : InnerCtx × List Bool ↦ effLen q.1.1.1.1.1.1.2 q.1.1.1.2)
        (encPair encInnerCtx encBits) encUnary := by
      unfold effLen
      exact ComputableInPolyTime.unary_min.comp
        (hℓ_raw.prod (ComputableInPolyTime.unary_log_two.comp
          (ComputableInPolyTime.unary_max.comp (hN.prod (ComputableInPolyTime.const 1)))))
    have hk₀ := ComputableInPolyTime.unary_min.comp (hk₀_raw.prod hℓ)
    have hr := ComputableInPolyTime.unary_min.comp (hr_raw.prod hℓ)
    have hqExp := ComputableInPolyTime.unary_min.comp (hq_raw.prod hℓ)
    have hN_pb : PolyBounded (fun q : InnerCtx × List Bool ↦ (encPair encInnerCtx encBits q).length)
        (fun q ↦ q.1.1.1.2 + 1) :=
      hN.polyBounded.add (.const 1)
    have hxs := ComputableInPolyTime.bitsEnumList_of_polyBounded hℓ
      (hN_pb.mono fun q ↦ two_pow_effLen_le _ _)
    have henum_k₀ := ComputableInPolyTime.bitsEnumList_of_polyBounded hk₀
      (hN_pb.mono fun q ↦ (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _)).trans
        (two_pow_effLen_le _ _))
    have hrs := ComputableInPolyTime.bitsEnumList_of_polyBounded hr
      (hN_pb.mono fun q ↦ (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _)).trans
        (two_pow_effLen_le _ _))
    have henum_q := ComputableInPolyTime.bitsEnumList_of_polyBounded hqExp
      (hN_pb.mono fun q ↦ (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _)).trans
        (two_pow_effLen_le _ _))
    have htest_m : ComputableInPolyTime
        (fun p : ℕ × List Bool ↦ decide (p.2.count true ≤ p.1))
        (encPair encUnary encBits) encBool := by
      fun_prop
    have hmasks := ComputableInPolyTime.filterWith htest_m hd hxs
    have hys := ComputableInPolyTime.mapWith computableInPolyTime_evalPolyMapBits
      ((hmasks.prod hn₀).prod hcoeff) hxs
    have hxs_len := (ComputableInPolyTime.length (enc := encBits)).comp hxs
    have hkPow := (ComputableInPolyTime.length (enc := encBits)).comp henum_k₀
    have hrs_len := (ComputableInPolyTime.length (enc := encBits)).comp hrs
    have hqPow := (ComputableInPolyTime.length (enc := encBits)).comp henum_q
    have htest_minH : ComputableInPolyTime
        (fun p : ((List (List Bool) × ℕ) × ℕ) × List Bool ↦
          decide (p.1.1.1.countP (bitsEq p.2) * p.1.1.2 ≤ p.1.2))
        (encPair (encPair (encPair (encList encBits) encUnary) encUnary) encBits) encBool := by
      have ht1 := ComputableInPolyTime.fst
        (encPair (encPair (encList encBits) encUnary) encUnary) encBits
      have ht2 := ComputableInPolyTime.snd
        (encPair (encPair (encList encBits) encUnary) encUnary) encBits
      have ht11 := (ComputableInPolyTime.fst (encPair (encList encBits) encUnary) encUnary).comp
        ht1
      have hlist := (ComputableInPolyTime.fst (encList encBits) encUnary).comp ht11
      have hk := (ComputableInPolyTime.snd (encList encBits) encUnary).comp ht11
      have hxlen := (ComputableInPolyTime.snd (encPair (encList encBits) encUnary) encUnary).comp
        ht1
      have hr1 := ComputableInPolyTime.fst
        (encPair (encPair (encPair (encList encBits) encUnary) encUnary) encBits) encBits
      have hr2 := ComputableInPolyTime.snd
        (encPair (encPair (encPair (encList encBits) encUnary) encUnary) encBits) encBits
      have hpred : ComputableInPolyTime
          (fun q : (((List (List Bool) × ℕ) × ℕ) × List Bool) × List Bool ↦ bitsEq q.1.2 q.2)
          (encPair (encPair (encPair (encPair (encList encBits) encUnary) encUnary) encBits)
            encBits) encBool :=
        (computableInPolyTime_bitsEq.comp ((ht2.comp hr1).prod hr2)).of_enc_eq fun _ ↦ rfl
      have hcnt := ComputableInPolyTime.countPWithInput (test := fun a b ↦ bitsEq a.2 b) hlist hpred
      exact ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.unary_mul.comp (hcnt.prod hk)).prod hxlen)
    have hhasMinH := ComputableInPolyTime.allWith htest_minH ((hys.prod hkPow).prod hxs_len) hys
    have hkW : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) × List Bool ↦
          kWiseEval p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits))
          encBits) encBits := by
      have hp1' := ComputableInPolyTime.fst
        (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits)) encBits
      have hp2' := ComputableInPolyTime.snd
        (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits)) encBits
      have hp11' := (ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encUnary)
        (encPair encBits encBits)).comp hp1'
      have hp12' := (ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary)
        (encPair encBits encBits)).comp hp1'
      exact (computableInPolyTime_kWiseEval.comp (hp11'.prod (hp12'.prod hp2'))).of_enc_eq
        fun _ ↦ rfl
    have hzs := ComputableInPolyTime.mapWith hkW (((hn₀.prod hr).prod ht).prod (hsetup.prod hseed))
      hys
    have hl1 := computableInPolyTime_l1Scaled.comp (((hxs_len.prod hrs_len).prod hzs).prod hrs)
    have h2xr := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hxs_len)).prod
        hrs_len)
    have hql1 := ComputableInPolyTime.unary_mul.comp (hqPow.prod hl1)
    have hlt := ComputableInPolyTime.unary_lt.comp (h2xr.prod hql1)
    exact ((ComputableInPolyTime.of_finite (fun b : Bool × Bool ↦ b.1 && b.2)).comp
      (hhasMinH.prod hlt)).of_enc_eq fun _ ↦ rfl
  exact hcore.comp hconv

/-- Exact semantic specification of `isBadPolyMap`: when `2 ^ ℓ ≤ N` and `k₀, r, q ≤ ℓ`,
`isBadPolyMap (((p, N), setup), seed) coeffBits = true` holds if and only if the degree-`≤ d`
polynomial map encoded by `coeffBits` produces a distribution `Y` with `minEntropy Y ≥ k₀` whose
image under `kWiseEval n₀ r t setup seed` has statistical distance strictly greater than `2 ^ (-q)`
from `U_r`. -/
theorem isBadPolyMap_eq_true_iff {p : AlgoParams} {N : ℕ} {setup seed coeffBits : List Bool}
    (hN : 2 ^ p.1.1.2 ≤ N) (hk₀ : p.1.2.2 ≤ p.1.1.2) (hr : p.2.1.1 ≤ p.1.1.2)
    (hq : p.2.1.2 ≤ p.1.1.2) :
    let d := p.1.1.1
    let ℓ := p.1.1.2
    let n₀ := p.1.2.1
    let k₀ := p.1.2.2
    let r := p.2.1.1
    let qExp := p.2.1.2
    let t := p.2.2
    let P : BitString ℓ → BitString n₀ :=
      fun x ↦ bitsToBitString n₀ (evalPolyMapBits (monomialMasks ℓ d) n₀ coeffBits (List.ofFn x))
    let Y : PMF (BitString n₀) := (PMF.uniformOfFintype (BitString ℓ)).map P
    let f : BitString n₀ → BitString r :=
      fun y ↦ bitsToBitString r (kWiseEval n₀ r t setup seed (List.ofFn y))
    isBadPolyMap ((((p, N), setup), seed), coeffBits) = true ↔
      (k₀ : ℝ) ≤ minEntropy Y ∧
        (2 : ℝ) ^ (-(qExp : ℝ)) < dist (Y.map f) (PMF.uniformOfFintype (BitString r)) := by
  classical
  dsimp only
  set d := p.1.1.1
  set ℓ := p.1.1.2
  set n₀ := p.1.2.1
  set k₀ := p.1.2.2
  set r := p.2.1.1
  set qExp := p.2.1.2
  set t := p.2.2
  set P : BitString ℓ → BitString n₀ :=
    fun x ↦ bitsToBitString n₀ (evalPolyMapBits (monomialMasks ℓ d) n₀ coeffBits (List.ofFn x))
  set Y : PMF (BitString n₀) := (PMF.uniformOfFintype (BitString ℓ)).map P
  set f : BitString n₀ → BitString r :=
    fun y ↦ bitsToBitString r (kWiseEval n₀ r t setup seed (List.ofFn y))
  have hℓ : effLen ℓ N = ℓ := effLen_eq_of_pow_le hN
  have hk_min : min k₀ ℓ = k₀ := Nat.min_eq_left hk₀
  have hr_min : min r ℓ = r := Nat.min_eq_left hr
  have hq_min : min qExp ℓ = qExp := Nat.min_eq_left hq
  set masks := monomialMasks ℓ d
  set xs := enumList ℓ
  set ys := xs.map (evalPolyMapBits masks n₀ coeffBits)
  set zs := ys.map (kWiseEval n₀ r t setup seed)
  -- Helper relating `ys.countP (bitsEq (List.ofFn y))` to `(Y y).toReal * 2 ^ ℓ`.
  have hY_prob (y : BitString n₀) :
      (Y y).toReal = (ys.countP (bitsEq (List.ofFn y)) : ℝ) / (2 : ℝ) ^ ℓ := by
    have hcnt : ys.countP (bitsEq (List.ofFn y)) =
        (Finset.univ.filter fun x : BitString ℓ ↦ P x = y).card := by
      have h1 : ys.countP (bitsEq (List.ofFn y)) =
          xs.countP (fun w ↦ bitsEq (List.ofFn y) (evalPolyMapBits masks n₀ coeffBits w)) := by
        rw [List.countP_map]; rfl
      rw [h1, countP_enumList]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitsEq_eq_true_iff]
      constructor
      · intro h
        funext i
        dsimp only [P, masks] at h ⊢
        rw [bitsToBitString_apply, ← h, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_ofFn]
      · intro h
        refine List.ext_getElem (by simp [length_evalPolyMapBits]) fun i hi hi' ↦ ?_
        have hi0 : i < n₀ := by simpa using hi
        have h' := congrFun h ⟨i, hi0⟩
        dsimp only [P, masks] at h'
        rw [bitsToBitString_apply, List.getD_eq_getElem _ _ hi'] at h'
        simpa [List.getElem_ofFn] using h'.symm
    rw [hcnt]
    simp only [Y, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
    have hsum : ∑ x : BitString ℓ,
        (if y = P x then ((Fintype.card (BitString ℓ) : ℝ≥0∞)⁻¹) else 0).toReal =
        ((Finset.univ.filter fun x : BitString ℓ ↦ P x = y).card : ℝ) / (2 : ℝ) ^ ℓ := by
      have hterm (x : BitString ℓ) :
          (if y = P x then ((Fintype.card (BitString ℓ) : ℝ≥0∞)⁻¹) else 0).toReal =
          if P x = y then ((2 : ℝ) ^ ℓ)⁻¹ else 0 := by
        by_cases h : P x = y
        · rw [ite_eq_left h.symm, ite_eq_left h]
          simp
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
          simp
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact hsum
  -- Helper relating `zs.countP (bitsEq (List.ofFn z))` to `((Y.map f) z).toReal * 2 ^ ℓ`.
  have hZ_prob (z : BitString r) :
      ((Y.map f) z).toReal = (zs.countP (bitsEq (List.ofFn z)) : ℝ) / (2 : ℝ) ^ ℓ := by
    have hmap : Y.map f = (PMF.uniformOfFintype (BitString ℓ)).map (f ∘ P) := by
      simp [Y, PMF.map_comp]
    have hcnt : zs.countP (bitsEq (List.ofFn z)) =
        (Finset.univ.filter fun x : BitString ℓ ↦ f (P x) = z).card := by
      have h1 : zs.countP (bitsEq (List.ofFn z)) =
          xs.countP (fun w ↦ bitsEq (List.ofFn z)
            (kWiseEval n₀ r t setup seed (evalPolyMapBits masks n₀ coeffBits w))) := by
        simp only [zs, ys, List.map_map, List.countP_map]; rfl
      rw [h1, countP_enumList]
      congr 1
      ext x
      have hP_ofFn : List.ofFn (P x) = evalPolyMapBits masks n₀ coeffBits (List.ofFn x) := by
        refine List.ext_getElem (by simp [length_evalPolyMapBits]) fun i hi hi' ↦ ?_
        simp only [List.getElem_ofFn, P, bitsToBitString_apply]
        exact List.getD_eq_getElem _ _ hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitsEq_eq_true_iff, ← hP_ofFn]
      constructor
      · intro h
        funext i
        dsimp only [f]
        rw [bitsToBitString_apply, ← h, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_ofFn]
      · intro h
        refine List.ext_getElem (by simp [length_kWiseEval]) fun i hi hi' ↦ ?_
        have hi0 : i < r := by simpa using hi
        have h' := congrFun h ⟨i, hi0⟩
        dsimp only [f] at h'
        rw [bitsToBitString_apply, List.getD_eq_getElem _ _ hi'] at h'
        simpa [List.getElem_ofFn] using h'.symm
    rw [hmap, hcnt]
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, Function.comp_apply]
    rw [ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
    have hterm (x : BitString ℓ) :
        (if z = f (P x) then ((Fintype.card (BitString ℓ) : ℝ≥0∞)⁻¹) else 0).toReal =
        if f (P x) = z then ((2 : ℝ) ^ ℓ)⁻¹ else 0 := by
      by_cases h : f (P x) = z
      · rw [ite_eq_left h.symm, ite_eq_left h]
        simp
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
        simp
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  -- Equivalence 1: min-entropy check.
  have hMinH_iff :
      (ys.all fun y ↦ decide (ys.countP (bitsEq y) * (enumList k₀).length ≤ xs.length)) = true ↔
        (k₀ : ℝ) ≤ minEntropy Y := by
    rw [le_minEntropy_iff]
    simp only [List.all_eq_true, decide_eq_true_eq, length_enumList]
    have hxs_len : xs.length = 2 ^ ℓ := length_enumList ℓ
    constructor
    · intro hall y
      rw [hY_prob y, Real.rpow_neg two_pos.le, Real.rpow_natCast, div_le_iff₀ (by positivity),
        inv_eq_one_div, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      by_cases hmem : List.ofFn y ∈ ys
      · have hle := hall (List.ofFn y) hmem
        rw [hxs_len] at hle
        exact_mod_cast hle
      · have hzero : ys.countP (bitsEq (List.ofFn y)) = 0 := by
          rw [List.countP_eq_zero]
          intro w hw hEq
          rw [bitsEq_eq_true_iff] at hEq
          exact hmem (hEq ▸ hw)
        rw [hzero, Nat.cast_zero, zero_mul]; positivity
    · intro hle y hy
      have hylen : y.length = n₀ := by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
        exact length_evalPolyMapBits masks n₀ coeffBits x
      have hy_eq : List.ofFn (bitsToBitString n₀ y) = y := by
        refine List.ext_getElem (by simp [hylen]) fun i hi hi' ↦ ?_
        simp only [List.getElem_ofFn, bitsToBitString_apply]
        exact List.getD_eq_getElem _ _ hi'
      have h1 := hle (bitsToBitString n₀ y)
      rw [hY_prob, hy_eq, Real.rpow_neg two_pos.le, Real.rpow_natCast,
        div_le_iff₀ (by positivity), inv_eq_one_div, one_div_mul_eq_div,
        le_div_iff₀ (by positivity)] at h1
      rw [hxs_len]
      exact_mod_cast h1
  -- Equivalence 2: statistical distance check.
  have hDist_iff :
      decide (2 * xs.length * (enumList r).length <
        (enumList qExp).length * l1Scaled xs.length (enumList r).length (enumList r) zs) = true ↔
        (2 : ℝ) ^ (-(qExp : ℝ)) < dist (Y.map f) (PMF.uniformOfFintype (BitString r)) := by
    have hl1_eq : (l1Scaled xs.length (enumList r).length (enumList r) zs : ℝ) =
        2 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ r * dist (Y.map f) (PMF.uniformOfFintype (BitString r)) := by
      rw [l1Scaled_eq_sum, dist_eq]
      have hsum_list :
          ((enumList r).map fun z ↦
            natAbsDiff ((enumList r).length * zs.countP (bitsEq z)) xs.length).sum =
          ∑ z : BitString r,
            natAbsDiff (2 ^ r * zs.countP (bitsEq (List.ofFn z))) (2 ^ ℓ) := by
        simp only [enumList, List.map_map]
        have h1 := List.sum_toFinset
          (f := fun z : BitString r ↦ natAbsDiff (2 ^ r * zs.countP (bitsEq (List.ofFn z))) (2 ^ ℓ))
          (nodup_enum r)
        have hall : (enum r).toFinset = Finset.univ := by ext z; simp
        simpa [hall, Function.comp_def, xs, length_enumList] using h1.symm
      rw [hsum_list, Nat.cast_sum]
      simp_rw [natAbsDiff_cast]
      rw [show 2 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ r *
          ((∑ z : BitString r,
            |((Y.map f) z).toReal - ((PMF.uniformOfFintype (BitString r)) z).toReal|) / 2) =
          ∑ z : BitString r,
            ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ r) *
              |((Y.map f) z).toReal - ((PMF.uniformOfFintype (BitString r)) z).toReal| by
        rw [← Finset.mul_sum]; ring]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hZ_prob z, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        BitString.card, Nat.cast_pow, Nat.cast_ofNat,
        ← abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ * (2 : ℝ) ^ r), ← abs_mul]
      congr 1
      push_cast
      field_simp
    rw [decide_eq_true_eq]
    have hxs_len : xs.length = 2 ^ ℓ := length_enumList ℓ
    have hrs_len : (enumList r).length = 2 ^ r := length_enumList r
    have hq_len : (enumList qExp).length = 2 ^ qExp := length_enumList qExp
    have hpos_den : (0 : ℝ) < 2 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ r := by positivity
    have hpos_q : (0 : ℝ) < (2 : ℝ) ^ qExp := by positivity
    constructor
    · intro hlt
      have hlt' : (2 : ℝ) * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ r <
          (2 : ℝ) ^ qExp * (l1Scaled xs.length (enumList r).length (enumList r) zs : ℝ) := by
        rw [hxs_len, hrs_len, hq_len] at hlt
        rw [hxs_len, hrs_len]
        exact_mod_cast hlt
      rw [hl1_eq] at hlt'
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_lt_iff_one_lt_mul₀' hpos_q]
      nlinarith
    · intro hlt
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_lt_iff_one_lt_mul₀' hpos_q] at hlt
      have hlt' : (2 : ℝ) * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ r <
          (2 : ℝ) ^ qExp * (l1Scaled xs.length (enumList r).length (enumList r) zs : ℝ) := by
        rw [hl1_eq]; nlinarith
      rw [hxs_len, hrs_len, hq_len]
      rw [hxs_len, hrs_len] at hlt'
      exact_mod_cast hlt'
  unfold isBadPolyMap
  dsimp only
  rw [hℓ, hk_min, hr_min, hq_min]
  simp only [Bool.and_eq_true]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hMinH_iff.mp h1, hDist_iff.mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hMinH_iff.mpr h1, hDist_iff.mpr h2⟩⟩

/-! ### Algorithm 1: two-level streaming search, soundness, completeness, and `ComputableInO` -/

/-- Outer context for Algorithm 1: `((params, N), setup)`. -/
abbrev OuterCtx := (AlgoParams × ℕ) × List Bool

/-- Encoding of `OuterCtx`. -/
abbrev encOuterCtx : OuterCtx ↪ List Bool :=
  encPair (encPair encAlgoParams encUnary) encBits

/-- Inner search of Algorithm 1: returns `true` iff some degree-`≤ d` polynomial source on `ℓ`
inputs has `H_∞ ≥ k₀` and causes `seed` to have statistical distance `> 2 ^ (-q)` from `U_r`. -/
@[expose] def hasBadPolyMap (q : OuterCtx × List Bool) : Bool :=
  let p := q.1.1.1
  let N := q.1.1.2
  let M := (monomialMasks (effLen p.1.1.2 N) p.1.1.1).length
  (BooleanSearch.run isBadPolyMap (q, p.1.2.1 * M)).isSome

/-- Outer predicate of Algorithm 1: returns `true` iff `seed` passes every degree-`≤ d` polynomial
source test. -/
@[expose] def isGoodSeed (q : OuterCtx × List Bool) : Bool :=
  !(hasBadPolyMap q)

/-- **Algorithm 1** (`algo:t-wise-independent-extractor`, `sections/constructions.tex:325-348`):
given parameters `p = (((d, ℓ), (n₀, k₀)), ((r, q), t))`, unary budget `N ≥ 2 ^ ℓ`, and precomputed
field modulus `setup = kWiseSetup n₀ r t`, streams all `2 ^ (t * max n₀ r)` seeds and returns the
first seed defining a `2 ^ (-q)`-extractor for all degree-`≤ d` polynomial sources on `ℓ` inputs
and `n₀` outputs with min-entropy at least `k₀` (or `none` if none exists in the family). -/
@[expose] def algo1Search (ctx : OuterCtx) : Option (List Bool) :=
  let p := ctx.1.1
  BooleanSearch.run isGoodSeed (ctx, p.2.2 * max p.1.2.1 p.2.1.1)

/-- Soundness of Algorithm 1: if `algo1Search ((p, N), setup) = some seed` (with `2 ^ ℓ ≤ N` and
`k₀, r, q ≤ ℓ`), then `kWiseEval n₀ r t setup seed` is a `2 ^ (-q)`-extractor for every degree-`≤ d`
polynomial source on `ℓ` inputs and `n₀` outputs with min-entropy at least `k₀`. -/
theorem algo1Search_sound {p : AlgoParams} {N : ℕ} {setup seed : List Bool}
    (hN : 2 ^ p.1.1.2 ≤ N) (hk₀ : p.1.2.2 ≤ p.1.1.2) (hr : p.2.1.1 ≤ p.1.1.2)
    (hq : p.2.1.2 ≤ p.1.1.2) (hres : algo1Search ((p, N), setup) = some seed) :
    seed.length = p.2.2 * max p.1.2.1 p.2.1.1 ∧
    IsSeedlessExtractor
      (fun y : BitString p.1.2.1 ↦
        bitsToBitString p.2.1.1 (kWiseEval p.1.2.1 p.2.1.1 p.2.2 setup seed (List.ofFn y)))
      (BinaryPolySourcesBounded p.1.2.1 p.1.1.1 p.1.1.2 (p.1.2.2 : ℝ))
      ((2 : ℝ) ^ (-(p.2.1.2 : ℝ))) := by
  obtain ⟨hlen_s, hgood⟩ := BooleanSearch.run_some isGoodSeed _ hres
  refine ⟨hlen_s, ?_⟩
  simp only [isGoodSeed, hasBadPolyMap, Bool.not_eq_true', Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none, BooleanSearch.run_eq_none_iff] at hgood
  intro Y ⟨⟨m', hm', hY_poly⟩, hY_min⟩
  have hY_ℓ : IsBinaryPolySourceWithInputs p.1.1.1 p.1.1.2 Y := hY_poly.mono_inputs hm'
  obtain ⟨coeffBits, hcoeff_len, hY_eq⟩ :=
    (isBinaryPolySourceWithInputs_iff_exists_evalPolyMapBits Y).mp hY_ℓ
  have hbad_false := hgood coeffBits (by rwa [effLen_eq_of_pow_le hN])
  by_contra hgt
  push Not at hgt
  have hbad_true : isBadPolyMap ((((p, N), setup), seed), coeffBits) = true :=
    (isBadPolyMap_eq_true_iff hN hk₀ hr hq).mpr ⟨hY_eq ▸ hY_min, hY_eq ▸ hgt⟩
  exact Bool.false_ne_true (hbad_false.symm.trans hbad_true)

/-- Completeness of Algorithm 1: if there exists any seed `s : BitString (t * max n₀ r)` such that
`kWiseEval n₀ r t setup (List.ofFn s)` is a `2 ^ (-q)`-extractor for all degree-`≤ d` polynomial
sources on `ℓ` inputs and `n₀` outputs with min-entropy at least `k₀`, then `algo1Search` succeeds
and returns `some seed`. -/
theorem algo1Search_complete {p : AlgoParams} {N : ℕ} {setup : List Bool}
    (hN : 2 ^ p.1.1.2 ≤ N) (hk₀ : p.1.2.2 ≤ p.1.1.2) (hr : p.2.1.1 ≤ p.1.1.2)
    (hq : p.2.1.2 ≤ p.1.1.2)
    (hex : ∃ s : BitString (p.2.2 * max p.1.2.1 p.2.1.1),
      IsSeedlessExtractor
        (fun y : BitString p.1.2.1 ↦
          bitsToBitString p.2.1.1
            (kWiseEval p.1.2.1 p.2.1.1 p.2.2 setup (List.ofFn s) (List.ofFn y)))
        (BinaryPolySourcesBounded p.1.2.1 p.1.1.1 p.1.1.2 (p.1.2.2 : ℝ))
        ((2 : ℝ) ^ (-(p.2.1.2 : ℝ)))) :
    ∃ seed : List Bool, algo1Search ((p, N), setup) = some seed := by
  obtain ⟨s, hs⟩ := hex
  have hne : algo1Search ((p, N), setup) ≠ none := by
    rw [algo1Search, BooleanSearch.run_ne_none_iff]
    refine ⟨List.ofFn s, by simp, ?_⟩
    simp only [isGoodSeed, hasBadPolyMap, Bool.not_eq_true', Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none, BooleanSearch.run_eq_none_iff]
    intro coeffBits hcoeff_len
    rw [effLen_eq_of_pow_le hN] at hcoeff_len
    by_contra hne_f
    have hbad_true : isBadPolyMap ((((p, N), setup), List.ofFn s), coeffBits) = true :=
      Bool.eq_true_of_not_eq_false hne_f
    obtain ⟨hmin, hdist_gt⟩ := (isBadPolyMap_eq_true_iff hN hk₀ hr hq).mp hbad_true
    let Y : PMF (BitString p.1.2.1) := (PMF.uniformOfFintype (BitString p.1.1.2)).map fun x ↦
      bitsToBitString p.1.2.1
        (evalPolyMapBits (monomialMasks p.1.1.2 p.1.1.1) p.1.2.1 coeffBits (List.ofFn x))
    have hY_poly : IsBinaryPolySourceWithInputs p.1.1.1 p.1.1.2 Y :=
      (isBinaryPolySourceWithInputs_iff_exists_evalPolyMapBits Y).mpr ⟨coeffBits, hcoeff_len, rfl⟩
    have hY_mem : Y ∈ BinaryPolySourcesBounded p.1.2.1 p.1.1.1 p.1.1.2 (p.1.2.2 : ℝ) :=
      ⟨⟨p.1.1.2, le_rfl, hY_poly⟩, hmin⟩
    have hle := hs Y hY_mem
    linarith
  exact Option.ne_none_iff_exists'.mp hne

/-- MultiTapeTM time and space certificate for Algorithm 1 (`algo1Search`): runs in time
`(2 ^ (t * max n₀ r) + 1) * (2 ^ (n₀ * M_eff) + 1) * overhead ctx` and space `overhead ctx`,
where `overhead` is polynomially bounded in the encoded length of `ctx = ((p, N), setup)`. -/
theorem computableInO_algo1Search :
    ∃ overhead : OuterCtx → ℕ,
      PolyBounded (fun ctx ↦ (encOuterCtx ctx).length) overhead ∧
      ComputableInO algo1Search encOuterCtx BooleanSearch.encResult
        (fun ctx ↦
          let p := ctx.1.1
          let N := ctx.1.2
          let M := (monomialMasks (effLen p.1.1.2 N) p.1.1.1).length
          (2 ^ (p.2.2 * max p.1.2.1 p.2.1.1) + 1) * (2 ^ (p.1.2.1 * M) + 1) * overhead ctx)
        overhead := by
  -- Inner search certificate: `BooleanSearch.run isBadPolyMap (q, w)` in `(2^w + 1) * poly`.
  let cInner :
      NativeCertificate isBadPolyMap (BooleanSearch.encTestInput encInnerCtx) encBool :=
    NativeCertificate.ofPolyTime computableInPolyTime_isBadPolyMap
  have hcInner : cInner.IsPolynomial :=
    NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_isBadPolyMap
  obtain ⟨ov1, ws1, hov1, hws1, hrun1⟩ := BooleanSearch.exists_computableInO cInner hcInner
  -- Prepare input `(q, n₀ * M_eff)` from `BooleanSearch.encTestInput encOuterCtx`.
  have hwidth_inner : ComputableInPolyTime
      (fun ctx : OuterCtx ↦
        ctx.1.1.1.2.1 * (monomialMasks (effLen ctx.1.1.1.1.2 ctx.1.2) ctx.1.1.1.1.1).length)
      encOuterCtx encUnary := by
    have hpN := ComputableInPolyTime.fst (encPair encAlgoParams encUnary) encBits
    have hp := (ComputableInPolyTime.fst encAlgoParams encUnary).comp hpN
    have hN := (ComputableInPolyTime.snd encAlgoParams encUnary).comp hpN
    have hp1 := (ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary)).comp hp
    have hp11 := (ComputableInPolyTime.fst (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hp1
    have hp12 := (ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hp1
    have hd := (ComputableInPolyTime.fst encUnary encUnary).comp hp11
    have hℓ_raw := (ComputableInPolyTime.snd encUnary encUnary).comp hp11
    have hn₀ := (ComputableInPolyTime.fst encUnary encUnary).comp hp12
    have hℓ : ComputableInPolyTime (fun ctx : OuterCtx ↦ effLen ctx.1.1.1.1.2 ctx.1.2)
        encOuterCtx encUnary := by
      unfold effLen
      exact ComputableInPolyTime.unary_min.comp
        (hℓ_raw.prod (ComputableInPolyTime.unary_log_two.comp
          (ComputableInPolyTime.unary_max.comp (hN.prod (ComputableInPolyTime.const 1)))))
    have hN_pb : PolyBounded (fun ctx : OuterCtx ↦ (encOuterCtx ctx).length)
        (fun ctx ↦ ctx.1.2 + 1) :=
      hN.polyBounded.add (.const 1)
    have hxs := ComputableInPolyTime.bitsEnumList_of_polyBounded hℓ
      (hN_pb.mono fun ctx ↦ two_pow_effLen_le _ _)
    have hmasks : ComputableInPolyTime
        (fun ctx : OuterCtx ↦ monomialMasks (effLen ctx.1.1.1.1.2 ctx.1.2) ctx.1.1.1.1.1)
        encOuterCtx (encList encBits) := by
      unfold monomialMasks
      have htest_m : ComputableInPolyTime
          (fun p : ℕ × List Bool ↦ decide (p.2.count true ≤ p.1))
          (encPair encUnary encBits) encBool := by
        fun_prop
      exact ComputableInPolyTime.filterWith htest_m hd hxs
    exact ComputableInPolyTime.unary_mul.comp
      (hn₀.prod ((ComputableInPolyTime.length (enc := encBits)).comp hmasks))
  have hprep : ComputableInPolyTime
      (fun q : OuterCtx × List Bool ↦
        (q, q.1.1.1.1.2.1 * (monomialMasks (effLen q.1.1.1.1.1.2 q.1.1.2) q.1.1.1.1.1.1).length))
      (BooleanSearch.encTestInput encOuterCtx) (encPair encInnerCtx encUnary) := by
    have hq1 := ComputableInPolyTime.fst encOuterCtx (encList encBool)
    have hq2 := ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.snd encOuterCtx (encList encBool))
    exact (hq1.prod hq2).prod (hwidth_inner.comp hq1)
  obtain ⟨Tp, Sp, hTp, hSp, hpO⟩ := hprep.exists_computableInO
  have hisNotSome : ComputableInPolyTime (fun o : Option (List Bool) ↦ !o.isSome)
      BooleanSearch.encResult encBool :=
    (ComputableInPolyTime.of_finite (fun b : Bool ↦ !b)).comp
      (ComputableInPolyTime.optionIsSome
        (ComputableInPolyTime.id' (encIn := BooleanSearch.encResult)))
  obtain ⟨Tn, Sn, hTn, hSn, hnO⟩ := hisNotSome.exists_computableInO
  let widthInner (ctx : OuterCtx) : ℕ :=
    ctx.1.1.1.2.1 * (monomialMasks (effLen ctx.1.1.1.1.2 ctx.1.2) ctx.1.1.1.1.1).length
  have hcomp1 : ComputableInO isGoodSeed (BooleanSearch.encTestInput encOuterCtx) encBool
      (fun q ↦ (Tp q + (2 ^ widthInner q.1 + 1) * ov1 (q, widthInner q.1)) +
        Tn (BooleanSearch.run isBadPolyMap (q, widthInner q.1)))
      (fun q ↦ (Sp q + ws1 (q, widthInner q.1)) +
        Sn (BooleanSearch.run isBadPolyMap (q, widthInner q.1))) :=
    hnO.comp (hrun1.comp hpO)
  obtain ⟨an, bn, hTn_le⟩ := hTn.exists_le
  obtain ⟨cn, dn, hSn_le⟩ := hSn.exists_le
  obtain ⟨a1, b1, hov1_le⟩ := hov1.exists_le
  obtain ⟨c1, d1, hws1_le⟩ := hws1.exists_le
  obtain ⟨ap, bp, hTp_le⟩ := hTp.exists_le
  obtain ⟨cp, dp, hSp_le⟩ := hSp.exists_le
  obtain ⟨cOut, hOut_le⟩ := hrun1.length_le
  let cOuter : NativeCertificate isGoodSeed (BooleanSearch.encTestInput encOuterCtx) encBool :=
    ⟨_, _, hcomp1⟩
  -- Bound the lengths of test inputs on `(ctx, seed)` with `seed.length = p.2`.
  have hwidth_pb : PolyBounded (fun p : OuterCtx × ℕ ↦ (encPair encOuterCtx encUnary p).length)
      (fun p ↦ widthInner p.1) :=
    (hwidth_inner.comp (ComputableInPolyTime.fst encOuterCtx encUnary)).polyBounded
  let B : OuterCtx × ℕ → ℕ := fun p ↦
    4 * (encOuterCtx p.1).length + 6 * p.2 + widthInner p.1 + 10
  have hB : PolyBounded (fun p : OuterCtx × ℕ ↦ (encPair encOuterCtx encUnary p).length) B := by
    have h1 := ((PolyBounded.self.mul (.const 6)).add hwidth_pb).add (.const 10)
    exact h1.mono fun p ↦ by
      simp only [B, length_encPair, encUnary_apply, List.length_replicate]
      omega
  let outB : OuterCtx × ℕ → ℕ := fun p ↦ cOut * (c1 * (B p + 1) ^ d1 + 1)
  have houtB : PolyBounded (fun p : OuterCtx × ℕ ↦ (encPair encOuterCtx encUnary p).length) outB :=
    (PolyBounded.const cOut).mul
      ((NativeCertificate.polyBounded_pow_of_polyBounded hB c1 d1).add (.const 1))
  let Touter : OuterCtx × ℕ → ℕ := fun p ↦
    ap * (B p + 1) ^ bp + (2 ^ widthInner p.1 + 1) * (a1 * (B p + 1) ^ b1) +
      an * (outB p + 1) ^ bn
  let Souter : OuterCtx × ℕ → ℕ := fun p ↦
    cp * (B p + 1) ^ dp + c1 * (B p + 1) ^ d1 + cn * (outB p + 1) ^ dn
  have hlen1 (p : OuterCtx × ℕ) (w : List Bool) (hw : w.length = p.2) :
      (BooleanSearch.encTestInput encOuterCtx (p.1, w)).length ≤ B p := by
    have hlw : (encList encBool w).length ≤ w.length * 3 := by
      simpa using length_encList_le encBool w (b := 1) (fun b _ ↦ by simp)
    simp only [BooleanSearch.encTestInput, length_encPair, B]
    omega
  have hlen2 (p : OuterCtx × ℕ) (w : List Bool) (hw : w.length = p.2) :
      (encPair encInnerCtx encUnary ((p.1, w), widthInner p.1)).length ≤ B p := by
    simp only [encInnerCtx, length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
      hw, B]
    omega
  have hTouter (p : OuterCtx × ℕ) (w : List Bool) (hw : w.length = p.2) :
      cOuter.time (p.1, w) ≤ Touter p := by
    dsimp only [cOuter, Touter]
    have h1 : Tp (p.1, w) ≤ ap * (B p + 1) ^ bp :=
      (hTp_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen1 p w hw; omega) _))
    have h2 : ov1 ((p.1, w), widthInner p.1) ≤ a1 * (B p + 1) ^ b1 :=
      (hov1_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen2 p w hw; omega) _))
    have hws_b : ws1 ((p.1, w), widthInner p.1) ≤ c1 * (B p + 1) ^ d1 :=
      (hws1_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen2 p w hw; omega) _))
    have h3 : Tn (BooleanSearch.run isBadPolyMap ((p.1, w), widthInner p.1)) ≤
        an * (outB p + 1) ^ bn :=
      (hTn_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right ((hOut_le _).trans (Nat.mul_le_mul_left _ (by omega))) 1) _))
    have h4 : (2 ^ widthInner p.1 + 1) * ov1 ((p.1, w), widthInner p.1) ≤
        (2 ^ widthInner p.1 + 1) * (a1 * (B p + 1) ^ b1) :=
      Nat.mul_le_mul_left _ h2
    omega
  have hSouter (p : OuterCtx × ℕ) (w : List Bool) (hw : w.length = p.2) :
      cOuter.space (p.1, w) ≤ Souter p := by
    dsimp only [cOuter, Souter]
    have h1 : Sp (p.1, w) ≤ cp * (B p + 1) ^ dp :=
      (hSp_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen1 p w hw; omega) _))
    have h2 : ws1 ((p.1, w), widthInner p.1) ≤ c1 * (B p + 1) ^ d1 :=
      (hws1_le _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := hlen2 p w hw; omega) _))
    have h3 : Sn (BooleanSearch.run isBadPolyMap ((p.1, w), widthInner p.1)) ≤
        cn * (outB p + 1) ^ dn :=
      (hSn_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right ((hOut_le _).trans (Nat.mul_le_mul_left _ (by omega))) 1) _))
    omega
  obtain ⟨ov2, hov2, hrun2⟩ := BooleanSearch.exists_computableInO_of_bounds cOuter hTouter hSouter
  -- Compose with `ctx ↦ (ctx, t * max n₀ r)`.
  have houter_in : ComputableInPolyTime
      (fun ctx : OuterCtx ↦ (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1))
      encOuterCtx (encPair encOuterCtx encUnary) := by
    have hpN := ComputableInPolyTime.fst (encPair encAlgoParams encUnary) encBits
    have hp := (ComputableInPolyTime.fst encAlgoParams encUnary).comp hpN
    have hp1 := (ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary)).comp hp
    have hp2 := (ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary)).comp hp
    have hp12 := (ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hp1
    have hp21 := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hp2
    have hn₀ := (ComputableInPolyTime.fst encUnary encUnary).comp hp12
    have hr := (ComputableInPolyTime.fst encUnary encUnary).comp hp21
    have ht := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hp2
    exact (ComputableInPolyTime.id' (encIn := encOuterCtx)).prod
      (ComputableInPolyTime.unary_mul.comp (ht.prod (ComputableInPolyTime.unary_max.comp
        (hn₀.prod hr))))
  obtain ⟨To, So, hTo, hSo, hoO⟩ := houter_in.exists_computableInO
  have hfull := hrun2.comp hoO
  have hlen_o : PolyBounded (fun ctx : OuterCtx ↦ (encOuterCtx ctx).length)
      (fun ctx ↦ (encPair encOuterCtx encUnary
        (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1)).length) :=
    houter_in.polyBounded_length
  let qOut (ctx : OuterCtx) : OuterCtx × ℕ :=
    (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1)
  let ov : OuterCtx → ℕ := fun ctx ↦
    To ctx + So ctx + ov2 (qOut ctx) + Souter (qOut ctx) +
      (ap * (B (qOut ctx) + 1) ^ bp + a1 * (B (qOut ctx) + 1) ^ b1 +
        an * (outB (qOut ctx) + 1) ^ bn) + 1
  have hov : PolyBounded (fun ctx : OuterCtx ↦ (encOuterCtx ctx).length) ov := by
    have hSouter_pb : PolyBounded (fun p : OuterCtx × ℕ ↦ (encPair encOuterCtx encUnary p).length)
        Souter :=
      ((NativeCertificate.polyBounded_pow_of_polyBounded hB cp dp).add
        (NativeCertificate.polyBounded_pow_of_polyBounded hB c1 d1)).add
        (NativeCertificate.polyBounded_pow_of_polyBounded houtB cn dn)
    have hT1_pb : PolyBounded (fun p : OuterCtx × ℕ ↦ (encPair encOuterCtx encUnary p).length)
        (fun p ↦ ap * (B p + 1) ^ bp + a1 * (B p + 1) ^ b1 + an * (outB p + 1) ^ bn) :=
      ((NativeCertificate.polyBounded_pow_of_polyBounded hB ap bp).add
        (NativeCertificate.polyBounded_pow_of_polyBounded hB a1 b1)).add
        (NativeCertificate.polyBounded_pow_of_polyBounded houtB an bn)
    exact ((((hTo.add hSo).add (hov2.comp hlen_o)).add (hSouter_pb.comp hlen_o)).add
      (hT1_pb.comp hlen_o)).add (.const 1)
  refine ⟨ov, hov, hfull.mono_le (fun ctx ↦ ?_) (fun ctx ↦ ?_)⟩
  · dsimp only [Function.comp_apply, Touter, ov, qOut, widthInner]
    set P1 := 2 ^ (ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) + 1
    set P2 := 2 ^ (ctx.1.1.1.2.1 * (monomialMasks (effLen ctx.1.1.1.1.2 ctx.1.2)
      ctx.1.1.1.1.1).length) + 1
    set M := To ctx + So ctx + ov2 (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) +
      Souter (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) +
      (ap * (B (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) + 1) ^ bp +
        a1 * (B (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) + 1) ^ b1 +
        an * (outB (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) + 1) ^ bn) + 1
    have hP1 : 1 ≤ P1 := Nat.le_add_left 1 _
    have hP2 : 1 ≤ P2 := Nat.le_add_left 1 _
    set S1 := ov2 (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) +
      ap * (B (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) + 1) ^ bp +
      an * (outB (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) + 1) ^ bn
    set S2 := a1 * (B (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) + 1) ^ b1
    have hsum_le : To ctx + S1 + S2 ≤ M := by dsimp only [S1, S2, M]; omega
    have h1 : To ctx ≤ P1 * P2 * To ctx := Nat.le_mul_of_pos_left _ (Nat.mul_pos hP1 hP2)
    have h2 : P1 * S1 ≤ P1 * P2 * S1 := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left P1 (Nat.le_mul_of_pos_left S1 hP2)
    have h3 : P1 * (P2 * S2) = P1 * P2 * S2 := (Nat.mul_assoc P1 P2 S2).symm
    have h4 : P1 * P2 * (To ctx + S1 + S2) ≤ P1 * P2 * M := Nat.mul_le_mul_left _ hsum_le
    have hLHS : To ctx + P1 * (ov2 (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) +
        (ap * (B (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) + 1) ^ bp +
          P2 * S2 +
          an * (outB (ctx, ctx.1.1.2.2 * max ctx.1.1.1.2.1 ctx.1.1.2.1.1) + 1) ^ bn)) =
        To ctx + P1 * S1 + P1 * (P2 * S2) := by
      dsimp only [S1]; ring
    rw [hLHS, h3]
    linarith
  · dsimp only [Function.comp_apply, ov, qOut]
    omega

end Papers.arxiv_2309_11019
