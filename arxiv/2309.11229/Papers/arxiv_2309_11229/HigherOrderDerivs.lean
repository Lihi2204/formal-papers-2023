module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11229.Preliminary
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.BitIndices

/-!
# Higher-Order Derivatives and Moore Determinant for $\mathrm{tr}_n(x^{2^{r+1}-1})$

This module formalizes the trace monomial Boolean function $f(x) = \mathrm{tr}_n(x^{2^{r+1}-1})$,
its iterated derivative expansion (`Lemma \ref{def_rth_der}`), the $2$-linearized Moore
determinant criterion in characteristic $2$, and the quadraticity of $(r - 1)$-th order
derivatives from `arXiv:2309.11229v1` (Section 5).

## Main results

- `traceMersenneFunc`: $f(x) = \mathrm{tr}_n(x^{2^{r+1}-1})$ with `_def`, `_apply`, and
  `traceMersenneFunc_mem_rmCodeOver`.
- `bitChains`: the descending bitwise chain set `0 ≺ d_t ≺ ... ≺ d_1 ≺ d_0 = 2^{r+1}-1` with
  `wt(d_k) = r + 1 - k`.
- `embChains`, `remSet`, `iterDeriv_traceMersenneFunc_emb`, `iterDeriv_traceMersenneFunc`:
  `Lemma \ref{def_rth_der}`, valid for all `t ≤ r` and arbitrary `a : Fin t → F`.
- `det_frobeniusMatrix_ne_zero`, `sum_perm_pow_two_pow_ne_zero`: Moore determinant nonvanishing
  for `ZMod 2`-linearly independent tuples over `ZMod 2`-fields.
- `isQuadraticFunction_iterDeriv_traceMersenneFunc`: every `(r - 1)`-th order derivative is a
  quadratic Boolean function.

## Source correspondence

- `main.tex:1458-1499` (Section 5, `Lemma \ref{def_rth_der}` and derivative kernel setup).
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

/-! ### 1. The trace monomial function $\mathrm{tr}_n(x^{2^{r+1}-1})$ and bit chains -/

section BitChainsAndDerivs

private lemma charP_two_of_alg {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- The trace monomial Boolean function $f(x) = \mathrm{tr}_n(x^{2^{r+1}-1})$ on `F`. -/
noncomputable def traceMersenneFunc (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ)
    (x : F) : ZMod 2 :=
  absTrace F (x ^ (2 ^ (r + 1) - 1))

/-- Definitional unfolding of `traceMersenneFunc`. -/
lemma traceMersenneFunc_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) :
    traceMersenneFunc F r = fun x ↦ absTrace F (x ^ (2 ^ (r + 1) - 1)) := by
  ext x; rw [traceMersenneFunc]

/-- Pointwise evaluation of `traceMersenneFunc`. -/
@[simp]
lemma traceMersenneFunc_apply (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) (x : F) :
    traceMersenneFunc F r x = absTrace F (x ^ (2 ^ (r + 1) - 1)) := by
  rw [traceMersenneFunc]

/-- `traceMersenneFunc F r` has Reed–Muller degree at most `r + 1`. -/
theorem traceMersenneFunc_mem_rmCodeOver (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r : ℕ) : traceMersenneFunc F r ∈ rmCodeOver F (r + 1 : ℤ) := by
  have h := absTrace_mul_pow_mem_rmCodeOver (F := F) 1 (2 ^ (r + 1) - 1)
  rw [binaryWeight_two_pow_sub_one] at h; simpa [traceMersenneFunc_def] using h

private lemma iterDeriv_mem_rmCodeOver {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] :
    ∀ (l : List F) {d : ℤ} {f : F → ZMod 2},
      f ∈ rmCodeOver F d → iterDeriv l f ∈ rmCodeOver F (d - l.length)
  | [], _, _, hf => by simpa using hf
  | a :: l, d, f, hf => by
    have h1 := deriv_mem_rmCodeOver (iterDeriv_mem_rmCodeOver l hf) a
    rw [iterDeriv_cons, List.length_cons]; convert h1 using 2; omega

private lemma iterDeriv_ofFn_snoc {F : Type*} [AddCommSemigroup F] {t : ℕ}
    (a : Fin (t + 1) → F) (f : F → ZMod 2) :
    iterDeriv (List.ofFn a) f =
      deriv (a (Fin.last t)) (iterDeriv (List.ofFn fun i : Fin t ↦ a i.castSucc) f) := by
  rw [List.ofFn_succ', List.concat_eq_append, iterDeriv_append, iterDeriv_singleton,
    iterDeriv_deriv_swap]

private lemma pow_two_pow_add {F : Type*} [CommRing F] [CharP F 2] (x y : F) :
    ∀ k : ℕ, (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, pow_two_pow_add x y k, pow_mul, pow_mul, add_sq,
      show (2 : F) * x ^ (2 ^ k) * y ^ (2 ^ k) = 0 by rw [CharTwo.two_eq_zero, zero_mul, zero_mul],
      add_zero]

private lemma sum_pow_two_pow {ι F : Type*} [CommRing F] [CharP F 2] (s : Finset ι)
    (f : ι → F) (k : ℕ) : (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_pow (pow_ne_zero k two_ne_zero)]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_two_pow_add, ih]

private lemma pow_sum_fin {ι F : Type*} [CommMonoid F] (x : F) (s : Finset ι) (f : ι → ℕ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

private lemma sum_fin_two_pow (k : ℕ) : ∑ m : Fin k, 2 ^ (m : ℕ) = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ']
    have hpos : 0 < 2 ^ k := pow_pos two_pos k; omega

private lemma poly_finset_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma poly_eval_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma testBit_eq_true_iff_div_mod_eq_one (n k : ℕ) :
    n.testBit k = true ↔ (n / 2 ^ k) % 2 = 1 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, Nat.div_one, Nat.testBit_zero]
    cases h : n % 2 with
    | zero => simp
    | succ m =>
      have : n % 2 < 2 := Nat.mod_lt n two_pos; have : m = 0 := by omega
      subst this; simp
  | succ k ih => rw [Nat.testBit_succ, pow_succ', ← Nat.div_div_eq_div_mul]; exact ih (n / 2)

private lemma equivBitIndices_card_eq_binaryWeight (n : ℕ) :
    (Finset.equivBitIndices n).card = binaryWeight n := by
  rw [Finset.equivBitIndices_apply, List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [binaryWeight_zero]
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [binaryWeight_two_mul, show 2 * m = Nat.bit false m from by simp [Nat.bit],
          Nat.bitIndices_bit_false m, List.length_map, ih m (by omega)]
      · rw [binaryWeight_two_mul_add_one, show 2 * m + 1 = Nat.bit true m from by simp [Nat.bit],
          Nat.bitIndices_bit_true m, List.length_cons, List.length_map, ih m (by omega)]

private lemma equivBitIndices_sum_fin_two_pow {r : ℕ} (S : Finset (Fin (r + 1))) :
    Finset.equivBitIndices (∑ m ∈ S, 2 ^ (m : ℕ)) = S.image Fin.val := by
  rw [(Finset.sum_image (fun _ _ _ _ h ↦ Fin.val_injective h)).symm]
  ext j; simp [Finset.equivBitIndices_apply]

private lemma binaryWeight_sum_fin_two_pow {r : ℕ} (S : Finset (Fin (r + 1))) :
    binaryWeight (∑ m ∈ S, 2 ^ (m : ℕ)) = S.card := by
  rw [← equivBitIndices_card_eq_binaryWeight, equivBitIndices_sum_fin_two_pow,
    Finset.card_image_of_injective _ Fin.val_injective]

private lemma bitSub_of_disjoint_equivBitIndices {a c : ℕ}
    (hdisj : Disjoint (Finset.equivBitIndices a) (Finset.equivBitIndices c)) :
    bitSub a (a + c) := by
  have ha : ∑ i ∈ Finset.equivBitIndices a, 2 ^ i = a := Finset.equivBitIndices.symm_apply_apply a
  have hc : ∑ i ∈ Finset.equivBitIndices c, 2 ^ i = c := Finset.equivBitIndices.symm_apply_apply c
  have hac : a + c = ∑ i ∈ Finset.equivBitIndices a ∪ Finset.equivBitIndices c, 2 ^ i := by
    rw [Finset.sum_union hdisj, ha, hc]
  rw [bitSub_iff]; intro k; by_cases hka : (a / 2 ^ k) % 2 = 0
  · rw [hka]; exact Nat.zero_le _
  · have hka1 : (a / 2 ^ k) % 2 = 1 := by have := Nat.mod_lt (a / 2 ^ k) two_pos; omega
    have htest : (a + c).testBit k = true := by
      rw [hac, Nat.testBit_sum_two_pow, decide_eq_true_eq]
      exact Finset.mem_union_left _ (by simp [Finset.equivBitIndices_apply,
        (testBit_eq_true_iff_div_mod_eq_one a k).mpr hka1])
    rw [testBit_eq_true_iff_div_mod_eq_one] at htest; rw [hka1, htest]

private lemma bitSub_step_two_pow {a b : ℕ} (h : bitSub a b)
    (hwt : binaryWeight b = binaryWeight a + 1) :
    ∃ j : ℕ, b = a + 2 ^ j ∧ j ∈ Finset.equivBitIndices b ∧
      j ∉ Finset.equivBitIndices a ∧ Finset.equivBitIndices a ⊆ Finset.equivBitIndices b := by
  rw [bitSub_iff] at h
  have hsub : Finset.equivBitIndices a ⊆ Finset.equivBitIndices b := fun k hk ↦ by
    simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices,
      testBit_eq_true_iff_div_mod_eq_one] at hk ⊢
    have hk_le := h k; have hlt2 : (b / 2 ^ k) % 2 < 2 := Nat.mod_lt _ two_pos; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (equivBitIndices b \ equivBitIndices a).card = 1 by
    rw [Finset.card_sdiff_of_subset hsub, equivBitIndices_card_eq_binaryWeight,
      equivBitIndices_card_eq_binaryWeight]; omega)
  have ha : ∑ i ∈ Finset.equivBitIndices a, 2 ^ i = a := Finset.equivBitIndices.symm_apply_apply a
  have hb : ∑ i ∈ Finset.equivBitIndices b, 2 ^ i = b := Finset.equivBitIndices.symm_apply_apply b
  have hsplit := Finset.sum_sdiff hsub (f := fun i : ℕ ↦ 2 ^ i)
  rw [hj, Finset.sum_singleton, ha, hb] at hsplit
  have hj_mem := Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)
  exact ⟨j, by rw [← hsplit, add_comm], hj_mem.1, hj_mem.2, hsub⟩

/-- The finite set of descending bitwise chains `0 ≺ d_t ≺ ... ≺ d_1 ≺ d_0 = 2^(r+1) - 1`
satisfying `binaryWeight (d k) = r + 1 - k` for all `k : Fin (t + 1)`. -/
def bitChains (r t : ℕ) : Finset (Fin (t + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (t + 1) ↦ Finset.range (2 ^ (r + 1))).filter fun d ↦
    d 0 = 2 ^ (r + 1) - 1 ∧
      (∀ k : Fin (t + 1), 0 < d k ∧ binaryWeight (d k) = r + 1 - k) ∧
      (∀ i : Fin t, ∀ m : Fin (r + 1),
        (d i.succ / 2 ^ (m : ℕ)) % 2 ≤ (d i.castSucc / 2 ^ (m : ℕ)) % 2)

/-- Definitional unfolding of `bitChains`. -/
lemma bitChains_def (r t : ℕ) :
    bitChains r t =
      (Fintype.piFinset fun _ : Fin (t + 1) ↦ Finset.range (2 ^ (r + 1))).filter fun d ↦
        d 0 = 2 ^ (r + 1) - 1 ∧
          (∀ k : Fin (t + 1), 0 < d k ∧ binaryWeight (d k) = r + 1 - k) ∧
          (∀ i : Fin t, ∀ m : Fin (r + 1),
            (d i.succ / 2 ^ (m : ℕ)) % 2 ≤ (d i.castSucc / 2 ^ (m : ℕ)) % 2) := by
  rw [bitChains]

private lemma bitChains_le_d0 {r t : ℕ} {d : Fin (t + 1) → ℕ}
    (hd0 : d 0 = 2 ^ (r + 1) - 1) (hsub : ∀ i : Fin t, bitSub (d i.succ) (d i.castSucc))
    (k : Fin (t + 1)) : d k < 2 ^ (r + 1) := by
  suffices hle : ∀ m (hm : m < t + 1), d ⟨m, hm⟩ ≤ d 0 by
    have hdk : d k ≤ d 0 := hle k.1 k.2
    have hpow : 0 < 2 ^ (r + 1) := pow_pos two_pos (r + 1); omega
  intro m hm; induction m with
  | zero => exact le_rfl
  | succ m ih => exact (le_of_bitSub (hsub ⟨m, by omega⟩)).trans (ih (by omega))

/-- Membership criterion for `bitChains r t`. -/
lemma mem_bitChains {r t : ℕ} {d : Fin (t + 1) → ℕ} :
    d ∈ bitChains r t ↔
      d 0 = 2 ^ (r + 1) - 1 ∧
        (∀ k : Fin (t + 1), 0 < d k ∧ binaryWeight (d k) = r + 1 - k) ∧
        (∀ i : Fin t, bitSub (d i.succ) (d i.castSucc)) := by
  rw [bitChains_def, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hpi, hd0, hwt, hsub⟩
    refine ⟨hd0, hwt, fun i ↦ (bitSub_iff _ _).mpr fun m ↦ ?_⟩
    by_cases hm : m < r + 1
    · exact hsub i ⟨m, hm⟩
    · have hlt : d i.succ < 2 ^ (r + 1) := Finset.mem_range.mp (hpi i.succ)
      have hpow : 2 ^ (r + 1) ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow), Nat.zero_mod]; exact Nat.zero_le _
  · rintro ⟨hd0, hwt, hsub⟩
    exact ⟨fun k ↦ Finset.mem_range.mpr (bitChains_le_d0 hd0 hsub k), hd0, hwt,
      fun i m ↦ (bitSub_iff _ _).mp (hsub i) m.1⟩

/-- The finite set of injective maps `Fin t → Fin (r + 1)` indexing descending bit-chains. -/
def embChains (r t : ℕ) : Finset (Fin t → Fin (r + 1)) :=
  Finset.univ.filter fun e ↦ ∀ i j : Fin t, e i = e j → i = j

/-- Definitional unfolding of `embChains`. -/
lemma embChains_def (r t : ℕ) :
    embChains r t = Finset.univ.filter fun e : Fin t → Fin (r + 1) ↦
      ∀ i j : Fin t, e i = e j → i = j := by
  rw [embChains]

/-- Membership criterion for `embChains r t`. -/
lemma mem_embChains {r t : ℕ} {e : Fin t → Fin (r + 1)} :
    e ∈ embChains r t ↔ Function.Injective e := by
  simp [embChains_def, Function.Injective]

/-- The set of bit positions in `Fin (r + 1)` not appearing in the image of `e`. -/
def remSet (r t : ℕ) (e : Fin t → Fin (r + 1)) : Finset (Fin (r + 1)) :=
  Finset.univ \ Finset.univ.image e

/-- Definitional unfolding of `remSet`. -/
lemma remSet_def (r t : ℕ) (e : Fin t → Fin (r + 1)) :
    remSet r t e = Finset.univ \ Finset.univ.image e := by
  rw [remSet]

/-- Membership criterion for `remSet r t e`. -/
lemma mem_remSet {r t : ℕ} {e : Fin t → Fin (r + 1)} {m : Fin (r + 1)} :
    m ∈ remSet r t e ↔ ∀ i : Fin t, e i ≠ m := by
  simp [remSet_def]

/-- Cardinality of `remSet r t e` for an injective map `e : Fin t → Fin (r + 1)`. -/
lemma card_remSet {r t : ℕ} {e : Fin t → Fin (r + 1)}
    (he : Function.Injective e) : (remSet r t e).card = r + 1 - t := by
  rw [remSet_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]

private def stepRem (r t : ℕ) (e : Fin t → Fin (r + 1)) (k : ℕ) : Finset (Fin (r + 1)) :=
  Finset.univ \ (Finset.univ.filter fun i : Fin t ↦ (i : ℕ) < k).image e

private noncomputable def chainOfEmb (r t : ℕ) (e : Fin t → Fin (r + 1)) (k : Fin (t + 1)) : ℕ :=
  ∑ m ∈ stepRem r t e k, 2 ^ (m : ℕ)

private lemma stepRem_succ {r t : ℕ} {e : Fin t → Fin (r + 1)} (he : Function.Injective e)
    (i : Fin t) :
    stepRem r t e i.castSucc = insert (e i) (stepRem r t e i.succ) ∧
      e i ∉ stepRem r t e i.succ := by
  refine ⟨?_, fun h ↦ by
    simp only [stepRem, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter] at h
    exact h.2 ⟨i, ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩, rfl⟩⟩
  ext m; simp only [stepRem, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter, Fin.val_castSucc, Fin.val_succ, not_exists, not_and]
  refine ⟨fun hm ↦ by_cases (fun hmi : m = e i ↦ Or.inl hmi) fun hmi ↦ Or.inr fun j hj hjm ↦
      hm j (by have : j ≠ i := fun h ↦ hmi (h ▸ hjm.symm); omega) hjm, ?_⟩
  rintro (rfl | hm)
  · intro j _ heq'; have := he heq'; omega
  · intro j hj; exact hm j (by omega)

private lemma chainOfEmb_step {r t : ℕ} {e : Fin t → Fin (r + 1)} (he : Function.Injective e)
    (i : Fin t) : chainOfEmb r t e i.castSucc = chainOfEmb r t e i.succ + 2 ^ (e i : ℕ) := by
  obtain ⟨heq, hnot⟩ := stepRem_succ he i
  change ∑ m ∈ stepRem r t e i.castSucc, 2 ^ (m : ℕ) =
    ∑ m ∈ stepRem r t e i.succ, 2 ^ (m : ℕ) + 2 ^ (e i : ℕ)
  rw [heq, Finset.sum_insert hnot, add_comm]

private lemma chainOfEmb_mem_bitChains {r t : ℕ} (ht : t ≤ r) {e : Fin t → Fin (r + 1)}
    (he : Function.Injective e) : chainOfEmb r t e ∈ bitChains r t := by
  rw [mem_bitChains]; refine ⟨?_, fun k ↦ ?_, fun i ↦ ?_⟩
  · change ∑ m ∈ stepRem r t e 0, 2 ^ (m : ℕ) = _
    rw [show stepRem r t e 0 = Finset.univ from by ext m; simp [stepRem], sum_fin_two_pow]
  · have hwt : binaryWeight (chainOfEmb r t e k) = (stepRem r t e k).card :=
      binaryWeight_sum_fin_two_pow _
    have hfilt : (Finset.univ.filter (fun j : Fin t ↦ (j : ℕ) < k)).card = k :=
      (Finset.card_bij (fun (j : Fin t) _ ↦ (j : ℕ))
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, by
          have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
        (Finset.card_range k)
    have hcard_S : (stepRem r t e k).card = r + 1 - k := by
      rw [stepRem, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_image_of_injective _ he, hfilt]
    rw [hcard_S] at hwt
    have hpos : 0 < chainOfEmb r t e k := by
      by_contra h0; have hz : chainOfEmb r t e k = 0 := by omega
      rw [hz, binaryWeight_zero] at hwt; have hk : (k : ℕ) ≤ t := Nat.lt_succ_iff.mp k.2; omega
    exact ⟨hpos, hwt⟩
  · rw [chainOfEmb_step he i]; obtain ⟨_, hnot⟩ := stepRem_succ he i
    refine bitSub_of_disjoint_equivBitIndices ?_
    change Disjoint (Finset.equivBitIndices (∑ m ∈ stepRem r t e i.succ, 2 ^ (m : ℕ)))
      (Finset.equivBitIndices (∑ m ∈ ({e i} : Finset (Fin (r + 1))), 2 ^ (m : ℕ)))
    rw [equivBitIndices_sum_fin_two_pow, equivBitIndices_sum_fin_two_pow, Finset.disjoint_left]
    intro x hx1 hx2; rw [Finset.mem_image] at hx1 hx2
    obtain ⟨m₁, hm₁, rfl⟩ := hx1; obtain ⟨m₂, hm₂, heq⟩ := hx2
    rw [Finset.mem_singleton] at hm₂; subst hm₂; exact hnot (Fin.val_injective heq ▸ hm₁)

private lemma chainOfEmb_inj {r t : ℕ} {e₁ e₂ : Fin t → Fin (r + 1)}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (heq : chainOfEmb r t e₁ = chainOfEmb r t e₂) : e₁ = e₂ := by
  ext i; have h1 := congrArg (fun d : Fin (t + 1) → ℕ ↦ d i.castSucc - d i.succ) heq
  rw [chainOfEmb_step he₁ i, chainOfEmb_step he₂ i, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left] at h1
  exact congrArg Fin.val (Fin.ext (Nat.pow_right_injective (by norm_num : 1 < 2) h1))

private lemma chainOfEmb_surj {r t : ℕ} {d : Fin (t + 1) → ℕ} (hd : d ∈ bitChains r t) :
    ∃ e ∈ embChains r t, chainOfEmb r t e = d := by
  rw [mem_bitChains] at hd; obtain ⟨hd0, hd_wt, hd_sub⟩ := hd
  have hwt_succ : ∀ i : Fin t, binaryWeight (d i.castSucc) = binaryWeight (d i.succ) + 1 :=
    fun i ↦ by
      have h1 := (hd_wt i.castSucc).2; have h2 := (hd_wt i.succ).2
      have hpos : 0 < binaryWeight (d i.succ) := binaryWeight_pos_of_ne_zero (hd_wt i.succ).1.ne'
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  have hsub_chain : ∀ {j₁ j₂ : Fin (t + 1)}, j₁ ≤ j₂ →
      Finset.equivBitIndices (d j₂) ⊆ Finset.equivBitIndices (d j₁) := fun {j₁ j₂} hle ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    induction k generalizing j₂ with
    | zero => have : j₁ = j₂ := Fin.ext (by omega); subst this; exact Subset.rfl
    | succ k ih =>
      let idx : Fin t := ⟨j₁.1 + k, by have := j₂.2; omega⟩
      have hj_eq : idx.succ = j₂ := Fin.ext (by simp [idx]; omega)
      have hj_le : j₁ ≤ idx.castSucc := by simp [Fin.le_def, idx]
      obtain ⟨_, _, _, _, hsub_step⟩ := bitSub_step_two_pow (hd_sub idx) (hwt_succ idx)
      exact (hj_eq ▸ hsub_step).trans (ih hj_le rfl)
  have hstep : ∀ i : Fin t, ∃ b : Fin (r + 1), d i.castSucc = d i.succ + 2 ^ (b : ℕ) ∧
      (b : ℕ) ∈ Finset.equivBitIndices (d i.castSucc) ∧
      (b : ℕ) ∉ Finset.equivBitIndices (d i.succ) := fun i ↦ by
    obtain ⟨b, hb_eq, hb_in, hb_not, _⟩ := bitSub_step_two_pow (hd_sub i) (hwt_succ i)
    have hb_lt : b < r + 1 := by
      have hmem0 := hsub_chain (Fin.zero_le i.castSucc) hb_in
      rw [hd0, ← sum_fin_two_pow (r + 1), equivBitIndices_sum_fin_two_pow, Finset.mem_image]
        at hmem0
      obtain ⟨m, _, hm⟩ := hmem0; exact hm ▸ m.2
    exact ⟨⟨b, hb_lt⟩, hb_eq, hb_in, hb_not⟩
  choose e he_eq he_in he_not using hstep
  have he_inj : Function.Injective e := by
    intro i₁ i₂ heq; by_contra hne; wlog hlt : i₁ < i₂
    · exact this hd0 hd_wt hd_sub hwt_succ hsub_chain e he_eq he_in he_not heq.symm
        (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hin := hsub_chain (show i₁.succ ≤ i₂.castSucc from hlt) (he_in i₂)
    have hnot := he_not i₁; rw [heq] at hnot; exact hnot hin
  refine ⟨e, mem_embChains.mpr he_inj, ?_⟩
  ext k; induction k using Fin.induction with
  | zero =>
    change ∑ m ∈ stepRem r t e 0, 2 ^ (m : ℕ) = d 0
    rw [show stepRem r t e 0 = Finset.univ from by ext m; simp [stepRem], sum_fin_two_pow, hd0]
  | succ i ih => have hsc := chainOfEmb_step he_inj i; have hsd := he_eq i; omega

private lemma sum_powerset_card_sub_one {r : ℕ} {F : Type*} [CommRing F]
    (S : Finset (Fin (r + 1))) (hSne : S.Nonempty) (x c : F) :
    ∑ T ∈ S.powerset.filter (fun T ↦ T.card = S.card - 1),
        (∏ m ∈ T, x ^ (2 ^ (m : ℕ))) * ∏ m ∈ S \ T, c ^ (2 ^ (m : ℕ)) =
      ∑ m ∈ S, x ^ (∑ k ∈ S.erase m, 2 ^ (k : ℕ)) * c ^ (2 ^ (m : ℕ)) := by
  classical
  symm
  refine Finset.sum_bij (fun m _ ↦ S.erase m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    (fun T hT ↦ ?_) (fun m hm ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _),
      Finset.card_erase_of_mem hm⟩
  · by_contra hne; have hmem := Finset.mem_erase.mpr ⟨hne, hm₁⟩
    rw [← heq] at hmem; exact (Finset.notMem_erase m₁ _) hmem
  · rw [Finset.mem_filter, Finset.mem_powerset] at hT; have hpos := hSne.card_pos
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp
      (show (S \ T).card = 1 by rw [Finset.card_sdiff_of_subset hT.1, hT.2]; omega)
    refine ⟨m, Finset.sdiff_subset (hm ▸ Finset.mem_singleton_self m), ?_⟩
    ext k; simp only [Finset.mem_erase]; refine ⟨fun ⟨hk, hkr⟩ ↦ ?_, fun hkT ↦ ?_⟩
    · by_contra hkT; have h1 : k ∈ S \ T := Finset.mem_sdiff.mpr ⟨hkr, hkT⟩
      rw [hm, Finset.mem_singleton] at h1; exact hk h1
    · have h1 : k ∉ S \ T := fun h ↦ (Finset.mem_sdiff.mp h).2 hkT
      rw [hm, Finset.mem_singleton] at h1; exact ⟨h1, hT.1 hkT⟩
  · have hsdiff : S \ S.erase m = {m} := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      refine ⟨fun ⟨hk, hn⟩ ↦ by_contra fun hne ↦ hn ⟨hne, hk⟩, ?_⟩
      rintro rfl; exact ⟨hm, fun h' ↦ h'.1 rfl⟩
    rw [hsdiff, Finset.prod_singleton, pow_sum_fin]

/-- Embedding-indexed form of `Lemma \ref{def_rth_der}` (`main.tex:1458-1465`): for all `t ≤ r`
and `a : Fin t → F`, `iterDeriv (List.ofFn a) (traceMersenneFunc F r)` equals the trace of the
sum over `embChains r t` plus a function in `rmCodeOver F (r - t : ℤ)`. -/
theorem iterDeriv_traceMersenneFunc_emb {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r t : ℕ} (ht : t ≤ r) (a : Fin t → F) :
    ∃ p ∈ rmCodeOver F ((r : ℤ) - t),
      iterDeriv (List.ofFn a) (traceMersenneFunc F r) =
        (fun x : F ↦ absTrace F (∑ e ∈ embChains r t,
          x ^ (∑ m ∈ remSet r t e, 2 ^ (m : ℕ)) * ∏ i : Fin t, a i ^ (2 ^ (e i : ℕ)))) + p := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  induction t with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [List.ofFn_zero, iterDeriv_nil, add_zero, traceMersenneFunc_def]; ext x; congr 1
    have hemb : embChains r 0 = {Fin.elim0} := by
      ext e; simp only [mem_embChains, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ h ▸ Function.injective_of_subsingleton _⟩
    rw [hemb, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      show remSet r 0 Fin.elim0 = Finset.univ from by ext m; simp [remSet_def], sum_fin_two_pow]
  | succ t ih =>
    let a' : Fin t → F := fun i ↦ a i.castSucc; let c : F := a (Fin.last t)
    obtain ⟨p', hp', hiter⟩ := ih (Nat.le_of_succ_le ht) a'
    let low_fn : F → ZMod 2 := fun x ↦ absTrace F (∑ e ∈ embChains r t,
      ∑ T ∈ (remSet r t e).powerset.filter (fun T ↦ T.card < r - t),
        (∏ m ∈ T, x ^ (2 ^ (m : ℕ))) * (∏ m ∈ remSet r t e \ T, c ^ (2 ^ (m : ℕ))) *
          ∏ i : Fin t, a' i ^ (2 ^ (e i : ℕ)))
    have hlow_mem : low_fn ∈ rmCodeOver F ((r : ℤ) - (t + 1 : ℕ)) := by
      have hsum : low_fn = ∑ e ∈ embChains r t,
          ∑ T ∈ (remSet r t e).powerset.filter (fun T ↦ T.card < r - t),
            fun x : F ↦ absTrace F (((∏ m ∈ remSet r t e \ T, c ^ (2 ^ (m : ℕ))) *
              ∏ i : Fin t, a' i ^ (2 ^ (e i : ℕ))) * x ^ (∑ m ∈ T, 2 ^ (m : ℕ))) := by
        ext x; simp only [low_fn, Finset.sum_apply, absTrace_sum]
        refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
        rw [pow_sum_fin]; congr 1; ring
      rw [hsum]; refine Submodule.sum_mem _ fun e _ ↦ Submodule.sum_mem _ fun T hT ↦ ?_
      rw [Finset.mem_filter] at hT
      exact rmCodeOver_mono F (by rw [binaryWeight_sum_fin_two_pow]; omega)
        (absTrace_mul_pow_mem_rmCodeOver _ _)
    refine ⟨low_fn + deriv c p', Submodule.add_mem _ hlow_mem
      (by convert deriv_mem_rmCodeOver hp' c using 2; omega), ?_⟩
    rw [iterDeriv_ofFn_snoc, hiter, deriv_add]
    have hderiv_S : deriv c (fun x ↦ absTrace F (∑ e ∈ embChains r t,
        x ^ (∑ m ∈ remSet r t e, 2 ^ (m : ℕ)) * ∏ i : Fin t, a' i ^ (2 ^ (e i : ℕ)))) =
        (fun x : F ↦ absTrace F (∑ e ∈ embChains r (t + 1),
          x ^ (∑ m ∈ remSet r (t + 1) e, 2 ^ (m : ℕ)) *
            ∏ i : Fin (t + 1), a i ^ (2 ^ (e i : ℕ)))) + low_fn := by
      ext x; simp only [deriv_apply, low_fn, Pi.add_apply, ← absTrace_add]
      congr 1; rw [← Finset.sum_add_distrib]
      have hexp : ∀ e ∈ embChains r t,
          (x ^ (∑ m ∈ remSet r t e, 2 ^ (m : ℕ)) * ∏ i : Fin t, a' i ^ (2 ^ (e i : ℕ)) +
            (x + c) ^ (∑ m ∈ remSet r t e, 2 ^ (m : ℕ)) *
              ∏ i : Fin t, a' i ^ (2 ^ (e i : ℕ))) =
          (∑ m ∈ remSet r t e, x ^ (∑ k ∈ (remSet r t e).erase m, 2 ^ (k : ℕ)) *
              c ^ (2 ^ (m : ℕ)) * ∏ i : Fin t, a' i ^ (2 ^ (e i : ℕ))) +
            ∑ T ∈ (remSet r t e).powerset.filter (fun T ↦ T.card < r - t),
              (∏ m ∈ T, x ^ (2 ^ (m : ℕ))) * (∏ m ∈ remSet r t e \ T, c ^ (2 ^ (m : ℕ))) *
                ∏ i : Fin t, a' i ^ (2 ^ (e i : ℕ)) := by
        intro e he; rw [mem_embChains] at he
        have hcard : (remSet r t e).card = r + 1 - t := card_remSet he
        have hSne : (remSet r t e).Nonempty := Finset.card_pos.mp (by omega)
        rw [← add_mul, pow_sum_fin, pow_sum_fin]
        have hprod_xc : ∏ m ∈ remSet r t e, (x + c) ^ (2 ^ (m : ℕ)) =
            ∑ T ∈ (remSet r t e).powerset,
              (∏ m ∈ T, x ^ (2 ^ (m : ℕ))) * ∏ m ∈ remSet r t e \ T, c ^ (2 ^ (m : ℕ)) := by
          simp_rw [pow_two_pow_add]; exact Finset.prod_add _ _ _
        rw [hprod_xc, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Subset.rfl),
          Finset.sdiff_self, Finset.prod_empty, mul_one, ← add_assoc, CharTwo.add_self_eq_zero,
          zero_add]
        let highP := (remSet r t e).powerset.filter (fun T ↦ T.card = (remSet r t e).card - 1)
        let lowP := (remSet r t e).powerset.filter (fun T ↦ T.card < r - t)
        have hpart : (remSet r t e).powerset.erase (remSet r t e) = highP ∪ lowP := by
          ext T; simp only [highP, lowP, Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
            Finset.mem_powerset]
          refine ⟨fun ⟨hne, hsub⟩ ↦ ?_, ?_⟩
          · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
            rw [hcard] at hlt; rcases eq_or_lt_of_le (show T.card ≤ r - t by omega) with h | h
            · exact Or.inl ⟨hsub, by omega⟩
            · exact Or.inr ⟨hsub, h⟩
          · rintro (⟨hsub, h⟩ | ⟨hsub, h⟩) <;>
              exact ⟨fun heq ↦ by rw [heq, hcard] at h; omega, hsub⟩
        have hdisj : Disjoint highP lowP := by
          rw [Finset.disjoint_filter]; intro T _ h1 h2; omega
        rw [hpart, Finset.sum_union hdisj, add_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1; rw [← Finset.sum_mul, sum_powerset_card_sub_one (remSet r t e) hSne x c,
          Finset.sum_mul]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun q _ ↦ Fin.snoc q.fst q.snd) ?_ ?_ ?_ ?_
      · rintro ⟨e, m⟩ hp
        rw [Finset.mem_sigma, mem_embChains, remSet_def, Finset.mem_sdiff, Finset.mem_image] at hp
        rw [mem_embChains]; intro i₁ i₂ heq
        induction i₁ using Fin.lastCases with
        | last =>
          induction i₂ using Fin.lastCases with
          | last => rfl
          | cast i₂ =>
            rw [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact absurd ⟨i₂, Finset.mem_univ _, heq.symm⟩ hp.2.2
        | cast i₁ =>
          induction i₂ using Fin.lastCases with
          | last =>
            rw [Fin.snoc_castSucc, Fin.snoc_last] at heq
            exact absurd ⟨i₁, Finset.mem_univ _, heq⟩ hp.2.2
          | cast i₂ =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at heq
            exact congrArg Fin.castSucc (hp.1 heq)
      · rintro ⟨e₁, m₁⟩ _ ⟨e₂, m₂⟩ _ heq
        have hm : m₁ = m₂ := by simpa [Fin.snoc_last] using congrFun heq (Fin.last t)
        have he : e₁ = e₂ := funext fun j ↦ by
          simpa [Fin.snoc_castSucc] using congrFun heq j.castSucc
        subst he hm; rfl
      · intro e' he'; rw [mem_embChains] at he'
        let e : Fin t → Fin (r + 1) := fun i ↦ e' i.castSucc
        have hm_rem : e' (Fin.last t) ∈ remSet r t e := by
          rw [remSet_def, Finset.mem_sdiff, Finset.mem_image]; refine ⟨Finset.mem_univ _, ?_⟩
          rintro ⟨i, _, hi⟩; have := congrArg Fin.val (he' hi)
          simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        refine ⟨⟨e, e' (Fin.last t)⟩, Finset.mem_sigma.mpr ⟨mem_embChains.mpr
          (fun i₁ i₂ h ↦ Fin.castSucc_injective _ (he' h)), hm_rem⟩, ?_⟩
        ext j; exact Fin.lastCases (by simp [Fin.snoc_last])
          (fun i ↦ by simp [e, Fin.snoc_castSucc]) j
      · rintro ⟨e, m⟩ _
        have hrem_eq : remSet r (t + 1) (Fin.snoc e m) = (remSet r t e).erase m := by
          ext k; simp only [remSet_def, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
            true_and, Finset.mem_image]
          refine ⟨fun hk ↦ ⟨fun hkm ↦ hk ⟨Fin.last t, by simp [Fin.snoc_last, hkm]⟩,
            fun ⟨i, hi⟩ ↦ hk ⟨i.castSucc, by simp [Fin.snoc_castSucc, hi]⟩⟩,
            fun ⟨hkm, hk_e⟩ ⟨j, hj⟩ ↦ Fin.lastCases (fun hj' ↦ hkm (by simpa using hj'.symm))
              (fun i hj' ↦ hk_e ⟨i, by simpa using hj'⟩) j hj⟩
        rw [hrem_eq, Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, a', c]
        ring
    rw [hderiv_S]; ext x; simp only [Pi.add_apply]; ring

/-- `Lemma \ref{def_rth_der}` (`main.tex:1458-1465`): for all `t ≤ r` and all `a : Fin t → F`
(without needing distinctness or nonzeroness), the `t`-th iterated derivative of
`traceMersenneFunc F r` along `a` equals
`x ↦ tr_n(∑ d ∈ bitChains r t, x ^ (d (Fin.last t)) * ∏ i : Fin t, a i ^ (d i.castSucc - d i.succ))`
plus a Boolean function `p ∈ rmCodeOver F (r - t : ℤ)`. -/
theorem iterDeriv_traceMersenneFunc {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r t : ℕ} (ht : t ≤ r) (a : Fin t → F) :
    ∃ p ∈ rmCodeOver F ((r : ℤ) - t),
      iterDeriv (List.ofFn a) (traceMersenneFunc F r) =
        (fun x : F ↦ absTrace F (∑ d ∈ bitChains r t,
          x ^ (d (Fin.last t)) * ∏ i : Fin t, a i ^ (d i.castSucc - d i.succ))) + p := by
  obtain ⟨p, hp, hiter⟩ := iterDeriv_traceMersenneFunc_emb ht a; refine ⟨p, hp, ?_⟩
  rw [hiter]; ext x; simp only [Pi.add_apply]; congr 2
  refine Finset.sum_bij (s := embChains r t) (t := bitChains r t) (fun e _ ↦ chainOfEmb r t e)
    (fun _ he ↦ chainOfEmb_mem_bitChains ht (mem_embChains.mp he))
    (fun _ h₁ _ h₂ heq ↦ chainOfEmb_inj (mem_embChains.mp h₁) (mem_embChains.mp h₂) heq)
    (fun _ hd ↦ by obtain ⟨e, he, h⟩ := chainOfEmb_surj hd; exact ⟨e, he, h⟩) (fun e he ↦ ?_)
  have he_inj := mem_embChains.mp he
  change x ^ (∑ m ∈ remSet r t e, 2 ^ (m : ℕ)) * _ =
    x ^ (∑ m ∈ stepRem r t e t, 2 ^ (m : ℕ)) * _
  rw [show stepRem r t e t = remSet r t e from by ext m; simp [stepRem, remSet_def]]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [chainOfEmb_step he_inj i, Nat.add_sub_cancel_left]

end BitChainsAndDerivs

/-! ### 2. Moore determinant in characteristic `2` and quadraticity of derivatives -/

section MooreDeterminant

private lemma zmod_two_smul_pow_two_pow {F : Type*} [Ring F] [Algebra (ZMod 2) F]
    (c : ZMod 2) (x : F) (k : ℕ) :
    (c • x) ^ (2 ^ k) = (algebraMap (ZMod 2) F c) * x ^ (2 ^ k) := by
  have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hc c with rfl | rfl
  · simp [zero_pow (pow_ne_zero k two_ne_zero)]
  · simp

/-- Moore determinant nonvanishing in characteristic `2`: if `v : Fin m → F` is linearly
independent over `ZMod 2`, then the matrix `(v i) ^ (2 ^ (j : ℕ))` has nonzero determinant. -/
theorem det_frobeniusMatrix_ne_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    {v : Fin m → F} (hv : LinearIndependent (ZMod 2) v) :
    (Matrix.of (fun i j : Fin m ↦ (v i) ^ (2 ^ (j : ℕ)))).det ≠ 0 := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.det_isEmpty]; exact one_ne_zero
  · intro hdet
    let M : Matrix (Fin m) (Fin m) F := Matrix.of (fun i j ↦ (v i) ^ (2 ^ (j : ℕ)))
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let Q : Polynomial F := ∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (2 ^ (j : ℕ))
    have hQ0 : Q ≠ 0 := by
      have hex : ∃ j₀ : Fin m, c j₀ ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hc0 (funext hnone)
      obtain ⟨j₀, hj₀⟩ := hex; intro hQz
      have hcoeff := congrArg (fun P : Polynomial F ↦ P.coeff (2 ^ (j₀ : ℕ))) hQz
      simp only [Q, poly_finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hcoeff
      have hinj : ∀ j : Fin m, 2 ^ (j₀ : ℕ) = 2 ^ (j : ℕ) ↔ j = j₀ := fun j ↦
        ⟨fun heq ↦ Fin.ext ((Nat.pow_right_injective (by norm_num : 1 < 2) heq).symm),
          fun h ↦ h ▸ rfl⟩
      simp_rw [hinj, Finset.sum_ite_eq', Finset.mem_univ,
        ite_eq_left_iff.mpr (fun h ↦ absurd True.intro h)] at hcoeff
      exact hj₀ hcoeff
    have hQ_deg : Q.natDegree ≤ 2 ^ (m - 1) :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
    have hQ_eval : ∀ α : Fin m → ZMod 2, Q.eval (∑ i : Fin m, α i • v i) = 0 := fun α ↦ by
      dsimp only [Q]; rw [poly_eval_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hlin : ∑ j : Fin m, c j * (∑ i : Fin m, α i • v i) ^ (2 ^ (j : ℕ)) =
          ∑ i : Fin m, algebraMap (ZMod 2) F (α i) *
            (∑ j : Fin m, c j * (v i) ^ (2 ^ (j : ℕ))) := by
        simp_rw [sum_pow_two_pow, zmod_two_smul_pow_two_pow, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hlin]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congrFun hMc i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      have hi' : ∑ j : Fin m, c j * (v i) ^ (2 ^ (j : ℕ)) = 0 := by
        convert hi using 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hi', mul_zero]
    let φ : (Fin m → ZMod 2) → F := fun α ↦ ∑ i : Fin m, α i • v i
    have hφ_inj : Function.Injective φ := fun α β h ↦ by
      ext i; exact Fintype.linearIndependent_iffₛ.mp hv α β h i
    have hR_sub : (Finset.univ : Finset (Fin m → ZMod 2)).image φ ⊆ Q.roots.toFinset :=
      fun x hx ↦ by
        rw [Finset.mem_image] at hx; obtain ⟨α, _, rfl⟩ := hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def]; exact hQ_eval α
    have hcard_le : 2 ^ m ≤ 2 ^ (m - 1) := by
      have hcardR : #((Finset.univ : Finset (Fin m → ZMod 2)).image φ) = 2 ^ m := by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]
      calc 2 ^ m = _ := hcardR.symm
        _ ≤ #Q.roots.toFinset := Finset.card_le_card hR_sub
        _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ 2 ^ (m - 1) := hQ_deg
    have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

/-- In characteristic `2`, the permutation sum `∑ σ, ∏ i, v i ^ (2 ^ σ i)` equals the Moore
determinant and is nonzero whenever `v : Fin m → F` is `ZMod 2`-linearly independent. -/
theorem sum_perm_pow_two_pow_ne_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    {v : Fin m → F} (hv : LinearIndependent (ZMod 2) v) :
    ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, (v i) ^ (2 ^ (σ i : ℕ)) ≠ 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hdet : (Matrix.of (fun i j : Fin m ↦ (v i) ^ (2 ^ (j : ℕ)))).det =
      ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, (v i) ^ (2 ^ (σ i : ℕ)) := by
    rw [Matrix.det_apply]
    have hsign : ∀ (σ : Equiv.Perm (Fin m)) (x : F), Equiv.Perm.sign σ • x = x := fun σ x ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]
      · rw [h]; change (-1 : ℤ) • x = x; rw [neg_one_zsmul, CharTwo.neg_eq]
    simp_rw [hsign, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun σ ↦ ?_
    refine (Fintype.prod_equiv σ.symm _ _ fun i ↦ ?_).symm; simp
  rw [← hdet]; exact det_frobeniusMatrix_ne_zero hv

/-- Every `(r - 1)`-th order derivative of `traceMersenneFunc F r` (`r ≥ 1`) is a quadratic
Boolean function. -/
theorem isQuadraticFunction_iterDeriv_traceMersenneFunc {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : 1 ≤ r) (a : Fin (r - 1) → F) :
    IsQuadraticFunction F (iterDeriv (List.ofFn a) (traceMersenneFunc F r)) := by
  rw [isQuadraticFunction_iff]
  have hmem := iterDeriv_mem_rmCodeOver (List.ofFn a) (traceMersenneFunc_mem_rmCodeOver F r)
  rw [List.length_ofFn] at hmem; convert hmem using 2; omega

end MooreDeterminant

end Papers.arxiv_2309_11229
