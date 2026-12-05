module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Nadezhda Voronova, "Approximate
   degree lower bounds for oracle identification problems", arXiv:2303.03921,
   https://arxiv.org/abs/2303.03921. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Approximate Degree Lower Bounds of Oracle Identification Problems

This module formalizes the core definitions from Mark Bun and Nadezhda Voronova,
"Approximate degree lower bounds for oracle identification problems" (arXiv:2303.03921),
Section 3.1–3.2 and Section 4.1:

- Bounded polynomial approximation and `ε`-approximate degree for partial Boolean functions,
  together with the quantum polynomial-method bridge via
  `Cslib.Quantum.measureProb_run_mem_lowDegree`.
- Greater-than functions `GT_i` and the decision ordered search problem `OS_{2^n}`.
- Good bases `R`, inner-product oracles `Y[R](r, x)`, and Parity Under Randomness `PUR[R]_r`.
- Substring functions `χ_s`, anchored substring functions `φ_{i, s}`, and the hidden string
  (`HS_{2^{n+1}-1}`) and anchored hidden string (`AHS_{2^{n+2}-n-4}`) decision problems.
-/

public section

namespace Papers.arxiv_2303_03921

open Cslib Cslib.BitString Finset
open scoped BigOperators NNReal

/-! ### Partial Boolean Function Approximate Degree -/

/-- A real function `p : BitString N → ℝ` is a bounded `ε`-approximation to a partial Boolean
function `f` on promise domain `D ⊆ BitString N` if `|p x - f x| ≤ ε` for all `x ∈ D` and
`-ε ≤ p x ≤ 1 + ε` for all `x : BitString N`. -/
@[expose] def IsBoundedApproxPoly {N : ℕ} (D : Set (BitString N)) (f : BooleanFunction N)
    (ε : ℝ) (p : BitString N → ℝ) : Prop :=
  (∀ x ∈ D, |p x - bitVal ℝ (f x)| ≤ ε) ∧ (∀ x, -ε ≤ p x ∧ p x ≤ 1 + ε)

/-- The `ε`-approximate degree `adeg_ε(f)` of a partial Boolean function `f` on domain `D`:
the least total degree `d` of a polynomial `p ∈ lowDegree ℝ (Fin N) d` that is a bounded
`ε`-approximation to `f` on `D`. -/
noncomputable def partialApproxDegree {N : ℕ} (ε : ℝ) (D : Set (BitString N))
    (f : BooleanFunction N) : ℕ :=
  sInf {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin N) d, IsBoundedApproxPoly D f ε p}

/-- The standard (`1/3`)-approximate degree `adeg(f) = adeg_{1/3}(f)` of a partial Boolean
function. -/
noncomputable abbrev partialApproxDegreeStd {N : ℕ} (D : Set (BitString N))
    (f : BooleanFunction N) : ℕ :=
  partialApproxDegree (1 / 3) D f

/-- A polynomial of degree at most `d` bounded-`ε`-approximating `f` on `D` bounds
`partialApproxDegree ε D f` by `d`. -/
theorem partialApproxDegree_le_of_mem_lowDegree {N d : ℕ} {ε : ℝ} {D : Set (BitString N)}
    {f : BooleanFunction N} {p : BitString N → ℝ} (hp : p ∈ lowDegree ℝ (Fin N) d)
    (happrox : IsBoundedApproxPoly D f ε p) :
    partialApproxDegree ε D f ≤ d :=
  Nat.sInf_le ⟨p, hp, happrox⟩

/-- For `0 ≤ ε`, the feasible set for `partialApproxDegree` is nonempty (witnessed by the
exact multilinear extension of `f`) and the infimum is attained. -/
theorem exists_mem_lowDegree_partialApproxDegree {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (D : Set (BitString N)) (f : BooleanFunction N) :
    ∃ p ∈ lowDegree ℝ (Fin N) (partialApproxDegree ε D f), IsBoundedApproxPoly D f ε p := by
  have hmem : N ∈ {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin N) d, IsBoundedApproxPoly D f ε p} := by
    refine ⟨fun x => bitVal ℝ (f x), ?_, ?_, ?_⟩
    · simpa only [Fintype.card_fin] using mem_lowDegree_self (R := ℝ) (fun x => bitVal ℝ (f x))
    · intro x _
      simpa using hε
    · intro x
      dsimp only
      cases f x <;> simp only [bitVal_false, bitVal_true] <;> constructor <;> linarith
  exact Nat.sInf_mem ⟨N, hmem⟩

/-- For `0 ≤ ε`, `partialApproxDegree ε D f ≤ N`. -/
theorem partialApproxDegree_le_card {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (D : Set (BitString N))
    (f : BooleanFunction N) : partialApproxDegree ε D f ≤ N := by
  refine partialApproxDegree_le_of_mem_lowDegree (p := fun x => bitVal ℝ (f x)) ?_
    ⟨fun x _ => by simpa using hε, fun x => ?_⟩
  · simpa only [Fintype.card_fin] using mem_lowDegree_self (R := ℝ) (fun x => bitVal ℝ (f x))
  · dsimp only
    cases f x <;> simp only [bitVal_false, bitVal_true] <;> constructor <;> linarith

/-- `partialApproxDegree` is antitone in the error tolerance `ε`. -/
theorem partialApproxDegree_antitone {N : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h : ε₁ ≤ ε₂)
    (D : Set (BitString N)) (f : BooleanFunction N) :
    partialApproxDegree ε₂ D f ≤ partialApproxDegree ε₁ D f := by
  obtain ⟨p, hp, hD, hB⟩ := exists_mem_lowDegree_partialApproxDegree hε₁ D f
  exact partialApproxDegree_le_of_mem_lowDegree hp
    ⟨fun x hx => (hD x hx).trans h,
      fun x => ⟨by linarith [(hB x).1], by linarith [(hB x).2]⟩⟩

/-- Partial approximate degree depends only on the values of `f` on the promise domain `D`. -/
theorem partialApproxDegree_congr {N : ℕ} {ε : ℝ} {D : Set (BitString N)}
    {f g : BooleanFunction N} (hfg : ∀ x ∈ D, f x = g x) :
    partialApproxDegree ε D f = partialApproxDegree ε D g := by
  refine congrArg sInf (Set.ext fun d => ?_)
  constructor <;> rintro ⟨p, hp, hD, hB⟩ <;> refine ⟨p, hp, fun x hx => ?_, hB⟩
  · rw [← hfg x hx]; exact hD x hx
  · rw [hfg x hx]; exact hD x hx

/-- Negating the output preserves `partialApproxDegree`. -/
theorem partialApproxDegree_not {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (D : Set (BitString N))
    (f : BooleanFunction N) :
    partialApproxDegree ε D (fun x => !f x) = partialApproxDegree ε D f := by
  have key (g : BooleanFunction N) :
      partialApproxDegree ε D g ≤ partialApproxDegree ε D (fun x => !g x) := by
    obtain ⟨p, hp, hD, hB⟩ := exists_mem_lowDegree_partialApproxDegree hε D (fun x => !g x)
    refine partialApproxDegree_le_of_mem_lowDegree (one_sub_mem_lowDegree hp) ⟨fun x hx => ?_, ?_⟩
    · have h1 := hD x hx
      rw [bitVal_not, ← abs_neg] at h1
      convert h1 using 2
      simp only [Pi.sub_apply, Pi.one_apply]
      ring
    · intro x
      simp only [Pi.sub_apply, Pi.one_apply]
      exact ⟨by linarith [(hB x).2], by linarith [(hB x).1]⟩
  refine le_antisymm ?_ (key f)
  simpa only [Bool.not_not] using key (fun x => !f x)

/-- On the total domain `Set.univ`, `partialApproxDegree` coincides with
`Cslib.QueryComplexity.approxDegree`. -/
theorem partialApproxDegree_univ_eq {N : ℕ} (ε : ℝ≥0) (f : BooleanFunction N) :
    partialApproxDegree (ε : ℝ) Set.univ f = QueryComplexity.approxDegree ε f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpf⟩ := QueryComplexity.exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    refine partialApproxDegree_le_of_mem_lowDegree hp ⟨fun x _ => hpf x, fun x => ?_⟩
    have h := abs_le.mp (hpf x)
    cases hf : f x <;> simp only [hf, bitVal_false, bitVal_true] at h <;> constructor <;> linarith
  · obtain ⟨p, hp, hD, _⟩ := exists_mem_lowDegree_partialApproxDegree ε.2 Set.univ f
    exact QueryComplexity.approxDegree_le_of_mem_lowDegree hp fun x => hD x (Set.mem_univ x)

/-- **Polynomial method for partial Boolean functions** (Beals–Buhrman–Cleve–Mosca–de Wolf):
any `T`-query quantum algorithm with a unit initial state that computes `f` on promise domain `D`
with error at most `ε ≥ 0` satisfies `partialApproxDegree ε D f ≤ 2 * T`. -/
theorem partialApproxDegree_le_two_mul_quantum {N : ℕ} {W : Type*} [Fintype W]
    {D : Set (BitString N)} {f : BooleanFunction N} {ε : ℝ} (hε : 0 ≤ ε)
    (U : ℕ → Quantum.State N W →ₗᵢ[ℂ] Quantum.State N W) {ψ₀ : Quantum.State N W}
    (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) (S : Finset (Fin N × Bool × W))
    (h : ∀ x ∈ D, |Quantum.measureProb (Quantum.run U ψ₀ x T) S - bitVal ℝ (f x)| ≤ ε) :
    partialApproxDegree ε D f ≤ 2 * T := by
  refine partialApproxDegree_le_of_mem_lowDegree
    (Quantum.measureProb_run_mem_lowDegree U ψ₀ T S) ⟨h, fun x => ?_⟩
  have h0 : 0 ≤ Quantum.measureProb (Quantum.run U ψ₀ x T) S := Quantum.measureProb_nonneg _ S
  have h1 : Quantum.measureProb (Quantum.run U ψ₀ x T) S ≤ 1 := by
    have hle := Quantum.measureProb_le_measureProb_univ (Quantum.run U ψ₀ x T) S
    rw [Quantum.measureProb_univ, Quantum.norm_run, hψ₀] at hle
    simpa using hle
  exact ⟨by linarith, by linarith⟩

/-! ### MSB-First Binary Representation, Greater-Than, and Ordered Search -/

/-- The natural number represented by `x : BitString n` in MSB-first binary notation,
`∑ k : Fin n, x k * 2 ^ (n - 1 - k)`. -/
@[expose] def toNatMSB {n : ℕ} (x : BitString n) : ℕ :=
  ∑ k : Fin n, if x k then 2 ^ (n - 1 - k.1) else 0

/-- The MSB-first `n`-bit binary representation of a natural number `k`. -/
@[expose] def ofNatMSB (n : ℕ) (k : ℕ) : BitString n :=
  fun j => Nat.testBit k (n - 1 - j.1)

/-- Bit `j` of `ofNatMSB n k` equals `Nat.testBit k (n - 1 - j.1)`. -/
theorem ofNatMSB_apply (n k : ℕ) (j : Fin n) :
    ofNatMSB n k j = Nat.testBit k (n - 1 - j.1) := rfl

/-- `toNatMSB x` is strictly less than `2 ^ n`. -/
theorem toNatMSB_lt {n : ℕ} (x : BitString n) : toNatMSB x < 2 ^ n := by
  induction n with
  | zero => simp [toNatMSB]
  | succ n ih =>
    rw [toNatMSB, Fin.sum_univ_succ]
    have htail : (∑ j : Fin n, if x j.succ then 2 ^ (n - 1 - j.1) else 0) < 2 ^ n :=
      ih (fun j => x j.succ)
    have hconv : (∑ j : Fin n, if x j.succ then 2 ^ (n + 1 - 1 - j.succ.1) else 0) =
        ∑ j : Fin n, if x j.succ then 2 ^ (n - 1 - j.1) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      simp only [Fin.val_succ]
      omega
    rw [hconv]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    split_ifs <;> rw [pow_succ'] <;> omega

/-- `toNatMSB (ofNatMSB n k) = k` whenever `k < 2 ^ n`. -/
theorem toNatMSB_ofNatMSB {n k : ℕ} (hk : k < 2 ^ n) : toNatMSB (ofNatMSB n k) = k := by
  induction n generalizing k with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hk; simp [toNatMSB, hk]
  | succ n ih =>
    rw [toNatMSB, Fin.sum_univ_succ]
    have hconv : (∑ j : Fin n, if ofNatMSB (n + 1) k j.succ then
          2 ^ (n + 1 - 1 - j.succ.1) else 0) =
        toNatMSB (ofNatMSB n (k % 2 ^ n)) := by
      rw [toNatMSB]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : n + 1 - 1 - j.succ.1 = n - 1 - j.1 := by simp only [Fin.val_succ]; omega
      have hbit : ofNatMSB (n + 1) k j.succ = ofNatMSB n (k % 2 ^ n) j := by
        simp only [ofNatMSB, hidx, Nat.testBit_mod_two_pow]
        have hlt : n - 1 - j.1 < n := by omega
        simp [hlt]
      rw [hbit, hidx]
    rw [hconv, ih (Nat.mod_lt k (by positivity))]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, ofNatMSB]
    set q := k / 2 ^ n
    have hdiv : q < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hk
    have hmod : 2 ^ n * q + k % 2 ^ n = k := Nat.div_add_mod k (2 ^ n)
    have hq_cases : q = 0 ∨ q = 1 := by revert hdiv; generalize q = m; omega
    have htb : Nat.testBit k n = decide (q = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases hq_cases with h0 | h1
      · simp [q, h0]
      · simp [q, h1]
    rw [htb]
    rcases hq_cases with h0 | h1
    · rw [h0] at hmod
      simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      simpa using hmod
    · rw [h1] at hmod
      simp only [h1, decide_true, ↓reduceIte]
      simpa [mul_one] using hmod

/-- `ofNatMSB n (toNatMSB x) = x` for every `x : BitString n`. -/
theorem ofNatMSB_toNatMSB {n : ℕ} (x : BitString n) : ofNatMSB n (toNatMSB x) = x := by
  induction n with
  | zero => funext j; exact j.elim0
  | succ n ih =>
    have hdecomp :
        toNatMSB x = (if x 0 then 2 ^ n else 0) + toNatMSB (fun j : Fin n => x j.succ) := by
      rw [toNatMSB, Fin.sum_univ_succ, toNatMSB]
      refine congrArg ((if x 0 then 2 ^ n else 0) + ·) (Finset.sum_congr rfl fun j _ => ?_)
      congr 2
      simp only [Fin.val_succ]
      omega
    have htail_lt : toNatMSB (fun j : Fin n => x j.succ) < 2 ^ n := toNatMSB_lt _
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [ofNatMSB, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hdecomp,
        Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases hx : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.div_eq_of_lt htail_lt]; rfl
      · simp only [↓reduceIte]
        have hq : (2 ^ n + toNatMSB (fun j : Fin n => x j.succ)) / 2 ^ n = 1 := by
          rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt htail_lt]
        rw [hq]; rfl
    · have hidx : n + 1 - 1 - i.succ.1 = n - 1 - i.1 := by simp only [Fin.val_succ]; omega
      have hlt : n - 1 - i.1 < n := by omega
      have hmod : toNatMSB x % 2 ^ n = toNatMSB (fun j : Fin n => x j.succ) := by
        rw [hdecomp]
        cases x 0
        · simp [Nat.mod_eq_of_lt htail_lt]
        · simp [Nat.add_mod_left, Nat.mod_eq_of_lt htail_lt]
      have hrec := congrFun (ih (fun j : Fin n => x j.succ)) i
      simpa only [ofNatMSB, hidx, ← hmod, Nat.testBit_mod_two_pow, hlt, decide_true,
        Bool.true_and] using hrec

/-- Explicit equivalence between `BitString n` and `Fin (2 ^ n)` via MSB-first binary encoding. -/
@[expose] def equivFinPow (n : ℕ) : BitString n ≃ Fin (2 ^ n) where
  toFun x := ⟨toNatMSB x, toNatMSB_lt x⟩
  invFun k := ofNatMSB n k.1
  left_inv := ofNatMSB_toNatMSB
  right_inv k := Fin.ext (toNatMSB_ofNatMSB k.2)

/-- If two `n`-bit strings agree on all indices `< k` and differ at `k`, then
`toNatMSB x ≤ toNatMSB y` holds iff `x k = false` and `y k = true`. -/
theorem toNatMSB_le_iff_of_first_diff {n : ℕ} {x y : BitString n} (k : Fin n)
    (hpre : ∀ j : Fin n, j.1 < k.1 → x j = y j) (hdiff : x k ≠ y k) :
    toNatMSB x ≤ toNatMSB y ↔ x k = false ∧ y k = true := by
  have hsplit (z : BitString n) :
      toNatMSB z =
        (∑ j ∈ univ.filter (fun j : Fin n => j.1 < k.1), if z j then 2 ^ (n - 1 - j.1) else 0) +
        (if z k then 2 ^ (n - 1 - k.1) else 0) +
        (∑ j ∈ univ.filter (fun j : Fin n => k.1 < j.1), if z j then 2 ^ (n - 1 - j.1) else 0) := by
    rw [toNatMSB]
    have hunion : (univ : Finset (Fin n)) =
        (univ.filter fun j : Fin n => j.1 < k.1) ∪
          ({k} ∪ univ.filter fun j : Fin n => k.1 < j.1) := by
      ext j
      simp only [mem_univ, mem_union, mem_filter, true_and, mem_singleton, true_iff]
      rcases lt_trichotomy j.1 k.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (univ.filter fun j : Fin n => j.1 < k.1)
        ({k} ∪ univ.filter fun j : Fin n => k.1 < j.1) := by
      rw [disjoint_left]
      intro j hj1 hj2
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton] at hj1 hj2
      rcases hj2 with rfl | hj2 <;> omega
    have hd2 : Disjoint ({k} : Finset (Fin n)) (univ.filter fun j : Fin n => k.1 < j.1) := by
      rw [disjoint_singleton_left]; simp
    conv_lhs => rw [hunion]
    rw [sum_union hd1, sum_union hd2, sum_singleton, add_assoc]
  have htail_bound (z : BitString n) :
      (∑ j ∈ univ.filter (fun j : Fin n => k.1 < j.1), if z j then 2 ^ (n - 1 - j.1) else 0) <
        2 ^ (n - 1 - k.1) := by
    have hle : (∑ j ∈ univ.filter (fun j : Fin n => k.1 < j.1),
          if z j then 2 ^ (n - 1 - j.1) else 0) ≤
        ∑ m ∈ range (n - 1 - k.1), 2 ^ m := by
      have hinj : ∀ j ∈ univ.filter (fun j : Fin n => k.1 < j.1),
          n - 1 - j.1 ∈ range (n - 1 - k.1) := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and, mem_range] at hj ⊢
        omega
      calc (∑ j ∈ univ.filter (fun j : Fin n => k.1 < j.1),
              if z j then 2 ^ (n - 1 - j.1) else 0)
          ≤ ∑ j ∈ univ.filter (fun j : Fin n => k.1 < j.1), 2 ^ (n - 1 - j.1) :=
            sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
        _ = ∑ m ∈ (univ.filter (fun j : Fin n => k.1 < j.1)).image (fun j : Fin n => n - 1 - j.1),
              2 ^ m := by
            rw [sum_image]
            intro a _ b _ hab
            dsimp only at hab
            have ha := a.2
            have hb := b.2
            ext; omega
        _ ≤ ∑ m ∈ range (n - 1 - k.1), 2 ^ m :=
            sum_le_sum_of_subset (image_subset_iff.mpr hinj)
    have hgeom : ∑ m ∈ range (n - 1 - k.1), 2 ^ m < 2 ^ (n - 1 - k.1) := by
      have h := Nat.geomSum_eq (m := 2) (by decide) (n - 1 - k.1)
      have h1 : 1 ≤ 2 ^ (n - 1 - k.1) := Nat.one_le_two_pow
      omega
    exact lt_of_le_of_lt hle hgeom
  have hpre_eq :
      (∑ j ∈ univ.filter (fun j : Fin n => j.1 < k.1), if x j then 2 ^ (n - 1 - j.1) else 0) =
      (∑ j ∈ univ.filter (fun j : Fin n => j.1 < k.1), if y j then 2 ^ (n - 1 - j.1) else 0) :=
    sum_congr rfl fun j hj => by rw [hpre j (mem_filter.mp hj).2]
  rw [hsplit x, hsplit y, hpre_eq]
  have htx := htail_bound x
  have hty := htail_bound y
  cases hx : x k <;> cases hy : y k
  · exact absurd (hx.trans hy.symm) hdiff
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, and_self, iff_true]
    omega
  · simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    exact ⟨fun h => by omega, fun h => absurd h.1 Bool.false_ne_true.symm⟩
  · exact absurd (hx.trans hy.symm) hdiff

/-- The greater-than function `GT_i(x)` (Definition in Section 3.1): `1` iff `x ≤ i` as `n`-bit
binary numbers. -/
@[expose] def greaterThan {n : ℕ} (i x : BitString n) : Bool :=
  decide (toNatMSB x ≤ toNatMSB i)

/-- Characterization of `greaterThan i x` via `toNatMSB`. -/
theorem greaterThan_eq_decide {n : ℕ} (i x : BitString n) :
    greaterThan i x = decide (toNatMSB x ≤ toNatMSB i) := rfl

/-- The ordered-search input vector `(GT_{0^n}(x), …, GT_{1^n}(x)) = 0^k 1^{2^n - k}` where
`k = toNatMSB x`. -/
@[expose] def osVector {n : ℕ} (x : BitString n) : BitString (2 ^ n) :=
  fun j => greaterThan (ofNatMSB n j.1) x

/-- Coordinate `j` of `osVector x` equals `greaterThan (ofNatMSB n j.1) x`. -/
theorem osVector_eq_greaterThan {n : ℕ} (x : BitString n) (j : Fin (2 ^ n)) :
    osVector x j = greaterThan (ofNatMSB n j.1) x := rfl

/-- Explicit formula `osVector x j = decide (toNatMSB x ≤ j.1)`. -/
@[simp] theorem osVector_apply {n : ℕ} (x : BitString n) (j : Fin (2 ^ n)) :
    osVector x j = decide (toNatMSB x ≤ j.1) := by
  simp [osVector, greaterThan, toNatMSB_ofNatMSB j.2]

/-- The number of `false` entries in `osVector x` equals `toNatMSB x`. -/
theorem card_filter_osVector_false {n : ℕ} (x : BitString n) :
    #(univ.filter fun j : Fin (2 ^ n) => osVector x j = false) = toNatMSB x := by
  have hsub : (univ.filter fun j : Fin (2 ^ n) => osVector x j = false) =
      (range (toNatMSB x)).attach.image
        (fun a => ⟨a.1, lt_trans (mem_range.mp a.2) (toNatMSB_lt x)⟩) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, osVector_apply, decide_eq_false_iff_not, not_le,
      mem_image, mem_attach, Subtype.exists, mem_range]
    exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨a, ha, hja⟩ => by simpa [← hja] using ha⟩
  rw [hsub, card_image_of_injective]
  · simp
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

/-- `osVector` is injective on `BitString n`. -/
theorem osVector_injective {n : ℕ} : Function.Injective (@osVector n) := by
  intro x y hxy
  have hcard : toNatMSB x = toNatMSB y := by
    rw [← card_filter_osVector_false x, ← card_filter_osVector_false y, hxy]
  rw [← ofNatMSB_toNatMSB x, ← ofNatMSB_toNatMSB y, hcard]

/-- The promise domain `{0^k 1^{2^n - k} | k < 2^n}` of the ordered search problem `OS_{2^n}`. -/
abbrev orderedSearchDomain (n : ℕ) : Set (BitString (2 ^ n)) :=
  Set.range osVector

/-- Characterization of `orderedSearchDomain n` as threshold strings `0^k 1^{2^n - k}`. -/
theorem mem_orderedSearchDomain_iff {n : ℕ} {y : BitString (2 ^ n)} :
    y ∈ orderedSearchDomain n ↔ ∃ k : Fin (2 ^ n), ∀ j : Fin (2 ^ n), y j = decide (k.1 ≤ j.1) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨toNatMSB x, toNatMSB_lt x⟩, fun j => osVector_apply x j⟩
  · rintro ⟨k, hk⟩
    refine ⟨ofNatMSB n k.1, funext fun j => ?_⟩
    rw [osVector_apply, toNatMSB_ofNatMSB k.2, hk j]

/-- The decision ordered search function `OS_{2^n}` (Definition in Section 3.1): on
`0^k 1^{2^n - k}`, returns the parity of the `n`-bit binary representation of `k`. -/
def orderedSearch (n : ℕ) (y : BitString (2 ^ n)) : Bool :=
  parity n (ofNatMSB n #(univ.filter fun j : Fin (2 ^ n) => y j = false))

/-- On every valid ordered-search input `osVector x`, `orderedSearch n` equals `parity n x`. -/
@[simp] theorem orderedSearch_osVector {n : ℕ} (x : BitString n) :
    orderedSearch n (osVector x) = parity n x := by
  rw [orderedSearch, card_filter_osVector_false, ofNatMSB_toNatMSB]

/-! ### Good Bases, Inner-Product Oracles, and Parity Under Randomness -/

/-- The inner product modulo `2` of two `n`-bit strings, `⟨r, x⟩ = ∑ k, (r k && x k)` in `Bool`. -/
@[expose] def innerProdMod2 {n : ℕ} (r x : BitString n) : Bool :=
  ∑ k : Fin n, (r k && x k)

/-- Sum expansion of `innerProdMod2 r x`. -/
theorem innerProdMod2_eq_sum {n : ℕ} (r x : BitString n) :
    innerProdMod2 r x = ∑ k : Fin n, (r k && x k) := rfl

/-- `innerProdMod2` is bilinear (additive in its first argument in the Boolean ring). -/
theorem innerProdMod2_add_left {n : ℕ} (r₁ r₂ x : BitString n) :
    innerProdMod2 (r₁ + r₂) x = (innerProdMod2 r₁ x ^^ innerProdMod2 r₂ x) := by
  simp only [innerProdMod2, ← Bool.add_eq_xor, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Bool.add_eq_xor]
  cases r₁ k <;> cases r₂ k <;> cases x k <;> rfl

/-- `innerProdMod2` vanishes on `0`. -/
@[simp] theorem innerProdMod2_zero_left {n : ℕ} (x : BitString n) :
    innerProdMod2 (0 : BitString n) x = false := by
  rw [innerProdMod2]
  simp only [Pi.zero_apply, Bool.zero_eq_false, Bool.false_and]
  exact Finset.sum_const_zero

/-- `innerProdMod2` with a finite sum in the Boolean ring distributes as a sum. -/
theorem innerProdMod2_sum_left {n : ℕ} {α : Type*} (s : Finset α) (f : α → BitString n)
    (x : BitString n) :
    innerProdMod2 (∑ i ∈ s, f i) x = ∑ i ∈ s, innerProdMod2 (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProdMod2_zero_left, Bool.zero_eq_false]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, innerProdMod2_add_left, ih, Bool.add_eq_xor]

/-- `innerProdMod2` with the all-ones string `fun _ => true` equals `parity n x`. -/
@[simp] theorem innerProdMod2_allOnes {n : ℕ} (x : BitString n) :
    innerProdMod2 (fun _ => true) x = parity n x := by
  simp [innerProdMod2, parity, parityOn_eq_sum]

/-- The `j`-th standard basis vector `1_j ∈ {0, 1}^n`. -/
@[expose] def basisVec {n : ℕ} (j : Fin n) : BitString n :=
  fun k => decide (k = j)

/-- Taking the inner product of `x` with `basisVec j` extracts bit `x j`. -/
@[simp] theorem innerProdMod2_basisVec {n : ℕ} (j : Fin n) (x : BitString n) :
    innerProdMod2 (basisVec j) x = x j := by
  rw [innerProdMod2, sum_eq_single j]
  · simp [basisVec]
  · intro k _ hkj; simp [basisVec, hkj, Bool.zero_eq_false]
  · simp

/-- The template subset `R^τ = {v ∈ {0, 1}^n | ∀ k, τ k = false → v k = false}` for a binary
template `τ : BitString n`. -/
abbrev TemplateSet {n : ℕ} (τ : BitString n) : Type :=
  {v : BitString n // ∀ k, τ k = false → v k = false}

/-- The all-zero bitstring belongs to every `TemplateSet τ`. -/
def TemplateSet.zero {n : ℕ} (τ : BitString n) : TemplateSet τ :=
  ⟨fun _ => false, fun _ _ => rfl⟩

/-- Every `TemplateSet τ` is nonempty. -/
instance instNonemptyTemplateSet {n : ℕ} (τ : BitString n) : Nonempty (TemplateSet τ) :=
  ⟨TemplateSet.zero τ⟩

/-- A *good base* `R = B × ∏_{ℓ < m'} R^{τ_ℓ}` of size `m = n + m'` (Section 3.2):
the first `n` coordinates are fixed to the standard basis vectors `1_0, …, 1_{n-1}`, and the
remaining `m'` coordinates are drawn independently from `R^{τ_ℓ}`. -/
@[ext] structure GoodBase (n : ℕ) where
  /-- Number of random template coordinates `m'`. -/
  m' : ℕ
  /-- The `m'` binary templates `τ_0, …, τ_{m'-1} ∈ {0, 1}^n`. -/
  templates : Fin m' → BitString n

namespace GoodBase

variable {n : ℕ}

/-- Total size `m = n + m'` of a good base. -/
abbrev size (B : GoodBase n) : ℕ :=
  n + B.m'

/-- Total size equality `B.size = n + B.m'`. -/
theorem size_eq (B : GoodBase n) : B.size = n + B.m' := rfl

/-- A sample `r ∈ R` from a good base `B` specifies a vector in `R^{τ_ℓ}` for each `ℓ : Fin B.m'`.
-/
abbrev Sample (B : GoodBase n) : Type :=
  ∀ ℓ : Fin B.m', TemplateSet (B.templates ℓ)

/-- The `j`-th `n`-bit string `r_j` of a sample `r ∈ R`: `basisVec j` for `j < n`, and
`(r (j - n)).1` for `j ≥ n`. -/
@[expose] def vec (B : GoodBase n) (r : B.Sample) (j : Fin B.size) : BitString n :=
  if h : j.1 < n then basisVec ⟨j.1, h⟩
  else (r ⟨j.1 - n, by have hj := j.2; dsimp only [size] at hj; omega⟩).1

/-- Piecewise characterization of `B.vec r j`. -/
theorem vec_eq_dite (B : GoodBase n) (r : B.Sample) (j : Fin B.size) :
    B.vec r j = if h : j.1 < n then basisVec ⟨j.1, h⟩
      else (r ⟨j.1 - n, by have hj := j.2; dsimp only [size] at hj; omega⟩).1 := rfl

/-- For `j : Fin n`, the basis coordinate of `B.vec r` is `basisVec j`. -/
@[simp] theorem vec_basis (B : GoodBase n) (r : B.Sample) (j : Fin n) :
    B.vec r ⟨j.1, by dsimp only [size]; omega⟩ = basisVec j := by
  simp [vec, j.2]

/-- For `ℓ : Fin B.m'`, the random coordinate `n + ℓ` of `B.vec r` is `(r ℓ).1`. -/
@[simp] theorem vec_rand (B : GoodBase n) (r : B.Sample) (ℓ : Fin B.m') :
    B.vec r ⟨n + ℓ.1, by dsimp only [size]; omega⟩ = (r ℓ).1 := by
  have h : ¬(n + ℓ.1 < n) := by omega
  simp only [vec, h, ↓reduceDIte]
  have heq : (⟨n + ℓ.1 - n, by omega⟩ : Fin B.m') = ℓ := by ext; dsimp only; omega
  rw [heq]

/-- The uniform distribution `r ← R` over a good base `B`. -/
noncomputable def uniform (B : GoodBase n) : PMF B.Sample :=
  Cslib.Probability.PMF.uniformOfFintype B.Sample

/-- Pointwise evaluation of `B.uniform` equals `(Fintype.card B.Sample : ENNReal)⁻¹`. -/
@[simp] theorem uniform_apply (B : GoodBase n) (r : B.Sample) :
    B.uniform r = (Fintype.card B.Sample : ENNReal)⁻¹ :=
  Cslib.Probability.PMF.uniformOfFintype_apply r

/-- The inner-product oracle `Y[R](r, x) ∈ {0, 1}^m`, whose `j`-th bit is `⟨r_j, x⟩ mod 2`. -/
@[expose] def oracle (B : GoodBase n) (r : B.Sample) (x : BitString n) : BitString B.size :=
  fun j => innerProdMod2 (B.vec r j) x

/-- Coordinate `j` of `B.oracle r x` is `innerProdMod2 (B.vec r j) x`. -/
theorem oracle_apply (B : GoodBase n) (r : B.Sample) (x : BitString n) (j : Fin B.size) :
    B.oracle r x j = innerProdMod2 (B.vec r j) x := rfl

/-- The first `n` bits of `B.oracle r x` recover `x` directly. -/
@[simp] theorem oracle_basis (B : GoodBase n) (r : B.Sample) (x : BitString n) (j : Fin n) :
    B.oracle r x ⟨j.1, by dsimp only [size]; omega⟩ = x j := by
  simp [oracle]

/-- The `(n + ℓ)`-th bit of `B.oracle r x` is `⟨(r ℓ).1, x⟩ mod 2`. -/
@[simp] theorem oracle_rand (B : GoodBase n) (r : B.Sample) (x : BitString n) (ℓ : Fin B.m') :
    B.oracle r x ⟨n + ℓ.1, by dsimp only [size]; omega⟩ = innerProdMod2 (r ℓ).1 x := by
  simp [oracle]

/-- For every sample `r`, the oracle map `x ↦ Y[R](r, x)` is injective. -/
theorem oracle_injective (B : GoodBase n) (r : B.Sample) : Function.Injective (B.oracle r) := by
  intro x y hxy
  funext j
  have := congrFun hxy ⟨j.1, by dsimp only [size]; omega⟩
  simpa only [oracle_basis] using this

/-- The promise domain `D[R]_r = {Y[R](r, x) | x ∈ {0, 1}^n}` of `PUR[R]_r`. -/
abbrev oracleDomain (B : GoodBase n) (r : B.Sample) : Set (BitString B.size) :=
  Set.range (B.oracle r)

/-- The Parity Under Randomness function `PUR[R]_r : {0, 1}^m → {0, 1}` (Section 3.4.2):
computes the parity of the first `n` (basis) coordinates. -/
def pur (B : GoodBase n) (_r : B.Sample) (y : BitString B.size) : Bool :=
  ∑ j : Fin n, y ⟨j.1, by dsimp only [size]; omega⟩

/-- On every oracle output `Y[R](r, x)`, `PUR[R]_r` equals `parity n x`. -/
@[simp] theorem pur_oracle (B : GoodBase n) (r : B.Sample) (x : BitString n) :
    B.pur r (B.oracle r x) = parity n x := by
  simp [pur, parity, parityOn_eq_sum]

end GoodBase

/-! ### Hidden String (`HS`) and Anchored Hidden String (`AHS`) -/

/-- An index `s ∈ {0, 1}^{≤ n}` of a substring query for length-`n` strings. -/
abbrev SubstrQuery (n : ℕ) : Type :=
  Σ k : Fin (n + 1), BitString k.1

/-- There are `2 ^ (n + 1) - 1` binary strings of length at most `n`. -/
theorem card_substrQuery (n : ℕ) : Fintype.card (SubstrQuery n) = 2 ^ (n + 1) - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [ih, pow_succ (2 : ℕ) (n + 1)]
    omega

/-- Explicit bijection `SubstrQuery n ≃ Fin (2 ^ (n + 1) - 1)`. -/
noncomputable def equivSubstrFin (n : ℕ) : SubstrQuery n ≃ Fin (2 ^ (n + 1) - 1) :=
  Fintype.equivFinOfCardEq (card_substrQuery n)

/-- The substring indicator `χ_s(x)` (Definition in Section 4.1): `true` iff `s` occurs as a
contiguous substring of `x`. -/
@[expose] def isSubstring {n : ℕ} (s : SubstrQuery n) (x : BitString n) : Bool :=
  decide (∃ (i : Fin (n + 1 - s.1.1)),
    ∀ j : Fin s.1.1, x ⟨i.1 + j.1, by omega⟩ = s.2 j)

/-- Characterization of `isSubstring s x = true`. -/
theorem isSubstring_eq_true_iff {n : ℕ} (s : SubstrQuery n) (x : BitString n) :
    isSubstring s x = true ↔
      ∃ (i : Fin (n + 1 - s.1.1)),
        ∀ j : Fin s.1.1, x ⟨i.1 + j.1, by omega⟩ = s.2 j :=
  decide_eq_true_iff

/-- The hidden-string input vector `(χ_s(x))_{s ∈ {0, 1}^{≤ n}} ∈ {0, 1}^{2^{n+1} - 1}`. -/
@[expose] noncomputable def hsVector {n : ℕ} (x : BitString n) : BitString (2 ^ (n + 1) - 1) :=
  fun idx => isSubstring ((equivSubstrFin n).symm idx) x

/-- Coordinate `idx` of `hsVector x` is `isSubstring ((equivSubstrFin n).symm idx) x`. -/
theorem hsVector_apply {n : ℕ} (x : BitString n) (idx : Fin (2 ^ (n + 1) - 1)) :
    hsVector x idx = isSubstring ((equivSubstrFin n).symm idx) x := rfl

/-- Evaluating `hsVector x` at the index of `s` returns `isSubstring s x`. -/
@[simp] theorem hsVector_equivSubstrFin {n : ℕ} (x : BitString n) (s : SubstrQuery n) :
    hsVector x (equivSubstrFin n s) = isSubstring s x := by
  simp [hsVector]

/-- `hsVector` is injective on `BitString n`. -/
theorem hsVector_injective {n : ℕ} : Function.Injective (@hsVector n) := by
  intro x y hxy
  have h1 : isSubstring ⟨⟨n, Nat.lt_succ_self n⟩, x⟩ x = true := by
    simp only [isSubstring, decide_eq_true_eq]
    exact ⟨⟨0, by omega⟩, fun j => by simp⟩
  have h2 : isSubstring ⟨⟨n, Nat.lt_succ_self n⟩, x⟩ y = true := by
    rw [← hsVector_equivSubstrFin, ← hxy, hsVector_equivSubstrFin]
    exact h1
  simp only [isSubstring, decide_eq_true_eq] at h2
  obtain ⟨⟨i, hi⟩, hmatch⟩ := h2
  have hi0 : i = 0 := by omega
  funext j
  have hj := hmatch j
  simp only [hi0, zero_add] at hj
  exact hj.symm

/-- The promise domain `{(χ_s(x))_s | x ∈ {0, 1}^n}` of `HS_{2^{n+1} - 1}`. -/
noncomputable abbrev hiddenStringDomain (n : ℕ) : Set (BitString (2 ^ (n + 1) - 1)) :=
  Set.range hsVector

/-- The decision hidden string function `HS_{2^{n+1} - 1}` (Definition in Section 4.1):
on `(χ_s(x))_s`, outputs `parity n x`. -/
noncomputable def hiddenString (n : ℕ) (y : BitString (2 ^ (n + 1) - 1)) : Bool :=
  @dite _ (y ∈ hiddenStringDomain n) (Classical.propDecidable _)
    (fun h => parity n h.choose) (fun _ => false)

/-- On every valid hidden-string input `hsVector x`, `hiddenString n` equals `parity n x`. -/
@[simp] theorem hiddenString_hsVector {n : ℕ} (x : BitString n) :
    hiddenString n (hsVector x) = parity n x := by
  have hmem : hsVector x ∈ hiddenStringDomain n := ⟨x, rfl⟩
  simp only [hiddenString, hmem, ↓reduceDIte]
  exact congrArg (parity n) (hsVector_injective hmem.choose_spec)

/-- An index `(i, s)` with `i ∈ Fin n` and `s ∈ {0, 1}^{≤ n - i}` of an anchored substring
query. -/
abbrev AnchoredQuery (n : ℕ) : Type :=
  Σ (i : Fin n) (k : Fin (n - i.1 + 1)), BitString k.1

/-- There are `2 ^ (n + 2) - n - 4` anchored substring queries for length-`n` strings. -/
theorem card_anchoredQuery (n : ℕ) : Fintype.card (AnchoredQuery n) = 2 ^ (n + 2) - n - 4 := by
  rw [Fintype.card_sigma]
  have hinner (i : Fin n) :
      Fintype.card (Σ k : Fin (n - i.1 + 1), BitString k.1) = 2 ^ (n - i.1 + 1) - 1 :=
    card_substrQuery (n - i.1)
  simp_rw [hinner]
  clear hinner
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero]
    have hshift : (∑ x : Fin n, (2 ^ (n + 1 - x.succ.1 + 1) - 1)) =
        ∑ x : Fin n, (2 ^ (n - x.1 + 1) - 1) := by
      refine sum_congr rfl fun x _ => ?_
      congr 2
      simp only [Fin.val_succ]
      omega
    rw [hshift, ih]
    have h1 : n + 4 ≤ 2 ^ (n + 2) := by
      clear hshift ih
      induction n with
      | zero => decide
      | succ m ihm => rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; omega
    have h2 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    have h3 : 2 ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ']
    have h4 : 2 ^ (n + 1 + 1) = 2 ^ (n + 2) := rfl
    rw [h3, h4]
    omega

/-- Explicit bijection `AnchoredQuery n ≃ Fin (2 ^ (n + 2) - n - 4)`. -/
noncomputable def equivAnchoredFin (n : ℕ) : AnchoredQuery n ≃ Fin (2 ^ (n + 2) - n - 4) :=
  Fintype.equivFinOfCardEq (card_anchoredQuery n)

/-- The anchored substring indicator `φ_{i, s}(x)` (Definition in Section 4.1): `true` iff `s`
matches the substring of `x` starting at position `i`. -/
@[expose] def isAnchoredSubstring {n : ℕ} (q : AnchoredQuery n) (x : BitString n) : Bool :=
  decide (∀ j : Fin q.2.1.1, x ⟨q.1.1 + j.1, by omega⟩ = q.2.2 j)

/-- Characterization of `isAnchoredSubstring q x` via `decide`. -/
theorem isAnchoredSubstring_eq_decide {n : ℕ} (q : AnchoredQuery n) (x : BitString n) :
    isAnchoredSubstring q x =
      decide (∀ j : Fin q.2.1.1, x ⟨q.1.1 + j.1, by omega⟩ = q.2.2 j) := rfl

/-- Characterization of `isAnchoredSubstring q x = true`. -/
theorem isAnchoredSubstring_eq_true_iff {n : ℕ} (q : AnchoredQuery n) (x : BitString n) :
    isAnchoredSubstring q x = true ↔
      ∀ j : Fin q.2.1.1, x ⟨q.1.1 + j.1, by omega⟩ = q.2.2 j :=
  decide_eq_true_iff

/-- The anchored hidden-string input vector `(φ_{i, s}(x))_{i, s} ∈ {0, 1}^{2^{n+2} - n - 4}`. -/
@[expose] noncomputable def ahsVector {n : ℕ} (x : BitString n) :
    BitString (2 ^ (n + 2) - n - 4) :=
  fun idx => isAnchoredSubstring ((equivAnchoredFin n).symm idx) x

/-- Coordinate `idx` of `ahsVector x` is `isAnchoredSubstring ((equivAnchoredFin n).symm idx) x`. -/
theorem ahsVector_apply {n : ℕ} (x : BitString n) (idx : Fin (2 ^ (n + 2) - n - 4)) :
    ahsVector x idx = isAnchoredSubstring ((equivAnchoredFin n).symm idx) x := rfl

/-- Evaluating `ahsVector x` at the index of `q` returns `isAnchoredSubstring q x`. -/
@[simp] theorem ahsVector_equivAnchoredFin {n : ℕ} (x : BitString n) (q : AnchoredQuery n) :
    ahsVector x (equivAnchoredFin n q) = isAnchoredSubstring q x := by
  simp [ahsVector]

/-- `ahsVector` is injective on `BitString n`. -/
theorem ahsVector_injective {n : ℕ} : Function.Injective (@ahsVector n) := by
  intro x y hxy
  cases n with
  | zero => funext j; exact j.elim0
  | succ n =>
    let q : AnchoredQuery (n + 1) := ⟨⟨0, Nat.succ_pos n⟩, ⟨n + 1, by simp⟩, x⟩
    have h1 : isAnchoredSubstring q x = true := by
      simp [isAnchoredSubstring, q]
    have h2 : isAnchoredSubstring q y = true := by
      rw [← ahsVector_equivAnchoredFin, ← hxy, ahsVector_equivAnchoredFin]
      exact h1
    simp only [isAnchoredSubstring, decide_eq_true_eq, q, zero_add] at h2
    funext j
    exact (h2 j).symm

/-- The promise domain `{(φ_{i, s}(x))_{i, s} | x ∈ {0, 1}^n}` of `AHS_{2^{n+2} - n - 4}`. -/
noncomputable abbrev anchoredHiddenStringDomain (n : ℕ) : Set (BitString (2 ^ (n + 2) - n - 4)) :=
  Set.range ahsVector

/-- The decision anchored hidden string function `AHS_{2^{n+2} - n - 4}` (Definition in
Section 4.1): on `(φ_{i, s}(x))_{i, s}`, outputs `parity n x`. -/
noncomputable def anchoredHiddenString (n : ℕ) (y : BitString (2 ^ (n + 2) - n - 4)) : Bool :=
  @dite _ (y ∈ anchoredHiddenStringDomain n) (Classical.propDecidable _)
    (fun h => parity n h.choose) (fun _ => false)

/-- On every valid anchored hidden-string input `ahsVector x`, `anchoredHiddenString n` equals
`parity n x`. -/
@[simp] theorem anchoredHiddenString_ahsVector {n : ℕ} (x : BitString n) :
    anchoredHiddenString n (ahsVector x) = parity n x := by
  have hmem : ahsVector x ∈ anchoredHiddenStringDomain n := ⟨x, rfl⟩
  simp only [anchoredHiddenString, hmem, ↓reduceDIte]
  exact congrArg (parity n) (ahsVector_injective hmem.choose_spec)

end Papers.arxiv_2303_03921
