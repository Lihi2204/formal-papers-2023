module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Valjakas Djaljapayan, Yen-chi
   Roger Lin, Wei-Hsuan Yu, "Stability for hyperplane covers", arXiv:2306.07574,
   https://arxiv.org/abs/2306.07574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07574.Defs
public import Papers.arxiv_2306_07574.GoodBadRedundant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Minimum Covers in Dimension Six (Sections 1.2, 4.1, and Appendix A)

This file formalizes the computational six-dimensional covering results of
*Stability for hyperplane covers* (Das, Djaljapayan, Lin, Yu, `arXiv:2306.07574`), using only
standard Lean axioms (pure kernel `decide` verification, with zero `native_decide`):

* The exact sixth harmonic number `H_6 = 49 / 20` (`harmonic_six`) and the ceiling identity
  `⌈49 * k / 20⌉₊ = (49 * k + 19) / 20` (`ceil_49_mul_div_20`).
* A fast kernel-decidable verifier (`verifyWeightedCover`) for weighted collections of integer
  hyperplanes in `ℝ⁶`, together with its soundness theorem
  (`exists_isAlmostCover_of_verifyWeightedCover`).
* Appendix A (`app:20cover`, Table 2): the explicit 49-hyperplane almost `20`-cover of `Q⁶`
  (`appendixACover20`), establishing `f(6, 20) = 49` (`almostCoverMin_six_twenty`).
* Seventeen `ℤ₅`-symmetric explicit base covers for
  `k ∈ {23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 41, 53}`, proving exact
  values `f(6, k) = ⌈49 * k / 20⌉₊` for each base `k`.
* Theorem 1.4 (`thm:nequals6`): for all `k ≥ 65` with `k % 20 ≠ 2` and `k % 20 ≠ 11`,
  `f(6, k) = ⌈49 * k / 20⌉₊` (`almostCoverMin_six_eq`).
-/

namespace Papers.arxiv_2306_07574

public section

open scoped BigOperators

/-! ### Exact Harmonic Number and Ceiling Arithmetic -/

/-- The sixth harmonic number equals `49 / 20`. -/
theorem harmonic_six : (harmonic 6 : ℝ) = 49 / 20 := by
  simp only [harmonic_succ, harmonic_zero]
  norm_num

/-- Exact integer formula for `⌈49 * k / 20⌉₊`. -/
theorem ceil_49_mul_div_20 (k : ℕ) : ⌈(49 * (k : ℝ)) / 20⌉₊ = (49 * k + 19) / 20 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hnat : 49 * k ≤ 20 * ((49 * k + 19) / 20) := by omega
    have hreal : ((49 * k : ℕ) : ℝ) ≤ ((20 * ((49 * k + 19) / 20) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hreal
    linarith
  · have hceil : (49 * (k : ℝ)) / 20 ≤ (⌈(49 * (k : ℝ)) / 20⌉₊ : ℝ) := Nat.le_ceil _
    have hreal : ((49 * k : ℕ) : ℝ) ≤ ((20 * ⌈(49 * (k : ℝ)) / 20⌉₊ : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : 49 * k ≤ 20 * ⌈(49 * (k : ℝ)) / 20⌉₊ := Nat.cast_le.mp hreal
    omega

/-! ### Kernel-Decidable Verifier for Six-Dimensional Integer Hyperplane Covers -/

/-- A 6-tuple of integer hyperplane coefficients `(c₀, c₁, c₂, c₃, c₄, c₅)`. -/
abbrev Int6 : Type := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- Convert a 6-tuple of integers to a coefficient vector `Fin 6 → ℝ`. -/
def vec6ToReal (v : Int6) : Fin 6 → ℝ
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2.1
  | ⟨2, _⟩ => v.2.2.1
  | ⟨3, _⟩ => v.2.2.2.1
  | ⟨4, _⟩ => v.2.2.2.2.1
  | ⟨5, _⟩ => v.2.2.2.2.2

@[simp] lemma vec6ToReal_0 (v : Int6) : vec6ToReal v 0 = (v.1 : ℝ) := by rfl
@[simp] lemma vec6ToReal_1 (v : Int6) : vec6ToReal v 1 = (v.2.1 : ℝ) := by rfl
@[simp] lemma vec6ToReal_2 (v : Int6) : vec6ToReal v 2 = (v.2.2.1 : ℝ) := by rfl
@[simp] lemma vec6ToReal_3 (v : Int6) : vec6ToReal v 3 = (v.2.2.2.1 : ℝ) := by rfl
@[simp] lemma vec6ToReal_4 (v : Int6) : vec6ToReal v 4 = (v.2.2.2.2.1 : ℝ) := by rfl
@[simp] lemma vec6ToReal_5 (v : Int6) : vec6ToReal v 5 = (v.2.2.2.2.2 : ℝ) := by rfl

/-- Cyclic shift of the first five coordinates, fixing the sixth coordinate. -/
def z5Shift (v : Int6) : Int6 :=
  (v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.1, v.2.2.2.2.2)

lemma z5Shift_def (v : Int6) :
    z5Shift v = (v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.1, v.2.2.2.2.2) := by rfl

/-- Expand a `ℤ₅`-orbit specification into a list of weighted hyperplanes `(v, mult)`. When the
Boolean flag is `true`, all five cyclic shifts of the first five coordinates are emitted; when
`false`, only `v` itself is emitted. -/
def expandZ5 : List (Int6 × Bool × ℕ) → List (Int6 × ℕ)
  | [] => []
  | (v, false, m) :: rest => (v, m) :: expandZ5 rest
  | (v, true, m) :: rest =>
    let v1 := z5Shift v
    let v2 := z5Shift v1
    let v3 := z5Shift v2
    let v4 := z5Shift v3
    (v, m) :: (v1, m) :: (v2, m) :: (v3, m) :: (v4, m) :: expandZ5 rest

/-- Integer dot product of `v : Int6` with the `{0, 1}`-vector encoded by six Booleans. -/
def dotBool6 (v : Int6) (b0 b1 b2 b3 b4 b5 : Bool) : ℤ :=
  (if b0 then v.1 else 0) + (if b1 then v.2.1 else 0) + (if b2 then v.2.2.1 else 0) +
    (if b3 then v.2.2.2.1 else 0) + (if b4 then v.2.2.2.2.1 else 0) +
    (if b5 then v.2.2.2.2.2 else 0)

lemma dotBool6_def (v : Int6) (b0 b1 b2 b3 b4 b5 : Bool) :
    dotBool6 v b0 b1 b2 b3 b4 b5 =
      (if b0 then v.1 else 0) + (if b1 then v.2.1 else 0) + (if b2 then v.2.2.1 else 0) +
        (if b3 then v.2.2.2.1 else 0) + (if b4 then v.2.2.2.2.1 else 0) +
        (if b5 then v.2.2.2.2.2 else 0) := by rfl

/-- Total multiplicity of hyperplanes in `planes` covering the Boolean vertex
`(b0, b1, b2, b3, b4, b5)`. -/
def coverCountAt : List (Int6 × ℕ) → Bool → Bool → Bool → Bool → Bool → Bool → ℕ
  | [], _, _, _, _, _, _ => 0
  | p :: ps, b0, b1, b2, b3, b4, b5 =>
    (if dotBool6 p.1 b0 b1 b2 b3 b4 b5 == 1 then p.2 else 0) +
      coverCountAt ps b0 b1 b2 b3 b4 b5

/-- Total multiplicity (cardinality) of a weighted list of integer hyperplanes. -/
def totalMult : List (Int6 × ℕ) → ℕ
  | [] => 0
  | p :: ps => p.2 + totalMult ps

/-- Boolean check that every hyperplane vector in `planes` is nonzero. -/
def allNonzeroInt6 : List (Int6 × ℕ) → Bool
  | [] => true
  | p :: ps => (p.1 != (0, 0, 0, 0, 0, 0)) && allNonzeroInt6 ps

private def allBool (f : Bool → Bool) : Bool :=
  f false && f true

/-- Check a Boolean predicate over all 63 nonzero 6-tuples of Booleans. -/
def allNonzeroBool6 (P : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allBool fun b0 ↦ allBool fun b1 ↦ allBool fun b2 ↦
    allBool fun b3 ↦ allBool fun b4 ↦ allBool fun b5 ↦
      !(b0 || b1 || b2 || b3 || b4 || b5) || P b0 b1 b2 b3 b4 b5

/-- Decidable certificate checker verifying that `planes` represents a weighted multiset of `m`
nonzero integer hyperplanes forming an almost `k`-cover of `Q⁶`. -/
def verifyWeightedCover (k m : ℕ) (planes : List (Int6 × ℕ)) : Bool :=
  allNonzeroInt6 planes && (totalMult planes == m) &&
    allNonzeroBool6 fun b0 b1 b2 b3 b4 b5 ↦
      Nat.ble k (coverCountAt planes b0 b1 b2 b3 b4 b5)

lemma verifyWeightedCover_def (k m : ℕ) (planes : List (Int6 × ℕ)) :
    verifyWeightedCover k m planes =
      (allNonzeroInt6 planes && (totalMult planes == m) &&
        allNonzeroBool6 fun b0 b1 b2 b3 b4 b5 ↦
          Nat.ble k (coverCountAt planes b0 b1 b2 b3 b4 b5)) := by rfl

/-- Realize a list of weighted integer hyperplanes as a `Multiset (Fin 6 → ℝ)`. -/
def multisetOfWeightedPlanes (planes : List (Int6 × ℕ)) : Multiset (Fin 6 → ℝ) :=
  (planes.map fun p ↦ Multiset.replicate p.2 (vec6ToReal p.1)).sum

lemma multisetOfWeightedPlanes_def (planes : List (Int6 × ℕ)) :
    multisetOfWeightedPlanes planes =
      (planes.map fun p ↦ Multiset.replicate p.2 (vec6ToReal p.1)).sum := by rfl

private lemma multisetOfWeightedPlanes_nil : multisetOfWeightedPlanes [] = 0 := by rfl

private lemma multisetOfWeightedPlanes_cons (p : Int6 × ℕ) (ps : List (Int6 × ℕ)) :
    multisetOfWeightedPlanes (p :: ps) =
      Multiset.replicate p.2 (vec6ToReal p.1) + multisetOfWeightedPlanes ps := by
  simp only [multisetOfWeightedPlanes_def, List.map_cons, List.sum_cons]

private lemma allBool_eq_true {f : Bool → Bool} (h : allBool f = true) (b : Bool) :
    f b = true := by
  simp only [allBool, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private lemma allNonzeroBool6_spec {P : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : allNonzeroBool6 P = true) {b0 b1 b2 b3 b4 b5 : Bool}
    (hne : (b0 || b1 || b2 || b3 || b4 || b5) = true) :
    P b0 b1 b2 b3 b4 b5 = true := by
  have h0 := allBool_eq_true h b0
  have h1 := allBool_eq_true h0 b1
  have h2 := allBool_eq_true h1 b2
  have h3 := allBool_eq_true h2 b3
  have h4 := allBool_eq_true h3 b4
  have h5 := allBool_eq_true h4 b5
  simpa [hne] using h5

private lemma vec6ToReal_ne_zero {v : Int6} (hv : v ≠ (0, 0, 0, 0, 0, 0)) :
    vec6ToReal v ≠ 0 := by
  intro h0
  apply hv
  have h0' : (v.1 : ℝ) = 0 := congrFun h0 0
  have h1' : (v.2.1 : ℝ) = 0 := congrFun h0 1
  have h2' : (v.2.2.1 : ℝ) = 0 := congrFun h0 2
  have h3' : (v.2.2.2.1 : ℝ) = 0 := congrFun h0 3
  have h4' : (v.2.2.2.2.1 : ℝ) = 0 := congrFun h0 4
  have h5' : (v.2.2.2.2.2 : ℝ) = 0 := congrFun h0 5
  rcases v with ⟨c0, c1, c2, c3, c4, c5⟩
  have e0 : c0 = 0 := Int.cast_eq_zero.mp h0'
  have e1 : c1 = 0 := Int.cast_eq_zero.mp h1'
  have e2 : c2 = 0 := Int.cast_eq_zero.mp h2'
  have e3 : c3 = 0 := Int.cast_eq_zero.mp h3'
  have e4 : c4 = 0 := Int.cast_eq_zero.mp h4'
  have e5 : c5 = 0 := Int.cast_eq_zero.mp h5'
  simp [e0, e1, e2, e3, e4, e5]

private lemma sum_vec6ToReal_eq_dotBool6 (v : Int6) (S : Finset (Fin 6)) :
    ∑ i ∈ S, vec6ToReal v i =
      (dotBool6 v (decide ((0 : Fin 6) ∈ S)) (decide ((1 : Fin 6) ∈ S))
        (decide ((2 : Fin 6) ∈ S)) (decide ((3 : Fin 6) ∈ S))
        (decide ((4 : Fin 6) ∈ S)) (decide ((5 : Fin 6) ∈ S)) : ℝ) := by
  have hrew : ∑ i ∈ S, vec6ToReal v i = ∑ i : Fin 6, if i ∈ S then vec6ToReal v i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hrew, Fin.sum_univ_six, dotBool6_def]
  simp only [vec6ToReal_0, vec6ToReal_1, vec6ToReal_2, vec6ToReal_3, vec6ToReal_4, vec6ToReal_5,
    decide_eq_true_eq, Int.cast_add]
  split_ifs <;> simp

private lemma card_multisetOfWeightedPlanes (planes : List (Int6 × ℕ)) :
    (multisetOfWeightedPlanes planes).card = totalMult planes := by
  induction planes with
  | nil => simp [multisetOfWeightedPlanes_nil, totalMult]
  | cons p ps ih =>
    rw [multisetOfWeightedPlanes_cons, Multiset.card_add, Multiset.card_replicate, ih, totalMult]

private lemma ne_zero_of_mem_multisetOfWeightedPlanes {planes : List (Int6 × ℕ)}
    (hall : allNonzeroInt6 planes = true) {c : Fin 6 → ℝ}
    (hc : c ∈ multisetOfWeightedPlanes planes) : c ≠ 0 := by
  induction planes with
  | nil => simp [multisetOfWeightedPlanes_nil] at hc
  | cons p ps ih =>
    simp only [allNonzeroInt6, Bool.and_eq_true, bne_iff_ne] at hall
    rw [multisetOfWeightedPlanes_cons, Multiset.mem_add] at hc
    rcases hc with hmem | hrest
    · have heq := Multiset.eq_of_mem_replicate hmem
      rw [heq]
      exact vec6ToReal_ne_zero hall.1
    · exact ih hall.2 hrest

private lemma card_filter_multisetOfWeightedPlanes (planes : List (Int6 × ℕ))
    (S : Finset (Fin 6)) :
    ((multisetOfWeightedPlanes planes).filter (fun c ↦ ∑ i ∈ S, c i = 1)).card =
      coverCountAt planes (decide ((0 : Fin 6) ∈ S)) (decide ((1 : Fin 6) ∈ S))
        (decide ((2 : Fin 6) ∈ S)) (decide ((3 : Fin 6) ∈ S))
        (decide ((4 : Fin 6) ∈ S)) (decide ((5 : Fin 6) ∈ S)) := by
  classical
  induction planes with
  | nil => simp [multisetOfWeightedPlanes_nil, coverCountAt]
  | cons p ps ih =>
    rw [multisetOfWeightedPlanes_cons, Multiset.filter_add, Multiset.card_add, ih, coverCountAt]
    congr 1
    have hiff : (∑ i ∈ S, vec6ToReal p.1 i = 1) ↔
        (dotBool6 p.1 (decide ((0 : Fin 6) ∈ S)) (decide ((1 : Fin 6) ∈ S))
          (decide ((2 : Fin 6) ∈ S)) (decide ((3 : Fin 6) ∈ S))
          (decide ((4 : Fin 6) ∈ S)) (decide ((5 : Fin 6) ∈ S)) == 1) = true := by
      rw [sum_vec6ToReal_eq_dotBool6, beq_iff_eq]
      exact_mod_cast Iff.rfl
    by_cases h : ∑ i ∈ S, vec6ToReal p.1 i = 1
    · have hb : (dotBool6 p.1 (decide ((0 : Fin 6) ∈ S)) (decide ((1 : Fin 6) ∈ S))
          (decide ((2 : Fin 6) ∈ S)) (decide ((3 : Fin 6) ∈ S))
          (decide ((4 : Fin 6) ∈ S)) (decide ((5 : Fin 6) ∈ S)) == 1) = true := hiff.mp h
      have hfilt : (Multiset.replicate p.2 (vec6ToReal p.1)).filter (fun c ↦ ∑ i ∈ S, c i = 1) =
          Multiset.replicate p.2 (vec6ToReal p.1) :=
        Multiset.filter_eq_self.mpr fun c hc ↦ (Multiset.eq_of_mem_replicate hc) ▸ h
      simp [hfilt, hb]
    · have hb : (dotBool6 p.1 (decide ((0 : Fin 6) ∈ S)) (decide ((1 : Fin 6) ∈ S))
          (decide ((2 : Fin 6) ∈ S)) (decide ((3 : Fin 6) ∈ S))
          (decide ((4 : Fin 6) ∈ S)) (decide ((5 : Fin 6) ∈ S)) == 1) = false := by
        cases hval : (dotBool6 p.1 (decide ((0 : Fin 6) ∈ S)) (decide ((1 : Fin 6) ∈ S))
          (decide ((2 : Fin 6) ∈ S)) (decide ((3 : Fin 6) ∈ S))
          (decide ((4 : Fin 6) ∈ S)) (decide ((5 : Fin 6) ∈ S)) == 1)
        · rfl
        · exact absurd (hiff.mpr hval) h
      have hfilt : (Multiset.replicate p.2 (vec6ToReal p.1)).filter (fun c ↦ ∑ i ∈ S, c i = 1) =
          0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro c hc
        rw [Multiset.mem_filter] at hc
        exact h ((Multiset.eq_of_mem_replicate hc.1) ▸ hc.2)
      simp [hfilt, hb]

/-- Soundness of `verifyWeightedCover`: a verified weighted list yields an almost `k`-cover of
`Q⁶` of cardinality `m`. -/
theorem isAlmostCover_multisetOfWeightedPlanes_of_verifyWeightedCover {k m : ℕ}
    {planes : List (Int6 × ℕ)} (h : verifyWeightedCover k m planes = true) :
    (multisetOfWeightedPlanes planes).card = m ∧
      IsAlmostCover 6 k (multisetOfWeightedPlanes planes) := by
  classical
  simp only [verifyWeightedCover_def, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hall, htot⟩, hcov⟩
  refine ⟨by rw [card_multisetOfWeightedPlanes, htot], ?_⟩
  rw [isAlmostCover_iff]
  refine ⟨fun c hc ↦ ne_zero_of_mem_multisetOfWeightedPlanes hall hc, ?_⟩
  intro S hS
  rw [card_filter_multisetOfWeightedPlanes]
  have hne : (decide ((0 : Fin 6) ∈ S) || decide ((1 : Fin 6) ∈ S) || decide ((2 : Fin 6) ∈ S) ||
      decide ((3 : Fin 6) ∈ S) || decide ((4 : Fin 6) ∈ S) || decide ((5 : Fin 6) ∈ S)) = true := by
    rcases hS with ⟨i, hi⟩
    fin_cases i <;> simp_all
  have hble := allNonzeroBool6_spec hcov hne
  exact Nat.ble_eq.mp hble

/-- Existential soundness bridge: a verified weighted list proves the existence of an almost
`k`-cover of `Q⁶` of cardinality `m`. -/
theorem exists_isAlmostCover_of_verifyWeightedCover {k m : ℕ} {planes : List (Int6 × ℕ)}
    (h : verifyWeightedCover k m planes = true) :
    ∃ ℋ : Multiset (Fin 6 → ℝ), ℋ.card = m ∧ IsAlmostCover 6 k ℋ :=
  ⟨multisetOfWeightedPlanes planes,
    isAlmostCover_multisetOfWeightedPlanes_of_verifyWeightedCover h⟩

private lemma almostCoverMin_six_eq_of_verify {k m : ℕ} {planes : List (Int6 × ℕ)}
    (hver : verifyWeightedCover k m planes = true) (hm : m = (49 * k + 19) / 20) :
    almostCoverMin 6 k = m := by
  apply le_antisymm
  · rcases exists_isAlmostCover_of_verifyWeightedCover hver with ⟨ℋ, hcard, hcov⟩
    rw [← hcard]
    exact almostCoverMin_le_card hcov
  · have hlb := ceil_harmonic_mul_le_almostCoverMin 6 k
    rw [harmonic_six, div_mul_eq_mul_div, ceil_49_mul_div_20, ← hm] at hlb
    exact hlb

/-! ### Appendix A: Explicit Almost 20-Cover of `Q⁶` of Size 49 -/

/-- The 49 explicit hyperplanes of Appendix A, Table 2 (`tbl:f62049`), each with multiplicity 1. -/
def appendixACover20List : List (Int6 × ℕ) :=
  [((1, 1, 1, 0, -1, -1), 1), ((1, 1, 1, 0, -2, 0), 1), ((1, 1, 1, -1, -1, 0), 1),
   ((1, 1, 0, 1, -1, 0), 1), ((1, 1, 0, -2, 1, 1), 1), ((1, 1, -1, 1, 1, -1), 1),
   ((1, 1, -1, 1, 0, -1), 1), ((1, 1, -1, 0, 0, 1), 1), ((1, 1, -2, 1, 0, 0), 1),
   ((1, 0, 1, 0, 1, -1), 1), ((1, 0, 1, 0, 0, 0), 1), ((1, 0, 1, 0, 0, -1), 1),
   ((1, 0, 1, -1, -1, 1), 1), ((1, 0, 0, 1, 1, 1), 1), ((1, 0, 0, 1, -1, 0), 1),
   ((1, 0, 0, 0, 1, 0), 1), ((1, 0, 0, 0, 0, 1), 1), ((1, 0, -1, 1, 1, 0), 1),
   ((1, 0, -1, 1, 0, 1), 1), ((1, -2, 0, 0, 1, 1), 1), ((0, 1, 1, 1, 1, 0), 1),
   ((0, 1, 1, 1, 0, -1), 1), ((0, 1, 1, 0, 0, 1), 1), ((0, 1, 1, 0, 0, 0), 1),
   ((0, 1, 0, 1, -2, 1), 1), ((0, 1, 0, 0, 1, 0), 1), ((0, 1, 0, 0, 1, 0), 1),
   ((0, 1, 0, 0, 0, 1), 1), ((0, 1, 0, 0, 0, 0), 1), ((0, 1, -1, 1, 1, 1), 1),
   ((0, 0, 1, 1, 1, -1), 1), ((0, 0, 1, 1, 0, 0), 1), ((0, 0, 1, 1, 0, 0), 1),
   ((0, 0, 1, 0, 1, 0), 1), ((0, 0, 1, 0, 0, 1), 1), ((0, 0, 1, 0, 0, 1), 1),
   ((0, 0, 1, 0, 0, 0), 1), ((0, 0, 1, -1, 1, 0), 1), ((0, 0, 0, 1, 1, 0), 1),
   ((0, 0, 0, 1, 0, 1), 1), ((0, 0, 0, 1, 0, 0), 1), ((0, 0, 0, 0, 1, 1), 1),
   ((0, 0, 0, 0, 1, 0), 1), ((0, 0, 0, 0, 1, 0), 1), ((0, 0, 0, 0, 0, 1), 1),
   ((0, 0, -1, 1, 0, 1), 1), ((0, 0, -1, 0, 1, 1), 1), ((0, -1, 1, 0, 1, 1), 1),
   ((-1, 1, 0, 1, -1, 1), 1)]

/-- The explicit multiset of 49 hyperplanes from Appendix A, Table 2. -/
def appendixACover20 : Multiset (Fin 6 → ℝ) :=
  multisetOfWeightedPlanes appendixACover20List

lemma appendixACover20_def :
    appendixACover20 = multisetOfWeightedPlanes appendixACover20List := by rfl

private theorem verify_appendixACover20 :
    verifyWeightedCover 20 49 appendixACover20List = true := by
  decide

/-- The Appendix A cover contains exactly 49 hyperplanes. -/
theorem card_appendixACover20 : appendixACover20.card = 49 :=
  (isAlmostCover_multisetOfWeightedPlanes_of_verifyWeightedCover verify_appendixACover20).1

/-- The Appendix A collection of 49 hyperplanes is an almost `20`-cover of `Q⁶`. -/
theorem isAlmostCover_appendixACover20 : IsAlmostCover 6 20 appendixACover20 :=
  (isAlmostCover_multisetOfWeightedPlanes_of_verifyWeightedCover verify_appendixACover20).2

/-- Appendix A (`app:20cover`): `f(6, 20) = 49`. -/
theorem almostCoverMin_six_twenty : almostCoverMin 6 20 = 49 :=
  almostCoverMin_six_eq_of_verify verify_appendixACover20 rfl

/-! ### Explicit `ℤ₅`-Symmetric Base Covers for Dimension Six -/

private def z5CoverSpec23 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 1), false, 1), ((1, 1, 1, 1, 1, 0), false, 1),
   ((1, 1, 1, 1, 1, -1), false, 1), ((1, 1, 1, 1, 1, -2), false, 1),
   ((1, 1, 1, 1, 1, -4), false, 1), ((-2, 0, 1, 1, 1, 1), true, 1),
   ((0, 0, 0, 1, 1, 0), true, 1), ((0, 0, 0, 1, 1, -1), true, 1),
   ((-1, 0, 0, 1, 1, 0), true, 1), ((0, 0, 1, 0, 1, 0), true, 2),
   ((-2, 0, 1, 0, 1, 1), true, 1), ((0, 0, 0, 0, 1, 1), true, 2),
   ((0, 0, 0, 0, 1, 0), true, 1), ((0, 0, 0, 0, 0, 1), false, 2)]

private def z5CoverSpec24 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, -2), false, 2), ((1, 1, 1, 1, 1, -3), false, 3),
   ((0, 1, 1, 1, 1, 1), true, 1), ((0, 0, 1, 1, 1, 0), true, 1), ((0, 1, 0, 1, 1, 0), true, 1),
   ((0, 0, 0, 1, 1, -1), true, 1), ((0, 0, 1, 0, 1, -1), true, 1),
   ((0, 0, 0, 0, 1, 1), true, 3), ((0, 0, 0, 0, 1, 0), true, 2), ((0, 0, 0, 0, 0, 1), false, 4)]

private def z5CoverSpec25 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, -2), false, 1), ((1, 1, 1, 1, 1, -3), false, 1),
   ((0, 1, 1, 1, 1, 0), true, 1), ((0, 0, 1, 1, 1, -1), true, 1),
   ((0, 1, 0, 1, 1, 0), true, 1), ((0, 0, 0, 1, 1, 1), true, 1),
   ((-1, 0, 1, 1, 0, 1), true, 1), ((-1, 0, -1, 1, 1, 1), true, 1),
   ((0, 0, 1, 0, 1, 0), true, 1), ((0, 0, 0, 0, 1, 1), true, 1), ((0, 0, 0, 0, 1, 0), true, 3),
   ((-1, 0, 0, 1, 0, 1), true, 1)]

private def z5CoverSpec26 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 1), false, 1), ((1, 1, 1, 1, 1, 0), false, 1),
   ((1, 1, 1, 1, 1, -3), false, 1), ((1, 1, 1, 1, 1, -4), false, 1),
   ((-2, 0, 1, 1, 1, 1), true, 1), ((-2, 0, 1, 1, 1, 0), true, 1),
   ((0, 0, 0, 1, 1, 0), true, 2), ((0, 0, 1, 0, 1, 0), true, 2),
   ((-2, 0, 1, 0, 1, 1), true, 1), ((0, 0, 0, 0, 1, 1), true, 2),
   ((0, 0, 0, 0, 1, 0), true, 2), ((-1, 0, 1, -1, 1, 1), true, 1)]

private def z5CoverSpec27 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 1), false, 1), ((1, 1, 1, 1, 1, 0), false, 1),
   ((1, 1, 1, 1, 1, -1), false, 2), ((1, 1, 1, 1, 1, -2), false, 1),
   ((1, 1, 1, 1, 1, -4), false, 1), ((-2, 0, 1, 1, 1, 1), true, 1),
   ((0, 0, 0, 1, 1, 0), true, 2), ((-2, 0, 0, 1, 1, 1), true, 1),
   ((0, 0, 1, 0, 1, 0), true, 2), ((-1, 0, 1, 0, 1, 0), true, 1),
   ((-2, 0, 1, 0, 1, 1), true, 1), ((0, 0, 0, 0, 1, 1), true, 2),
   ((0, 0, 0, 0, 1, 0), true, 2), ((0, 0, 0, 0, 0, 1), false, 1)]

private def z5CoverSpec28 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, -3), false, 1), ((0, 1, 1, 1, 1, 0), true, 1),
   ((0, 0, 1, 1, 1, -2), true, 1), ((0, 1, 0, 1, 1, -2), true, 1),
   ((0, 0, 0, 1, 1, 0), true, 2), ((-2, 1, 0, 1, 1, 1), true, 1),
   ((-2, 1, -1, 1, 1, 1), true, 1), ((0, 0, 1, 0, 1, 0), true, 1),
   ((0, 0, 0, 0, 1, 1), true, 3), ((0, 0, 0, 0, 1, 0), true, 2), ((0, 0, 0, 0, 0, 1), false, 3)]

private def z5CoverSpec29 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 1), false, 1), ((1, 1, 1, 1, 1, 0), false, 1),
   ((1, 1, 1, 1, 1, -1), false, 1), ((1, 1, 1, 1, 1, -2), false, 1),
   ((1, 1, 1, 1, 1, -3), false, 4), ((1, 1, 1, 1, 1, -4), false, 1),
   ((0, 0, 1, 1, 1, -1), true, 1), ((0, 0, 0, 1, 1, 1), true, 1),
   ((0, 0, 0, 1, 1, 0), true, 1), ((0, 0, 1, 0, 1, 0), true, 1),
   ((0, 0, 1, 0, 1, -1), true, 1), ((-2, 0, 1, 0, 1, 1), true, 1),
   ((-1, 1, 0, 0, 1, 0), true, 1), ((0, 0, 0, 0, 1, 1), true, 3),
   ((0, 0, 0, 0, 1, 0), true, 2), ((0, 0, 0, 0, 0, 1), false, 3)]

private def z5CoverSpec30 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 0), false, 3), ((1, 1, 1, 1, 1, -1), false, 3),
   ((1, 1, 1, 1, 1, -2), false, 3), ((0, 0, 1, 1, 1, 0), true, 1),
   ((0, 0, 1, 1, 1, -1), true, 1), ((-1, 0, 1, 1, 0, 1), true, 1),
   ((0, 0, 1, 0, 1, 0), true, 1), ((0, 0, 1, 0, 1, -1), true, 2),
   ((0, 0, 0, 0, 1, 1), true, 3), ((0, 0, 0, 0, 1, 0), true, 2), ((-1, 0, 0, 0, 1, 1), true, 2)]

private def z5CoverSpec32 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, -2), false, 1), ((1, 1, 1, 1, 1, -3), false, 1),
   ((1, 1, 1, 1, 1, -4), false, 5), ((-2, 0, 1, 1, 1, 1), true, 1),
   ((0, 0, 0, 1, 1, 0), true, 3), ((-3, 1, 0, 1, 1, 1), true, 1),
   ((0, 0, 1, 0, 1, 0), true, 2), ((-1, 0, 1, 0, 1, 0), true, 1),
   ((-2, 1, 0, 0, 1, 1), true, 1), ((0, 0, 0, 0, 1, 1), true, 3),
   ((0, 0, 0, 0, 1, 0), true, 2), ((0, 0, 0, 0, 0, 1), false, 2)]

private def z5CoverSpec34 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 1), false, 3), ((1, 1, 1, 1, 1, 0), false, 1),
   ((1, 1, 1, 1, 1, -3), false, 1), ((1, 1, 1, 1, 1, -4), false, 3),
   ((0, 0, 1, 1, 1, 0), true, 1), ((0, 0, 1, 1, 1, -1), true, 1),
   ((0, 1, 0, 1, 1, 0), true, 1), ((-1, 0, 1, 1, 0, 1), true, 1),
   ((-2, 0, 1, 1, 0, 1), true, 2), ((0, 0, 1, 0, 1, 0), true, 2),
   ((0, 0, 0, 0, 1, 1), true, 3), ((0, 0, 0, 0, 1, 0), true, 4), ((0, 0, 0, 0, 0, 1), false, 1)]

private def z5CoverSpec35 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 1), false, 2), ((1, 1, 1, 1, 1, -1), false, 2),
   ((1, 1, 1, 1, 1, -2), false, 2), ((1, 1, 1, 1, 1, -4), false, 2),
   ((-1, 0, 1, 1, 1, 0), true, 1), ((0, 1, 0, 1, 1, -1), true, 1),
   ((0, 0, 0, 1, 1, 1), true, 2), ((0, 0, 0, 1, 1, 0), true, 1),
   ((-1, 0, 0, 1, 1, 1), true, 1), ((0, 0, 1, 0, 1, 1), true, 1),
   ((0, 0, 1, 0, 1, 0), true, 1), ((-1, 0, 1, 0, 1, 0), true, 1),
   ((-1, 1, 0, 0, 1, 0), true, 1), ((0, 0, 0, 0, 1, 1), true, 1),
   ((0, 0, 0, 0, 1, 0), true, 3), ((-1, 0, 0, 1, 0, 1), true, 1),
   ((0, 0, 0, 0, 0, 1), false, 3)]

private def z5CoverSpec36 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, -1), false, 2), ((1, 1, 1, 1, 1, -2), false, 1),
   ((-4, 1, 1, 1, 1, 1), true, 1), ((0, 0, 1, 1, 1, -1), true, 1),
   ((-1, 0, 1, 1, 1, 0), true, 1), ((0, 0, 0, 1, 1, 0), true, 1),
   ((-1, 0, 1, 1, 0, 1), true, 1), ((-2, 0, 1, 1, 0, 1), true, 1),
   ((-2, 1, 0, 1, 1, 0), true, 1), ((-2, 0, 0, 1, 1, 1), true, 1),
   ((0, 0, 1, 0, 1, 0), true, 3), ((0, 0, 0, 0, 1, 1), true, 3), ((0, 0, 0, 0, 1, 0), true, 3),
   ((0, 0, 0, 0, 0, 1), false, 1)]

private def z5CoverSpec37 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 0), false, 1), ((1, 1, 1, 1, 1, -1), false, 3),
   ((0, 1, 1, 1, 1, 1), true, 1), ((-3, 1, 1, 1, 1, 0), true, 1),
   ((-3, 0, 1, 1, 1, 1), true, 1), ((0, 0, 0, 1, 1, 0), true, 2),
   ((-1, 0, 1, 1, 0, 1), true, 1), ((-1, 0, 0, 1, 1, 1), true, 1),
   ((0, 0, 1, 0, 1, 1), true, 1), ((0, 0, 1, 0, 1, 0), true, 3), ((0, 0, 0, 0, 1, 1), true, 1),
   ((0, 0, 0, 0, 1, 0), true, 4), ((-1, 0, 0, 0, 1, 1), true, 1),
   ((0, 0, 0, 0, 0, 1), false, 2)]

private def z5CoverSpec38 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 1), false, 5), ((1, 1, 1, 1, 1, -3), false, 1),
   ((0, 0, 1, 1, 1, 0), true, 1), ((0, 0, 1, 1, 1, -1), true, 1),
   ((-1, 0, 1, 1, 1, 0), true, 1), ((-1, 0, 1, 1, 0, 1), true, 1),
   ((-1, 0, 1, 1, 0, 0), true, 1), ((-2, 0, 1, 1, 0, 1), true, 1),
   ((-1, 1, 0, 1, 1, -1), true, 1), ((-2, 0, 0, 1, 1, 1), true, 1),
   ((0, 0, 1, 0, 1, 0), true, 3), ((0, 0, 0, 0, 1, 1), true, 3), ((0, 0, 0, 0, 1, 0), true, 3),
   ((0, 0, 0, 0, 0, 1), false, 3)]

private def z5CoverSpec39 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, -1), false, 1), ((1, 1, 1, 1, 1, -2), false, 3),
   ((1, 1, 1, 1, 1, -3), false, 3), ((-1, 0, 1, 1, 1, -1), true, 1),
   ((-2, 0, 1, 1, 1, 1), true, 1), ((0, 1, 0, 1, 1, 0), true, 1),
   ((0, 0, 0, 1, 1, 0), true, 1), ((0, 0, 0, 1, 1, -1), true, 2),
   ((-1, 0, 0, 1, 1, 0), true, 2), ((0, 0, 1, 0, 1, 0), true, 2),
   ((0, 0, 1, 0, 1, -1), true, 1), ((-1, 0, 1, 0, 1, 1), true, 1),
   ((0, 0, 0, 0, 1, 1), true, 4), ((-1, 0, 0, 1, 0, 1), true, 1),
   ((0, 0, 0, 0, 0, 1), false, 4)]

private def z5CoverSpec41 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 0), false, 3), ((1, 1, 1, 1, 1, -3), false, 2),
   ((-4, 1, 1, 1, 1, 1), true, 1), ((0, 0, 1, 1, 1, 0), true, 1),
   ((0, 0, 1, 1, 1, -1), true, 2), ((0, 1, 0, 1, 1, -1), true, 1),
   ((0, 0, 0, 1, 1, 0), true, 1), ((-1, 1, 0, 1, 1, -1), true, 1),
   ((0, 0, 1, 0, 1, 0), true, 1), ((-1, 0, 1, 0, 1, 0), true, 1),
   ((-2, 0, 1, 0, 1, 1), true, 1), ((0, 0, 0, 0, 1, 1), true, 5),
   ((0, 0, 0, 0, 1, 0), true, 3), ((-1, 0, 0, 0, 1, 1), true, 1),
   ((0, 0, 0, 0, 0, 1), false, 1)]

private def z5CoverSpec53 : List (Int6 × Bool × ℕ) :=
  [((1, 1, 1, 1, 1, 1), false, 1), ((1, 1, 1, 1, 1, 0), false, 4),
   ((1, 1, 1, 1, 1, -1), false, 2), ((1, 1, 1, 1, 1, -4), false, 1),
   ((0, 1, 1, 1, 1, -2), true, 1), ((-4, 1, 1, 1, 1, 1), true, 1),
   ((0, 0, 0, 1, 1, 0), true, 4), ((-1, 0, 1, 1, 0, 0), true, 1),
   ((-1, 0, 0, 1, 1, 1), true, 1), ((-3, 1, 0, 1, 1, 1), true, 1),
   ((0, 0, 1, 0, 1, 1), true, 1), ((0, 0, 1, 0, 1, 0), true, 3),
   ((-1, 0, 1, 0, 1, 1), true, 1), ((-1, 1, 0, 0, 1, 0), true, 1),
   ((-2, 1, 0, 0, 1, 1), true, 1), ((0, 0, 0, 0, 1, 1), true, 3),
   ((0, 0, 0, 0, 1, 0), true, 4), ((-1, 0, 0, 0, 1, 1), true, 1),
   ((0, 0, 0, 0, 0, 1), false, 2)]

/-- Exact value `f(6, 23) = 57`. -/
theorem almostCoverMin_six_23 : almostCoverMin 6 23 = 57 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec23) (by decide) rfl

/-- Exact value `f(6, 24) = 59`. -/
theorem almostCoverMin_six_24 : almostCoverMin 6 24 = 59 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec24) (by decide) rfl

/-- Exact value `f(6, 25) = 62`. -/
theorem almostCoverMin_six_25 : almostCoverMin 6 25 = 62 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec25) (by decide) rfl

/-- Exact value `f(6, 26) = 64`. -/
theorem almostCoverMin_six_26 : almostCoverMin 6 26 = 64 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec26) (by decide) rfl

/-- Exact value `f(6, 27) = 67`. -/
theorem almostCoverMin_six_27 : almostCoverMin 6 27 = 67 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec27) (by decide) rfl

/-- Exact value `f(6, 28) = 69`. -/
theorem almostCoverMin_six_28 : almostCoverMin 6 28 = 69 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec28) (by decide) rfl

/-- Exact value `f(6, 29) = 72`. -/
theorem almostCoverMin_six_29 : almostCoverMin 6 29 = 72 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec29) (by decide) rfl

/-- Exact value `f(6, 30) = 74`. -/
theorem almostCoverMin_six_30 : almostCoverMin 6 30 = 74 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec30) (by decide) rfl

/-- Exact value `f(6, 32) = 79`. -/
theorem almostCoverMin_six_32 : almostCoverMin 6 32 = 79 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec32) (by decide) rfl

/-- Exact value `f(6, 34) = 84`. -/
theorem almostCoverMin_six_34 : almostCoverMin 6 34 = 84 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec34) (by decide) rfl

/-- Exact value `f(6, 35) = 86`. -/
theorem almostCoverMin_six_35 : almostCoverMin 6 35 = 86 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec35) (by decide) rfl

/-- Exact value `f(6, 36) = 89`. -/
theorem almostCoverMin_six_36 : almostCoverMin 6 36 = 89 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec36) (by decide) rfl

/-- Exact value `f(6, 37) = 91`. -/
theorem almostCoverMin_six_37 : almostCoverMin 6 37 = 91 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec37) (by decide) rfl

/-- Exact value `f(6, 38) = 94`. -/
theorem almostCoverMin_six_38 : almostCoverMin 6 38 = 94 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec38) (by decide) rfl

/-- Exact value `f(6, 39) = 96`. -/
theorem almostCoverMin_six_39 : almostCoverMin 6 39 = 96 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec39) (by decide) rfl

/-- Exact value `f(6, 41) = 101`. -/
theorem almostCoverMin_six_41 : almostCoverMin 6 41 = 101 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec41) (by decide) rfl

/-- Exact value `f(6, 53) = 130`. -/
theorem almostCoverMin_six_53 : almostCoverMin 6 53 = 130 :=
  almostCoverMin_six_eq_of_verify (planes := expandZ5 z5CoverSpec53) (by decide) rfl

/-! ### Theorem 1.4: Exact Minimum Size of Almost `k`-Covers of `Q⁶` -/

private lemma almostCoverMin_six_eq_of_base {k k₀ : ℕ}
    (hge : k₀ ≤ k) (hmod : k % 20 = k₀ % 20)
    (hbase : almostCoverMin 6 k₀ = (49 * k₀ + 19) / 20) :
    almostCoverMin 6 k = ⌈(49 * (k : ℝ)) / 20⌉₊ := by
  apply le_antisymm
  · rw [ceil_49_mul_div_20]
    have hk : k = k₀ + ((k - k₀) / 20) * 20 := by omega
    have hle := almostCoverMin_add_mul_le 6 k₀ 20 ((k - k₀) / 20)
    rw [← hk, hbase, almostCoverMin_six_twenty] at hle
    have harith : (49 * k₀ + 19) / 20 + (k - k₀) / 20 * 49 = (49 * k + 19) / 20 := by omega
    omega
  · have hlb := ceil_harmonic_mul_le_almostCoverMin 6 k
    rw [harmonic_six, div_mul_eq_mul_div] at hlb
    exact hlb

/-- Theorem 1.4 (`thm:nequals6`): for all `k ≥ 65` with `k ≢ 2, 11 (mod 20)`, the minimum size
of an almost `k`-cover of `Q⁶` equals `⌈49 * k / 20⌉₊`. -/
theorem almostCoverMin_six_eq {k : ℕ} (hk : 65 ≤ k) (h2 : k % 20 ≠ 2) (h11 : k % 20 ≠ 11) :
    almostCoverMin 6 k = ⌈(49 * (k : ℝ)) / 20⌉₊ := by
  have hlt : k % 20 < 20 := Nat.mod_lt k (by omega)
  match h : k % 20 with
  | 0 => exact almostCoverMin_six_eq_of_base (k₀ := 20) (by omega) h almostCoverMin_six_twenty
  | 1 => exact almostCoverMin_six_eq_of_base (k₀ := 41) (by omega) h almostCoverMin_six_41
  | 2 => exact absurd h h2
  | 3 => exact almostCoverMin_six_eq_of_base (k₀ := 23) (by omega) h almostCoverMin_six_23
  | 4 => exact almostCoverMin_six_eq_of_base (k₀ := 24) (by omega) h almostCoverMin_six_24
  | 5 => exact almostCoverMin_six_eq_of_base (k₀ := 25) (by omega) h almostCoverMin_six_25
  | 6 => exact almostCoverMin_six_eq_of_base (k₀ := 26) (by omega) h almostCoverMin_six_26
  | 7 => exact almostCoverMin_six_eq_of_base (k₀ := 27) (by omega) h almostCoverMin_six_27
  | 8 => exact almostCoverMin_six_eq_of_base (k₀ := 28) (by omega) h almostCoverMin_six_28
  | 9 => exact almostCoverMin_six_eq_of_base (k₀ := 29) (by omega) h almostCoverMin_six_29
  | 10 => exact almostCoverMin_six_eq_of_base (k₀ := 30) (by omega) h almostCoverMin_six_30
  | 11 => exact absurd h h11
  | 12 => exact almostCoverMin_six_eq_of_base (k₀ := 32) (by omega) h almostCoverMin_six_32
  | 13 => exact almostCoverMin_six_eq_of_base (k₀ := 53) (by omega) h almostCoverMin_six_53
  | 14 => exact almostCoverMin_six_eq_of_base (k₀ := 34) (by omega) h almostCoverMin_six_34
  | 15 => exact almostCoverMin_six_eq_of_base (k₀ := 35) (by omega) h almostCoverMin_six_35
  | 16 => exact almostCoverMin_six_eq_of_base (k₀ := 36) (by omega) h almostCoverMin_six_36
  | 17 => exact almostCoverMin_six_eq_of_base (k₀ := 37) (by omega) h almostCoverMin_six_37
  | 18 => exact almostCoverMin_six_eq_of_base (k₀ := 38) (by omega) h almostCoverMin_six_38
  | 19 => exact almostCoverMin_six_eq_of_base (k₀ := 39) (by omega) h almostCoverMin_six_39
  | n + 20 => omega

end

end Papers.arxiv_2306_07574
