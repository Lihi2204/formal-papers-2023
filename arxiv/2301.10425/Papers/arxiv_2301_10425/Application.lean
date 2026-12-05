module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi V, M S Sunitha, "k-Power Graphs of
   Finite Groups", arXiv:2301.10425 (v1), https://arxiv.org/abs/2301.10425v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10425.Basic

import Mathlib.Tactic.Ring

/-!
# Directed $k$-Power Graphs and the Shifting Chair Problem

This module formalizes Section 4 of Swathi V V and M S Sunitha, *"$k$-Power Graphs of Finite
Groups"* (`arXiv:2301.10425v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Directed cyclic $k$-power graph degrees**: exact indegree formula
   `inDegree_cyclicDirKPowerGraph` in `cyclicDirKPowerGraph n k` (`n ≠ 0`) and the bidirectional
   degree-one characterization `forall_inDegree_and_outDegree_eq_one_cyclicDirKPowerGraph_iff`
   (`Nat.Coprime n k`).
2. **The Shifting Chair Problem**: seating evolution `shiftingChairPos n k i`, single-step
   recurrences `shiftingChairPos_succ` and `shiftingChairPos_natCast_succ`, equivalence with arcs
   of `cyclicDirKPowerGraph n k` (`shiftingChairPos_eq_iff_cyclicDirKPowerGraph_adj`), bijectivity
   characterizations (`bijective_shiftingChairPos_iff`,
   `bijective_shiftingChairPos_iff_degree_eq_one`), least whistle count
   `minShiftingChairWhistles_isLeast` and `minShiftingChairWhistles_dirGraph_isLeast`, upper bound
   `minShiftingChairWhistles_le_add_one`, and the concrete benchmark `shiftingChair_six_benchmark`.

## Main declarations (in `Papers.arxiv_2301_10425`)

- `inDegree_cyclicDirKPowerGraph`, `forall_inDegree_and_outDegree_eq_one_cyclicDirKPowerGraph_iff`
- `shiftingChairPos`, `shiftingChairPos_def`, `shiftingChairPos_apply`, `shiftingChairPos_one`,
  `shiftingChairPos_succ`, `shiftingChairPos_natCast_succ`
- `shiftingChairPos_eq_iff_cyclicDirKPowerGraph_adj`, `bijective_shiftingChairPos_iff`,
  `bijective_shiftingChairPos_iff_degree_eq_one`
- `minShiftingChairWhistles_isLeast`, `minShiftingChairWhistles_dirGraph_isLeast`,
  `minShiftingChairWhistles_le_add_one`, `shiftingChair_six_benchmark`

## Source correspondence

- `main.tex`:
  - Section 4, Shifting Chair Problem and Theorem 17 (`lines 499–514`):
    `inDegree_cyclicDirKPowerGraph`,
    `forall_inDegree_and_outDegree_eq_one_cyclicDirKPowerGraph_iff`, `shiftingChairPos`,
    `shiftingChairPos_natCast_succ`, `bijective_shiftingChairPos_iff`,
    `minShiftingChairWhistles_isLeast`, `minShiftingChairWhistles_dirGraph_isLeast`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10425

open Finset

private lemma exists_nsmul_eq_zmod_iff {n k : ℕ} [NeZero n] {a : ZMod n} :
    (∃ x : ZMod n, k • x = a) ↔ Nat.gcd n k ∣ a.val := by
  constructor
  · rintro ⟨x, hx⟩
    have hmod : k * x.val ≡ a.val [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hx]
    have hmod_d : k * x.val ≡ a.val [MOD Nat.gcd n k] := hmod.of_dvd (Nat.gcd_dvd_left n k)
    have hzero : k * x.val ≡ 0 [MOD Nat.gcd n k] :=
      Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_right n k).trans (dvd_mul_right k x.val))
    exact Nat.modEq_zero_iff_dvd.mp (hmod_d.symm.trans hzero)
  · rintro ⟨q, hq⟩
    refine ⟨((Nat.gcdB n k * (q : ℤ) : ℤ) : ZMod n), ?_⟩
    have hbez : (Nat.gcd n k : ℤ) = n * Nat.gcdA n k + k * Nat.gcdB n k := Nat.gcd_eq_gcd_ab n k
    have hbez_q : (a.val : ℤ) =
        (n : ℤ) * (Nat.gcdA n k * q) + (k : ℤ) * (Nat.gcdB n k * q) := by
      calc
        (a.val : ℤ) = ((Nat.gcd n k * q : ℕ) : ℤ) := by rw [hq]
        _ = (Nat.gcd n k : ℤ) * q := by push_cast; ring
        _ = (n : ℤ) * (Nat.gcdA n k * q) + (k : ℤ) * (Nat.gcdB n k * q) := by rw [hbez]; ring
    have hcast : ((a.val : ℤ) : ZMod n) =
        ((k : ℤ) : ZMod n) * ((Nat.gcdB n k * (q : ℤ) : ℤ) : ZMod n) := by
      simpa [ZMod.natCast_self] using congrArg (Int.cast (R := ZMod n)) hbez_q
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
    simpa [nsmul_eq_mul] using hcast.symm

private lemma card_filter_nsmul_eq {n k : ℕ} [NeZero n] (a : ZMod n) :
    #{x : ZMod n | k • x = a} = if Nat.gcd n k ∣ a.val then Nat.gcd n k else 0 := by
  classical
  set d := Nat.gcd n k
  have hn_pos : 0 < n := NeZero.pos n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hn_pos
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n k
  have hd_dvd_k : d ∣ k := Nat.gcd_dvd_right n k
  by_cases ha : d ∣ a.val
  · rw [ite_eq_left ha]
    obtain ⟨x₀, hx₀⟩ := exists_nsmul_eq_zmod_iff.mpr ha
    set m := n / d
    have hm_mul : m * d = n := Nat.div_mul_cancel hd_dvd_n
    have hcop : Nat.Coprime m (k / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) hd_pos
    have hker : ∀ y : ZMod n, k • y = 0 ↔ ∃ j : Fin d, y = ((m * j.val : ℕ) : ZMod n) := by
      intro y
      constructor
      · intro hy
        have hdvd_n : n ∣ k * y.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, ← nsmul_eq_mul, hy]
        have hdvd_d : d * m ∣ d * ((k / d) * y.val) := by
          have hk_mul : k = d * (k / d) := (Nat.mul_div_cancel' hd_dvd_k).symm
          have hn_mul : n = d * m := by rw [← hm_mul, mul_comm]
          rw [hk_mul, mul_assoc] at hdvd_n
          rwa [← hn_mul]
        obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd_d)
        have hj_lt : j < d := by
          have hy_lt : j * m < d * m := by simpa [hj, ← hm_mul, mul_comm] using y.val_lt
          exact Nat.lt_of_mul_lt_mul_right hy_lt
        exact ⟨⟨j, hj_lt⟩, by rw [← ZMod.natCast_zmod_val y, hj]⟩
      · rintro ⟨j, rfl⟩
        have hmul_eq : k * (m * j.val) = n * ((k / d) * j.val) := by
          calc
            k * (m * j.val) = (k / d * d) * (m * j.val) := by rw [Nat.div_mul_cancel hd_dvd_k]
            _ = (m * d) * ((k / d) * j.val) := by ring
            _ = n * ((k / d) * j.val) := by rw [hm_mul]
        rw [nsmul_eq_mul, ← Nat.cast_mul, hmul_eq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hinj : Function.Injective (fun j : Fin d ↦ x₀ + ((m * j.val : ℕ) : ZMod n)) := by
      intro j₁ j₂ hj
      have hcast : ((m * j₁.val : ℕ) : ZMod n) = ((m * j₂.val : ℕ) : ZMod n) :=
        add_left_cancel hj
      have hlt₁ : m * j₁.val < n := by
        rw [← hm_mul]; exact Nat.mul_lt_mul_of_pos_left j₁.isLt hm_pos
      have hlt₂ : m * j₂.val < n := by
        rw [← hm_mul]; exact Nat.mul_lt_mul_of_pos_left j₂.isLt hm_pos
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos hval)
    refine Finset.card_bij (fun j _ ↦ x₀ + ((m * j.val : ℕ) : ZMod n)) ?_ (fun _ _ _ _ h ↦ hinj h)
      ?_ |>.symm.trans (Finset.card_fin d)
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, smul_add, hx₀]
      rw [(hker _).mpr ⟨j, rfl⟩, add_zero]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨j, hj⟩ := (hker (x - x₀)).mp (by rw [smul_sub, hx, hx₀, sub_self])
      exact ⟨j, Finset.mem_univ j, by rw [← hj, add_sub_cancel]⟩
  · rw [ite_eq_right ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact ha (exists_nsmul_eq_zmod_iff.mp ⟨x, hx⟩)

/-! ### Directed $k$-Power Graphs and the Shifting Chair Problem -/

section DirectedAndShiftingChair

/-- Exact indegree in `cyclicDirKPowerGraph n k` (`n ≠ 0`): `Nat.gcd n k` if
`Nat.gcd n k ∣ a.val` and `0` otherwise. -/
theorem inDegree_cyclicDirKPowerGraph {n k : ℕ} [NeZero n] (a : ZMod n) :
    (cyclicDirKPowerGraph n k).inDegree a = if Nat.gcd n k ∣ a.val then Nat.gcd n k else 0 := by
  rw [Digraph.inDegree_eq_card_filter]
  convert card_filter_nsmul_eq a using 2
  ext x
  simp [cyclicDirKPowerGraph_adj, eq_comm]

/-- In `cyclicDirKPowerGraph n k` (`n ≠ 0`), every vertex has indegree `1` and outdegree `1` if and
only if `Nat.Coprime n k`. -/
theorem forall_inDegree_and_outDegree_eq_one_cyclicDirKPowerGraph_iff {n k : ℕ} [NeZero n] :
    (∀ a : ZMod n, (cyclicDirKPowerGraph n k).inDegree a = 1 ∧
      (cyclicDirKPowerGraph n k).outDegree a = 1) ↔
      Nat.Coprime n k := by
  constructor
  · intro hall
    have h0 := (hall 0).1
    rw [inDegree_cyclicDirKPowerGraph, ZMod.val_zero, ite_eq_left (dvd_zero _)] at h0
    exact h0
  · intro hcop a
    refine ⟨?_, outDegree_cyclicDirKPowerGraph n k a⟩
    rw [inDegree_cyclicDirKPowerGraph, hcop.gcd_eq_one]
    simp

/-- Position of person `i : ZMod n` after `k` whistles in the Shifting Chair Problem (`k = 1` sits
at chair `i`, and each subsequent whistle advances person `i` by `i` clockwise). -/
def shiftingChairPos (n k : ℕ) (i : ZMod n) : ZMod n := k • i

/-- Definitional expansion of `shiftingChairPos`. -/
lemma shiftingChairPos_def (n k : ℕ) (i : ZMod n) : shiftingChairPos n k i = k • i := rfl

@[simp, grind =]
theorem shiftingChairPos_apply (n k : ℕ) (i : ZMod n) : shiftingChairPos n k i = k • i := rfl

/-- On the first whistle (`k = 1`), person `i` sits at chair `i`. -/
theorem shiftingChairPos_one (n : ℕ) (i : ZMod n) : shiftingChairPos n 1 i = i :=
  one_nsmul i

/-- On each subsequent whistle, person `i` advances by `i` steps clockwise. -/
theorem shiftingChairPos_succ (n k : ℕ) (i : ZMod n) :
    shiftingChairPos n (k + 1) i = shiftingChairPos n k i + i :=
  succ_nsmul i k

/-- In the 1-indexed circular seating (`i ∈ {1, ..., n}` cast to `ZMod n`), person `i` starts at
chair `(i : ZMod n)` on whistle `1` and advances by `1 + (i - 1) = i` chairs on each subsequent
whistle. -/
theorem shiftingChairPos_natCast_succ (n k i : ℕ) (hi : 1 ≤ i) :
    shiftingChairPos n (k + 1) (i : ZMod n) =
      shiftingChairPos n k (i : ZMod n) + (1 : ZMod n) + ((i - 1 : ℕ) : ZMod n) := by
  rw [shiftingChairPos_succ, add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hi]

/-- Movement of person `i` to chair `j` after `k` whistles coincides with arcs of
`cyclicDirKPowerGraph n k`. -/
theorem shiftingChairPos_eq_iff_cyclicDirKPowerGraph_adj {n k : ℕ} {i j : ZMod n} :
    shiftingChairPos n k i = j ↔ (cyclicDirKPowerGraph n k).Adj i j := by
  rw [cyclicDirKPowerGraph_adj, shiftingChairPos_apply, eq_comm]

/-- After `k` whistles (`n ≠ 0`), every chair is occupied by a unique person if and only if
`Nat.Coprime n k`. -/
theorem bijective_shiftingChairPos_iff {n k : ℕ} [NeZero n] :
    Function.Bijective (shiftingChairPos n k) ↔ Nat.Coprime n k := by
  constructor
  · intro hbij
    refine (forall_inDegree_and_outDegree_eq_one_cyclicDirKPowerGraph_iff).mp fun a ↦ ?_
    refine ⟨?_, outDegree_cyclicDirKPowerGraph n k a⟩
    rw [Digraph.inDegree_eq_card_filter]
    obtain ⟨x, hx, huniq⟩ := hbij.existsUnique a
    refine Finset.card_eq_one.mpr ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ← shiftingChairPos_eq_iff_cyclicDirKPowerGraph_adj]
    exact ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ hx⟩
  · intro hcop
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop.symm
    have hfn : shiftingChairPos n k = fun i : ZMod n ↦ (u : ZMod n) * i := by
      ext i
      rw [shiftingChairPos_apply, nsmul_eq_mul, ZMod.coe_unitOfCoprime]
    rw [hfn]
    exact u.mulLeft_bijective

/-- Equivalently, `shiftingChairPos n k` is bijective if and only if every vertex in
`cyclicDirKPowerGraph n k` has indegree `1` and outdegree `1`. -/
theorem bijective_shiftingChairPos_iff_degree_eq_one {n k : ℕ} [NeZero n] :
    Function.Bijective (shiftingChairPos n k) ↔
      ∀ a : ZMod n, (cyclicDirKPowerGraph n k).inDegree a = 1 ∧
        (cyclicDirKPowerGraph n k).outDegree a = 1 :=
  bijective_shiftingChairPos_iff.trans
    forall_inDegree_and_outDegree_eq_one_cyclicDirKPowerGraph_iff.symm

private lemma coprime_add_one (n : ℕ) : Nat.Coprime n (n + 1) := by simp

private lemma nonempty_whistles_gt_one (n : ℕ) [NeZero n] :
    {k : ℕ | 1 < k ∧ Nat.Coprime n k}.Nonempty :=
  ⟨n + 1, Nat.succ_lt_succ (NeZero.pos n), coprime_add_one n⟩

/-- The least number of whistles `k > 1` solving the Shifting Chair Problem is
`sInf {k : ℕ | 1 < k ∧ Nat.Coprime n k}`. -/
theorem minShiftingChairWhistles_isLeast (n : ℕ) [NeZero n] :
    IsLeast {k : ℕ | 1 < k ∧ Function.Bijective (shiftingChairPos n k)}
      (sInf {k : ℕ | 1 < k ∧ Nat.Coprime n k}) := by
  have heq : {k : ℕ | 1 < k ∧ Function.Bijective (shiftingChairPos n k)} =
      {k : ℕ | 1 < k ∧ Nat.Coprime n k} := by
    ext k
    simp only [Set.mem_ofPred_eq, bijective_shiftingChairPos_iff]
  rw [heq]
  exact ⟨Nat.sInf_mem (nonempty_whistles_gt_one n), fun _ h ↦ Nat.sInf_le h⟩

/-- Directed-graph formulation: `sInf {k : ℕ | 1 < k ∧ Nat.Coprime n k}` is the least `k > 1`
such that every vertex of `cyclicDirKPowerGraph n k` has indegree `1` and outdegree `1`. -/
theorem minShiftingChairWhistles_dirGraph_isLeast (n : ℕ) [NeZero n] :
    IsLeast
      {k : ℕ | 1 < k ∧ ∀ a : ZMod n, (cyclicDirKPowerGraph n k).inDegree a = 1 ∧
        (cyclicDirKPowerGraph n k).outDegree a = 1}
      (sInf {k : ℕ | 1 < k ∧ Nat.Coprime n k}) := by
  have heq :
      {k : ℕ | 1 < k ∧ ∀ a : ZMod n, (cyclicDirKPowerGraph n k).inDegree a = 1 ∧
        (cyclicDirKPowerGraph n k).outDegree a = 1} =
      {k : ℕ | 1 < k ∧ Nat.Coprime n k} := by
    ext k
    simp only [Set.mem_ofPred_eq, forall_inDegree_and_outDegree_eq_one_cyclicDirKPowerGraph_iff]
  rw [heq]
  exact ⟨Nat.sInf_mem (nonempty_whistles_gt_one n), fun _ h ↦ Nat.sInf_le h⟩

/-- The smallest valid whistle count `k > 1` is bounded above by `n + 1`. -/
theorem minShiftingChairWhistles_le_add_one (n : ℕ) [NeZero n] :
    sInf {k : ℕ | 1 < k ∧ Function.Bijective (shiftingChairPos n k)} ≤ n + 1 :=
  Nat.sInf_le
    ⟨Nat.succ_lt_succ (NeZero.pos n), bijective_shiftingChairPos_iff.mpr (coprime_add_one n)⟩

/-- Concrete Shifting Chair benchmark on `6` chairs: `k = 5` is the smallest `k > 1` yielding a
bijective seating and bidirectional degree `1` in `cyclicDirKPowerGraph 6 k`. -/
theorem shiftingChair_six_benchmark :
    IsLeast
      {k : ℕ | 1 < k ∧ ∀ a : ZMod 6, (cyclicDirKPowerGraph 6 k).inDegree a = 1 ∧
        (cyclicDirKPowerGraph 6 k).outDegree a = 1}
      5 := by
  have hsInf : sInf {k : ℕ | 1 < k ∧ Nat.Coprime 6 k} = 5 := by
    refine le_antisymm (Nat.sInf_le ⟨by decide, by decide⟩) ?_
    obtain ⟨hgt, hcop⟩ := Nat.sInf_mem (nonempty_whistles_gt_one 6)
    by_contra hlt
    have hle : sInf {k : ℕ | 1 < k ∧ Nat.Coprime 6 k} ≤ 4 := by omega
    have hcases : sInf {k : ℕ | 1 < k ∧ Nat.Coprime 6 k} = 2 ∨
        sInf {k : ℕ | 1 < k ∧ Nat.Coprime 6 k} = 3 ∨
        sInf {k : ℕ | 1 < k ∧ Nat.Coprime 6 k} = 4 := by omega
    rcases hcases with h | h | h <;> rw [h] at hcop <;> revert hcop <;> decide
  simpa [hsInf] using minShiftingChairWhistles_dirGraph_isLeast 6

end DirectedAndShiftingChair

end Papers.arxiv_2301_10425
