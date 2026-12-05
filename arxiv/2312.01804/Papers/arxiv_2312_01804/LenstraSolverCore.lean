module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.Encoding
public import Papers.arxiv_2312_01804.LenstraSolverDefs
import CslibFrontier.Foundations.LinearAlgebra.Rank
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness, Bit-Length Bounds, and Budget Functions for the Lenstra ILP Solver

This module proves unconditional soundness of `lenstraDecider`, establishes bit-length and
denominator-clearing specifications (`clearRowDenClamped_spec`, `commonDenClamped_spec`,
`ratInv_cramer_bound`, `equal_span_unimodular`, `ker_eq_zero_exists_linIndep_rows`,
`substituteSlice_bits_bound`), and defines the explicit dimension/row-count budget function
`lenstraBudget` together with its `tower` upper bound.
-/

namespace Papers.arxiv_2312_01804

public section

/-! ### Initial-System Normalization and Unconditional Soundness -/

/-- Normalizing row lengths of `sys` to `sys.numVars` preserves `ILPFeasible`, `IsBoundedLP`,
row count, and does not increase `maxSysBits`. -/
theorem initSys_equiv (sys : IntLinearSystem) :
    let initSys : IntLinearSystem :=
      ⟨sys.numVars, sys.rows.map fun r =>
        ((List.range sys.numVars).map fun j => r.1.getD j 0, r.2)⟩
    initSys.numVars = sys.numVars ∧
    initSys.rows.length = sys.rows.length ∧
    (∀ r ∈ initSys.rows, r.1.length = sys.numVars) ∧
    maxSysBits initSys ≤ maxSysBits sys ∧
    (ILPFeasible initSys ↔ ILPFeasible sys) ∧
    (IsBoundedLP initSys ↔ IsBoundedLP sys) := by
  let rowNorm : List ℤ × ℤ → List ℤ × ℤ := fun r =>
    ((List.range sys.numVars).map fun j => r.1.getD j 0, r.2)
  let initSys : IntLinearSystem := ⟨sys.numVars, sys.rows.map rowNorm⟩
  have hget : ∀ (r : List ℤ × ℤ) (j : Fin sys.numVars),
      (rowNorm r).1.getD j.val 0 = r.1.getD j.val 0 := fun r j => by
    simp only [rowNorm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
      j.isLt, Option.map_some, Option.getD_some]
  have hbits : maxSysBits initSys ≤ maxSysBits sys := by
    have hfold : ∀ (L : List (List ℤ × ℤ)) (acc : ℕ),
        acc ≤ maxSysBits sys →
        (∀ r ∈ L, r.2.natAbs.size ≤ maxSysBits sys ∧
          ∀ z ∈ r.1, z.natAbs.size ≤ maxSysBits sys) →
        L.foldl (fun a r =>
          max (r.1.foldl (fun m z => max m z.natAbs.size) a) r.2.natAbs.size) acc ≤
          maxSysBits sys := by
      intro L
      induction L with
      | nil => intro acc ha _; exact ha
      | cons r L ih =>
        intro acc ha hL
        obtain ⟨hr2, hr1⟩ := hL r (by simp)
        refine ih _ (max_le ?_ hr2) (fun r' hr' => hL r' (by simp [hr']))
        have hinner : ∀ (xs : List ℤ) (b : ℕ), b ≤ maxSysBits sys →
            (∀ z ∈ xs, z.natAbs.size ≤ maxSysBits sys) →
            xs.foldl (fun b z => max b z.natAbs.size) b ≤ maxSysBits sys := by
          intro xs; induction xs with
          | nil => intro b hb _; exact hb
          | cons z xs ihx =>
            intro b hb hxs
            exact ihx _ (max_le hb (hxs z (by simp))) (fun z' hz' => hxs z' (by simp [hz']))
        exact hinner r.1 acc ha hr1
    exact hfold initSys.rows 1 (one_le_maxSysBits sys) (fun r hr => by
      simp only [initSys, List.mem_map] at hr
      obtain ⟨r₀, hr₀, rfl⟩ := hr
      obtain ⟨h2, h1⟩ := entry_size_le_maxSysBits sys hr₀
      refine ⟨h2, fun z hz => ?_⟩
      simp only [rowNorm, List.mem_map, List.mem_range] at hz
      obtain ⟨j, _, rfl⟩ := hz
      by_cases hj : j < r₀.1.length
      · rw [List.getD_eq_getElem _ _ hj]; exact h1 _ (List.getElem_mem hj)
      · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp)
  have hpoly : ∀ x : Fin sys.numVars → ℝ, InPolyhedron initSys x ↔ InPolyhedron sys x := by
    intro x
    rw [inPolyhedron_iff, inPolyhedron_iff]
    constructor
    · intro h r hr
      have h1 := h (rowNorm r) (List.mem_map_of_mem hr)
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hget r j]
    · intro h r hr
      simp only [initSys, List.mem_map] at hr
      obtain ⟨r₀, hr₀, rfl⟩ := hr
      refine le_trans (le_of_eq ?_) (h r₀ hr₀)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hget r₀ j]
  refine ⟨rfl, List.length_map _, fun r hr => ?_, hbits, ?_, ?_⟩
  · simp only [List.mem_map] at hr
    obtain ⟨r₀, _, rfl⟩ := hr
    simp
  · rw [ilpFeasible_iff, ilpFeasible_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, fun r hr => ?_⟩
      have h1 := hx (rowNorm r) (List.mem_map_of_mem hr)
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hget r j]
    · rintro ⟨x, hx⟩
      refine ⟨x, fun r hr => ?_⟩
      simp only [List.mem_map] at hr
      obtain ⟨r₀, hr₀, rfl⟩ := hr
      refine le_trans (le_of_eq ?_) (hx r₀ hr₀)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hget r₀ j]
  · rw [isBoundedLP_iff, isBoundedLP_iff]
    constructor
    · rintro ⟨R, hR⟩; exact ⟨R, fun x hx => hR x ((hpoly x).mpr hx)⟩
    · rintro ⟨R, hR⟩; exact ⟨R, fun x hx => hR x ((hpoly x).mp hx)⟩

/-- `lenstraExpandNode` is unconditionally sound: if it returns `(true, _)`, then `cur` is ILP
feasible, and any returned child that is ILP feasible witnesses `ILPFeasible cur`. -/
theorem lenstraExpandNode_sound (maxBits budget maxRows maxVars : ℕ) (cur : IntLinearSystem) :
    let res := lenstraExpandNode maxBits budget maxRows maxVars cur
    (res.1 = true → ILPFeasible cur) ∧
    (∀ c ∈ res.2, ILPFeasible c → ILPFeasible cur) := by
  rw [lenstraExpandNode_eq]
  split_ifs with hok h0 h1
  · exact ⟨by simp, by simp⟩
  · refine ⟨fun hall => ?_, by simp⟩
    have h0' : cur.numVars = 0 := beq_iff_eq.mp h0
    rw [ilpFeasible_iff]
    refine ⟨fun _ => 0, fun r hr => ?_⟩
    have hr0 : (0 : ℤ) ≤ r.2 := by
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      exact hall r hr
    have hsum : (∑ j : Fin cur.numVars, r.1.getD j.val 0 * (0 : ℤ)) = 0 :=
      Finset.sum_eq_zero fun j _ => mul_zero _
    rw [hsum]; exact hr0
  · refine ⟨fun h => (solveOneVar_iff_ilpFeasible cur (beq_iff_eq.mp h1)).mp h, by simp⟩
  · have hp2 : 2 ≤ cur.numVars := by
      have h0' : cur.numVars ≠ 0 := by simpa using h0
      have h1' : cur.numVars ≠ 1 := by simpa using h1
      omega
    have hp1 : 1 ≤ cur.numVars := by omega
    dsimp only
    split_ifs with hempty
    · exact ⟨by simp, by simp⟩
    · cases hnull : ratNullVec maxBits cur.numVars _ with
      | some h =>
        dsimp only
        rcases heuc : euclidUnimodular cur.numVars h with ⟨U, Uinv, g⟩
        dsimp only
        split_ifs with hg hdiv hcsz
        · exact ⟨by simp, by simp⟩
        · refine ⟨by simp, fun c hc => ?_⟩
          simp only [List.mem_singleton] at hc; subst hc
          exact substituteSlice_sound_ilp hp1 U _
        · exact ⟨by simp, by simp⟩
        · exact ⟨by simp, by simp⟩
      | none =>
        dsimp only
        cases hsimp : findMaxSimplex maxBits budget cur.numVars _ with
        | none => exact ⟨by simp, by simp⟩
        | some vs =>
          dsimp only
          cases hinv : ratInv maxBits cur.numVars _ with
          | none => exact ⟨by simp, by simp⟩
          | some B_mat =>
            dsimp only
            split_ifs with hx0
            · refine ⟨fun _ => ?_, by simp⟩
              rw [Bool.and_eq_true] at hx0
              rw [ilpFeasible_iff]
              exact ⟨fun j => (List.map Rat.num _).getD j.val 0,
                (checkIntPoint_eq_true cur _).mp hx0.2⟩
            · cases huinv : ratInv maxBits cur.numVars _ with
              | none => exact ⟨by simp, by simp⟩
              | some Uinv_Q =>
                refine ⟨by simp, fun c hc => ?_⟩
                simp only [List.mem_filter, List.mem_map] at hc
                obtain ⟨⟨s, _, rfl⟩, _⟩ := hc
                exact substituteSlice_sound_ilp hp1 _ _

/-- Unconditional soundness of `lenstraDecider`: if `lenstraDecider (sys, budget) = true`, then
`sys` has an integer solution. -/
theorem lenstraDecider_sound {sys : IntLinearSystem} {budget : ℕ}
    (h : lenstraDecider (sys, budget) = true) : ILPFeasible sys := by
  let maxBits := budget * (maxSysBits sys + 1)
  let maxRows := sys.rows.length
  let maxVars := sys.numVars
  let initSys : IntLinearSystem :=
    ⟨sys.numVars, sys.rows.map fun r =>
      ((List.range sys.numVars).map fun j => r.1.getD j 0, r.2)⟩
  have hinv : ∀ (L : List ℕ) (st : Bool × List IntLinearSystem),
      (st.1 = true → ILPFeasible initSys) →
      (∀ c ∈ st.2, ILPFeasible c → ILPFeasible initSys) →
      let st' := L.foldl (lenstraWorklistStep maxBits budget maxRows maxVars) st
      (st'.1 = true → ILPFeasible initSys) ∧
      (∀ c ∈ st'.2, ILPFeasible c → ILPFeasible initSys) := by
    intro L
    induction L with
    | nil => intro st h1 h2; exact ⟨h1, h2⟩
    | cons _ L ih =>
      intro st h1 h2
      rw [List.foldl_cons]
      refine ih _ ?_ ?_
      · intro htr
        rw [lenstraWorklistStep_eq] at htr; dsimp only at htr
        split_ifs at htr with hs1
        · exact h1 hs1
        · cases hst2 : st.2 with
          | nil => simp [hst2] at htr
          | cons cur rest =>
            simp only [hst2] at htr
            have hexp := lenstraExpandNode_sound maxBits budget maxRows maxVars cur
            rcases hres : lenstraExpandNode maxBits budget maxRows maxVars cur with ⟨fnd, ch⟩
            rw [hres] at htr hexp
            dsimp only at htr hexp
            by_cases hf : fnd = true
            · exact h2 cur (hst2 ▸ by simp) (hexp.1 hf)
            · simp [hf] at htr
      · intro c hc hfeas
        rw [lenstraWorklistStep_eq] at hc; dsimp only at hc
        split_ifs at hc with hs1
        · simp at hc
        · cases hst2 : st.2 with
          | nil => simp [hst2] at hc
          | cons cur rest =>
            simp only [hst2] at hc
            have hexp := lenstraExpandNode_sound maxBits budget maxRows maxVars cur
            rcases hres : lenstraExpandNode maxBits budget maxRows maxVars cur with ⟨fnd, ch⟩
            rw [hres] at hc hexp
            dsimp only at hc hexp
            split_ifs at hc with hf
            · simp at hc
            · have hmem := List.mem_of_mem_take hc
              rw [List.mem_append] at hmem
              rcases hmem with hch | hrest
              · exact h2 cur (hst2 ▸ by simp) (hexp.2 c hch hfeas)
              · exact h2 c (hst2 ▸ List.mem_cons_of_mem _ hrest) hfeas
  have hstep := hinv (List.range budget) (false, [initSys]) (by simp)
    (fun c hc hfeas => by simp only [List.mem_singleton] at hc; subst hc; exact hfeas)
  exact (initSys_equiv sys).2.2.2.2.1.mp (hstep.1 h)

/-! ### Arithmetic, Bit-Length, and Denominator-Clearing Helpers -/

/-- If `n.size ≤ B`, then `n ≤ 2 ^ B`. -/
theorem nat_le_two_pow_of_size {n B : ℕ} (h : n.size ≤ B) : n ≤ 2 ^ B :=
  le_of_lt (Nat.size_le.mp h)

/-- If `1 ≤ B` and `n ≤ (2 ^ B) ^ e`, then `n.size ≤ (e + 1) * B`. -/
theorem size_le_mul_of_le_pow {n B e : ℕ} (hB : 1 ≤ B) (hn : n ≤ (2 ^ B) ^ e) :
    n.size ≤ (e + 1) * B := by
  rw [Nat.size_le]
  calc n ≤ (2 ^ B) ^ e := hn
    _ = 2 ^ (B * e) := (pow_mul 2 B e).symm
    _ < 2 ^ ((e + 1) * B) := Nat.pow_lt_pow_right (by decide) (by nlinarith)

/-- Elementary exponential domination: `n ≤ 2 ^ n` for all `n : ℕ`. -/
theorem nat_le_two_pow_self (n : ℕ) : n ≤ 2 ^ n :=
  le_of_lt Nat.lt_two_pow_self

/-- For `p ≥ 2`, `p + 1 ≤ 2 ^ p`. -/
theorem succ_le_two_pow {p : ℕ} (hp : 2 ≤ p) : p + 1 ≤ 2 ^ p := by
  induction p with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have h := ih hk
      rw [pow_succ]; omega
    · have : k = 1 := by omega
      subst this; decide

/-- `sysSizeOk maxBits maxRows maxVars sys = true` whenever `sys` satisfies dimension, row-count,
row-length, and `maxSysBits` bounds. -/
theorem sysSizeOk_of_bounds {maxBits maxRows maxVars : ℕ} {sys : IntLinearSystem}
    (hv : sys.numVars ≤ maxVars) (hr : sys.rows.length ≤ maxRows)
    (hrl : ∀ r ∈ sys.rows, r.1.length ≤ maxVars)
    (hb : maxSysBits sys ≤ maxBits) :
    sysSizeOk maxBits maxRows maxVars sys = true := by
  simp only [sysSizeOk_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, intSizeOk_eq]
  refine ⟨⟨hv, hr⟩, fun r hmem => ?_⟩
  obtain ⟨hr2, hr1⟩ := entry_size_le_maxSysBits sys hmem
  exact ⟨⟨hrl r hmem, fun z hz => le_trans (hr1 z hz) hb⟩, le_trans hr2 hb⟩

/-- Specification of `clearRowDenClamped`: when every entry of `row` (length `p`) has denominator
at most `D` and numerator at most `B` and `(D ^ p).size ≤ maxBits`, `clearRowDenClamped` scales
`row` by a positive integer `D_row ≤ D ^ p` yielding an integral list of length `p` with entries
bounded by `D ^ p * B`. -/
theorem clearRowDenClamped_spec {maxBits p D B : ℕ} (row : List ℚ) (hlen : row.length = p)
    (hD : 1 ≤ D)
    (hrow : ∀ q ∈ row, q.den ≤ D ∧ q.num.natAbs ≤ B)
    (hbits : (D ^ p).size ≤ maxBits) :
    ∃ D_row : ℕ, 1 ≤ D_row ∧ D_row ≤ D ^ p ∧
      (clearRowDenClamped maxBits row).length = p ∧
      (∀ j : Fin p, (clearRowDenClamped maxBits row).getD j.val 0 =
        (D_row : ℚ) * row.getD j.val 0) ∧
      ∀ j : Fin p, ∃ z : ℤ, z.natAbs ≤ D ^ p * B ∧
        (clearRowDenClamped maxBits row).getD j.val 0 = (z : ℚ) := by
  have hfold : ∀ (L : List ℚ) (acc : ℕ), 1 ≤ acc →
      (∀ q ∈ L, q.den ≤ D) → (acc * D ^ L.length).size ≤ maxBits →
      let d := L.foldl (fun (a : ℕ) q => if (a * q.den).size ≤ maxBits then a * q.den else a) acc
      1 ≤ d ∧ d ≤ acc * D ^ L.length ∧ ∀ q ∈ L, q.den ∣ d := by
    intro L
    induction L with
    | nil =>
      intro acc ha _ _; simp [ha]
    | cons q L ih =>
      intro acc ha hL hsz
      rw [List.foldl_cons]
      have hqD : q.den ≤ D := hL q (by simp)
      have hmul_le : acc * q.den ≤ acc * D ^ (q :: L).length := by
        rw [List.length_cons, pow_succ', ← mul_assoc]
        exact le_trans (Nat.mul_le_mul_left acc hqD)
          (Nat.le_mul_of_pos_right _ (one_le_pow₀ hD))
      have hfit : (acc * q.den).size ≤ maxBits := le_trans (Nat.size_le_size hmul_le) hsz
      simp only [hfit, ↓reduceIte]
      have hacc' : 1 ≤ acc * q.den := Nat.mul_pos ha q.pos
      have hsz' : (acc * q.den * D ^ L.length).size ≤ maxBits := by
        refine le_trans (Nat.size_le_size ?_) hsz
        rw [List.length_cons, pow_succ', ← mul_assoc]
        exact Nat.mul_le_mul_right (D ^ L.length) (Nat.mul_le_mul_left acc hqD)
      obtain ⟨hd1, hdle, hddvd⟩ := ih (acc * q.den) hacc' (fun x hx => hL x (by simp [hx])) hsz'
      have hacc_dvd : ∀ (M : List ℚ) (a : ℕ), a ∣
          M.foldl (fun (x : ℕ) r => if (x * r.den).size ≤ maxBits then x * r.den else x) a := by
        intro M; induction M with
        | nil => intro a; exact dvd_refl a
        | cons r M ihM =>
          intro a; rw [List.foldl_cons]; split_ifs
          · exact dvd_trans (dvd_mul_right a r.den) (ihM _)
          · exact ihM a
      refine ⟨hd1, le_trans hdle ?_, fun x hx => ?_⟩
      · rw [List.length_cons, pow_succ', ← mul_assoc]
        exact Nat.mul_le_mul_right (D ^ L.length) (Nat.mul_le_mul_left acc hqD)
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact dvd_trans (dvd_mul_left x.den acc) (hacc_dvd L (acc * x.den))
        · exact hddvd x hx
  have hsz0 : (1 * D ^ row.length).size ≤ maxBits := by simpa [hlen] using hbits
  obtain ⟨hd1, hdle, hddvd⟩ := hfold row 1 le_rfl (fun q hq => (hrow q hq).1) hsz0
  set D_row := row.foldl
    (fun (acc : ℕ) q => if (acc * q.den).size ≤ maxBits then acc * q.den else acc) 1
  have hdle' : D_row ≤ D ^ p := by simpa [hlen] using hdle
  refine ⟨D_row, hd1, hdle', by simp [clearRowDenClamped_eq, hlen], fun j => ?_, fun j => ?_⟩
  · have hj : j.val < row.length := hlen.symm ▸ j.isLt
    simp only [clearRowDenClamped_eq]
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getD_eq_getElem _ _ hj]
  · have hj : j.val < row.length := hlen.symm ▸ j.isLt
    have hmem : row[j.val] ∈ row := List.getElem_mem hj
    obtain ⟨_, hnum⟩ := hrow row[j.val] hmem
    obtain ⟨k, hk⟩ := hddvd row[j.val] hmem
    refine ⟨(k : ℤ) * row[j.val].num, ?_, ?_⟩
    · calc ((k : ℤ) * row[j.val].num).natAbs
          = k * row[j.val].num.natAbs := by simp [Int.natAbs_mul]
        _ ≤ D_row * row[j.val].num.natAbs := Nat.mul_le_mul_right _ (by
            have : k ≤ row[j.val].den * k := Nat.le_mul_of_pos_left k row[j.val].pos
            omega)
        _ ≤ D ^ p * B := Nat.mul_le_mul hdle' hnum
    · simp only [clearRowDenClamped_eq]
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
      change (D_row : ℚ) * row[j.val] = _
      rw [hk]
      calc (((row[j.val].den * k : ℕ) : ℚ)) * row[j.val]
          = (k : ℚ) * (row[j.val] * (row[j.val].den : ℚ)) := by push_cast; ring
        _ = (k : ℚ) * (row[j.val].num : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (((k : ℤ) * row[j.val].num : ℤ) : ℚ) := by push_cast; ring

/-- Specification of `commonDenClamped`: when `M` is `p × p`, `v` has length `p`, every entry
denominator of `M` and `v` is at most `D`, and `(D ^ (p * p + p)).size ≤ maxBits`, returns a
positive integer `D_L ≤ D ^ (p * p + p)` divisible by every entry denominator of `M` and `v`. -/
theorem commonDenClamped_spec {maxBits p D : ℕ} (M : List (List ℚ)) (v : List ℚ)
    (hMlen : M.length = p) (hMrow : ∀ row ∈ M, row.length = p) (hvlen : v.length = p)
    (hD : 1 ≤ D)
    (hM : ∀ row ∈ M, ∀ q ∈ row, q.den ≤ D) (hv : ∀ q ∈ v, q.den ≤ D)
    (hbits : (D ^ (p * p + p)).size ≤ maxBits) :
    let D_L := commonDenClamped maxBits M v
    1 ≤ D_L ∧ D_L ≤ D ^ (p * p + p) ∧
    (∀ row ∈ M, ∀ q ∈ row, ((D_L : ℚ) * q).den = 1 ∧
      (((D_L : ℚ) * q).num : ℚ) = (D_L : ℚ) * q) ∧
    (∀ q ∈ v, ((D_L : ℚ) * q).den = 1 ∧
      (((D_L : ℚ) * q).num : ℚ) = (D_L : ℚ) * q) := by
  let step : ℕ → ℚ → ℕ := fun a q => if (a * q.den).size ≤ maxBits then a * q.den else a
  have hflat : commonDenClamped maxBits M v = (v ++ M.flatten).foldl step 1 := by
    rw [List.foldl_append]
    rw [commonDenClamped_eq]
    have hgo : ∀ (N : List (List ℚ)) (acc : ℕ),
        N.foldl (fun a row => row.foldl step a) acc = N.flatten.foldl step acc := by
      intro N; induction N with
      | nil => intro _; rfl
      | cons r N ih =>
        intro acc; rw [List.foldl_cons, List.flatten_cons, List.foldl_append, ih]
    exact hgo M _
  have hall_len : (v ++ M.flatten).length = p + p * p := by
    rw [List.length_append, hvlen, List.length_flatten]
    have hmap : M.map List.length = List.replicate p p := by
      refine List.ext_getElem (by simp [hMlen]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hMrow _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hall_den : ∀ q ∈ v ++ M.flatten, q.den ≤ D := by
    intro q hq
    rw [List.mem_append, List.mem_flatten] at hq
    rcases hq with hq | ⟨row, hrow, hqr⟩
    · exact hv q hq
    · exact hM row hrow q hqr
  have hfold : ∀ (L : List ℚ) (acc : ℕ), 1 ≤ acc →
      (∀ q ∈ L, q.den ≤ D) → (acc * D ^ L.length).size ≤ maxBits →
      let d := L.foldl step acc
      1 ≤ d ∧ d ≤ acc * D ^ L.length ∧ ∀ q ∈ L, q.den ∣ d := by
    intro L
    induction L with
    | nil => intro acc ha _ _; simp [ha]
    | cons q L ih =>
      intro acc ha hL hsz
      rw [List.foldl_cons]
      have hqD : q.den ≤ D := hL q (by simp)
      have hmul_le : acc * q.den ≤ acc * D ^ (q :: L).length := by
        rw [List.length_cons, pow_succ', ← mul_assoc]
        exact le_trans (Nat.mul_le_mul_left acc hqD)
          (Nat.le_mul_of_pos_right _ (one_le_pow₀ hD))
      have hfit : (acc * q.den).size ≤ maxBits := le_trans (Nat.size_le_size hmul_le) hsz
      have hstep_eq : step acc q = acc * q.den := by simp [step, hfit]
      rw [hstep_eq]
      have hsz' : (acc * q.den * D ^ L.length).size ≤ maxBits := by
        refine le_trans (Nat.size_le_size ?_) hsz
        rw [List.length_cons, pow_succ', ← mul_assoc]
        exact Nat.mul_le_mul_right (D ^ L.length) (Nat.mul_le_mul_left acc hqD)
      obtain ⟨hd1, hdle, hddvd⟩ := ih (acc * q.den) (Nat.mul_pos ha q.pos)
        (fun x hx => hL x (by simp [hx])) hsz'
      have hacc_dvd : ∀ (K : List ℚ) (a : ℕ), a ∣ K.foldl step a := by
        intro K; induction K with
        | nil => intro a; exact dvd_refl a
        | cons r K ihK =>
          intro a; rw [List.foldl_cons]; dsimp only [step]; split_ifs
          · exact dvd_trans (dvd_mul_right a r.den) (ihK _)
          · exact ihK a
      refine ⟨hd1, le_trans hdle ?_, fun x hx => ?_⟩
      · rw [List.length_cons, pow_succ', ← mul_assoc]
        exact Nat.mul_le_mul_right (D ^ L.length) (Nat.mul_le_mul_left acc hqD)
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact dvd_trans (dvd_mul_left x.den acc) (hacc_dvd L (acc * x.den))
        · exact hddvd x hx
  have hsz0 : (1 * D ^ (v ++ M.flatten).length).size ≤ maxBits := by
    rw [one_mul, hall_len, add_comm]; exact hbits
  obtain ⟨hd1, hdle, hddvd⟩ := hfold (v ++ M.flatten) 1 le_rfl hall_den hsz0
  rw [← hflat] at hd1 hdle hddvd
  rw [one_mul, hall_len, add_comm] at hdle
  have hclear : ∀ q : ℚ, q.den ∣ commonDenClamped maxBits M v →
      ((commonDenClamped maxBits M v : ℚ) * q).den = 1 ∧
      ((((commonDenClamped maxBits M v : ℚ) * q).num : ℚ)) =
        (commonDenClamped maxBits M v : ℚ) * q := by
    intro q ⟨k, hk⟩
    have heq : (commonDenClamped maxBits M v : ℚ) * q = (((k : ℤ) * q.num : ℤ) : ℚ) := by
      rw [hk]
      calc (((q.den * k : ℕ) : ℚ)) * q = (k : ℚ) * (q * (q.den : ℚ)) := by push_cast; ring
        _ = (k : ℚ) * (q.num : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (((k : ℤ) * q.num : ℤ) : ℚ) := by push_cast; ring
    rw [heq]; exact ⟨Rat.den_intCast _, by rw [Rat.num_intCast]⟩
  refine ⟨hd1, hdle, fun row hrow q hq => hclear q (hddvd q (List.mem_append_right _
    (List.mem_flatten.mpr ⟨row, hrow, hq⟩))),
    fun q hq => hclear q (hddvd q (List.mem_append_left _ hq))⟩

/-- Cramer entry bound for a rational matrix inverse: if `A * B = 1` over `ℚ` and `D₀ • A` is
integral with entries bounded by `B_A`, then `B` admits a positive common denominator
`D_B ≤ p! * B_A ^ p` with numerators bounded by `D₀ * (p! * B_A ^ p)`. -/
theorem ratInv_cramer_bound {p D₀ B_A : ℕ} {A B : Matrix (Fin p) (Fin p) ℚ}
    (hAB : A * B = 1) (hD₀ : 1 ≤ D₀) (hBA : 1 ≤ B_A)
    (hA : ∀ i j, ∃ z : ℤ, z.natAbs ≤ B_A ∧ (D₀ : ℚ) * A i j = (z : ℚ)) :
    ∃ D_B : ℕ, 1 ≤ D_B ∧ D_B ≤ p.factorial * B_A ^ p ∧
      ∀ i j : Fin p, ∃ z : ℤ, z.natAbs ≤ D₀ * (p.factorial * B_A ^ p) ∧
        (D_B : ℚ) * B i j = (z : ℚ) := by
  classical
  choose A_Z hAZ_le hAZ_eq using hA
  let AZ : Matrix (Fin p) (Fin p) ℤ := Matrix.of A_Z
  have hAZ_map : (Int.castRingHom ℚ).mapMatrix AZ = (D₀ : ℚ) • A := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.smul_apply, smul_eq_mul, AZ, Matrix.of_apply]
    exact (hAZ_eq i j).symm
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hD₀_ne : (D₀ : ℚ) ≠ 0 := by exact_mod_cast (show D₀ ≠ 0 by omega)
  have hAZ_det_ne : AZ.det ≠ 0 := by
    intro h0
    have h1 : ((AZ.det : ℤ) : ℚ) = ((Int.castRingHom ℚ).mapMatrix AZ).det :=
      RingHom.map_det (Int.castRingHom ℚ) AZ
    rw [h0, Int.cast_zero, hAZ_map, Matrix.det_smul, Fintype.card_fin] at h1
    exact mul_ne_zero (pow_ne_zero p hD₀_ne) hA_det_ne h1.symm
  have hAZ_det_le : AZ.det.natAbs ≤ p.factorial * B_A ^ p :=
    natAbs_det_le_factorial_mul_pow AZ hAZ_le
  have hadj_mul : (Int.castRingHom ℚ).mapMatrix AZ.adjugate * ((D₀ : ℚ) • A) =
      (AZ.det : ℚ) • (1 : Matrix (Fin p) (Fin p) ℚ) := by
    rw [← hAZ_map, ← map_mul ((Int.castRingHom ℚ).mapMatrix), Matrix.adjugate_mul]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Int.coe_castRingHom]
    split_ifs <;> simp
  have hB_eq : (AZ.det : ℚ) • B = (D₀ : ℚ) • (Int.castRingHom ℚ).mapMatrix AZ.adjugate := by
    have h1 := congrArg (· * B) hadj_mul
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hAB, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul] at h1
    exact h1.symm
  have hadj_le : ∀ i j : Fin p, (AZ.adjugate i j).natAbs ≤ p.factorial * B_A ^ p := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine natAbs_det_le_factorial_mul_pow (AZ.updateRow j (Pi.single i 1)) fun r c => ?_
    by_cases hr : r = j
    · subst hr; rw [Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simpa using hBA
      · simp [Pi.single_eq_of_ne hc]
    · rw [Matrix.updateRow_ne hr]; exact hAZ_le r c
  let sgn : ℤ := if 0 ≤ AZ.det then 1 else -1
  have hsgn_mul : (AZ.det.natAbs : ℤ) = sgn * AZ.det := by
    dsimp only [sgn]; split_ifs with hnn
    · rw [one_mul, Int.natAbs_of_nonneg hnn]
    · rw [neg_one_mul]; exact Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnn)
  refine ⟨AZ.det.natAbs, Int.natAbs_pos.mpr hAZ_det_ne, hAZ_det_le, fun i j => ?_⟩
  refine ⟨sgn * (D₀ : ℤ) * AZ.adjugate i j, ?_, ?_⟩
  · have hsgn_abs : sgn.natAbs = 1 := by dsimp only [sgn]; split_ifs <;> decide
    rw [Int.natAbs_mul, Int.natAbs_mul, hsgn_abs, one_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left D₀ (hadj_le i j)
  · have hent := congrFun (congrFun hB_eq i) j
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom] at hent
    have hcast : ((AZ.det.natAbs : ℕ) : ℚ) = (sgn : ℚ) * (AZ.det : ℚ) := by
      have h := congrArg (Int.cast : ℤ → ℚ) hsgn_mul
      simpa using h
    rw [hcast, mul_assoc, hent]; push_cast; ring

/-- Equal `ℤ`-spans of two linearly independent `p`-tuples of integer vectors in `ℤ^p` are related
by mutually inverse unimodular integer change-of-basis matrices. -/
theorem equal_span_unimodular {p : ℕ} (B_red L_rows : List (List ℤ))
    (hli_L : LinearIndependent ℝ (listRealRows p L_rows))
    (hspan : Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B_red.getD i.val [])) =
      Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (L_rows.getD i.val []))) :
    ∃ U_int W_int : Matrix (Fin p) (Fin p) ℤ,
      intMatOfList p p B_red = U_int * intMatOfList p p L_rows ∧
      intMatOfList p p L_rows = W_int * intMatOfList p p B_red ∧
      U_int * W_int = 1 ∧ W_int * U_int = 1 := by
  classical
  have hmem_B : ∀ k : Fin p, ∃ u : Fin p → ℤ,
      intVecOfList p (B_red.getD k.val []) =
        ∑ j : Fin p, u j • intVecOfList p (L_rows.getD j.val []) := by
    intro k
    have hmk : intVecOfList p (B_red.getD k.val []) ∈
        Submodule.span ℤ (Set.range fun j : Fin p => intVecOfList p (L_rows.getD j.val [])) := by
      rw [← hspan]; exact Submodule.subset_span ⟨k, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmk
    obtain ⟨c, hc⟩ := hmk
    exact ⟨c, hc.symm⟩
  have hmem_L : ∀ k : Fin p, ∃ w : Fin p → ℤ,
      intVecOfList p (L_rows.getD k.val []) =
        ∑ j : Fin p, w j • intVecOfList p (B_red.getD j.val []) := by
    intro k
    have hmk : intVecOfList p (L_rows.getD k.val []) ∈
        Submodule.span ℤ (Set.range fun j : Fin p => intVecOfList p (B_red.getD j.val [])) := by
      rw [hspan]; exact Submodule.subset_span ⟨k, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmk
    obtain ⟨c, hc⟩ := hmk
    exact ⟨c, hc.symm⟩
  choose u hu using hmem_B
  choose w hw using hmem_L
  let U_int : Matrix (Fin p) (Fin p) ℤ := Matrix.of u
  let W_int : Matrix (Fin p) (Fin p) ℤ := Matrix.of w
  have hBL : intMatOfList p p B_red = U_int * intMatOfList p p L_rows := by
    ext k r
    have hk := congrFun (hu k) r
    simp only [intVecOfList_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    simpa [intMatOfList_apply, Matrix.mul_apply, U_int, Matrix.of_apply] using hk
  have hLB : intMatOfList p p L_rows = W_int * intMatOfList p p B_red := by
    ext k r
    have hk := congrFun (hw k) r
    simp only [intVecOfList_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    simpa [intMatOfList_apply, Matrix.mul_apply, W_int, Matrix.of_apply] using hk
  have hL_unit : IsUnit ((Int.castRingHom ℝ).mapMatrix (intMatOfList p p L_rows)) := by
    have hli_row : LinearIndependent ℝ (fun i : Fin p =>
        ((Int.castRingHom ℝ).mapMatrix (intMatOfList p p L_rows)) i) := by
      have hrow : (fun i : Fin p =>
          ((Int.castRingHom ℝ).mapMatrix (intMatOfList p p L_rows)) i) =
          WithLp.ofLp ∘ listRealRows p L_rows := by
        funext i j
        simp [RingHom.mapMatrix_apply, Matrix.map_apply, intMatOfList_apply, listRealRows_apply]
      rw [hrow]
      exact hli_L.map' (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap (by simp)
    exact Matrix.linearIndependent_row_iff_isUnit.mp hli_row
  have hWUR : (Int.castRingHom ℝ).mapMatrix (W_int * U_int) = 1 := by
    have h1 : (W_int * U_int) * intMatOfList p p L_rows = 1 * intMatOfList p p L_rows := by
      rw [Matrix.mul_assoc, ← hBL, ← hLB, Matrix.one_mul]
    have h2 : (Int.castRingHom ℝ).mapMatrix (W_int * U_int) *
        (Int.castRingHom ℝ).mapMatrix (intMatOfList p p L_rows) =
        1 * (Int.castRingHom ℝ).mapMatrix (intMatOfList p p L_rows) := by
      rw [← map_mul ((Int.castRingHom ℝ).mapMatrix), h1,
        map_mul ((Int.castRingHom ℝ).mapMatrix), map_one ((Int.castRingHom ℝ).mapMatrix)]
    exact hL_unit.mul_right_cancel h2
  have hWU : W_int * U_int = 1 := by
    ext i j
    have h := congrFun (congrFun hWUR i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] at h
    by_cases hij : i = j
    · subst hij; simpa using h
    · simp only [Matrix.one_apply_ne hij] at h ⊢; exact_mod_cast h
  have hUW : U_int * W_int = 1 := by
    have hUWR : (Int.castRingHom ℝ).mapMatrix (U_int * W_int) = 1 := by
      have hdet_ne : ((Int.castRingHom ℝ).mapMatrix U_int).det ≠ 0 := by
        intro h0
        have h1 := congrArg Matrix.det hWUR
        rw [map_mul, Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
        exact zero_ne_one h1
      have hU_inv := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
      have hW_eq : (Int.castRingHom ℝ).mapMatrix W_int =
          ((Int.castRingHom ℝ).mapMatrix U_int)⁻¹ := by
        calc (Int.castRingHom ℝ).mapMatrix W_int
            = (Int.castRingHom ℝ).mapMatrix W_int * 1 := (Matrix.mul_one _).symm
          _ = (Int.castRingHom ℝ).mapMatrix W_int *
              ((Int.castRingHom ℝ).mapMatrix U_int * ((Int.castRingHom ℝ).mapMatrix U_int)⁻¹) := by
              rw [hU_inv]
          _ = (Int.castRingHom ℝ).mapMatrix (W_int * U_int) *
              ((Int.castRingHom ℝ).mapMatrix U_int)⁻¹ := by rw [← Matrix.mul_assoc, map_mul]
          _ = ((Int.castRingHom ℝ).mapMatrix U_int)⁻¹ := by rw [hWUR, Matrix.one_mul]
      rw [map_mul, hW_eq]; exact hU_inv
    ext i j
    have h := congrFun (congrFun hUWR i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] at h
    by_cases hij : i = j
    · subst hij; simpa using h
    · simp only [Matrix.one_apply_ne hij] at h ⊢; exact_mod_cast h
  exact ⟨U_int, W_int, hBL, hLB, hUW, hWU⟩

/-- If a rational `r × p` matrix `M` has trivial right kernel, then `p` of its rows are linearly
independent over `ℚ`. -/
theorem ker_eq_zero_exists_linIndep_rows {r p : ℕ} (M : Matrix (Fin r) (Fin p) ℚ)
    (hker : ∀ v : Fin p → ℚ, M.mulVec v = 0 → v = 0) :
    ∃ idx : Fin p → Fin r, LinearIndependent ℚ (fun c : Fin p => fun j : Fin p => M (idx c) j) := by
  classical
  have hspan_top : Submodule.span ℚ (Set.range fun i : Fin r => fun j : Fin p => M i j) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span ℚ (Set.range fun i : Fin r => fun j : Fin p => M i j) < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let v : Fin p → ℚ := fun j => φ (Pi.single j 1)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hφ_ne
      ext j
      simpa [v] using congrFun hv0 j
    have hMv : M.mulVec v = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, v]
      have hmi : (fun j : Fin p => M i j) ∈ LinearMap.ker φ :=
        hφ_le (Submodule.subset_span ⟨i, rfl⟩)
      rw [LinearMap.mem_ker] at hmi
      have hdecomp : (fun j : Fin p => M i j) = ∑ j : Fin p, M i j • Pi.single j (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hmi
      simpa [LinearMap.map_smul, smul_eq_mul] using hmi
    exact hv_ne (hker v hMv)
  obtain ⟨k, a, _, hspan_a, hli_a⟩ :=
    Submodule.exists_linearIndependent_fin_comp ℚ (fun i : Fin r => fun j : Fin p => M i j)
  rw [hspan_top] at hspan_a
  have hk_eq : k = p := by
    let b := Module.Basis.mk hli_a (le_of_eq hspan_a.symm)
    have hfin := Module.finrank_eq_card_basis b
    simp [Fintype.card_fin] at hfin
    omega
  subst hk_eq
  exact ⟨a, hli_a⟩

/-- Bound on `maxSysBits (substituteSlice cur U z)` in terms of entry bounds on `U` and `z`. -/
theorem substituteSlice_bits_bound {cur : IntLinearSystem} (U : List (List ℤ)) (z : ℤ)
    {B_U B_z : ℕ}
    (hU : ∀ r c : Fin cur.numVars, (intMatOfList cur.numVars cur.numVars U r c).natAbs ≤ B_U)
    (hz : z.natAbs ≤ B_z) :
    let p := cur.numVars
    let H := 2 ^ maxSysBits cur
    maxSysBits (substituteSlice cur U z) ≤
      max (maxSysBits cur) (H + p * H * B_U * (B_z + 1)).size := by
  let p := cur.numVars
  let H := 2 ^ maxSysBits cur
  let cap := max (maxSysBits cur) (H + p * H * B_U * (B_z + 1)).size
  have h1 : 1 ≤ cap := le_trans (one_le_maxSysBits cur) (le_max_left _ _)
  have haU_le : ∀ r ∈ cur.rows, ∀ k : Fin p,
      ((List.range p).foldl (fun acc i =>
        acc + r.1.getD i 0 * (U.getD i []).getD k.val 0) 0).natAbs ≤ p * H * B_U := by
    intro r hr k
    rw [range_foldl_add_eq_fin_sum p]
    obtain ⟨_, hr1⟩ := entry_size_le_maxSysBits cur hr
    have hterm : ∀ i : Fin p,
        (r.1.getD i.val 0 * (U.getD i.val []).getD k.val 0).natAbs ≤ H * B_U := fun i => by
      rw [Int.natAbs_mul]
      have hri : (r.1.getD i.val 0).natAbs ≤ H := by
        by_cases hi : i.val < r.1.length
        · rw [List.getD_eq_getElem _ _ hi]
          exact nat_le_two_pow_of_size (hr1 _ (List.getElem_mem hi))
        · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp
      exact Nat.mul_le_mul hri (hU i k)
    have hsum_natAbs : (∑ i : Fin p, r.1.getD i.val 0 * (U.getD i.val []).getD k.val 0).natAbs ≤
        ∑ i : Fin p, (r.1.getD i.val 0 * (U.getD i.val []).getD k.val 0).natAbs := by
      have h := Finset.abs_sum_le_sum_abs
        (fun i : Fin p => r.1.getD i.val 0 * (U.getD i.val []).getD k.val 0) Finset.univ
      simp only [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    calc (∑ i : Fin p, r.1.getD i.val 0 * (U.getD i.val []).getD k.val 0).natAbs
        ≤ ∑ i : Fin p, (r.1.getD i.val 0 * (U.getD i.val []).getD k.val 0).natAbs := hsum_natAbs
      _ ≤ ∑ _i : Fin p, H * B_U := Finset.sum_le_sum fun i _ => hterm i
      _ = p * (H * B_U) := by simp
      _ = p * H * B_U := by ring
  have hfold : ∀ (L : List (List ℤ × ℤ)) (acc : ℕ), acc ≤ cap →
      (∀ r ∈ L, r.2.natAbs.size ≤ cap ∧ ∀ x ∈ r.1, x.natAbs.size ≤ cap) →
      L.foldl (fun a r =>
        max (r.1.foldl (fun m x => max m x.natAbs.size) a) r.2.natAbs.size) acc ≤ cap := by
    intro L; induction L with
    | nil => intro acc ha _; exact ha
    | cons r L ih =>
      intro acc ha hL
      obtain ⟨hr2, hr1⟩ := hL r (by simp)
      refine ih _ (max_le ?_ hr2) (fun r' hr' => hL r' (by simp [hr']))
      have hinner : ∀ (xs : List ℤ) (b : ℕ), b ≤ cap → (∀ x ∈ xs, x.natAbs.size ≤ cap) →
          xs.foldl (fun b x => max b x.natAbs.size) b ≤ cap := by
        intro xs; induction xs with
        | nil => intro b hb _; exact hb
        | cons x xs ihx =>
          intro b hb hxs
          exact ihx _ (max_le hb (hxs x (by simp))) (fun y hy => hxs y (by simp [hy]))
      exact hinner r.1 acc ha hr1
  refine hfold (substituteSlice cur U z).rows 1 h1 fun row hrow => ?_
  rw [substituteSlice_eq] at hrow; dsimp only at hrow
  simp only [List.mem_map] at hrow
  obtain ⟨r, hr, rfl⟩ := hrow
  obtain ⟨hr2, _⟩ := entry_size_le_maxSysBits cur hr
  have hr2_le : r.2.natAbs ≤ H := nat_le_two_pow_of_size hr2
  refine ⟨?_, fun x hx => ?_⟩
  · refine le_trans (Nat.size_le_size ?_) (le_max_right _ _)
    let lastC : ℤ := ((List.range p).map fun k => (List.range p).foldl (fun acc i =>
      acc + r.1.getD i 0 * (U.getD i []).getD k 0) 0).getD (p - 1) 0
    have hlast : lastC.natAbs ≤ p * H * B_U := by
      dsimp only [lastC]
      by_cases hp0 : p = 0
      · simp [hp0]
      · have hlt : p - 1 < p := by omega
        rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
        exact haU_le r hr ⟨p - 1, hlt⟩
    change (r.2 - lastC * z).natAbs ≤ _
    calc (r.2 - lastC * z).natAbs
        ≤ r.2.natAbs + (lastC * z).natAbs := Int.natAbs_sub_le _ _
      _ = r.2.natAbs + lastC.natAbs * z.natAbs := by rw [Int.natAbs_mul]
      _ ≤ H + p * H * B_U * B_z := Nat.add_le_add hr2_le (Nat.mul_le_mul hlast hz)
      _ ≤ H + p * H * B_U * (B_z + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ B_z)) H
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjp : j < cur.numVars := by omega
    rw [List.getD_eq_getElem _ _ (by simp [hjp]), List.getElem_map, List.getElem_range]
    refine le_trans (Nat.size_le_size ?_) (le_max_right _ _)
    calc _ ≤ p * H * B_U := haU_le r hr ⟨j, hjp⟩
      _ ≤ p * H * B_U * (B_z + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ ≤ H + p * H * B_U * (B_z + 1) := Nat.le_add_left _ _

/-! ### Explicit Dimension-Indexed Exponent and Budget Functions -/

/-- Vertex denominator/numerator exponent `eV p` (`D_v ≤ H ^ (eV p)`). -/
@[expose] def eV (p : ℕ) : ℕ := p * p + p

/-- Cleared difference-matrix entry exponent `eDiff p`. -/
@[expose] def eDiff (p : ℕ) : ℕ := 2 * (p + 1) * eV p + 1

/-- Null-vector `h` entry exponent `eH p`. -/
@[expose] def eH (p : ℕ) : ℕ := (p * p + p * eDiff p) * (p + 1)

/-- Case 2a child bit-growth exponent `eCase2a p`. -/
@[expose] def eCase2a (p : ℕ) : ℕ := 3 + 3 * p + (p + 1) * (eH p + 1) + eV p

/-- Max-simplex determinant bit exponent `eSimplex p`. -/
@[expose] def eSimplex (p : ℕ) : ℕ := p * p + p * (4 * p * p * eV p + eV p + 1)

/-- Simplex matrix `A_simp` denominator/numerator exponent `eA p`. -/
@[expose] def eA (p : ℕ) : ℕ := (p + 2) * eV p + 1

/-- Inverse simplex matrix `B_mat` denominator/numerator exponent `eB p`. -/
@[expose] def eB (p : ℕ) : ℕ := p * p + (p + 1) * eA p

/-- Rational target `t_Q` denominator/numerator exponent `eT p`. -/
@[expose] def eT (p : ℕ) : ℕ := 2 * p + eB p + eA p + eV p

/-- Common denominator `D_L` exponent `eDL p`. -/
@[expose] def eDL (p : ℕ) : ℕ := (p * p + p) * eT p

/-- Integer target `t_Z` entry exponent `eTZ p`. -/
@[expose] def eTZ (p : ℕ) : ℕ := eDL p + eT p

/-- Lattice squared-norm sum `S₀` exponent `eS p`. -/
@[expose] def eS (p : ℕ) : ℕ := 2 * p + 2 * eDL p + 2 * eB p

/-- LLL potential bound `Q₀` exponent `eQ p`. -/
@[expose] def eQ (p : ℕ) : ℕ := p * p * eS p

/-- LLL + Babai nearest-plane bit exponent `eNP p`. -/
@[expose] def eNP (p : ℕ) : ℕ := eQ p + 2 * (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p)

/-- Unimodular matrix `U_Z` entry exponent `eU p`. -/
@[expose] def eU (p : ℕ) : ℕ := 2 * p + eA p + eQ p

/-- Inverse unimodular matrix `Uinv_Q` entry exponent `eUinv p`. -/
@[expose] def eUinv (p : ℕ) : ℕ := p * p + p * eU p

/-- Slice integer `z` magnitude exponent `eZ p`. -/
@[expose] def eZ (p : ℕ) : ℕ := 3 + 4 * p + eUinv p + eV p

/-- Case 2b child bit-growth exponent `eCase2b p`. -/
@[expose] def eCase2b (p : ℕ) : ℕ := 3 + p + eU p + eZ p

/-- One-level bit-length growth multiplier `bitStep p`. -/
@[expose]
def bitStep (p : ℕ) : ℕ :=
  2 + max (eCase2a p) (max (eSimplex p) (max (eNP p) (max (eUinv p) (eCase2b p))))

/-- Cumulative bit-length multiplier from dimension `p` down to `0`. -/
@[expose]
def descMult : ℕ → ℕ
  | 0 => 1
  | p + 1 => bitStep (p + 1) * descMult p

/-- Maximum number of hyperplane slices branched at a node of dimension `p`. -/
@[expose]
def branchFactor (p : ℕ) : ℕ := 2 * (p * p * (p + 1) * 2 ^ p) + 2

/-- Maximum DFS stack depth reachable from a node of dimension `p`. -/
@[expose]
def stackBound : ℕ → ℕ
  | 0 => 1
  | p + 1 => branchFactor (p + 1) + stackBound p

/-- Maximum DFS worklist steps needed to completely explore a subtree rooted at dimension `p`. -/
@[expose]
def subtreeNodes : ℕ → ℕ
  | 0 => 1
  | p + 1 => 1 + branchFactor (p + 1) * subtreeNodes p

theorem eV_eq (p : ℕ) : eV p = p * p + p := rfl
theorem eDiff_eq (p : ℕ) : eDiff p = 2 * (p + 1) * eV p + 1 := rfl
theorem eH_eq (p : ℕ) : eH p = (p * p + p * eDiff p) * (p + 1) := rfl
theorem eCase2a_eq (p : ℕ) : eCase2a p = 3 + 3 * p + (p + 1) * (eH p + 1) + eV p := rfl
theorem eSimplex_eq (p : ℕ) : eSimplex p = p * p + p * (4 * p * p * eV p + eV p + 1) := rfl
theorem eA_eq (p : ℕ) : eA p = (p + 2) * eV p + 1 := rfl
theorem eB_eq (p : ℕ) : eB p = p * p + (p + 1) * eA p := rfl
theorem eT_eq (p : ℕ) : eT p = 2 * p + eB p + eA p + eV p := rfl
theorem eDL_eq (p : ℕ) : eDL p = (p * p + p) * eT p := rfl
theorem eTZ_eq (p : ℕ) : eTZ p = eDL p + eT p := rfl
theorem eS_eq (p : ℕ) : eS p = 2 * p + 2 * eDL p + 2 * eB p := rfl
theorem eQ_eq (p : ℕ) : eQ p = p * p * eS p := rfl
theorem eNP_eq (p : ℕ) :
    eNP p = eQ p + 2 * (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p) := rfl
theorem eU_eq (p : ℕ) : eU p = 2 * p + eA p + eQ p := rfl
theorem eUinv_eq (p : ℕ) : eUinv p = p * p + p * eU p := rfl
theorem eZ_eq (p : ℕ) : eZ p = 3 + 4 * p + eUinv p + eV p := rfl
theorem eCase2b_eq (p : ℕ) : eCase2b p = 3 + p + eU p + eZ p := rfl
theorem bitStep_eq (p : ℕ) :
    bitStep p = 2 + max (eCase2a p) (max (eSimplex p) (max (eNP p) (max (eUinv p) (eCase2b p)))) :=
  rfl
theorem descMult_succ (p : ℕ) : descMult (p + 1) = bitStep (p + 1) * descMult p := rfl
theorem branchFactor_eq (p : ℕ) : branchFactor p = 2 * (p * p * (p + 1) * 2 ^ p) + 2 := rfl
theorem stackBound_succ (p : ℕ) : stackBound (p + 1) = branchFactor (p + 1) + stackBound p := rfl
theorem subtreeNodes_succ (p : ℕ) :
    subtreeNodes (p + 1) = 1 + branchFactor (p + 1) * subtreeNodes p := rfl

/-- Uniform unary budget sufficient for `lenstraDecider` on any bounded `p`-variable, `m`-row ILP.
-/
@[expose]
def lenstraBudget (p m : ℕ) : ℕ :=
  max (descMult p)
    (max (subtreeNodes p)
      (max (stackBound p)
        (max (branchFactor p)
          (max (2 ^ p) (((m + 1) ^ p + 1) ^ (p + 1))))))

/-- `bitStep p` is at least `2`. -/
theorem two_le_bitStep (p : ℕ) : 2 ≤ bitStep p := Nat.le_add_right 2 _

/-- `descMult p` is always positive. -/
theorem one_le_descMult (p : ℕ) : 1 ≤ descMult p := by
  induction p with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [descMult]
    exact Nat.mul_pos (by have := two_le_bitStep (k + 1); omega) ih

/-- `stackBound p` is always at least `1`. -/
theorem one_le_stackBound (p : ℕ) : 1 ≤ stackBound p := by
  induction p with
  | zero => exact le_rfl
  | succ k ih => dsimp only [stackBound]; omega

/-- `subtreeNodes p` is always at least `1`. -/
theorem one_le_subtreeNodes (p : ℕ) : 1 ≤ subtreeNodes p := by
  induction p with
  | zero => exact le_rfl
  | succ k ih => dsimp only [subtreeNodes]; omega

/-- `descMult` is monotone in dimension. -/
theorem descMult_mono : Monotone descMult := by
  refine monotone_nat_of_le_succ fun k => ?_
  dsimp only [descMult]
  exact Nat.le_mul_of_pos_left _ (by have := two_le_bitStep (k + 1); omega)

/-- `branchFactor` is monotone in dimension. -/
theorem branchFactor_mono : Monotone branchFactor := by
  intro a b hab
  dsimp only [branchFactor]
  have h1 : a * a ≤ b * b := Nat.mul_le_mul hab hab
  have h2 : a + 1 ≤ b + 1 := Nat.add_le_add_right hab 1
  have h3 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
  have h4 : a * a * (a + 1) * 2 ^ a ≤ b * b * (b + 1) * 2 ^ b :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  omega

/-- Elementary polynomial-to-exponential bound for `bitStep p`: `bitStep p ≤ 2 ^ (20 * (p + 2))`. -/
theorem bitStep_le_two_pow (p : ℕ) : bitStep p ≤ 2 ^ (20 * (p + 2)) := by
  let q := p + 2
  have hq : 2 ≤ q := by omega
  have hpq : p ≤ q := by omega
  have hp1q : p + 1 ≤ q := by omega
  have hpow : ∀ k, q ^ k ≤ 2 ^ (k * q) := fun k => by
    calc q ^ k ≤ (2 ^ q) ^ k := Nat.pow_le_pow_left (nat_le_two_pow_self q) k
      _ = 2 ^ (q * k) := (pow_mul 2 q k).symm
      _ = 2 ^ (k * q) := by rw [mul_comm]
  have hqm : ∀ {a b}, a ≤ b → q ^ a ≤ q ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hq1 : ∀ k, 1 ≤ q ^ k := fun _ => one_le_pow₀ (by omega)
  have hq_le : ∀ k, 1 ≤ k → q ≤ q ^ k := fun k hk => le_trans (by simp) (hqm hk)
  have heV : eV p ≤ q ^ 2 := by
    dsimp only [eV, q]; nlinarith
  have heDiff : eDiff p ≤ 3 * q ^ 3 := by
    dsimp only [eDiff]
    have h1 : 2 * (p + 1) * eV p ≤ 2 * q * q ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp1q) heV
    have h2 : 2 * q * q ^ 2 = 2 * q ^ 3 := by ring
    have h3 : 1 ≤ q ^ 3 := hq1 3
    omega
  have heH : eH p ≤ 4 * q ^ 5 := by
    dsimp only [eH]
    have h1 : p * p ≤ q ^ 4 :=
      le_trans (Nat.mul_le_mul hpq hpq) (by rw [← sq]; exact hqm (by decide))
    have h2 : p * eDiff p ≤ q * (3 * q ^ 3) := Nat.mul_le_mul hpq heDiff
    have h3 : q * (3 * q ^ 3) = 3 * q ^ 4 := by ring
    have h4 : (p * p + p * eDiff p) * (p + 1) ≤ (4 * q ^ 4) * q :=
      Nat.mul_le_mul (by omega) hp1q
    have h5 : (4 * q ^ 4) * q = 4 * q ^ 5 := by ring
    omega
  have heC2a : eCase2a p ≤ 10 * q ^ 6 := by
    dsimp only [eCase2a]
    have h1 : (p + 1) * (eH p + 1) ≤ q * (5 * q ^ 5) :=
      Nat.mul_le_mul hp1q (by have := hq1 5; omega)
    have h2 : q * (5 * q ^ 5) = 5 * q ^ 6 := by ring
    have h3 : q ≤ q ^ 6 := hq_le 6 (by decide)
    have h4 : q ^ 2 ≤ q ^ 6 := hqm (by decide)
    omega
  have heSimp : eSimplex p ≤ 7 * q ^ 5 := by
    dsimp only [eSimplex]
    have h1 : 4 * p * p * eV p ≤ 4 * q * q * q ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpq) hpq) heV
    have h2 : 4 * q * q * q ^ 2 = 4 * q ^ 4 := by ring
    have h3 : q ^ 2 ≤ q ^ 4 := hqm (by decide)
    have h4 : 1 ≤ q ^ 4 := hq1 4
    have h5 : p * (4 * p * p * eV p + eV p + 1) ≤ q * (6 * q ^ 4) :=
      Nat.mul_le_mul hpq (by omega)
    have h6 : q * (6 * q ^ 4) = 6 * q ^ 5 := by ring
    have h7 : p * p ≤ q ^ 5 :=
      le_trans (Nat.mul_le_mul hpq hpq) (by rw [← sq]; exact hqm (by decide))
    omega
  have heA : eA p ≤ 2 * q ^ 3 := by
    dsimp only [eA]
    have h1 : (p + 2) * eV p ≤ q * q ^ 2 := Nat.mul_le_mul le_rfl heV
    have h2 : q * q ^ 2 = q ^ 3 := by ring
    have h3 : 1 ≤ q ^ 3 := hq1 3
    omega
  have heB : eB p ≤ 3 * q ^ 4 := by
    dsimp only [eB]
    have h1 : p * p ≤ q ^ 4 :=
      le_trans (Nat.mul_le_mul hpq hpq) (by rw [← sq]; exact hqm (by decide))
    have h2 : (p + 1) * eA p ≤ q * (2 * q ^ 3) := Nat.mul_le_mul hp1q heA
    have h3 : q * (2 * q ^ 3) = 2 * q ^ 4 := by ring
    omega
  have heT : eT p ≤ 8 * q ^ 4 := by
    dsimp only [eT]
    have h1 : q ≤ q ^ 4 := hq_le 4 (by decide)
    have h2 : q ^ 2 ≤ q ^ 4 := hqm (by decide)
    have h3 : q ^ 3 ≤ q ^ 4 := hqm (by decide)
    omega
  have heDL : eDL p ≤ 16 * q ^ 6 := by
    dsimp only [eDL]
    have h1 : p * p + p ≤ 2 * q ^ 2 := by dsimp [q]; nlinarith
    have h2 : (p * p + p) * eT p ≤ (2 * q ^ 2) * (8 * q ^ 4) := Nat.mul_le_mul h1 heT
    have h3 : (2 * q ^ 2) * (8 * q ^ 4) = 16 * q ^ 6 := by ring
    omega
  have heTZ : eTZ p ≤ 24 * q ^ 6 := by
    dsimp only [eTZ]
    have h1 : q ^ 4 ≤ q ^ 6 := hqm (by decide)
    omega
  have heS : eS p ≤ 40 * q ^ 6 := by
    dsimp only [eS]
    have h1 : q ≤ q ^ 6 := hq_le 6 (by decide)
    have h2 : q ^ 4 ≤ q ^ 6 := hqm (by decide)
    omega
  have heQ : eQ p ≤ 40 * q ^ 8 := by
    dsimp only [eQ]
    have h1 : p * p ≤ q ^ 2 := by dsimp [q]; nlinarith
    have h2 : (p * p) * eS p ≤ q ^ 2 * (40 * q ^ 6) := Nat.mul_le_mul h1 heS
    have h3 : q ^ 2 * (40 * q ^ 6) = 40 * q ^ 8 := by ring
    omega
  have heNP : eNP p ≤ 350 * q ^ 9 := by
    dsimp only [eNP]
    have h1 : q ≤ q ^ 8 := hq_le 8 (by decide)
    have h2 : q ^ 6 ≤ q ^ 8 := hqm (by decide)
    have h3 : q ^ 8 ≤ q ^ 9 := hqm (by decide)
    have h4 : p * (2 + p + 2 * eQ p) ≤ q * (84 * q ^ 8) :=
      Nat.mul_le_mul hpq (by omega)
    have h5 : q * (84 * q ^ 8) = 84 * q ^ 9 := by ring
    omega
  have heU : eU p ≤ 44 * q ^ 8 := by
    dsimp only [eU]
    have h1 : q ≤ q ^ 8 := hq_le 8 (by decide)
    have h2 : q ^ 3 ≤ q ^ 8 := hqm (by decide)
    omega
  have heUinv : eUinv p ≤ 45 * q ^ 9 := by
    dsimp only [eUinv]
    have h1 : p * p ≤ q ^ 9 :=
      le_trans (Nat.mul_le_mul hpq hpq) (by rw [← sq]; exact hqm (by decide))
    have h2 : p * eU p ≤ q * (44 * q ^ 8) := Nat.mul_le_mul hpq heU
    have h3 : q * (44 * q ^ 8) = 44 * q ^ 9 := by ring
    omega
  have heZ : eZ p ≤ 52 * q ^ 9 := by
    dsimp only [eZ]
    have h1 : q ≤ q ^ 9 := hq_le 9 (by decide)
    have h2 : q ^ 2 ≤ q ^ 9 := hqm (by decide)
    omega
  have heC2b : eCase2b p ≤ 100 * q ^ 9 := by
    dsimp only [eCase2b]
    have h1 : q ≤ q ^ 9 := hq_le 9 (by decide)
    have h2 : q ^ 8 ≤ q ^ 9 := hqm (by decide)
    omega
  have hmax : bitStep p ≤ 352 * q ^ 9 := by
    dsimp only [bitStep]
    have hq5 : q ^ 5 ≤ q ^ 9 := hqm (by decide)
    have hq6 : q ^ 6 ≤ q ^ 9 := hqm (by decide)
    have h1 : 1 ≤ q ^ 9 := hq1 9
    omega
  have h352 : 352 ≤ 2 ^ (9 * q) := by
    have : 9 ≤ 9 * q := by omega
    exact le_trans (by norm_num : 352 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) this)
  calc bitStep p ≤ 352 * q ^ 9 := hmax
    _ ≤ 2 ^ (9 * q) * 2 ^ (9 * q) := Nat.mul_le_mul h352 (hpow 9)
    _ = 2 ^ (18 * q) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (20 * q) := Nat.pow_le_pow_right (by decide) (by omega)

/-- `lenstraBudget p m` is bounded by `tower 3 (p + m + 20)` (an iterated base-2 exponential of
height `3`). -/
theorem lenstraBudget_le_tower (p m : ℕ) : lenstraBudget p m ≤ tower 3 (p + m + 20) := by
  let N := p + m + 20
  have ht3 : tower 3 N = 2 ^ (2 ^ (2 ^ N)) := by
    rw [tower_succ, tower_succ, tower_succ, tower_zero]
  have hbase : 2 ^ N ≤ 2 ^ (2 ^ N) := nat_le_two_pow_self (2 ^ N)
  have hstep_le : ∀ k ≤ p, bitStep k ≤ 2 ^ (20 * (p + 2)) := fun k hk =>
    le_trans (bitStep_le_two_pow k) (Nat.pow_le_pow_right (by decide) (by omega))
  have hdesc : descMult p ≤ 2 ^ (20 * (p + 2) * p) := by
    have hgo : ∀ k ≤ p, descMult k ≤ (2 ^ (20 * (p + 2))) ^ k := by
      intro k hk
      induction k with
      | zero => simp [descMult]
      | succ k ih =>
        dsimp only [descMult]
        rw [pow_succ']
        exact Nat.mul_le_mul (hstep_le (k + 1) hk) (ih (by omega))
    have h1 := hgo p le_rfl
    rwa [← pow_mul] at h1
  have hbf : branchFactor p ≤ 2 ^ (4 * p + 4) := by
    dsimp only [branchFactor]
    have hp1 : p ≤ 2 ^ p := nat_le_two_pow_self p
    have hp2 : p + 1 ≤ 2 ^ (p + 1) := nat_le_two_pow_self (p + 1)
    have hprod : p * p * (p + 1) * 2 ^ p ≤ 2 ^ p * 2 ^ p * 2 ^ (p + 1) * 2 ^ p :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp1) hp2) le_rfl
    have heq : 2 ^ p * 2 ^ p * 2 ^ (p + 1) * 2 ^ p = 2 ^ (4 * p + 1) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [heq] at hprod
    have h2 : 2 * 2 ^ (4 * p + 1) + 2 ≤ 2 ^ (4 * p + 4) := by
      have : 2 ^ (4 * p + 4) = 8 * 2 ^ (4 * p + 1) := by
        rw [show 4 * p + 4 = (4 * p + 1) + 3 by ring, pow_add]; ring
      have hpos : 1 ≤ 2 ^ (4 * p + 1) := Nat.one_le_two_pow
      omega
    omega
  have hsub : subtreeNodes p ≤ 2 ^ ((4 * p + 5) * p) := by
    have hgo : ∀ k ≤ p, subtreeNodes k ≤ (2 ^ (4 * p + 5)) ^ k := by
      intro k hk
      induction k with
      | zero => simp [subtreeNodes]
      | succ k ih =>
        dsimp only [subtreeNodes]
        have hbfk : branchFactor (k + 1) ≤ 2 ^ (4 * p + 4) :=
          le_trans (branchFactor_mono hk) hbf
        have h1 : 1 ≤ subtreeNodes k := one_le_subtreeNodes k
        have h2 : 1 + branchFactor (k + 1) * subtreeNodes k ≤
            (branchFactor (k + 1) + 1) * subtreeNodes k := by nlinarith
        have h3 : branchFactor (k + 1) + 1 ≤ 2 ^ (4 * p + 5) := by
          have : 2 ^ (4 * p + 5) = 2 * 2 ^ (4 * p + 4) := pow_succ' 2 (4 * p + 4)
          have : 1 ≤ 2 ^ (4 * p + 4) := Nat.one_le_two_pow
          omega
        rw [pow_succ']
        exact le_trans h2 (Nat.mul_le_mul h3 (ih (by omega)))
    have h1 := hgo p le_rfl
    rwa [← pow_mul] at h1
  have hstk : stackBound p ≤ subtreeNodes p := by
    have hgo : ∀ k, stackBound k ≤ subtreeNodes k := fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        dsimp only [stackBound, subtreeNodes]
        have h1 : 1 ≤ subtreeNodes k := one_le_subtreeNodes k
        have h2 : 1 ≤ branchFactor (k + 1) := by dsimp [branchFactor]; omega
        nlinarith
    exact hgo p
  have hverts : ((m + 1) ^ p + 1) ^ (p + 1) ≤ 2 ^ ((N * p + 1) * (p + 1)) := by
    have hm1 : m + 1 ≤ 2 ^ N := le_trans (by omega) (nat_le_two_pow_self N)
    have hmp : (m + 1) ^ p ≤ 2 ^ (N * p) := by
      calc (m + 1) ^ p ≤ (2 ^ N) ^ p := Nat.pow_le_pow_left hm1 p
        _ = 2 ^ (N * p) := (pow_mul 2 N p).symm
    have hmp1 : (m + 1) ^ p + 1 ≤ 2 ^ (N * p + 1) := by
      have : 2 ^ (N * p + 1) = 2 * 2 ^ (N * p) := pow_succ' 2 (N * p)
      have : 1 ≤ 2 ^ (N * p) := Nat.one_le_two_pow
      omega
    calc ((m + 1) ^ p + 1) ^ (p + 1)
        ≤ (2 ^ (N * p + 1)) ^ (p + 1) := Nat.pow_le_pow_left hmp1 (p + 1)
      _ = 2 ^ ((N * p + 1) * (p + 1)) := (pow_mul 2 _ _).symm
  have hcub_le : ∀ a : ℕ, a ≤ 20 * N * N * N → 2 ^ a ≤ tower 3 N := fun a ha => by
    rw [ht3]
    refine Nat.pow_le_pow_right (by decide) (le_trans ha ?_)
    have hN20 : 20 ≤ N := by omega
    have h2N : 20 * N * N * N ≤ 2 ^ N := by
      have hgo : ∀ n, 20 ≤ n → 20 * n * n * n ≤ 2 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ih =>
          by_cases hk : 20 ≤ k
          · have h := ih hk
            have hstep : 20 * (k + 1) * (k + 1) * (k + 1) ≤ 2 * (20 * k * k * k) := by
              have h1 : k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ (by omega)
              have h2 : k ≤ k * k := Nat.le_mul_of_pos_right _ (by omega)
              have h3 : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * k * k + 3 * k + 1 := by ring
              have h4 : 3 * k * k + 3 * k + 1 ≤ k * k * k := by nlinarith
              nlinarith
            rw [pow_succ']
            exact le_trans hstep (Nat.mul_le_mul_left 2 h)
          · have : k = 19 := by omega
            subst this; norm_num
      exact hgo N hN20
    exact le_trans h2N hbase
  have hN : N = p + m + 20 := rfl
  have hNp : p + 1 ≤ N := by omega
  have hNN : N ≤ N * N := Nat.le_mul_of_pos_right _ (by omega)
  have hNNN : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [lenstraBudget]
  refine max_le (le_trans hdesc (hcub_le _ (by nlinarith [hN, hNNN])))
    (max_le (le_trans hsub (hcub_le _ (by nlinarith [hN, hNNN])))
      (max_le (le_trans hstk (le_trans hsub (hcub_le _ (by nlinarith [hN, hNNN]))))
        (max_le (le_trans hbf (hcub_le _ (by nlinarith [hN, hNNN])))
          (max_le (hcub_le p (by nlinarith [hN, hNNN]))
            (le_trans hverts (hcub_le _ (by
              have h1 : N * p + 1 ≤ 2 * N * N := by nlinarith [hN]
              have h2 : (N * p + 1) * (p + 1) ≤ (2 * N * N) * N := Nat.mul_le_mul h1 hNp
              nlinarith [h2])))))))

/-! ### Auxiliary Power, Floor, and Vertex-Difference Bound Helpers -/

/-- Magnitude bound for a rational scaled to a bounded integer. -/
theorem rat_cast_abs_le_of_mul_eq {q : ℚ} {d B : ℕ} (hd : 1 ≤ d)
    (hz : ∃ z : ℤ, z.natAbs ≤ B ∧ (d : ℚ) * q = (z : ℚ)) :
    |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨z, hz_le, hzq⟩ := hz
  have h1 : (d : ℝ) * (q : ℝ) = (z : ℝ) := by exact_mod_cast hzq
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have habs : (d : ℝ) * |(q : ℝ)| = |(z : ℝ)| := by
    rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ)), ← abs_mul, h1]
  have hzR : |(z : ℝ)| ≤ (B : ℝ) := by
    have : |(z : ℝ)| = ((z.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [this]; exact_mod_cast hz_le
  nlinarith [abs_nonneg (q : ℝ)]

/-- Magnitude bound for a shifted floor slice index `⌊q⌋ - W + s`. -/
theorem natAbs_floor_add_le {q : ℚ} {B W s : ℕ} (hq : |(q : ℝ)| ≤ (B : ℝ))
    (hs : s < 2 * W + 2) :
    ((⌊q⌋ - (W : ℤ)) + (s : ℤ)).natAbs ≤ B + W + 3 := by
  have hfl_le : (⌊q⌋ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.floor_le q
  have hlt_fl : (q : ℝ) < (⌊q⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hq_bounds := abs_le.mp hq
  have hfl_abs : (⌊q⌋.natAbs : ℝ) ≤ (B : ℝ) + 1 := by
    have h1 : |(⌊q⌋ : ℝ)| = ((⌊q⌋.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [← h1, abs_le]; constructor <;> linarith
  have hfl_nat : ⌊q⌋.natAbs ≤ B + 1 := by exact_mod_cast hfl_abs
  have hdiff : ((s : ℤ) - (W : ℤ)).natAbs ≤ W + 2 := by
    have : ((s : ℤ) - (W : ℤ)).natAbs ≤ max s W := by omega
    omega
  calc ((⌊q⌋ - (W : ℤ)) + (s : ℤ)).natAbs
      = (⌊q⌋ + ((s : ℤ) - (W : ℤ))).natAbs := by ring_nf
    _ ≤ ⌊q⌋.natAbs + ((s : ℤ) - (W : ℤ)).natAbs := Int.natAbs_add_le _ _
    _ ≤ (B + 1) + (W + 2) := Nat.add_le_add hfl_nat hdiff
    _ = B + W + 3 := by omega

/-- Denominator-cleared vertex difference matrix specification. -/
theorem diffMat_entry_bound {maxBits p D_v : ℕ} (verts : List (List ℚ)) (v0 : List ℚ)
    (hDv : 1 ≤ D_v)
    (hverts : ∀ v ∈ verts, ∃ d : ℕ, 1 ≤ d ∧ d ≤ D_v ∧ ∀ j : Fin p,
      ∃ z : ℤ, z.natAbs ≤ D_v ∧ (d : ℚ) * v.getD j.val 0 = (z : ℚ))
    (hv0 : v0 ∈ verts)
    (hbits : ((D_v ^ 2) ^ p).size ≤ maxBits) :
    let diffMat := verts.map fun v =>
      clearRowDenClamped maxBits ((List.range p).map fun j => v.getD j 0 - v0.getD j 0)
    ∃ D_rows : Fin verts.length → ℕ,
      (∀ i : Fin verts.length, 1 ≤ D_rows i) ∧
      (∀ (i : Fin verts.length) (j : Fin p),
        ratMatOfList verts.length p diffMat i j =
          (D_rows i : ℚ) * ((verts[i]).getD j.val 0 - v0.getD j.val 0)) ∧
      (∀ (i : Fin verts.length) (j : Fin p),
        ∃ z : ℤ, z.natAbs ≤ (D_v ^ 2) ^ p * (2 * D_v ^ 2) ∧
          ratMatOfList verts.length p diffMat i j = (z : ℚ)) := by
  let diffMat := verts.map fun v =>
    clearRowDenClamped maxBits ((List.range p).map fun j => v.getD j 0 - v0.getD j 0)
  obtain ⟨d0, hd0_1, hd0_le, hz0⟩ := hverts v0 hv0
  have hrow_spec : ∀ i : Fin verts.length,
      ∃ D_row : ℕ, 1 ≤ D_row ∧
        (∀ j : Fin p, ratMatOfList verts.length p diffMat i j =
          (D_row : ℚ) * ((verts[i]).getD j.val 0 - v0.getD j.val 0)) ∧
        (∀ j : Fin p, ∃ z : ℤ, z.natAbs ≤ (D_v ^ 2) ^ p * (2 * D_v ^ 2) ∧
          ratMatOfList verts.length p diffMat i j = (z : ℚ)) := by
    intro i
    obtain ⟨di, hdi_1, hdi_le, hzi⟩ := hverts verts[i] (List.getElem_mem i.isLt)
    let row := (List.range p).map fun j => (verts[i]).getD j 0 - v0.getD j 0
    have hrow_q : ∀ q ∈ row, q.den ≤ D_v ^ 2 ∧ q.num.natAbs ≤ 2 * D_v ^ 2 := by
      intro q hq
      simp only [row, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      obtain ⟨zi, hzi_le, hzi_eq⟩ := hzi ⟨j, hj⟩
      obtain ⟨z0, hz0_le, hz0_eq⟩ := hz0 ⟨j, hj⟩
      have hd_ne : (((di * d0 : ℕ) : ℤ)) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.mul_pos hdi_1 hd0_1)
      have hmul : (((di * d0 : ℕ) : ℤ) : ℚ) * ((verts[i]).getD j 0 - v0.getD j 0) =
          (((d0 : ℤ) * zi - (di : ℤ) * z0 : ℤ) : ℚ) := by
        push_cast
        calc (di : ℚ) * (d0 : ℚ) * ((verts[i]).getD j 0 - v0.getD j 0)
            = (d0 : ℚ) * ((di : ℚ) * (verts[i]).getD j 0) -
              (di : ℚ) * ((d0 : ℚ) * v0.getD j 0) := by ring
          _ = (d0 : ℚ) * (zi : ℚ) - (di : ℚ) * (z0 : ℚ) := by rw [hzi_eq, hz0_eq]
      obtain ⟨hnum, hden⟩ := rat_num_den_le_of_mul_eq hd_ne hmul
      refine ⟨le_trans hden ?_, le_trans hnum ?_⟩
      · rw [Int.natAbs_natCast, sq]; exact Nat.mul_le_mul hdi_le hd0_le
      · calc ((d0 : ℤ) * zi - (di : ℤ) * z0).natAbs
            ≤ ((d0 : ℤ) * zi).natAbs + ((di : ℤ) * z0).natAbs := Int.natAbs_sub_le _ _
          _ = d0 * zi.natAbs + di * z0.natAbs := by simp [Int.natAbs_mul]
          _ ≤ D_v * D_v + D_v * D_v :=
              Nat.add_le_add (Nat.mul_le_mul hd0_le hzi_le) (Nat.mul_le_mul hdi_le hz0_le)
          _ = 2 * D_v ^ 2 := by ring
    obtain ⟨D_row, hD1, _, _, hD_eq, hD_int⟩ :=
      clearRowDenClamped_spec row (by simp [row]) (one_le_pow₀ hDv) hrow_q hbits
    refine ⟨D_row, hD1, fun j => ?_, fun j => ?_⟩
    · have hm : ratMatOfList verts.length p diffMat i j =
          (clearRowDenClamped maxBits row).getD j.val 0 := by
        simp only [ratMatOfList_apply, diffMat, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some, row]; rfl
      rw [hm, hD_eq j]
      simp only [row, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        j.isLt, Option.map_some, Option.getD_some]
    · have hm : ratMatOfList verts.length p diffMat i j =
          (clearRowDenClamped maxBits row).getD j.val 0 := by
        simp only [ratMatOfList_apply, diffMat, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some, row]; rfl
      rw [hm]; exact hD_int j
  choose D_rows hD1 hD_eq hD_int using hrow_spec
  exact ⟨D_rows, hD1, hD_eq, hD_int⟩

end

end Papers.arxiv_2312_01804
