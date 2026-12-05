module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Camillo, Víctor H. Cervantes,
   "Measures of contextuality in cyclic systems and the negative probabilities measure CNT3",
   arXiv:2305.16574 (v1), https://arxiv.org/abs/2305.16574v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Tactic.NormNum
public import Papers.arxiv_2305_16574.PyramidReduction

/-!
# Worked Rank-3 Cyclic Systems: Consistently and Inconsistently Connected Examples

Worked rank-$3$ cyclic systems from Section 2 of Giulio Camillo and Víctor H. Cervantes,
*"Measures of contextuality in cyclic systems and the negative probabilities measure CNT3"*
(`arXiv:2305.16574v1`, `main.tex`, lines 991–1162) under standard
Lean axioms, with counterexamples and sharp repairs for Section 2 and Examples 2.1–2.2.

## Main declarations
- **Basis**: `rank3StateOfIdx`, `rank3StateEquiv`, `basisVecOfEquiv`, `rank3BasisVec`,
  `IsL1Orthonormal`.
- **Example 2.1 & Erratum 1 witnesses**: `ex1Bunch`, `ex1System`,
  `ex1System_isConsistentlyConnected`, `ex1XHatOfEquiv`, `ex1XHat`, `ex1YStar`, `cnt3_ex1System`,
  `isCNT3Optimal_ex1YStar`, `ex1_literalHv_counterexample`,
  `ex1_zeroConn_no_nonneg_activeAffineHyperplane`, `ex1PrintedZOfEquiv`, `ex1PrintedZ`,
  `not_isCNTFFeasible_ex1PrintedZ_of_equiv`, `ex1ZStar`, `cntf_ex1System`, `isCNTFOptimal_ex1ZStar`,
  `l1Dist_ex1YStar_ex1ZStar`, `cntf_ex1System_eq_two_mul_cnt3`.
- **Example 2.2**: `ex2LiteralThirdBunch`, `ex2LiteralTableSystem`, `ex2ThirdBunch`, `ex2System`,
  `ex2LiteralTableSystem_margin_two_false`, `not_isConsistentlyConnected_ex2System`, `ex2XHat`,
  `ex2YStar`, `cnt3_ex2System`, `isCNT3Optimal_ex2YStar`, `ex2ZStar`, `cntf_ex2System`,
  `isCNTFOptimal_ex2ZStar`, `l1Dist_ex2YStar_ex2ZStar`, `cntf_ex2System_eq_two_mul_cnt3`.

## Source correspondence
- Example 2.1 (`\label{ex:cons_connected}`, `main.tex:991-1083`),
  Example 2.2 (`\label{ex:incons_connected}`, `main.tex:1085-1162`), and Lemma 2.1 (`main.tex:724,
  730-743`).

## Formalization Notes
- **Lemma 2.1 (`main.tex:724, 730-743`)**: `ex1_literalHv_counterexample` constructs a nonnegative
  vector in `literalHv ex1System e₁₄` failing normalization, and
  `ex1_zeroConn_no_nonneg_activeAffineHyperplane` exhibits `e₃₂` in `FullRow.conn 0 true false`
  admitting no nonnegative `w ∈ activeAffineHyperplane ex1System e₃₂`.
- **Example 2.1 (`main.tex:1069-1078`)**: `ex1PrintedZ` violates `FullRow.conn 0 true false`
  (`1/24 > 0`, `ex1PrintedZ_conn0_violation`) and fails `IsCNTFFeasible` under every
  `Fin 64 ≃ CyclicState 3` (`not_isCNTFFeasible_ex1PrintedZ_of_equiv`, `9 > 8` pigeonhole);
  `(0, 2, 4, 0, 2, 4)/16` (`ex1ZStar`) restores `IsCNTFOptimal` and `3 * cnt3` distance.
- **Example 2.2 (`main.tex:1092-1098` vs. `1103-1116`)**: literal third-bunch headers give
  $\Pr(R_3^3 = 1) = 1/2 \ne 7/16$ (`ex2LiteralTableSystem_margin_two_false`); transposing its
  off-diagonal entries (`ex2ThirdBunch`, `ex2System`) matches $\mathbf{p}^*$, $\mathbf{y}^*$, and
  $\mathbf{z}^*$.
-/

public section

namespace Papers.arxiv_2305_16574

open scoped BigOperators Matrix

/-! ### Standard basis ordering and $\ell_1$-orthonormality on `CyclicState 3` -/

/-- Reverse-lexicographic assignment on `CyclicState 3` at `j : Fin 64` (`63 - j.val`). -/
def rank3StateOfIdx (j : Fin 64) : CyclicState 3 :=
  fun ⟨i, side⟩ ↦ (63 - j.val).testBit (5 - (2 * i.val + if side then 1 else 0))
private def codeOfRank3Bits (b5 b4 b3 b2 b1 b0 : Bool) : ℕ :=
  (if b5 then 32 else 0) + (if b4 then 16 else 0) + (if b3 then 8 else 0) +
    (if b2 then 4 else 0) + (if b1 then 2 else 0) + (if b0 then 1 else 0)
private def idxOfRank3State (s : CyclicState 3) : Fin 64 :=
  ⟨63 - codeOfRank3Bits (s (0, false)) (s (0, true)) (s (1, false))
    (s (1, true)) (s (2, false)) (s (2, true)), by omega⟩
private lemma rank3StateOfIdx_bits (i : ZMod 3) (side : Bool) :
    ∀ b5 b4 b3 b2 b1 b0 : Bool,
      (63 - (63 - codeOfRank3Bits b5 b4 b3 b2 b1 b0)).testBit
        (5 - (2 * i.val + if side then 1 else 0)) =
        match i.val, side with
        | 0, false => b5 | 0, true => b4 | 1, false => b3
        | 1, true => b2 | _, false => b1 | _, true => b0 := by
  fin_cases i <;> cases side <;> decide

/-- Bijection between `Fin 64` and `CyclicState 3` induced by `rank3StateOfIdx`. -/
def rank3StateEquiv : Fin 64 ≃ CyclicState 3 where
  toFun := rank3StateOfIdx
  invFun := idxOfRank3State
  left_inv := by decide
  right_inv s := by
    funext ⟨i, side⟩
    have h := rank3StateOfIdx_bits i side (s (0, false)) (s (0, true)) (s (1, false))
      (s (1, true)) (s (2, false)) (s (2, true))
    dsimp only [rank3StateOfIdx, idxOfRank3State]; rw [h]; fin_cases i <;> cases side <;> rfl

/-- Evaluating `rank3StateEquiv` at `j` returns `rank3StateOfIdx j`. -/
@[simp] lemma rank3StateEquiv_apply (j : Fin 64) : rank3StateEquiv j = rank3StateOfIdx j := by rfl

/-- Standard unit basis vector on `CyclicState 3` at index `j : Fin 64` under `π`. -/
def basisVecOfEquiv (π : Fin 64 ≃ CyclicState 3) (j : Fin 64) : CyclicState 3 → ℝ :=
  fun s ↦ if s = π j then 1 else 0

/-- Standard unit basis vector `\mathbf{e}_{j+1}` on `CyclicState 3` under `rank3StateEquiv`. -/
def rank3BasisVec (j : Fin 64) : CyclicState 3 → ℝ := basisVecOfEquiv rank3StateEquiv j

/-- A family of vectors on `CyclicState n` is `ℓ₁`-orthonormal if every vector has `ℓ₁`-norm `1`
and distinct vectors have pairwise disjoint supports. -/
def IsL1Orthonormal {n : ℕ} [NeZero n] {ι : Type*} (v : ι → CyclicState n → ℝ) : Prop :=
  (∀ m, l1Norm (v m) = 1) ∧ ∀ m₁ m₂, m₁ ≠ m₂ → ∀ s, v m₁ s ≠ 0 → v m₂ s = 0

/-- Unfolding characterization of `IsL1Orthonormal`. -/
@[simp] lemma isL1Orthonormal_iff {n : ℕ} [NeZero n] {ι : Type*} (v : ι → CyclicState n → ℝ) :
    IsL1Orthonormal v ↔
      (∀ m, l1Norm (v m) = 1) ∧ ∀ m₁ m₂, m₁ ≠ m₂ → ∀ s, v m₁ s ≠ 0 → v m₂ s = 0 := by exact Iff.rfl

/-! ### Private `96`-scaled integer arithmetic and Bell lower-bound helpers -/

private def b1 (k j : Fin 64) : ℤ := if j = k then 1 else 0
private lemma basisVecOfEquiv_apply_pi (π : Fin 64 ≃ CyclicState 3) (k j : Fin 64) :
    basisVecOfEquiv π k (π j) = (b1 k j : ℝ) := by
  simp only [basisVecOfEquiv, b1, π.injective.eq_iff]; split_ifs <;> norm_num
private noncomputable def pmfOfBunch96 (w : Bool × Bool → ℤ) (hnn : ∀ a b : Bool, 0 ≤ w (a, b))
    (hsum : w (false, false) + w (false, true) + w (true, false) + w (true, true) = 96) :
    PMF (Bool × Bool) :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal ((w b : ℝ) / 96)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ⟨a, b⟩ _ ↦
      div_nonneg (by exact_mod_cast hnn a b) (by norm_num)]
    have hc : (w (false, false) : ℝ) + w (false, true) + w (true, false) + w (true, true) = 96 :=
      by exact_mod_cast hsum
    rw [show (∑ b : Bool × Bool, (w b : ℝ) / 96) = 1 from by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]; linarith, ENNReal.ofReal_one])
private lemma pmfOfBunch96_toReal (w : Bool × Bool → ℤ) (hnn : ∀ a b : Bool, 0 ≤ w (a, b))
    (hsum : w (false, false) + w (false, true) + w (true, false) + w (true, true) = 96)
    (b : Bool × Bool) : (pmfOfBunch96 w hnn hsum b).toReal = (w b : ℝ) / 96 := by
  simp only [pmfOfBunch96, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (by exact_mod_cast hnn b.1 b.2) (by norm_num))
private def fstMarg96 (w : ZMod 3 → Bool × Bool → ℤ) (i : ZMod 3) (val : Bool) : ℤ :=
  w i (val, false) + w i (val, true)
private def sndMarg96 (w : ZMod 3 → Bool × Bool → ℤ) (i : ZMod 3) (val : Bool) : ℤ :=
  w i (false, val) + w i (true, val)
private def multimax96 (p₁ p₂ : ℤ) : Bool × Bool → ℤ
  | (false, false) => min (96 - p₁) (96 - p₂) | (false, true) => p₂ - min p₁ p₂
  | (true, false) => p₁ - min p₁ p₂ | (true, true) => min p₁ p₂
private def fullProbVec96 (w : ZMod 3 → Bool × Bool → ℤ) : FullRow 3 → ℤ
  | FullRow.margin i false val => fstMarg96 w i val
  | FullRow.margin i true val => sndMarg96 w i val
  | FullRow.bunch i a b => w i (a, b)
  | FullRow.conn i a b => multimax96 (fstMarg96 w i true) (sndMarg96 w (i - 1) true) (a, b)
private lemma fstMarginal_toReal_eq_96 {R : CyclicSystem 3} {w : ZMod 3 → Bool × Bool → ℤ}
    (hw : ∀ i b, (R.bunch i b).toReal = (w i b : ℝ) / 96) (i : ZMod 3) (val : Bool) :
    (R.fstMarginal i val).toReal = (fstMarg96 w i val : ℝ) / 96 := by
  rw [CyclicSystem.fstMarginal_apply,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hw, hw, fstMarg96]
  push_cast; ring
private lemma sndMarginal_toReal_eq_96 {R : CyclicSystem 3} {w : ZMod 3 → Bool × Bool → ℤ}
    (hw : ∀ i b, (R.bunch i b).toReal = (w i b : ℝ) / 96) (i : ZMod 3) (val : Bool) :
    (R.sndMarginal i val).toReal = (sndMarg96 w i val : ℝ) / 96 := by
  rw [CyclicSystem.sndMarginal_apply,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hw, hw, sndMarg96]
  push_cast; ring
private lemma min_div_96 (a b : ℤ) :
    min ((a : ℝ) / 96) ((b : ℝ) / 96) = ((min a b : ℤ) : ℝ) / 96 := by
  rcases le_total a b with h | h
  · rw [min_eq_left (by have : (a : ℝ) ≤ b := Int.cast_le.mpr h; linarith), min_eq_left h]
  · rw [min_eq_right (by have : (b : ℝ) ≤ a := Int.cast_le.mpr h; linarith), min_eq_right h]
private lemma fullProbVec_eq_96 {R : CyclicSystem 3} {w : ZMod 3 → Bool × Bool → ℤ}
    (hw : ∀ i b, (R.bunch i b).toReal = (w i b : ℝ) / 96) (r : FullRow 3) :
    R.fullProbVec r = (fullProbVec96 w r : ℝ) / 96 := by
  cases r with
  | margin i side val =>
    cases side <;> [simpa [fullProbVec96] using fstMarginal_toReal_eq_96 hw i val;
      simpa [fullProbVec96] using sndMarginal_toReal_eq_96 hw i val]
  | bunch i a b => simpa [fullProbVec96] using hw i (a, b)
  | conn i a b =>
    simp only [CyclicSystem.fullProbVec_conn, CyclicSystem.connectionCoupling_toReal_apply,
      fullProbVec96]
    have hp₁ : boolProbTrue (R.fstMarginal i) = (fstMarg96 w i true : ℝ) / 96 :=
      boolProbTrue_def _ ▸ fstMarginal_toReal_eq_96 hw i true
    have hp₂ : boolProbTrue (R.sndMarginal (i - 1)) = (sndMarg96 w (i - 1) true : ℝ) / 96 :=
      boolProbTrue_def _ ▸ sndMarginal_toReal_eq_96 hw (i - 1) true
    have h1 : 1 - (fstMarg96 w i true : ℝ) / 96 = ((96 - fstMarg96 w i true : ℤ) : ℝ) / 96 :=
      by push_cast; ring
    have h2 : 1 - (sndMarg96 w (i - 1) true : ℝ) / 96 =
      ((96 - sndMarg96 w (i - 1) true : ℤ) : ℝ) / 96 := by push_cast; ring
    cases a <;> cases b
    · rw [multimaximalWeight_false_false, hp₁, hp₂, h1, h2, min_div_96]; rfl
    · rw [multimaximalWeight_false_true, hp₁, hp₂, min_div_96]; simp [multimax96]; ring
    · rw [multimaximalWeight_true_false, hp₁, hp₂, min_div_96]; simp [multimax96]; ring
    · rw [multimaximalWeight_true_true, hp₁, hp₂, min_div_96]; rfl
private def holdsBool (r : FullRow 3) (s : CyclicState 3) : Bool :=
  match r with
  | FullRow.margin i side val => s (i, side) == val
  | FullRow.bunch i a b => (s (i, false) == a) && (s (i, true) == b)
  | FullRow.conn i a b => (s (i, false) == a) && (s (i - 1, true) == b)
private lemma holds_iff_holdsBool (r : FullRow 3) (s : CyclicState 3) :
    r.holds s ↔ holdsBool r s = true := by cases r <;> simp [holdsBool]
private noncomputable def realVec96 (v : Fin 64 → ℤ) : CyclicState 3 → ℝ :=
  fun s ↦ (v (rank3StateEquiv.symm s) : ℝ) / 96
private def sumFin64 (f : Fin 64 → ℤ) : ℤ := ((List.finRange 64).map f).sum
private def mulFull96 (v : Fin 64 → ℤ) (r : FullRow 3) : ℤ :=
  sumFin64 fun j ↦ if holdsBool r (rank3StateOfIdx j) then v j else 0
private def allFullRows3 : List (FullRow 3) :=
  ([0, 1, 2] : List (ZMod 3)).flatMap fun i ↦ [false, true].flatMap fun a ↦
    [false, true].flatMap fun b ↦ [FullRow.margin i a b, FullRow.bunch i a b, FullRow.conn i a b]
private lemma mem_allFullRows3 (r : FullRow 3) : r ∈ allFullRows3 := by
  cases r with
  | margin i a b | bunch i a b | conn i a b =>
    fin_cases i <;> dsimp only <;> cases a <;> cases b <;> simp [allFullRows3] <;> tauto
private lemma list_map_intCast_sum {α : Type*} (g : α → ℤ) (l : List α) :
    (l.map fun x ↦ (g x : ℝ)).sum = ((l.map g).sum : ℝ) := by
  induction l with | nil => simp | cons a l ih => simp [ih]
private lemma sum_fin64_cast (f : Fin 64 → ℤ) : (∑ j : Fin 64, (f j : ℝ)) = (sumFin64 f : ℝ) := by
  rw [Fin.sum_univ_def, sumFin64, list_map_intCast_sum]
private lemma fullIncidence_mulVec_realVec96 (v : Fin 64 → ℤ) (r : FullRow 3) :
    (fullIncidenceMatrix 3 *ᵥ realVec96 v) r = (mulFull96 v r : ℝ) / 96 := by
  simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, realVec96,
    ← rank3StateEquiv.sum_comp]
  have h (j : Fin 64) : (if r.holds (rank3StateEquiv j) then (1 : ℝ) else 0) *
      ((v (rank3StateEquiv.symm (rank3StateEquiv j)) : ℝ) / 96) =
      ((if holdsBool r (rank3StateOfIdx j) then v j else 0 : ℤ) : ℝ) / 96 := by
    rw [rank3StateEquiv.symm_apply_apply]; simp only [rank3StateEquiv_apply, holds_iff_holdsBool]
    cases holdsBool r (rank3StateOfIdx j) <;> simp
  simp_rw [h, div_eq_mul_inv, ← Finset.sum_mul, sum_fin64_cast]; rfl
private lemma sum_realVec96 (v : Fin 64 → ℤ) :
    (∑ s : CyclicState 3, realVec96 v s) = (sumFin64 v : ℝ) / 96 := by
  simp only [realVec96, ← rank3StateEquiv.sum_comp, rank3StateEquiv.symm_apply_apply,
    div_eq_mul_inv, ← Finset.sum_mul, sum_fin64_cast]
private lemma l1Norm_realVec96 (v : Fin 64 → ℤ) :
    l1Norm (realVec96 v) = (sumFin64 (fun j ↦ ↑(v j).natAbs) : ℝ) / 96 := by
  rw [l1Norm_apply, ← rank3StateEquiv.sum_comp]
  have h (j : Fin 64) : |realVec96 v (rank3StateEquiv j)| = (((v j).natAbs : ℤ) : ℝ) / 96 := by
    simp only [realVec96, rank3StateEquiv.symm_apply_apply, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 96), ← Int.cast_abs, ← Int.natCast_natAbs]
  simp_rw [h, div_eq_mul_inv, ← Finset.sum_mul, sum_fin64_cast]
private lemma l1Dist_realVec96 (u v : Fin 64 → ℤ) :
    l1Dist (realVec96 u) (realVec96 v) =
      (sumFin64 (fun j ↦ ↑(u j - v j).natAbs) : ℝ) / 96 := by
  rw [l1Dist_apply, ← l1Norm_realVec96 (fun j ↦ u j - v j), l1Norm_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; simp only [realVec96]; push_cast; ring
private lemma isL1Orthonormal_of_xHat6 (v : Fin 6 → CyclicState 3 → ℝ)
    (v6 : Fin 6 → Fin 64 → ℤ) (hv : ∀ m j, v m (rank3StateEquiv j) = (v6 m j : ℝ) / 6)
    (hnorm : ∀ m : Fin 6, sumFin64 (fun j ↦ ↑(16 * v6 m j).natAbs) = 96)
    (hdisj : ∀ m₁ m₂ : Fin 6, m₁ ≠ m₂ → ∀ j : Fin 64, v6 m₁ j ≠ 0 → v6 m₂ j = 0) :
    IsL1Orthonormal v := by
  have hv96 (m : Fin 6) : v m = realVec96 (fun j ↦ 16 * v6 m j) := by
    funext s; obtain ⟨j, rfl⟩ := rank3StateEquiv.surjective s
    simp only [realVec96, rank3StateEquiv.symm_apply_apply, hv m j]; push_cast; ring
  refine (isL1Orthonormal_iff v).mpr ⟨fun m ↦ ?_, fun m₁ m₂ hne s hs ↦ ?_⟩
  · rw [hv96 m, l1Norm_realVec96, hnorm m]; norm_num
  · rw [hv96 m₁] at hs; rw [hv96 m₂]
    have hj : v6 m₁ (rank3StateEquiv.symm s) ≠ 0 := fun h0 ↦ hs (by simp [realVec96, h0])
    simp [realVec96, hdisj m₁ m₂ hne _ hj]
private lemma neg_iff_of_vec96 {y : CyclicState 3 → ℝ} {v : Fin 64 → ℤ} (hy : y = realVec96 v)
    (j₀ : Fin 64) (hneg : ∀ j : Fin 64, v j < 0 ↔ j = j₀) (s : CyclicState 3) :
    y s < 0 ↔ s = rank3StateOfIdx j₀ := by
  have hiff : ((v (rank3StateEquiv.symm s) : ℝ) / 96 < 0) ↔ v (rank3StateEquiv.symm s) < 0 :=
    ⟨fun h ↦ Int.cast_lt_zero.mp (by linarith : (v (rank3StateEquiv.symm s) : ℝ) < 0),
      fun h ↦ div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h) (by norm_num)⟩
  rw [hy, realVec96, hiff, hneg, rank3StateEquiv.symm_apply_eq, rank3StateEquiv_apply]
private lemma le_abs_of_vec96 {z y : CyclicState 3 → ℝ} {zv yv : Fin 64 → ℤ}
    (hz : z = realVec96 zv) (hy : y = realVec96 yv)
    (hle : ∀ j : Fin 64, zv j ≤ ↑(yv j).natAbs) (s : CyclicState 3) : z s ≤ |y s| := by
  rw [hz, hy, realVec96, realVec96, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96)]
  have h1 : (zv (rank3StateEquiv.symm s) : ℝ) ≤ |(yv (rank3StateEquiv.symm s) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hle (rank3StateEquiv.symm s)
  linarith
private def oddSet024 : Finset (ZMod 6) := {0, 2, 4}
private lemma oddSet024_mem : oddSet024 ∈ oddSubsets 3 := by
  rw [mem_oddSubsets, show oddSet024.card = 3 by decide]; exact ⟨1, rfl⟩
private lemma cycleVertex_eq_mod (e : ZMod 6) :
    cycleVertex e = (((e.val / 2 : ℕ) : ZMod 3), decide (e.val % 2 = 1)) := by
  rw [cycleVertex_def]; by_cases h : Even e.val
  · simp [h, Nat.even_iff.mp h]
  · simp [h, show e.val % 2 = 1 by have := Nat.not_even_iff.mp h; exact this]
private lemma cycleEdgeRow_eq_mod (e : ZMod 6) (a b : Bool) :
    cycleEdgeRow e a b = if e.val % 2 = 0 then FullRow.bunch (e.val / 2 : ℕ) a b
      else FullRow.conn (((e.val / 2 : ℕ) : ZMod 3) + 1) b a := by
  rw [cycleEdgeRow_def]; by_cases h : Even e.val
  · simp [h, Nat.even_iff.mp h]
  · simp [h, Nat.not_even_iff.mp h]
private def oddBad96 (w : ZMod 3 → Bool × Bool → ℤ) : ℤ :=
  ∑ e : ZMod 6, ∑ p : Bool × Bool,
    if Bool.xor p.1 p.2 ≠ decide (e ∈ oddSet024) then
      fullProbVec96 w (if e.val % 2 = 0 then FullRow.bunch (e.val / 2 : ℕ) p.1 p.2
        else FullRow.conn (((e.val / 2 : ℕ) : ZMod 3) + 1) p.2 p.1) else 0
private lemma oddViolation_024_of_96 {R : CyclicSystem 3} {w : ZMod 3 → Bool × Bool → ℤ}
    (hw : ∀ i b, (R.bunch i b).toReal = (w i b : ℝ) / 96) (h72 : oddBad96 w = 72) :
    oddViolation R oddSet024 = 1 / 4 := by
  have hterm (e : ZMod 6) : edgeBadProb R oddSet024 e = ((∑ p : Bool × Bool,
      if Bool.xor p.1 p.2 ≠ decide (e ∈ oddSet024) then
        fullProbVec96 w (if e.val % 2 = 0 then FullRow.bunch (e.val / 2 : ℕ) p.1 p.2
          else FullRow.conn (((e.val / 2 : ℕ) : ZMod 3) + 1) p.2 p.1) else 0 : ℤ) : ℝ) / 96 := by
    simp only [edgeBadProb_def, cycleEdgeProb_def, cycleEdgeRow_eq_mod, fullProbVec_eq_96 hw]
    push_cast; simp only [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  rw [oddViolation_def, show (∑ e : ZMod 6, edgeBadProb R oddSet024 e) = (oddBad96 w : ℝ) / 96 by
    simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, oddBad96], h72]
  norm_num
private lemma isCNT3QuasiCoupling_of_vec96 {R : CyclicSystem 3} {w : ZMod 3 → Bool × Bool → ℤ}
    (hw : ∀ i b, (R.bunch i b).toReal = (w i b : ℝ) / 96) {y : CyclicState 3 → ℝ}
    {v : Fin 64 → ℤ} (hy : y = realVec96 v)
    (hall : allFullRows3.all (fun r ↦ decide (mulFull96 v r = fullProbVec96 w r)) = true) :
    IsCNT3QuasiCoupling R y := by
  rw [isCNT3QuasiCoupling_iff, hy]; ext r
  rw [fullIncidence_mulVec_realVec96, fullProbVec_eq_96 hw,
    of_decide_eq_true (List.all_eq_true.mp hall r (mem_allFullRows3 r))]
private lemma cnt3_and_opt_of_vec96 {R : CyclicSystem 3} {w : ZMod 3 → Bool × Bool → ℤ}
    (hw : ∀ i b, (R.bunch i b).toReal = (w i b : ℝ) / 96) {y : CyclicState 3 → ℝ}
    {v : Fin 64 → ℤ} (hy : y = realVec96 v) (hqc : IsCNT3QuasiCoupling R y)
    (h72 : oddBad96 w = 72) (hl1 : sumFin64 (fun j ↦ ↑(v j).natAbs) = 108) :
    cnt3 R = 1 / 8 ∧ IsCNT3Optimal R y := by
  have hl1R : l1Norm y - 1 = 1 / 8 := by rw [hy, l1Norm_realVec96, hl1]; norm_num
  have hviol : 1 / 4 ≤ ((3 : ℕ) - 1 : ℝ) * cnt3 R :=
    (oddViolation_024_of_96 hw h72 ▸ oddViolation_le_maxOddViolation R oddSet024_mem).trans
      (maxOddViolation_le_sub_one_mul_cnt3 R)
  have hcnt : cnt3 R = 1 / 8 := le_antisymm (by linarith [hqc.cnt3_le_l1Norm_sub_one])
    (by norm_num at hviol; linarith)
  exact ⟨hcnt, (isCNT3Optimal_iff R y).mpr ⟨hqc, hl1R.trans hcnt.symm⟩⟩
private lemma isCNTFFeasible_of_vec96 {R : CyclicSystem 3} {w : ZMod 3 → Bool × Bool → ℤ}
    (hw : ∀ i b, (R.bunch i b).toReal = (w i b : ℝ) / 96) {z : CyclicState 3 → ℝ}
    {v : Fin 64 → ℤ} (hz : z = realVec96 v)
    (hall : allFullRows3.all (fun r ↦ decide (mulFull96 v r ≤ fullProbVec96 w r)) = true)
    (hsum : sumFin64 v ≤ 96) (hnn : ∀ j : Fin 64, 0 ≤ v j) : IsCNTFFeasible R z := by
  rw [isCNTFFeasible_iff, mem_quasiCouplingPyramid_iff, hz]
  refine ⟨⟨fun r ↦ ?_, ?_⟩, fun s ↦ div_nonneg (by exact_mod_cast hnn _) (by norm_num)⟩
  · rw [fullIncidence_mulVec_realVec96, fullProbVec_eq_96 hw]
    have : (mulFull96 v r : ℝ) ≤ fullProbVec96 w r :=
      Int.cast_le.mpr (of_decide_eq_true (List.all_eq_true.mp hall r (mem_allFullRows3 r)))
    linarith
  · rw [sum_realVec96]; have : (sumFin64 v : ℝ) ≤ 96 := by exact_mod_cast hsum
    linarith
private lemma cntf_and_opt_of_vec96 {R : CyclicSystem 3} {w : ZMod 3 → Bool × Bool → ℤ}
    (hw : ∀ i b, (R.bunch i b).toReal = (w i b : ℝ) / 96) {z : CyclicState 3 → ℝ}
    {v : Fin 64 → ℤ} (hz : z = realVec96 v) (hf : IsCNTFFeasible R z)
    (h72 : oddBad96 w = 72) (hsum : sumFin64 v = 72) :
    cntf R = 1 / 4 ∧ IsCNTFOptimal R z := by
  have hsR : 1 - ∑ s, z s = 1 / 4 := by rw [hz, sum_realVec96, hsum]; norm_num
  have hlo : 1 / 4 ≤ cntf R :=
    (oddViolation_024_of_96 hw h72 ▸ oddViolation_le_maxOddViolation R oddSet024_mem).trans
      (maxOddViolation_le_cntf R)
  have hcnt : cntf R = 1 / 4 := le_antisymm (by linarith [hf.one_sub_sum_ge_cntf]) hlo
  exact ⟨hcnt, (isCNTFOptimal_iff R z).mpr ⟨hf, hsR.trans hcnt.symm⟩⟩

/-! ### Consistently connected rank-3 cyclic system (`ex1System`) -/

private def ex1Bunch96 : Bool × Bool → ℤ
  | (false, false) => 12 | (false, true) => 36 | (true, false) => 36 | (true, true) => 12

/-- Symmetric bunch distribution on `Bool × Bool` with `1/8` on equal outcomes and `3/8` else. -/
noncomputable def ex1Bunch : PMF (Bool × Bool) := pmfOfBunch96 ex1Bunch96 (by decide) (by decide)

/-- Real probability values of `ex1Bunch` on `Bool × Bool`. -/
@[simp] lemma ex1Bunch_toReal (b : Bool × Bool) :
    (ex1Bunch b).toReal = if b.1 = b.2 then 1 / 8 else 3 / 8 := by
  rw [ex1Bunch, pmfOfBunch96_toReal]; rcases b with ⟨_ | _, _ | _⟩ <;> norm_num [ex1Bunch96]

/-- Consistently connected rank-3 cyclic system in which all three contexts share `ex1Bunch`. -/
noncomputable def ex1System : CyclicSystem 3 := { two_le := by decide, bunch _ := ex1Bunch }
private def ex1Table96 : ZMod 3 → Bool × Bool → ℤ := fun _ ↦ ex1Bunch96
private lemma ex1System_bunch_toReal (i : ZMod 3) (b : Bool × Bool) :
    (ex1System.bunch i b).toReal = (ex1Table96 i b : ℝ) / 96 :=
  pmfOfBunch96_toReal ex1Bunch96 (by decide) (by decide) b

/-- The symmetric rank-3 cyclic system `ex1System` is consistently connected. -/
theorem ex1System_isConsistentlyConnected : ex1System.IsConsistentlyConnected := by
  rw [CyclicSystem.isConsistentlyConnected_iff]; intro i; ext a
  simp only [CyclicSystem.fstMarginal_apply, CyclicSystem.sndMarginal_apply, ex1System]
  cases a <;> simp [ex1Bunch, pmfOfBunch96, ex1Bunch96, add_comm]

/-- Explicit `12`-entry reduced probability vector of `ex1System`. -/
theorem ex1System_reducedProbVec (r : ReducedRow 3) :
    ex1System.reducedProbVec r = match r with
      | ReducedRow.margin _ _ => 1 / 2 | ReducedRow.bunch _ => 1 / 8
      | ReducedRow.conn _ => 1 / 2 := by
  rw [CyclicSystem.reducedProbVec_apply, fullProbVec_eq_96 ex1System_bunch_toReal]
  cases r with
  | margin i s => rw [ReducedRow.toFullRow_margin, show fullProbVec96 ex1Table96
      (FullRow.margin i s true) = 48 by fin_cases i <;> cases s <;> decide]; norm_num
  | bunch i => rw [ReducedRow.toFullRow_bunch, show fullProbVec96 ex1Table96
      (FullRow.bunch i true true) = 12 by fin_cases i <;> decide]; norm_num
  | conn i => rw [ReducedRow.toFullRow_conn, show fullProbVec96 ex1Table96
      (FullRow.conn i true true) = 48 by fin_cases i <;> decide]; norm_num

/-- Six `ℓ₁`-orthonormal vectors on `CyclicState 3` associated to `ex1System` relative to `π`. -/
noncomputable def ex1XHatOfEquiv (π : Fin 64 ≃ CyclicState 3) : Fin 6 → CyclicState 3 → ℝ
  | 0 => -basisVecOfEquiv π ⟨14 - 1, by decide⟩ | 1 => basisVecOfEquiv π ⟨7 - 1, by decide⟩
  | 2 => (1 / 2 : ℝ) •
      (basisVecOfEquiv π ⟨25 - 1, by decide⟩ + basisVecOfEquiv π ⟨40 - 1, by decide⟩)
  | 3 => (1 / 3 : ℝ) • (basisVecOfEquiv π ⟨26 - 1, by decide⟩ +
      basisVecOfEquiv π ⟨38 - 1, by decide⟩ + basisVecOfEquiv π ⟨42 - 1, by decide⟩)
  | 4 => basisVecOfEquiv π ⟨31 - 1, by decide⟩
  | 5 => (1 / 2 : ℝ) •
      (basisVecOfEquiv π ⟨34 - 1, by decide⟩ + basisVecOfEquiv π ⟨58 - 1, by decide⟩)

/-- Six `ℓ₁`-orthonormal vectors on `CyclicState 3` decomposing `ex1YStar`. -/
noncomputable def ex1XHat : Fin 6 → CyclicState 3 → ℝ := ex1XHatOfEquiv rank3StateEquiv
private def ex1XHat6 : Fin 6 → Fin 64 → ℤ
  | 0, j => -6 * b1 13 j | 1, j => 6 * b1 6 j | 2, j => 3 * (b1 24 j + b1 39 j)
  | 3, j => 2 * (b1 25 j + b1 37 j + b1 41 j) | 4, j => 6 * b1 30 j
  | 5, j => 3 * (b1 33 j + b1 57 j)
private lemma ex1XHatOfEquiv_apply_pi (π : Fin 64 ≃ CyclicState 3) (m : Fin 6) (j : Fin 64) :
    ex1XHatOfEquiv π m (π j) = (ex1XHat6 m j : ℝ) / 6 := by
  fin_cases m <;> simp only [ex1XHatOfEquiv, ex1XHat6, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, basisVecOfEquiv_apply_pi] <;> push_cast <;> ring

/-- The six vectors `ex1XHat` form an `ℓ₁`-orthonormal family on `CyclicState 3`. -/
theorem isL1Orthonormal_ex1XHat : IsL1Orthonormal ex1XHat :=
  isL1Orthonormal_of_xHat6 ex1XHat ex1XHat6 (ex1XHatOfEquiv_apply_pi rank3StateEquiv) (by decide)
    (by intro m₁ m₂; fin_cases m₁ <;> fin_cases m₂ <;> intro _ <;> first | contradiction | decide)

/-- Single-negative-component quasi-coupling `\mathbf{y}^*` for `ex1System`. -/
noncomputable def ex1YStar : CyclicState 3 → ℝ :=
  (1 / 16 : ℝ) • (3 • rank3BasisVec ⟨7 - 1, by decide⟩ - rank3BasisVec ⟨14 - 1, by decide⟩ +
    2 • rank3BasisVec ⟨25 - 1, by decide⟩ + rank3BasisVec ⟨26 - 1, by decide⟩ +
    3 • rank3BasisVec ⟨31 - 1, by decide⟩ + 2 • rank3BasisVec ⟨34 - 1, by decide⟩ +
    rank3BasisVec ⟨38 - 1, by decide⟩ + 2 • rank3BasisVec ⟨40 - 1, by decide⟩ +
    rank3BasisVec ⟨42 - 1, by decide⟩ + 2 • rank3BasisVec ⟨58 - 1, by decide⟩)

/-- Formula for `ex1YStar` with weights `(1, 3, 4, 3, 3, 4) / 16` on `ex1XHat`. -/
theorem ex1YStar_eq_xHat_comb :
    ex1YStar = (1 / 16 : ℝ) • (ex1XHat 0 + 3 • ex1XHat 1 + 4 • ex1XHat 2 +
      3 • ex1XHat 3 + 3 • ex1XHat 4 + 4 • ex1XHat 5) := by
  funext s; simp only [ex1YStar, rank3BasisVec, ex1XHat, ex1XHatOfEquiv, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]; simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast; ring
private def ex1YStar96 (j : Fin 64) : ℤ :=
  ex1XHat6 0 j + 3 * ex1XHat6 1 j + 4 * ex1XHat6 2 j +
    3 * ex1XHat6 3 j + 3 * ex1XHat6 4 j + 4 * ex1XHat6 5 j
private lemma ex1YStar_eq_realVec96 : ex1YStar = realVec96 ex1YStar96 := by
  rw [ex1YStar_eq_xHat_comb]; funext s; obtain ⟨j, rfl⟩ := rank3StateEquiv.surjective s
  simp only [Pi.add_apply, Pi.smul_apply, ex1XHat, realVec96, rank3StateEquiv.symm_apply_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, ex1XHatOfEquiv_apply_pi, ex1YStar96]; push_cast; ring

/-- Unique strictly negative coordinate of `ex1YStar` at `\mathbf{e}_{14}`. -/
theorem ex1YStar_neg_iff (s : CyclicState 3) :
    ex1YStar s < 0 ↔ s = rank3StateOfIdx ⟨14 - 1, by decide⟩ :=
  neg_iff_of_vec96 ex1YStar_eq_realVec96 ⟨14 - 1, by decide⟩ (by decide) s

/-- The sole negative component of `ex1YStar` equals `-1/16`. -/
theorem ex1YStar_at_e14 : ex1YStar (rank3StateOfIdx ⟨14 - 1, by decide⟩) = -1 / 16 := by
  rw [ex1YStar_eq_realVec96, realVec96, ← rank3StateEquiv_apply, rank3StateEquiv.symm_apply_apply,
    show ex1YStar96 ⟨14 - 1, by decide⟩ = -6 by decide]; norm_num

/-- The vector `ex1YStar` is a feasible quasi-coupling of `ex1System`. -/
theorem isCNT3QuasiCoupling_ex1YStar : IsCNT3QuasiCoupling ex1System ex1YStar :=
  isCNT3QuasiCoupling_of_vec96 ex1System_bunch_toReal ex1YStar_eq_realVec96 (by decide)
private lemma ex1_cnt3_opt : cnt3 ex1System = 1 / 8 ∧ IsCNT3Optimal ex1System ex1YStar :=
  cnt3_and_opt_of_vec96 ex1System_bunch_toReal ex1YStar_eq_realVec96 isCNT3QuasiCoupling_ex1YStar
    (by decide) (by decide)

/-- The negative probabilities contextuality measure of `ex1System` equals `1/8`. -/
theorem cnt3_ex1System : cnt3 ex1System = 1 / 8 := ex1_cnt3_opt.1

/-- The vector `ex1YStar` is an optimal solution of the `CNT3` linear program for `ex1System`. -/
theorem isCNT3Optimal_ex1YStar : IsCNT3Optimal ex1System ex1YStar := ex1_cnt3_opt.2

/-- The consistently connected rank-3 cyclic system `ex1System` is contextual. -/
theorem ex1System_isContextual : IsContextual ex1System := by
  rw [isContextual_iff]; intro hnc; linarith [hnc.cnt3_eq_zero, cnt3_ex1System]

/-! ### Counterexamples and sharp repair for `ex1System` and Lemma 2.1 -/

private lemma ex1_conn0_prob_zero : ex1System.fullProbVec (FullRow.conn 0 true false) = 0 := by
  rw [fullProbVec_eq_96 ex1System_bunch_toReal,
    show fullProbVec96 ex1Table96 (FullRow.conn 0 true false) = 0 by decide]; norm_num

/-- Nonnegative witness `x ∈ literalHv ex1System v` at `v = e₁₄` (in the zero-probability event
`FullRow.conn 0 true false`) whose shift `x - (cnt3 / 2) e_v` is not a quasi-coupling. -/
theorem ex1_literalHv_counterexample :
    let v := rank3StateOfIdx ⟨14 - 1, by decide⟩
    (FullRow.conn 0 true false).holds v ∧
      ex1System.fullProbVec (FullRow.conn 0 true false) = 0 ∧
      ∃ x : CyclicState 3 → ℝ, (∀ s, 0 ≤ x s) ∧ x ∈ literalHv ex1System v ∧
        ¬ IsCNT3QuasiCoupling ex1System
          (fun s ↦ x s - if s = v then cnt3 ex1System / 2 else 0) := by
  refine ⟨by simp only [FullRow.holds_conn, rank3StateOfIdx]; decide, ex1_conn0_prob_zero,
    exists_literalHv_of_single_neg_quasiCoupling isCNT3QuasiCoupling_ex1YStar ?_ (fun s hs ↦ ?_)⟩
  · rw [ex1YStar_at_e14, cnt3_ex1System]; norm_num
  · exact not_lt.mp fun hlt ↦ hs ((ex1YStar_neg_iff s).mp hlt)

/-- Concrete counterexample to choosing an arbitrary `v ∈ V` in Lemma 2.1: state `e₃₂` lies in
the zero-probability event `FullRow.conn 0 true false` of `ex1System`, yet
`(badEdges {0, 2, 4} v).card = 3 ≠ 5`, so `activeAffineHyperplane ex1System v` contains no
nonnegative vector. -/
theorem ex1_zeroConn_no_nonneg_activeAffineHyperplane :
    let v := rank3StateOfIdx ⟨31, by decide⟩
    (FullRow.conn 0 true false).holds v ∧
      ex1System.fullProbVec (FullRow.conn 0 true false) = 0 ∧
      ¬ ∃ w : CyclicState 3 → ℝ,
        (∀ s, 0 ≤ w s) ∧ w ∈ activeAffineHyperplane ex1System v := by
  let v := rank3StateOfIdx ⟨31, by decide⟩
  have hviol : oddViolation ex1System oddSet024 = maxOddViolation ex1System := by
    have h2 := ex1System_isContextual.cnt3_eq_maxOddViolation_div
    rw [cnt3_ex1System] at h2; norm_num at h2
    exact (oddViolation_024_of_96 ex1System_bunch_toReal (by decide)).trans (by linarith)
  have hbad_eq : badEdges oddSet024 v = Finset.univ.filter fun e : ZMod 6 ↦
      Bool.xor (v (((e.val / 2 : ℕ) : ZMod 3), decide (e.val % 2 = 1)))
        (v ((((e + 1).val / 2 : ℕ) : ZMod 3), decide ((e + 1).val % 2 = 1))) ≠
        decide (e ∈ oddSet024) := by
    ext e
    simp only [mem_badEdges, Finset.mem_filter, Finset.mem_univ, true_and, cycleVertex_eq_mod]
  refine ⟨by simp only [FullRow.holds_conn, rank3StateOfIdx]; decide, ex1_conn0_prob_zero,
    no_nonneg_activeAffineHyperplane_of_card_badEdges_ne ex1System_isContextual oddSet024_mem
      hviol (by rw [show (badEdges oddSet024 v).card = 3 by rw [hbad_eq]; decide]; decide)⟩

/-- Printed candidate vector with weights `(0, 2, 3, 2, 2, 3) / 16` on `ex1XHatOfEquiv π`. -/
noncomputable def ex1PrintedZOfEquiv (π : Fin 64 ≃ CyclicState 3) : CyclicState 3 → ℝ :=
  (1 / 16 : ℝ) • (0 • ex1XHatOfEquiv π 0 + 2 • ex1XHatOfEquiv π 1 + 3 • ex1XHatOfEquiv π 2 +
    2 • ex1XHatOfEquiv π 3 + 2 • ex1XHatOfEquiv π 4 + 3 • ex1XHatOfEquiv π 5)

/-- Printed candidate vector with weights `(0, 2, 3, 2, 2, 3) / 16` on `ex1XHat`. -/
noncomputable def ex1PrintedZ : CyclicState 3 → ℝ := ex1PrintedZOfEquiv rank3StateEquiv
private def ex1PrintedZ96 (j : Fin 64) : ℤ :=
  2 * ex1XHat6 1 j + 3 * ex1XHat6 2 j + 2 * ex1XHat6 3 j + 2 * ex1XHat6 4 j + 3 * ex1XHat6 5 j
private lemma ex1PrintedZOfEquiv_eq (π : Fin 64 ≃ CyclicState 3) (s : CyclicState 3) :
    ex1PrintedZOfEquiv π s = (ex1PrintedZ96 (π.symm s) : ℝ) / 96 := by
  obtain ⟨j, rfl⟩ := π.surjective s
  simp only [ex1PrintedZOfEquiv, zero_smul, zero_add, Pi.add_apply, Pi.smul_apply,
    π.symm_apply_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, ex1XHatOfEquiv_apply_pi, ex1PrintedZ96]; push_cast; ring

/-- On `FullRow.conn 0 true false`, `ex1PrintedZ` has weight `1/24` while `fullProbVec` is `0`. -/
theorem ex1PrintedZ_conn0_violation :
    (fullIncidenceMatrix 3 *ᵥ ex1PrintedZ) (FullRow.conn 0 true false) = 1 / 24 ∧
      ex1System.fullProbVec (FullRow.conn 0 true false) = 0 := by
  have heq : ex1PrintedZ = realVec96 ex1PrintedZ96 :=
    funext (ex1PrintedZOfEquiv_eq rank3StateEquiv)
  refine ⟨?_, ex1_conn0_prob_zero⟩
  rw [heq, fullIncidence_mulVec_realVec96,
    show mulFull96 ex1PrintedZ96 (FullRow.conn 0 true false) = 4 by decide]; norm_num

/-- For *every* bijection `π : Fin 64 ≃ CyclicState 3`, `ex1PrintedZOfEquiv π` fails
`IsCNTFFeasible ex1System` (`9` positive states vs. at most `8` connection-consistent states). -/
theorem not_isCNTFFeasible_ex1PrintedZ_of_equiv (π : Fin 64 ≃ CyclicState 3) :
    ¬ IsCNTFFeasible ex1System (ex1PrintedZOfEquiv π) := by
  intro hfeas
  obtain ⟨hpyr, hznn⟩ := (isCNTFFeasible_iff ex1System (ex1PrintedZOfEquiv π)).mp hfeas
  obtain ⟨hzle, _⟩ := (mem_quasiCouplingPyramid_iff ex1System (ex1PrintedZOfEquiv π)).mp hpyr
  let posIdx : Finset (Fin 64) := {6, 24, 25, 30, 33, 37, 39, 41, 57}
  have hpos_card : posIdx.card = 9 := by decide
  have hpos_wt : ∀ j ∈ posIdx, 0 < ex1PrintedZ96 j := by decide
  let diagSet : Finset (CyclicState 3) :=
    Finset.univ.image fun (f : ZMod 3 → Bool) ⟨i, side⟩ ↦ if side then f (i + 1) else f i
  have hdiag_card : diagSet.card ≤ 8 :=
    Finset.card_image_le.trans (by decide : (Finset.univ : Finset (ZMod 3 → Bool)).card ≤ 8)
  have hnot_sub : ¬ posIdx.map π.toEmbedding ⊆ diagSet := fun hsub ↦ by
    have := Finset.card_le_card hsub; rw [Finset.card_map, hpos_card] at this; omega
  obtain ⟨_, hs₀_mem, hs₀_nmem⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hs₀_mem
  have hnot_all_eq : ¬ ∀ i : ZMod 3, π j₀ (i, false) = π j₀ (i - 1, true) := fun hall ↦
    hs₀_nmem <| Finset.mem_image.mpr ⟨fun i ↦ π j₀ (i, false), Finset.mem_univ _, by
      funext ⟨i, side⟩; cases side <;> [rfl; simpa using hall (i + 1)]⟩
  push Not at hnot_all_eq; obtain ⟨i₀, hi₀⟩ := hnot_all_eq
  let a := π j₀ (i₀, false); let b := π j₀ (i₀ - 1, true)
  have hr_prob : ex1System.fullProbVec (FullRow.conn i₀ a b) = 0 := by
    have h0 : ∀ (i : ZMod 3) (x y : Bool), x ≠ y →
        fullProbVec96 ex1Table96 (FullRow.conn i x y) = 0 := by
      intro i x y; fin_cases i <;> revert x y <;> decide
    rw [fullProbVec_eq_96 ex1System_bunch_toReal, h0 i₀ a b hi₀]; norm_num
  have hj₀_pos : 0 < fullIncidenceMatrix 3 (FullRow.conn i₀ a b) (π j₀) *
      ex1PrintedZOfEquiv π (π j₀) := by
    rw [fullIncidenceMatrix_apply, ite_eq_left ((FullRow.holds_conn i₀ a b (π j₀)).mpr ⟨rfl, rfl⟩),
      one_mul, ex1PrintedZOfEquiv_eq, π.symm_apply_apply]
    exact div_pos (Int.cast_pos.mpr (hpos_wt j₀ hj₀)) (by norm_num)
  have hnn (s : CyclicState 3) :
      0 ≤ fullIncidenceMatrix 3 (FullRow.conn i₀ a b) s * ex1PrintedZOfEquiv π s := by
    rw [fullIncidenceMatrix_apply]; split_ifs <;> [exact mul_nonneg zero_le_one (hznn s); simp]
  have hr_pos : 0 < (fullIncidenceMatrix 3 *ᵥ ex1PrintedZOfEquiv π) (FullRow.conn i₀ a b) := by
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_pos' (fun s _ ↦ hnn s) ⟨π j₀, Finset.mem_univ _, hj₀_pos⟩
  linarith [hzle (FullRow.conn i₀ a b)]

/-- The printed vector `ex1PrintedZ` is not `CNTF`-feasible for `ex1System`. -/
theorem not_isCNTFFeasible_ex1PrintedZ : ¬ IsCNTFFeasible ex1System ex1PrintedZ :=
  not_isCNTFFeasible_ex1PrintedZ_of_equiv rank3StateEquiv

/-- Repaired optimal defective coupling with weights `(0, 2, 4, 0, 2, 4) / 16` on `ex1XHat`. -/
noncomputable def ex1ZStar : CyclicState 3 → ℝ := (1 / 16 : ℝ) •
  (0 • ex1XHat 0 + 2 • ex1XHat 1 + 4 • ex1XHat 2 + 0 • ex1XHat 3 + 2 • ex1XHat 4 + 4 • ex1XHat 5)
private def ex1ZStar96 (j : Fin 64) : ℤ :=
  2 * ex1XHat6 1 j + 4 * ex1XHat6 2 j + 2 * ex1XHat6 4 j + 4 * ex1XHat6 5 j
private lemma ex1ZStar_eq_realVec96 : ex1ZStar = realVec96 ex1ZStar96 := by
  funext s; obtain ⟨j, rfl⟩ := rank3StateEquiv.surjective s
  simp only [ex1ZStar, zero_smul, zero_add, add_zero, Pi.add_apply, Pi.smul_apply, ex1XHat,
    realVec96, rank3StateEquiv.symm_apply_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, ex1XHatOfEquiv_apply_pi, ex1ZStar96]; push_cast; ring

/-- The repaired vector `ex1ZStar` is a feasible defective coupling for `ex1System`. -/
theorem isCNTFFeasible_ex1ZStar : IsCNTFFeasible ex1System ex1ZStar :=
  isCNTFFeasible_of_vec96 ex1System_bunch_toReal ex1ZStar_eq_realVec96
    (by decide) (by decide) (by decide)
private lemma ex1_cntf_opt : cntf ex1System = 1 / 4 ∧ IsCNTFOptimal ex1System ex1ZStar :=
  cntf_and_opt_of_vec96 ex1System_bunch_toReal ex1ZStar_eq_realVec96 isCNTFFeasible_ex1ZStar
    (by decide) (by decide)

/-- The contextual fraction of `ex1System` equals `1/4`. -/
theorem cntf_ex1System : cntf ex1System = 1 / 4 := ex1_cntf_opt.1

/-- The repaired vector `ex1ZStar` is an optimal solution of the `CNTF` task for `ex1System`. -/
theorem isCNTFOptimal_ex1ZStar : IsCNTFOptimal ex1System ex1ZStar := ex1_cntf_opt.2

/-- Componentwise domination `ex1ZStar s ≤ |ex1YStar s|` across all `64` states. -/
theorem ex1ZStar_le_abs_ex1YStar (s : CyclicState 3) : ex1ZStar s ≤ |ex1YStar s| :=
  le_abs_of_vec96 ex1ZStar_eq_realVec96 ex1YStar_eq_realVec96 (by decide) s

/-- The `ℓ₁`-distance between `ex1YStar` and `ex1ZStar` equals `3 * cnt3 ex1System`. -/
theorem l1Dist_ex1YStar_ex1ZStar : l1Dist ex1YStar ex1ZStar = 3 * cnt3 ex1System := by
  rw [ex1YStar_eq_realVec96, ex1ZStar_eq_realVec96, l1Dist_realVec96, cnt3_ex1System,
    show sumFin64 (fun j ↦ ↑(ex1YStar96 j - ex1ZStar96 j).natAbs) = 36 by decide]; norm_num

/-- Identity `l1Dist ex1YStar ex1ZStar = cntf ex1System + cnt3 ex1System`. -/
theorem l1Dist_ex1YStar_ex1ZStar_eq_add :
    l1Dist ex1YStar ex1ZStar = cntf ex1System + cnt3 ex1System := by
  rw [l1Dist_ex1YStar_ex1ZStar, cntf_ex1System, cnt3_ex1System]; norm_num

/-- Proportionality relation `cntf ex1System = (3 - 1) * cnt3 ex1System`. -/
theorem cntf_ex1System_eq_two_mul_cnt3 : cntf ex1System = (3 - 1 : ℝ) * cnt3 ex1System := by
  rw [cntf_ex1System, cnt3_ex1System]; norm_num

/-! ### Inconsistently connected rank-3 cyclic system (`ex2System`) -/

private def ex2LiteralThird96 : Bool × Bool → ℤ
  | (false, false) => 12 | (false, true) => 36 | (true, false) => 42 | (true, true) => 6

/-- Untransposed third-bunch distribution mapping `(true, false) ↦ 7/16`. -/
noncomputable def ex2LiteralThirdBunch : PMF (Bool × Bool) :=
  pmfOfBunch96 ex2LiteralThird96 (by decide) (by decide)

/-- Rank-3 cyclic system with `ex2LiteralThirdBunch` at context `2` and `ex1Bunch` elsewhere. -/
noncomputable def ex2LiteralTableSystem : CyclicSystem 3 :=
  { two_le := by decide, bunch i := if i = 2 then ex2LiteralThirdBunch else ex1Bunch }

/-- Under `ex2LiteralTableSystem`, `\Pr(R_3^3 = 1)` equals `1/2` rather than `7/16`. -/
theorem ex2LiteralTableSystem_margin_two_false :
    ex2LiteralTableSystem.reducedProbVec (ReducedRow.margin 2 false) = 1 / 2 ∧
      ex2LiteralTableSystem.reducedProbVec (ReducedRow.margin 2 false) ≠ 7 / 16 := by
  have hval : ex2LiteralTableSystem.reducedProbVec (ReducedRow.margin 2 false) = 1 / 2 := by
    simp only [CyclicSystem.reducedProbVec_apply, ReducedRow.toFullRow_margin,
      CyclicSystem.fullProbVec_margin_false, CyclicSystem.fstMarginal_apply,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ex2LiteralTableSystem,
      ↓reduceIte, ex2LiteralThirdBunch, pmfOfBunch96_toReal]
    norm_num [ex2LiteralThird96]
  exact ⟨hval, by rw [hval]; norm_num⟩
private def ex2Third96 : Bool × Bool → ℤ
  | (false, false) => 12 | (false, true) => 42 | (true, false) => 36 | (true, true) => 6

/-- Third-bunch distribution with `(false, true) ↦ 7/16`, `(true, false) ↦ 3/8`, and
`(true, true) ↦ 1/16`, giving `\Pr(R_3^3 = 1) = 7/16`. -/
noncomputable def ex2ThirdBunch : PMF (Bool × Bool) :=
  pmfOfBunch96 ex2Third96 (by decide) (by decide)

/-- Real probability values of `ex2ThirdBunch` on `Bool × Bool`. -/
@[simp] lemma ex2ThirdBunch_toReal (b : Bool × Bool) :
    (ex2ThirdBunch b).toReal = match b with
      | (false, false) => 1 / 8 | (false, true) => 7 / 16
      | (true, false) => 3 / 8 | (true, true) => 1 / 16 := by
  rw [ex2ThirdBunch, pmfOfBunch96_toReal]; rcases b with ⟨_ | _, _ | _⟩ <;> norm_num [ex2Third96]

/-- Inconsistently connected rank-3 cyclic system with `ex2ThirdBunch` as its third bunch. -/
noncomputable def ex2System : CyclicSystem 3 :=
  { two_le := by decide, bunch i := if i = 2 then ex2ThirdBunch else ex1Bunch }
private def ex2Table96 (i : ZMod 3) : Bool × Bool → ℤ := if i = 2 then ex2Third96 else ex1Bunch96
private lemma ex2System_bunch_toReal (i : ZMod 3) (b : Bool × Bool) :
    (ex2System.bunch i b).toReal = (ex2Table96 i b : ℝ) / 96 := by
  simp only [ex2System, ex2Table96]
  split_ifs <;> exact pmfOfBunch96_toReal _ (by decide) (by decide) b

/-- The rank-3 cyclic system `ex2System` is inconsistently connected. -/
theorem not_isConsistentlyConnected_ex2System : ¬ ex2System.IsConsistentlyConnected := by
  rw [CyclicSystem.isConsistentlyConnected_iff]; intro h
  have h2 := congrArg (fun p : PMF Bool ↦ (p true).toReal) (h 2)
  rw [fstMarginal_toReal_eq_96 ex2System_bunch_toReal,
    sndMarginal_toReal_eq_96 ex2System_bunch_toReal,
    show fstMarg96 ex2Table96 2 true = 42 by decide,
    show sndMarg96 ex2Table96 (2 - 1) true = 48 by decide] at h2
  norm_num at h2

/-- Explicit `12`-entry reduced probability vector of `ex2System`. -/
theorem ex2System_reducedProbVec (r : ReducedRow 3) :
    ex2System.reducedProbVec r = match r with
      | ReducedRow.margin i side => if i = 2 ∧ side = false then 7 / 16 else 1 / 2
      | ReducedRow.bunch i => if i = 2 then 1 / 16 else 1 / 8
      | ReducedRow.conn i => if i = 2 then 7 / 16 else 1 / 2 := by
  rw [CyclicSystem.reducedProbVec_apply, fullProbVec_eq_96 ex2System_bunch_toReal]
  cases r with
  | margin i s =>
    have h : fullProbVec96 ex2Table96 (FullRow.margin i s true) =
        if i = 2 ∧ s = false then 42 else 48 := by fin_cases i <;> cases s <;> decide
    simp only [ReducedRow.toFullRow_margin, h]; split_ifs <;> norm_num
  | bunch i =>
    have h : fullProbVec96 ex2Table96 (FullRow.bunch i true true) =
        if i = 2 then 6 else 12 := by fin_cases i <;> decide
    simp only [ReducedRow.toFullRow_bunch, h]; split_ifs <;> norm_num
  | conn i =>
    have h : fullProbVec96 ex2Table96 (FullRow.conn i true true) =
        if i = 2 then 42 else 48 := by fin_cases i <;> decide
    simp only [ReducedRow.toFullRow_conn, h]; split_ifs <;> norm_num

/-- Six `ℓ₁`-orthonormal vectors on `CyclicState 3` decomposing `ex2YStar` and `ex2ZStar`. -/
noncomputable def ex2XHat : Fin 6 → CyclicState 3 → ℝ
  | 0 => -rank3BasisVec ⟨49 - 1, by decide⟩ | 2 => rank3BasisVec ⟨27 - 1, by decide⟩
  | 1 => (1 / 3 : ℝ) • (rank3BasisVec ⟨7 - 1, by decide⟩ +
      rank3BasisVec ⟨31 - 1, by decide⟩ + rank3BasisVec ⟨40 - 1, by decide⟩)
  | 3 => (1 / 2 : ℝ) • (rank3BasisVec ⟨23 - 1, by decide⟩ + rank3BasisVec ⟨39 - 1, by decide⟩)
  | 4 => rank3BasisVec ⟨25 - 1, by decide⟩
  | 5 => (1 / 2 : ℝ) • (rank3BasisVec ⟨34 - 1, by decide⟩ + rank3BasisVec ⟨58 - 1, by decide⟩)
private def ex2XHat6 : Fin 6 → Fin 64 → ℤ
  | 0, j => -6 * b1 48 j | 1, j => 2 * (b1 6 j + b1 30 j + b1 39 j) | 2, j => 6 * b1 26 j
  | 3, j => 3 * (b1 22 j + b1 38 j) | 4, j => 6 * b1 24 j | 5, j => 3 * (b1 33 j + b1 57 j)
private lemma ex2XHat_apply_pi (m : Fin 6) (j : Fin 64) :
    ex2XHat m (rank3StateEquiv j) = (ex2XHat6 m j : ℝ) / 6 := by
  fin_cases m <;> simp only [ex2XHat, rank3BasisVec, ex2XHat6, Pi.neg_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, basisVecOfEquiv_apply_pi] <;> push_cast <;> ring

/-- The six vectors `ex2XHat` form an `ℓ₁`-orthonormal family on `CyclicState 3`. -/
theorem isL1Orthonormal_ex2XHat : IsL1Orthonormal ex2XHat :=
  isL1Orthonormal_of_xHat6 ex2XHat ex2XHat6 ex2XHat_apply_pi (by decide)
    (by intro m₁ m₂; fin_cases m₁ <;> fin_cases m₂ <;> intro _ <;> first | contradiction | decide)

/-- Optimal quasi-coupling with weights `(1, 6, 1, 2, 2, 6) / 16` on `ex2XHat` for `ex2System`. -/
noncomputable def ex2YStar : CyclicState 3 → ℝ := (1 / 16 : ℝ) •
  (ex2XHat 0 + 6 • ex2XHat 1 + ex2XHat 2 + 2 • ex2XHat 3 + 2 • ex2XHat 4 + 6 • ex2XHat 5)
private def ex2YStar96 (j : Fin 64) : ℤ :=
  ex2XHat6 0 j + 6 * ex2XHat6 1 j + ex2XHat6 2 j +
    2 * ex2XHat6 3 j + 2 * ex2XHat6 4 j + 6 * ex2XHat6 5 j
private lemma ex2YStar_eq_realVec96 : ex2YStar = realVec96 ex2YStar96 := by
  funext s; obtain ⟨j, rfl⟩ := rank3StateEquiv.surjective s
  simp only [ex2YStar, Pi.add_apply, Pi.smul_apply, realVec96, rank3StateEquiv.symm_apply_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, ex2XHat_apply_pi, ex2YStar96]; push_cast; ring

/-- Unique strictly negative coordinate of `ex2YStar` at `\mathbf{e}_{49}`. -/
theorem ex2YStar_neg_iff (s : CyclicState 3) :
    ex2YStar s < 0 ↔ s = rank3StateOfIdx ⟨49 - 1, by decide⟩ :=
  neg_iff_of_vec96 ex2YStar_eq_realVec96 ⟨49 - 1, by decide⟩ (by decide) s

/-- The sole negative component of `ex2YStar` equals `-1/16`. -/
theorem ex2YStar_at_e49 : ex2YStar (rank3StateOfIdx ⟨49 - 1, by decide⟩) = -1 / 16 := by
  rw [ex2YStar_eq_realVec96, realVec96, ← rank3StateEquiv_apply, rank3StateEquiv.symm_apply_apply,
    show ex2YStar96 ⟨49 - 1, by decide⟩ = -6 by decide]; norm_num

/-- The vector `ex2YStar` is a feasible quasi-coupling of `ex2System`. -/
theorem isCNT3QuasiCoupling_ex2YStar : IsCNT3QuasiCoupling ex2System ex2YStar :=
  isCNT3QuasiCoupling_of_vec96 ex2System_bunch_toReal ex2YStar_eq_realVec96 (by decide)
private lemma ex2_cnt3_opt : cnt3 ex2System = 1 / 8 ∧ IsCNT3Optimal ex2System ex2YStar :=
  cnt3_and_opt_of_vec96 ex2System_bunch_toReal ex2YStar_eq_realVec96 isCNT3QuasiCoupling_ex2YStar
    (by decide) (by decide)

/-- The negative probabilities contextuality measure of `ex2System` equals `1/8`. -/
theorem cnt3_ex2System : cnt3 ex2System = 1 / 8 := ex2_cnt3_opt.1

/-- The vector `ex2YStar` is an optimal solution of the `CNT3` linear program for `ex2System`. -/
theorem isCNT3Optimal_ex2YStar : IsCNT3Optimal ex2System ex2YStar := ex2_cnt3_opt.2

/-- The inconsistently connected rank-3 cyclic system `ex2System` is contextual. -/
theorem ex2System_isContextual : IsContextual ex2System := by
  rw [isContextual_iff]; intro hnc; linarith [hnc.cnt3_eq_zero, cnt3_ex2System]

/-- Optimal defective coupling with weights `(0, 6, 1, 0, 1, 4) / 16` on `ex2XHat`. -/
noncomputable def ex2ZStar : CyclicState 3 → ℝ := (1 / 16 : ℝ) •
  (0 • ex2XHat 0 + 6 • ex2XHat 1 + ex2XHat 2 + 0 • ex2XHat 3 + ex2XHat 4 + 4 • ex2XHat 5)
private def ex2ZStar96 (j : Fin 64) : ℤ :=
  6 * ex2XHat6 1 j + ex2XHat6 2 j + ex2XHat6 4 j + 4 * ex2XHat6 5 j
private lemma ex2ZStar_eq_realVec96 : ex2ZStar = realVec96 ex2ZStar96 := by
  funext s; obtain ⟨j, rfl⟩ := rank3StateEquiv.surjective s
  simp only [ex2ZStar, zero_smul, zero_add, add_zero, Pi.add_apply, Pi.smul_apply, realVec96,
    rank3StateEquiv.symm_apply_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, ex2XHat_apply_pi, ex2ZStar96]; push_cast; ring

/-- The defective coupling `ex2ZStar` is feasible for `ex2System`. -/
theorem isCNTFFeasible_ex2ZStar : IsCNTFFeasible ex2System ex2ZStar :=
  isCNTFFeasible_of_vec96 ex2System_bunch_toReal ex2ZStar_eq_realVec96
    (by decide) (by decide) (by decide)
private lemma ex2_cntf_opt : cntf ex2System = 1 / 4 ∧ IsCNTFOptimal ex2System ex2ZStar :=
  cntf_and_opt_of_vec96 ex2System_bunch_toReal ex2ZStar_eq_realVec96 isCNTFFeasible_ex2ZStar
    (by decide) (by decide)

/-- The contextual fraction of `ex2System` equals `1/4`. -/
theorem cntf_ex2System : cntf ex2System = 1 / 4 := ex2_cntf_opt.1

/-- The vector `ex2ZStar` is an optimal solution of the `CNTF` linear program for `ex2System`. -/
theorem isCNTFOptimal_ex2ZStar : IsCNTFOptimal ex2System ex2ZStar := ex2_cntf_opt.2

/-- Componentwise domination `ex2ZStar s ≤ |ex2YStar s|` across all `64` states. -/
theorem ex2ZStar_le_abs_ex2YStar (s : CyclicState 3) : ex2ZStar s ≤ |ex2YStar s| :=
  le_abs_of_vec96 ex2ZStar_eq_realVec96 ex2YStar_eq_realVec96 (by decide) s

/-- The `ℓ₁`-distance between `ex2YStar` and `ex2ZStar` equals `3 * cnt3 ex2System`. -/
theorem l1Dist_ex2YStar_ex2ZStar : l1Dist ex2YStar ex2ZStar = 3 * cnt3 ex2System := by
  rw [ex2YStar_eq_realVec96, ex2ZStar_eq_realVec96, l1Dist_realVec96, cnt3_ex2System,
    show sumFin64 (fun j ↦ ↑(ex2YStar96 j - ex2ZStar96 j).natAbs) = 36 by decide]; norm_num

/-- Identity `l1Dist ex2YStar ex2ZStar = cntf ex2System + cnt3 ex2System`. -/
theorem l1Dist_ex2YStar_ex2ZStar_eq_add :
    l1Dist ex2YStar ex2ZStar = cntf ex2System + cnt3 ex2System := by
  rw [l1Dist_ex2YStar_ex2ZStar, cntf_ex2System, cnt3_ex2System]; norm_num

/-- Proportionality relation `cntf ex2System = (3 - 1) * cnt3 ex2System`. -/
theorem cntf_ex2System_eq_two_mul_cnt3 : cntf ex2System = (3 - 1 : ℝ) * cnt3 ex2System := by
  rw [cntf_ex2System, cnt3_ex2System]; norm_num

end Papers.arxiv_2305_16574
