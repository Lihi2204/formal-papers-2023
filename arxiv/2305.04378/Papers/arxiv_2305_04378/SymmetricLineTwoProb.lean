module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2305_04378.CrossDynamics
public import Papers.arxiv_2305_04378.SymmetricLineTwoCore

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Line Growth ($r = 2$): Turn-Coded Walks and Suffix Weight Bounds

Quantitative combinatorial foundations for Steps 2–4 of `\label{lemma-line-lower-2}` in symmetric
line growth $\mathcal{Z} = [0, 1]^2$ (`lineGrowthZeroSet 2 2`) under standard Lean axioms:

1. **Cross-neighborhood and binomial exponential bounds**: `card_crossNhd_le`,
   `sum_choose_mul_pow_le_exp`, and `sum_mul_choose_mul_pow_le`.
2. **Turn-coded lattice walks and summation-by-parts**: finite encoding of unit-step reversal-free
   paths, unique determination of the final turn for Manhattan geodesics (`n = l1Dist z u`) and of
   a U-turn pair for detours (`l1Dist z u < n`).
3. **Walk-code enumeration, unit-path encoding, and suffix turn-weight bounds**: `allWalkCodes`,
   `codeEnd`, `codeTurnVerts`, `suffixTargets`, `suffixCodes`, `exists_walkCode_of_unit_path`,
   `sum_allWalkCodes_le`, and `sum_suffixTargets_weight_le`.

## Main declarations

- `Papers.arxiv_2305_04378.card_crossNhd_le`,
  `Papers.arxiv_2305_04378.sum_choose_mul_pow_le_exp`,
  `Papers.arxiv_2305_04378.sum_mul_choose_mul_pow_le`, `Papers.arxiv_2305_04378.l1Dist`.
- `Papers.arxiv_2305_04378.allWalkCodes`, `Papers.arxiv_2305_04378.codeEnd`,
  `Papers.arxiv_2305_04378.codeTurnVerts`, `Papers.arxiv_2305_04378.suffixTargets`,
  `Papers.arxiv_2305_04378.suffixCodes`.
- `Papers.arxiv_2305_04378.exists_walkCode_of_unit_path`,
  `Papers.arxiv_2305_04378.sum_allWalkCodes_le`,
  `Papers.arxiv_2305_04378.sum_suffixTargets_weight_le`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{sec-line-2}`, `\label{lemma-line-lower-2}` (Steps 2–4 path enumeration and turn-sum
  bounds, lines 1695–1807).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Set
open scoped Finset unitInterval

/-! ### 1. Cross-neighborhood cardinality and binomial exponential bounds -/

section BinomialAndCrossNhd

theorem card_crossNhd_le (R : ℕ) (x : ℤ × ℤ) : #(crossNhd R x) ≤ 4 * R + 2 := by
  rw [crossNhd_def]
  calc
    #(crossHorizNhd R x ∪ crossVertNhd R x)
      ≤ #(crossHorizNhd R x) + #(crossVertNhd R x) := Finset.card_union_le _ _
    _ = (2 * R + 1) + (2 * R + 1) := by rw [card_crossHorizNhd, card_crossVertNhd]
    _ = 4 * R + 2 := by omega

theorem sum_choose_mul_pow_le_exp (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * q ^ k) ≤ Real.exp ((n : ℝ) * q) := by
  have hbinom : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * q ^ k) = (q + 1) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [hbinom]
  calc
    (q + 1) ^ n ≤ (Real.exp q) ^ n := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp q) n
    _ = Real.exp ((n : ℝ) * q) := by rw [← Real.exp_nat_mul]

theorem sum_mul_choose_mul_pow_le (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (Nat.choose n k : ℝ) * q ^ k) ≤
      (n : ℝ) * q * Real.exp ((n : ℝ) * q) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) * q ^ (k + 1) =
          ((m + 1 : ℕ) : ℝ) * q * ((Nat.choose m k : ℝ) * q ^ k) := fun k _ ↦ by
      have hnat : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
        rw [mul_comm, ← Nat.add_one_mul_choose_eq]
      have hcast : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by exact_mod_cast hnat
      rw [hcast, pow_succ']; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h1 := sum_choose_mul_pow_le_exp m hq
    have hexp : Real.exp ((m : ℝ) * q) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by push_cast; linarith) hq)
    exact mul_le_mul_of_nonneg_left (h1.trans hexp) (by positivity)

end BinomialAndCrossNhd

/-! ### 2. Turn-coded lattice walks and summation-by-parts -/

section TurnCodedWalks

private def dirVec : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (0, -1)

private def isHorizDir (d : Fin 4) : Bool := d.val < 2

private def negDir : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩

private def turnDir (d : Fin 4) (b : Bool) : Fin 4 :=
  if isHorizDir d then
    if b then ⟨3, by omega⟩ else ⟨2, by omega⟩
  else
    if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

private lemma isHorizDir_turnDir (d : Fin 4) (b : Bool) :
    isHorizDir (turnDir d b) = !isHorizDir d := by
  fin_cases d <;> cases b <;> rfl

private lemma turn_vec_ne_zero (d : Fin 4) (b : Bool) {a : ℤ}
    (h : a • (dirVec d - dirVec (turnDir d b)) = (0, 0)) : a = 0 := by
  fin_cases d <;> cases b <;> simp [dirVec, turnDir, isHorizDir, Prod.mk.injEq] at h <;> omega

private lemma uturn_linear_indep (d : Fin 4) (b : Bool) {a c : ℤ}
    (h : a • (dirVec d - dirVec (turnDir d b)) +
         c • (dirVec (turnDir d b) - dirVec (negDir d)) = (0, 0)) :
    a = 0 ∧ c = 0 := by
  fin_cases d <;> cases b <;>
    simp [dirVec, turnDir, negDir, isHorizDir, Prod.mk.injEq] at h <;> omega

private lemma dirVec_negDir (d : Fin 4) : dirVec (negDir d) = -dirVec d := by
  fin_cases d <;> rfl

private lemma dir_eq_or_negDir_of_same_axis {d₁ d₂ : Fin 4}
    (h : isHorizDir d₁ = isHorizDir d₂) : d₂ = d₁ ∨ d₂ = negDir d₁ := by
  fin_cases d₁ <;> fin_cases d₂ <;> simp [isHorizDir, negDir] at h ⊢

private lemma exists_turnDir_of_ne_axis {d₁ d₂ : Fin 4}
    (h : isHorizDir d₁ ≠ isHorizDir d₂) : ∃ b : Bool, d₂ = turnDir d₁ b := by
  fin_cases d₁ <;> fin_cases d₂ <;> simp [isHorizDir] at h
  all_goals first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

private lemma exists_dirVec_of_unitStep {u v : ℤ × ℤ} (h : IsUnitStep u v) :
    ∃ d : Fin 4, v = u + dirVec d := by
  rw [isUnitStep_def, stepHoriz_def, stepVert_def] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
    · exact ⟨⟨0, by omega⟩, by ext <;> simp [dirVec] <;> omega⟩
    · exact ⟨⟨1, by omega⟩, by ext <;> simp [dirVec] <;> omega⟩
  · rcases eq_or_eq_neg_of_abs_eq h2 with hpos | hneg
    · exact ⟨⟨2, by omega⟩, by ext <;> simp [dirVec] <;> omega⟩
    · exact ⟨⟨3, by omega⟩, by ext <;> simp [dirVec] <;> omega⟩

private lemma dirVec_inj : Function.Injective dirVec := by
  intro d₁ d₂ h
  fin_cases d₁ <;> fin_cases d₂ <;> simp [dirVec] at h ⊢

/-- Manhattan ($L^1$) distance between two lattice points. -/
def l1Dist (u v : ℤ × ℤ) : ℕ := (v.1 - u.1).natAbs + (v.2 - u.2).natAbs

theorem l1Dist_def (u v : ℤ × ℤ) : l1Dist u v = (v.1 - u.1).natAbs + (v.2 - u.2).natAbs := by rfl

private def walkDirsAux {k : ℕ} (d₀ : Fin 4) (bs : Fin k → Bool) : (j : ℕ) → j < k + 1 → Fin 4
  | 0, _ => d₀
  | j + 1, hj => turnDir (walkDirsAux d₀ bs j (by omega)) (bs ⟨j, by omega⟩)

/-- Segment directions along a walk with `k` turns determined by `(d₀, bs)`. -/
private def walkDirs {k : ℕ} (d₀ : Fin 4) (bs : Fin k → Bool) (j : Fin (k + 1)) : Fin 4 :=
  walkDirsAux d₀ bs j.val j.isLt

private lemma walkDirs_zero {k : ℕ} (d₀ : Fin 4) (bs : Fin k → Bool) :
    walkDirs d₀ bs 0 = d₀ := rfl

private lemma walkDirs_succ {k : ℕ} (d₀ : Fin 4) (bs : Fin k → Bool) (r : Fin k) :
    walkDirs d₀ bs r.succ = turnDir (walkDirs d₀ bs r.castSucc) (bs r) := rfl

private lemma isHorizDir_walkDirs {k : ℕ} (d₀ : Fin 4) (bs : Fin k → Bool) (j : Fin (k + 1)) :
    isHorizDir (walkDirs d₀ bs j) = if Even j.val then isHorizDir d₀ else !isHorizDir d₀ := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero => simp; rfl
  | succ m ih =>
    have hstep : walkDirs d₀ bs ⟨m + 1, hj⟩ =
        turnDir (walkDirs d₀ bs ⟨m, by omega⟩) (bs ⟨m, by omega⟩) := rfl
    rw [hstep, isHorizDir_turnDir, ih (by omega)]
    by_cases hm : Even m
    · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hodd]
    · have hev : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hev]

/-- Breakpoint indices `0, ts 0, ..., ts (k-1), n` for a walk of length `n` with `k` turns. -/
private def walkIdx {k : ℕ} (n : ℕ) (ts : Fin k → ℕ) : Fin (k + 2) → ℕ
  | ⟨0, _⟩ => 0
  | ⟨j + 1, _⟩ => if h : j < k then ts ⟨j, h⟩ else n

private def walkVertsAux {k : ℕ} (x₀ : ℤ × ℤ) (n : ℕ) (d₀ : Fin 4) (ts : Fin k → ℕ)
    (bs : Fin k → Bool) : (j : ℕ) → j < k + 2 → ℤ × ℤ
  | 0, _ => x₀
  | j + 1, hj =>
      walkVertsAux x₀ n d₀ ts bs j (by omega) +
        ((walkIdx n ts ⟨j + 1, hj⟩ - walkIdx n ts ⟨j, by omega⟩ : ℕ) : ℤ) •
          dirVec (walkDirs d₀ bs ⟨j, by omega⟩)

/-- Breakpoint vertices of a walk starting at `x₀` of length `n` with `k` turns. -/
private def walkVerts {k : ℕ} (x₀ : ℤ × ℤ) (n : ℕ) (d₀ : Fin 4) (ts : Fin k → ℕ)
    (bs : Fin k → Bool) (j : Fin (k + 2)) : ℤ × ℤ :=
  walkVertsAux x₀ n d₀ ts bs j.val j.isLt

private def walkEnd {k : ℕ} (x₀ : ℤ × ℤ) (n : ℕ) (d₀ : Fin 4) (ts : Fin k → ℕ)
    (bs : Fin k → Bool) : ℤ × ℤ :=
  walkVerts x₀ n d₀ ts bs (Fin.last (k + 1))

private def walkTurnVerts {k : ℕ} (x₀ : ℤ × ℤ) (n : ℕ) (d₀ : Fin 4) (ts : Fin k → ℕ)
    (bs : Fin k → Bool) : List (ℤ × ℤ) :=
  List.ofFn fun r : Fin k ↦ walkVerts x₀ n d₀ ts bs r.succ.castSucc

/-- Summation-by-parts formula expressing `walkEnd - x₀` as a linear combination of turn indices. -/
private lemma walkEnd_sub_start {k : ℕ} (x₀ : ℤ × ℤ) (n : ℕ) (d₀ : Fin 4) (ts : Fin k → ℕ)
    (bs : Fin k → Bool) (hmono : ∀ j : Fin (k + 1), walkIdx n ts j.castSucc ≤ walkIdx n ts j.succ) :
    walkEnd x₀ n d₀ ts bs - x₀ =
      (n : ℤ) • dirVec (walkDirs d₀ bs (Fin.last k)) +
        ∑ r : Fin k, (ts r : ℤ) •
          (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) := by
  suffices ∀ m (hm : m ≤ k + 1),
      walkVerts x₀ n d₀ ts bs ⟨m, by omega⟩ - x₀ =
        match m with
        | 0 => (0, 0)
        | m' + 1 =>
            (walkIdx n ts ⟨m' + 1, by omega⟩ : ℤ) • dirVec (walkDirs d₀ bs ⟨m', by omega⟩) +
              ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val < m'),
                (ts r : ℤ) •
                  (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) by
    have hlast := this (k + 1) le_rfl
    have hidx : walkIdx n ts ⟨k + 1, by omega⟩ = n := by simp [walkIdx]
    have hfilt : Finset.univ.filter (fun r : Fin k ↦ r.val < k) = Finset.univ := by
      ext r; simp
    simpa [walkEnd, Fin.last, hidx, hfilt] using hlast
  intro m hm
  induction m with
  | zero =>
    change x₀ - x₀ = (0, 0)
    rw [sub_self]; rfl
  | succ m ih =>
    have hstep : walkVerts x₀ n d₀ ts bs ⟨m + 1, by omega⟩ =
        walkVerts x₀ n d₀ ts bs ⟨m, by omega⟩ +
          ((walkIdx n ts ⟨m + 1, by omega⟩ - walkIdx n ts ⟨m, by omega⟩ : ℕ) : ℤ) •
            dirVec (walkDirs d₀ bs ⟨m, by omega⟩) := rfl
    have hle : walkIdx n ts ⟨m, by omega⟩ ≤ walkIdx n ts ⟨m + 1, by omega⟩ :=
      hmono ⟨m, by omega⟩
    have hsub : ((walkIdx n ts ⟨m + 1, by omega⟩ - walkIdx n ts ⟨m, by omega⟩ : ℕ) : ℤ) =
        (walkIdx n ts ⟨m + 1, by omega⟩ : ℤ) - (walkIdx n ts ⟨m, by omega⟩ : ℤ) :=
      Nat.cast_sub hle
    cases m with
    | zero =>
      dsimp only
      have h0 : walkVerts x₀ n d₀ ts bs ⟨0, by omega⟩ = x₀ := rfl
      have hidx0 : walkIdx n ts ⟨0, by omega⟩ = 0 := rfl
      have hemp : Finset.univ.filter (fun r : Fin k ↦ r.val < 0) = ∅ := by
        ext r; simp
      rw [hstep, h0, hidx0, Nat.sub_zero, add_sub_cancel_left, hemp, Finset.sum_empty, add_zero]
    | succ m' =>
      dsimp only
      have ih' := ih (by omega)
      dsimp only at ih'
      have hmk : m' < k := by omega
      let r₀ : Fin k := ⟨m', hmk⟩
      have hidx_eq : walkIdx n ts ⟨m' + 1, by omega⟩ = ts r₀ := by
        simp [walkIdx, hmk, r₀]
      have hfilt_split :
          Finset.univ.filter (fun r : Fin k ↦ r.val < m' + 1) =
            insert r₀ (Finset.univ.filter (fun r : Fin k ↦ r.val < m')) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r₀]; omega
      have hr₀_notMem : r₀ ∉ Finset.univ.filter (fun r : Fin k ↦ r.val < m') := by
        simp [r₀]
      rw [hfilt_split, Finset.sum_insert hr₀_notMem]
      have hsplit : walkVerts x₀ n d₀ ts bs ⟨m' + 2, by omega⟩ - x₀ =
          (walkVerts x₀ n d₀ ts bs ⟨m' + 1, by omega⟩ - x₀) +
            ((walkIdx n ts ⟨m' + 2, by omega⟩ : ℤ) - (ts r₀ : ℤ)) •
              dirVec (walkDirs d₀ bs ⟨m' + 1, by omega⟩) := by
        rw [hstep, hsub, hidx_eq]; abel
      rw [hsplit, ih', hidx_eq]
      have hd1 : walkDirs d₀ bs r₀.castSucc = walkDirs d₀ bs ⟨m', by omega⟩ := rfl
      have hd2 : walkDirs d₀ bs r₀.succ = walkDirs d₀ bs ⟨m' + 1, by omega⟩ := rfl
      rw [hd1, hd2, sub_smul, smul_sub]
      abel

/-- If a turn-coded walk has no U-turn, its endpoint Manhattan distance equals its length `n`. -/
private lemma l1Dist_walkEnd_eq_of_no_uturn {k : ℕ} (x₀ : ℤ × ℤ) (n : ℕ) (d₀ : Fin 4)
    (ts : Fin k → ℕ) (bs : Fin k → Bool)
    (hmono : ∀ j : Fin (k + 1), walkIdx n ts j.castSucc ≤ walkIdx n ts j.succ)
    (hno : ∀ r : Fin (k - 1),
      walkDirs d₀ bs ⟨r.val + 2, by omega⟩ ≠ negDir (walkDirs d₀ bs ⟨r.val, by omega⟩)) :
    l1Dist x₀ (walkEnd x₀ n d₀ ts bs) = n := by
  have hstep_eq : ∀ j : Fin (k + 1),
      walkDirs d₀ bs j =
        if hj : Even j.val then d₀
        else walkDirs d₀ bs ⟨1, by
          have := j.isLt
          cases h : j.val with
          | zero => exact (hj (h ▸ Even.zero)).elim
          | succ _ => omega⟩ := by
    intro ⟨j, hj⟩
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      match j with
      | 0 => simp [walkDirs_zero]
      | 1 => simp
      | j + 2 =>
        have hax : isHorizDir (walkDirs d₀ bs ⟨j, by omega⟩) =
            isHorizDir (walkDirs d₀ bs ⟨j + 2, hj⟩) := by
          rw [isHorizDir_walkDirs, isHorizDir_walkDirs]
          simp [Nat.even_add]
        have hor := dir_eq_or_negDir_of_same_axis hax
        have hne := hno ⟨j, by omega⟩
        have heq : walkDirs d₀ bs ⟨j + 2, hj⟩ = walkDirs d₀ bs ⟨j, by omega⟩ :=
          hor.resolve_right hne
        rw [heq, ih j (by omega) (by omega)]
        by_cases hj' : Even j
        · have hj2 : Even (j + 2) := by simpa [Nat.even_add] using hj'
          simp only [hj', hj2, ↓reduceDIte]
        · have hj2 : ¬ Even (j + 2) := by simpa [Nat.even_add] using hj'
          simp only [hj', hj2, ↓reduceDIte]
  have hsum_verts : ∀ m (hm : m ≤ k + 1),
      walkVerts x₀ n d₀ ts bs ⟨m, by omega⟩ - x₀ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < m),
          ((walkIdx n ts j.succ - walkIdx n ts j.castSucc : ℕ) : ℤ) •
            dirVec (walkDirs d₀ bs j) := by
    intro m hm
    induction m with
    | zero =>
      change x₀ - x₀ = ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < 0), _
      simp
    | succ m ih =>
      have hstep : walkVerts x₀ n d₀ ts bs ⟨m + 1, by omega⟩ - x₀ =
          (walkVerts x₀ n d₀ ts bs ⟨m, by omega⟩ - x₀) +
            ((walkIdx n ts ⟨m + 1, by omega⟩ - walkIdx n ts ⟨m, by omega⟩ : ℕ) : ℤ) •
              dirVec (walkDirs d₀ bs ⟨m, by omega⟩) := by
        change (walkVerts x₀ n d₀ ts bs ⟨m, by omega⟩ + _) - x₀ = _
        abel
      let j₀ : Fin (k + 1) := ⟨m, by omega⟩
      have hfilt : Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < m + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]; omega
      rw [hstep, ih (by omega), hfilt, Finset.sum_insert (by simp [j₀]), add_comm]
      rfl
  have hfilt_all : Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < k + 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
  have hdiff : walkEnd x₀ n d₀ ts bs - x₀ =
      ∑ j : Fin (k + 1),
        ((walkIdx n ts j.succ - walkIdx n ts j.castSucc : ℕ) : ℤ) • dirVec (walkDirs d₀ bs j) := by
    have h := hsum_verts (k + 1) le_rfl
    rw [hfilt_all] at h
    exact h
  let L : Fin (k + 1) → ℕ := fun j ↦ walkIdx n ts j.succ - walkIdx n ts j.castSucc
  have hL_sum : ∑ j : Fin (k + 1), L j = n := by
    suffices ∀ m (hm : m ≤ k + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < m), L j =
          walkIdx n ts ⟨m, by omega⟩ by
      have h := this (k + 1) le_rfl
      rw [hfilt_all] at h
      simpa [walkIdx] using h
    intro m hm
    induction m with
    | zero => simp [walkIdx]
    | succ m ih =>
      let j₀ : Fin (k + 1) := ⟨m, by omega⟩
      have hfilt : Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < m + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]; omega
      rw [hfilt, Finset.sum_insert (by simp [j₀]), ih (by omega)]
      have hle := hmono j₀
      change (walkIdx n ts ⟨m + 1, by omega⟩ - walkIdx n ts ⟨m, by omega⟩) +
        walkIdx n ts ⟨m, by omega⟩ = _
      exact Nat.sub_add_cancel hle
  let E : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ Even j.val), L j
  let O : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ ¬ Even j.val), L j
  have hEO : E + O = n :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (k + 1) ↦ Even j.val) L).trans
      hL_sum
  cases k with
  | zero =>
    have hdiff0 : walkEnd x₀ n d₀ ts bs - x₀ = (n : ℤ) • dirVec d₀ := by
      rw [hdiff, Fin.sum_univ_one, walkDirs_zero]
      simp [walkIdx]
    have h1 : (walkEnd x₀ n d₀ ts bs).1 - x₀.1 = ((n : ℤ) • dirVec d₀).1 := congrArg Prod.fst hdiff0
    have h2 : (walkEnd x₀ n d₀ ts bs).2 - x₀.2 = ((n : ℤ) • dirVec d₀).2 := congrArg Prod.snd hdiff0
    rw [l1Dist, h1, h2]
    fin_cases d₀ <;> simp [dirVec]
  | succ k' =>
    let d₁ : Fin 4 := walkDirs d₀ bs ⟨1, by omega⟩
    have hd₁_eq : d₁ = turnDir d₀ (bs 0) := by
      have h := walkDirs_succ d₀ bs 0
      simpa [d₁, walkDirs_zero] using h
    have hsum_split :
        walkEnd x₀ n d₀ ts bs - x₀ = (E : ℤ) • dirVec d₀ + (O : ℤ) • dirVec d₁ := by
      rw [hdiff,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (k' + 2) ↦ Even j.val)]
      congr 1
      · calc
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k' + 2) ↦ Even j.val),
              (L j : ℤ) • dirVec (walkDirs d₀ bs j)
            = ∑ j ∈ Finset.univ.filter (fun j : Fin (k' + 2) ↦ Even j.val),
                (L j : ℤ) • dirVec d₀ := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hev : Even j.val := (Finset.mem_filter.mp hj).2
                simp only [hstep_eq j, hev, ↓reduceDIte]
          _ = (E : ℤ) • dirVec d₀ := by
                rw [← Finset.sum_smul]; simp [E]
      · calc
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k' + 2) ↦ ¬ Even j.val),
              (L j : ℤ) • dirVec (walkDirs d₀ bs j)
            = ∑ j ∈ Finset.univ.filter (fun j : Fin (k' + 2) ↦ ¬ Even j.val),
                (L j : ℤ) • dirVec d₁ := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hodd : ¬ Even j.val := (Finset.mem_filter.mp hj).2
                simp only [hstep_eq j, hodd, ↓reduceDIte]; rfl
          _ = (O : ℤ) • dirVec d₁ := by
                rw [← Finset.sum_smul]; simp [O]
    have h1 : (walkEnd x₀ n d₀ ts bs).1 - x₀.1 = ((E : ℤ) • dirVec d₀ + (O : ℤ) • dirVec d₁).1 :=
      congrArg Prod.fst hsum_split
    have h2 : (walkEnd x₀ n d₀ ts bs).2 - x₀.2 = ((E : ℤ) • dirVec d₀ + (O : ℤ) • dirVec d₁).2 :=
      congrArg Prod.snd hsum_split
    rw [l1Dist, h1, h2, hd₁_eq]
    fin_cases d₀ <;> cases hb0 : bs 0 <;>
      simp [dirVec, turnDir, isHorizDir] <;> omega

/-- Every detour (`l1Dist x₀ (walkEnd ...) < n`) contains a U-turn
(`walkDirs (r + 2) = negDir (walkDirs r)`). -/
private lemma exists_uturn_of_l1Dist_lt {k : ℕ} (x₀ : ℤ × ℤ) (n : ℕ) (d₀ : Fin 4)
    (ts : Fin k → ℕ) (bs : Fin k → Bool)
    (hmono : ∀ j : Fin (k + 1), walkIdx n ts j.castSucc ≤ walkIdx n ts j.succ)
    (hlt : l1Dist x₀ (walkEnd x₀ n d₀ ts bs) < n) :
    2 ≤ k ∧ ∃ r : Fin (k - 1),
      walkDirs d₀ bs ⟨r.val + 2, by omega⟩ = negDir (walkDirs d₀ bs ⟨r.val, by omega⟩) := by
  by_contra hnot
  have hno : ∀ r : Fin (k - 1),
      walkDirs d₀ bs ⟨r.val + 2, by omega⟩ ≠ negDir (walkDirs d₀ bs ⟨r.val, by omega⟩) := by
    intro r heq
    exact hnot ⟨by have := r.isLt; omega, r, heq⟩
  have heq := l1Dist_walkEnd_eq_of_no_uturn x₀ n d₀ ts bs hmono hno
  omega

/-- Sorted turn indices extracted from a `k`-element finset `T ⊆ Finset.Ico 1 n`. -/
private def sortedTurns {k : ℕ} (T : Finset ℕ) (hT : #T = k) : Fin k → ℕ :=
  T.orderEmbOfFin hT

private lemma sortedTurns_mono_walkIdx {n k : ℕ} {T : Finset ℕ} (hTsub : T ⊆ Finset.Ico 1 n)
    (hT : #T = k) (j : Fin (k + 1)) :
    walkIdx n (sortedTurns T hT) j.castSucc ≤ walkIdx n (sortedTurns T hT) j.succ := by
  rcases j with ⟨j, hj⟩
  cases j with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hm : m < k := by omega
    by_cases hm1 : m + 1 < k
    · simp only [Fin.castSucc_mk, Fin.succ_mk, walkIdx, hm, hm1, ↓reduceDIte, sortedTurns]
      exact (T.orderEmbOfFin hT).monotone (by simp [Fin.le_def])
    · simp only [Fin.castSucc_mk, Fin.succ_mk, walkIdx, hm, hm1, ↓reduceDIte, sortedTurns]
      have hmem : (T.orderEmbOfFin hT) ⟨m, hm⟩ ∈ Finset.Ico 1 n :=
        hTsub (Finset.orderEmbOfFin_mem T hT ⟨m, hm⟩)
      exact (Finset.mem_Ico.mp hmem).2.le

/-- Injectivity for geodesic walks (`k ≥ 1`): removing the largest turn index is injective when
`x₀, n, d₀, bs` and endpoint `u` are fixed. -/
private lemma card_geodesic_turns_le (x₀ u : ℤ × ℤ) (n k : ℕ) (hk : 1 ≤ k) (d₀ : Fin 4)
    (bs : Fin k → Bool) :
    #(((Finset.Ico 1 n).powersetCard k).filter fun T ↦
        if hT : #T = k then walkEnd x₀ n d₀ (sortedTurns T hT) bs = u else False) ≤
      Nat.choose n (k - 1) := by
  classical
  let S := ((Finset.Ico 1 n).powersetCard k).filter fun T ↦
    if hT : #T = k then walkEnd x₀ n d₀ (sortedTurns T hT) bs = u else False
  let f : Finset ℕ → Finset ℕ := fun T ↦
    if hT : #T = k then T.erase (sortedTurns T hT ⟨k - 1, by omega⟩) else ∅
  have hmaps : Set.MapsTo f (S : Set (Finset ℕ))
      (((Finset.Ico 1 n).powersetCard (k - 1) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T hTmem
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hTmem
    obtain ⟨⟨hsub, hcard⟩, _⟩ := hTmem
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    simp only [f, hcard, ↓reduceDIte]
    have hmem_last : sortedTurns T hcard ⟨k - 1, by omega⟩ ∈ T :=
      Finset.orderEmbOfFin_mem T hcard _
    exact ⟨(Finset.erase_subset _ T).trans hsub, by rw [Finset.card_erase_of_mem hmem_last, hcard]⟩
  have hinj : Set.InjOn f (S : Set (Finset ℕ)) := by
    intro T₁ h1 T₂ h2 hfeq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
    obtain ⟨⟨hsub₁, hcard₁⟩, hend₁⟩ := h1
    obtain ⟨⟨hsub₂, hcard₂⟩, hend₂⟩ := h2
    simp only [hcard₁, hcard₂, ↓reduceDIte] at hend₁ hend₂
    simp only [f, hcard₁, hcard₂, ↓reduceDIte] at hfeq
    let ts₁ := sortedTurns T₁ hcard₁
    let ts₂ := sortedTurns T₂ hcard₂
    let lastIdx : Fin k := ⟨k - 1, by omega⟩
    have hprefix_eq : ∀ r : Fin k, r ≠ lastIdx → ts₁ r = ts₂ r := by
      set E := T₁.erase (ts₁ lastIdx)
      have hEcard : #E = k - 1 := by
        dsimp only [E, ts₁, sortedTurns]
        rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem T₁ hcard₁ _), hcard₁]
      let g₁ : Fin (k - 1) → ℕ := fun j ↦ ts₁ ⟨j.val, by omega⟩
      let g₂ : Fin (k - 1) → ℕ := fun j ↦ ts₂ ⟨j.val, by omega⟩
      have hg₁ : g₁ = E.orderEmbOfFin hEcard :=
        Finset.orderEmbOfFin_unique hEcard
          (fun j ↦ Finset.mem_erase.mpr ⟨((T₁.orderEmbOfFin hcard₁).strictMono
            (show (⟨j.val, by omega⟩ : Fin k) < lastIdx by simp [Fin.lt_def, lastIdx])).ne,
            Finset.orderEmbOfFin_mem T₁ hcard₁ _⟩)
          (fun a b hab ↦ (T₁.orderEmbOfFin hcard₁).strictMono hab)
      have hg₂ : g₂ = E.orderEmbOfFin hEcard :=
        Finset.orderEmbOfFin_unique hEcard
          (fun j ↦ hfeq.symm ▸ Finset.mem_erase.mpr ⟨((T₂.orderEmbOfFin hcard₂).strictMono
            (show (⟨j.val, by omega⟩ : Fin k) < lastIdx by simp [Fin.lt_def, lastIdx])).ne,
            Finset.orderEmbOfFin_mem T₂ hcard₂ _⟩)
          (fun a b hab ↦ (T₂.orderEmbOfFin hcard₂).strictMono hab)
      intro r hne
      have hr : r.val < k - 1 := by have := r.isLt; simp [Fin.ext_iff, lastIdx] at hne; omega
      exact congrFun (hg₁.trans hg₂.symm) ⟨r.val, hr⟩
    have heq1 := walkEnd_sub_start x₀ n d₀ ts₁ bs (sortedTurns_mono_walkIdx hsub₁ hcard₁)
    have heq2 := walkEnd_sub_start x₀ n d₀ ts₂ bs (sortedTurns_mono_walkIdx hsub₂ hcard₂)
    rw [hend₁] at heq1; rw [hend₂] at heq2
    have hsum_eq :
        ∑ r : Fin k, (ts₁ r : ℤ) •
          (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) =
        ∑ r : Fin k, (ts₂ r : ℤ) •
          (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) :=
      add_left_cancel (heq1.symm.trans heq2)
    have hsub_sum :
        ∑ r : Fin k, ((ts₁ r : ℤ) - (ts₂ r : ℤ)) •
          (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) = (0, 0) := by
      have h0 : ∑ r : Fin k,
          ((ts₁ r : ℤ) • (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) -
           (ts₂ r : ℤ) • (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ))) =
          (0, 0) := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]; rfl
      simpa [sub_smul] using h0
    rw [Finset.sum_eq_single lastIdx] at hsub_sum
    · rw [walkDirs_succ] at hsub_sum
      have hzero : (ts₁ lastIdx : ℤ) - (ts₂ lastIdx : ℤ) = 0 :=
        turn_vec_ne_zero (walkDirs d₀ bs lastIdx.castSucc) (bs lastIdx) hsub_sum
      have hlast_eq : ts₁ lastIdx = ts₂ lastIdx := by omega
      have hfeq' : T₁.erase (ts₁ lastIdx) = T₂.erase (ts₂ lastIdx) := hfeq
      have hmem1 : ts₁ lastIdx ∈ T₁ := Finset.orderEmbOfFin_mem T₁ hcard₁ lastIdx
      have hmem2 : ts₂ lastIdx ∈ T₂ := Finset.orderEmbOfFin_mem T₂ hcard₂ lastIdx
      rw [← Finset.insert_erase hmem1, ← Finset.insert_erase hmem2, hfeq', hlast_eq]
    · intro r _ hne
      rw [hprefix_eq r hne, sub_self, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  calc
    #S ≤ #((Finset.Ico 1 n).powersetCard (k - 1)) := Finset.card_le_card_of_injOn f hmaps hinj
    _ = Nat.choose #(Finset.Ico 1 n) (k - 1) := Finset.card_powersetCard _ _
    _ = Nat.choose (n - 1) (k - 1) := by rw [Nat.card_Ico]
    _ ≤ Nat.choose n (k - 1) := Nat.choose_le_choose _ (Nat.sub_le n 1)

/-- Injectivity for detour walks with a U-turn at `r₀`: removing the two turn indices `ts r₀` and
`ts (r₀ + 1)` is injective when `x₀, n, d₀, bs, r₀` and endpoint `u` are fixed. -/
private lemma card_uturn_turns_le (x₀ u : ℤ × ℤ) (n k : ℕ) (hk : 2 ≤ k) (d₀ : Fin 4)
    (bs : Fin k → Bool) (r₀ : Fin (k - 1))
    (huturn : walkDirs d₀ bs ⟨r₀.val + 2, by omega⟩ = negDir (walkDirs d₀ bs ⟨r₀.val, by omega⟩)) :
    #(((Finset.Ico 1 n).powersetCard k).filter fun T ↦
        if hT : #T = k then walkEnd x₀ n d₀ (sortedTurns T hT) bs = u else False) ≤
      Nat.choose n (k - 2) := by
  classical
  let i₁ : Fin k := ⟨r₀.val, by omega⟩
  let i₂ : Fin k := ⟨r₀.val + 1, by omega⟩
  have hi12 : i₁ ≠ i₂ := by simp [Fin.ext_iff, i₁, i₂]
  let S := ((Finset.Ico 1 n).powersetCard k).filter fun T ↦
    if hT : #T = k then walkEnd x₀ n d₀ (sortedTurns T hT) bs = u else False
  let f : Finset ℕ → Finset ℕ := fun T ↦
    if hT : #T = k then (T.erase (sortedTurns T hT i₁)).erase (sortedTurns T hT i₂) else ∅
  have hmaps : Set.MapsTo f (S : Set (Finset ℕ))
      (((Finset.Ico 1 n).powersetCard (k - 2) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T hTmem
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hTmem
    obtain ⟨⟨hsub, hcard⟩, _⟩ := hTmem
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    simp only [f, hcard, ↓reduceDIte]
    have hm1 : sortedTurns T hcard i₁ ∈ T := Finset.orderEmbOfFin_mem T hcard i₁
    have hm2 : sortedTurns T hcard i₂ ∈ T.erase (sortedTurns T hcard i₁) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hi12 ((T.orderEmbOfFin hcard).injective h.symm),
        Finset.orderEmbOfFin_mem T hcard i₂⟩
    refine ⟨(Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hsub), ?_⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, hcard]; omega
  have hinj : Set.InjOn f (S : Set (Finset ℕ)) := by
    intro T₁ h1 T₂ h2 hfeq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
    obtain ⟨⟨hsub₁, hcard₁⟩, hend₁⟩ := h1
    obtain ⟨⟨hsub₂, hcard₂⟩, hend₂⟩ := h2
    simp only [hcard₁, hcard₂, ↓reduceDIte] at hend₁ hend₂
    simp only [f, hcard₁, hcard₂, ↓reduceDIte] at hfeq
    let ts₁ := sortedTurns T₁ hcard₁
    let ts₂ := sortedTurns T₂ hcard₂
    have hother_eq : ∀ r : Fin k, r ≠ i₁ → r ≠ i₂ → ts₁ r = ts₂ r := by
      set E := (T₁.erase (ts₁ i₁)).erase (ts₁ i₂)
      have hm1 : ts₁ i₁ ∈ T₁ := Finset.orderEmbOfFin_mem T₁ hcard₁ i₁
      have hm2 : ts₁ i₂ ∈ T₁.erase (ts₁ i₁) :=
        Finset.mem_erase.mpr ⟨fun h ↦ hi12 ((T₁.orderEmbOfFin hcard₁).injective h.symm),
          Finset.orderEmbOfFin_mem T₁ hcard₁ i₂⟩
      have hEcard : #E = k - 2 := by
        rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, hcard₁]; omega
      let idx : Fin (k - 2) → Fin k := fun j ↦
        if j.val < r₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 2, by omega⟩
      have hidx_mono : StrictMono idx := fun a b hab ↦ by
        simp only [idx, Fin.lt_def] at hab ⊢; split_ifs <;> dsimp <;> omega
      have hidx_ne : ∀ j : Fin (k - 2), idx j ≠ i₁ ∧ idx j ≠ i₂ := fun j ↦ by
        simp only [idx, ne_eq, Fin.ext_iff, i₁, i₂]; split_ifs <;> dsimp <;> omega
      have hg₁ : (ts₁ ∘ idx) = E.orderEmbOfFin hEcard :=
        Finset.orderEmbOfFin_unique hEcard
          (fun j ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (hidx_ne j).2 ((T₁.orderEmbOfFin hcard₁).injective h),
            Finset.mem_erase.mpr ⟨fun h ↦ (hidx_ne j).1 ((T₁.orderEmbOfFin hcard₁).injective h),
              Finset.orderEmbOfFin_mem T₁ hcard₁ _⟩⟩)
          ((T₁.orderEmbOfFin hcard₁).strictMono.comp hidx_mono)
      have hg₂ : (ts₂ ∘ idx) = E.orderEmbOfFin hEcard :=
        Finset.orderEmbOfFin_unique hEcard
          (fun j ↦ hfeq.symm ▸ Finset.mem_erase.mpr
            ⟨fun h ↦ (hidx_ne j).2 ((T₂.orderEmbOfFin hcard₂).injective h),
            Finset.mem_erase.mpr ⟨fun h ↦ (hidx_ne j).1 ((T₂.orderEmbOfFin hcard₂).injective h),
              Finset.orderEmbOfFin_mem T₂ hcard₂ _⟩⟩)
          ((T₂.orderEmbOfFin hcard₂).strictMono.comp hidx_mono)
      intro r hne1 hne2
      have hr_ne : r.val ≠ r₀.val ∧ r.val ≠ r₀.val + 1 :=
        ⟨fun h ↦ hne1 (Fin.ext h), fun h ↦ hne2 (Fin.ext h)⟩
      by_cases hlt : r.val < r₀.val
      · have hj : idx ⟨r.val, by omega⟩ = r := by ext; simp [idx, hlt]
        simpa [Function.comp_def, hj] using congrFun (hg₁.trans hg₂.symm) ⟨r.val, by omega⟩
      · have hj : idx ⟨r.val - 2, by omega⟩ = r := by
          ext; simp only [idx]; split_ifs <;> dsimp <;> omega
        simpa [Function.comp_def, hj] using congrFun (hg₁.trans hg₂.symm) ⟨r.val - 2, by omega⟩
    have heq1 := walkEnd_sub_start x₀ n d₀ ts₁ bs (sortedTurns_mono_walkIdx hsub₁ hcard₁)
    have heq2 := walkEnd_sub_start x₀ n d₀ ts₂ bs (sortedTurns_mono_walkIdx hsub₂ hcard₂)
    rw [hend₁] at heq1; rw [hend₂] at heq2
    have hsum_eq :
        ∑ r : Fin k, (ts₁ r : ℤ) •
          (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) =
        ∑ r : Fin k, (ts₂ r : ℤ) •
          (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) :=
      add_left_cancel (heq1.symm.trans heq2)
    have hsub_sum :
        ∑ r : Fin k, ((ts₁ r : ℤ) - (ts₂ r : ℤ)) •
          (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) = (0, 0) := by
      have h0 : ∑ r : Fin k,
          ((ts₁ r : ℤ) • (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ)) -
           (ts₂ r : ℤ) • (dirVec (walkDirs d₀ bs r.castSucc) - dirVec (walkDirs d₀ bs r.succ))) =
          (0, 0) := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]; rfl
      simpa [sub_smul] using h0
    have htwo :
        ((ts₁ i₁ : ℤ) - (ts₂ i₁ : ℤ)) •
          (dirVec (walkDirs d₀ bs i₁.castSucc) - dirVec (walkDirs d₀ bs i₁.succ)) +
        ((ts₁ i₂ : ℤ) - (ts₂ i₂ : ℤ)) •
          (dirVec (walkDirs d₀ bs i₂.castSucc) - dirVec (walkDirs d₀ bs i₂.succ)) = (0, 0) := by
      rw [← hsub_sum]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin k)))]
      · rw [Finset.sum_pair hi12]
      · intro r _ hrnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
        rw [hother_eq r hrnot.1 hrnot.2, sub_self, zero_smul]
    have hd_i1_succ : walkDirs d₀ bs i₁.succ = turnDir (walkDirs d₀ bs i₁.castSucc) (bs i₁) :=
      walkDirs_succ d₀ bs i₁
    have hd_i2_cast : walkDirs d₀ bs i₂.castSucc = walkDirs d₀ bs i₁.succ := rfl
    have hd_i2_succ : walkDirs d₀ bs i₂.succ = negDir (walkDirs d₀ bs i₁.castSucc) := huturn
    rw [hd_i2_cast, hd_i1_succ, hd_i2_succ] at htwo
    obtain ⟨h01, h02⟩ := uturn_linear_indep (walkDirs d₀ bs i₁.castSucc) (bs i₁) htwo
    have heq_i1 : ts₁ i₁ = ts₂ i₁ := by omega
    have heq_i2 : ts₁ i₂ = ts₂ i₂ := by omega
    have hm11 : ts₁ i₁ ∈ T₁ := Finset.orderEmbOfFin_mem T₁ hcard₁ i₁
    have hm12 : ts₁ i₂ ∈ T₁.erase (ts₁ i₁) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hi12 ((T₁.orderEmbOfFin hcard₁).injective h.symm),
        Finset.orderEmbOfFin_mem T₁ hcard₁ i₂⟩
    have hm21 : ts₂ i₁ ∈ T₂ := Finset.orderEmbOfFin_mem T₂ hcard₂ i₁
    have hm22 : ts₂ i₂ ∈ T₂.erase (ts₂ i₁) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hi12 ((T₂.orderEmbOfFin hcard₂).injective h.symm),
        Finset.orderEmbOfFin_mem T₂ hcard₂ i₂⟩
    have hfeq' : (T₁.erase (ts₁ i₁)).erase (ts₁ i₂) = (T₂.erase (ts₂ i₁)).erase (ts₂ i₂) := hfeq
    rw [← Finset.insert_erase hm11, ← Finset.insert_erase hm12,
      ← Finset.insert_erase hm21, ← Finset.insert_erase hm22, hfeq', heq_i1, heq_i2]
  calc
    #S ≤ #((Finset.Ico 1 n).powersetCard (k - 2)) := Finset.card_le_card_of_injOn f hmaps hinj
    _ = Nat.choose #(Finset.Ico 1 n) (k - 2) := Finset.card_powersetCard _ _
    _ = Nat.choose (n - 1) (k - 2) := by rw [Nat.card_Ico]
    _ ≤ Nat.choose n (k - 2) := Nat.choose_le_choose _ (Nat.sub_le n 1)

private lemma l1Dist_add_smul_dirVec_le (x₀ v : ℤ × ℤ) (m : ℕ) (d : Fin 4) :
    l1Dist x₀ (v + (m : ℤ) • dirVec d) ≤ l1Dist x₀ v + m := by
  rw [l1Dist, l1Dist]
  fin_cases d <;> simp [dirVec] <;> omega

private lemma l1Dist_walkEnd_le {k : ℕ} (x₀ : ℤ × ℤ) (n : ℕ) (d₀ : Fin 4)
    (ts : Fin k → ℕ) (bs : Fin k → Bool)
    (hmono : ∀ j : Fin (k + 1), walkIdx n ts j.castSucc ≤ walkIdx n ts j.succ) :
    l1Dist x₀ (walkEnd x₀ n d₀ ts bs) ≤ n := by
  suffices ∀ m (hm : m ≤ k + 1),
      l1Dist x₀ (walkVerts x₀ n d₀ ts bs ⟨m, by omega⟩) ≤ walkIdx n ts ⟨m, by omega⟩ by
    have h := this (k + 1) le_rfl
    have hidx : walkIdx n ts ⟨k + 1, by omega⟩ = n := by simp [walkIdx]
    simpa [walkEnd, Fin.last, hidx] using h
  intro m hm
  induction m with
  | zero =>
    change l1Dist x₀ x₀ ≤ 0
    simp [l1Dist]
  | succ m ih =>
    have hstep : walkVerts x₀ n d₀ ts bs ⟨m + 1, by omega⟩ =
        walkVerts x₀ n d₀ ts bs ⟨m, by omega⟩ +
          ((walkIdx n ts ⟨m + 1, by omega⟩ - walkIdx n ts ⟨m, by omega⟩ : ℕ) : ℤ) •
            dirVec (walkDirs d₀ bs ⟨m, by omega⟩) := rfl
    rw [hstep]
    have h1 := l1Dist_add_smul_dirVec_le x₀ (walkVerts x₀ n d₀ ts bs ⟨m, by omega⟩)
      (walkIdx n ts ⟨m + 1, by omega⟩ - walkIdx n ts ⟨m, by omega⟩) (walkDirs d₀ bs ⟨m, by omega⟩)
    have h2 := ih (by omega)
    have hle : walkIdx n ts ⟨m, by omega⟩ ≤ walkIdx n ts ⟨m + 1, by omega⟩ := hmono ⟨m, by omega⟩
    omega

end TurnCodedWalks

/-! ### 3. Walk-code enumeration, unit-path encoding, and turn-weight sum bounds -/

section WalkCodesAndWeights

/-- Finite set of all turn-coded walks `(n, d₀, T, B)` of length `n ≤ N` with turn indices
`T ⊆ Finset.Ico 1 n` and turn-direction bits encoded by `B ⊆ T`. -/
noncomputable def allWalkCodes (N : ℕ) : Finset (ℕ × Fin 4 × Finset ℕ × Finset ℕ) := by
  classical
  exact (Finset.range (N + 1)).biUnion fun n ↦
    (Finset.univ : Finset (Fin 4)).biUnion fun d₀ ↦
      (Finset.Ico 1 n).powerset.biUnion fun T ↦
        T.powerset.image fun B ↦ (n, d₀, T, B)

theorem mem_allWalkCodes {N : ℕ} {c : ℕ × Fin 4 × Finset ℕ × Finset ℕ} :
    c ∈ allWalkCodes N ↔ c.1 ≤ N ∧ c.2.2.1 ⊆ Finset.Ico 1 c.1 ∧ c.2.2.2 ⊆ c.2.2.1 := by
  classical
  rcases c with ⟨n, d₀, T, B⟩
  simp only [allWalkCodes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and,
    Finset.mem_powerset, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨n', hn', d', T', hT', B', hB', rfl, rfl, rfl, rfl⟩
    exact ⟨by omega, hT', hB'⟩
  · rintro ⟨hn, hT, hB⟩
    exact ⟨n, by omega, d₀, T, hT, B, hB, rfl, rfl, rfl, rfl⟩

private noncomputable def walkCodeBools (T B : Finset ℕ) : Fin #T → Bool := by
  classical
  exact fun r ↦ decide (sortedTurns T rfl r ∈ B)

/-- Endpoint of the turn-coded walk `c` starting at `x₀`. -/
noncomputable def codeEnd (x₀ : ℤ × ℤ) (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) : ℤ × ℤ :=
  walkEnd x₀ c.1 c.2.1 (sortedTurns c.2.2.1 rfl) (walkCodeBools c.2.2.1 c.2.2.2)

/-- Ordered list of interior turn vertices of the turn-coded walk `c` starting at `x₀`. -/
noncomputable def codeTurnVerts (x₀ : ℤ × ℤ) (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) :
    List (ℤ × ℤ) :=
  walkTurnVerts x₀ c.1 c.2.1 (sortedTurns c.2.2.1 rfl) (walkCodeBools c.2.2.1 c.2.2.2)

@[simp] theorem codeTurnVerts_length (x₀ : ℤ × ℤ) (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) :
    (codeTurnVerts x₀ c).length = #c.2.2.1 := by
  simp [codeTurnVerts, walkTurnVerts]

/-- Target neighborhoods for the `#T` interior turn black sites of a suffix walk starting at `z`
with walk code `c`. -/
noncomputable def suffixTargets (ρ : ℕ) (z : ℤ × ℤ) (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) :
    List (Finset (ℤ × ℤ)) :=
  (codeTurnVerts z c).map (crossNhd (2 * ρ))

theorem suffixTargets_def (ρ : ℕ) (z : ℤ × ℤ) (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) :
    suffixTargets ρ z c = (codeTurnVerts z c).map (crossNhd (2 * ρ)) := by rfl

/-- Finite set of suffix walk codes of length `1 ≤ n ≤ N` with at least one turn connecting `z` to
`w`. -/
noncomputable def suffixCodes (N : ℕ) (z w : ℤ × ℤ) :
    Finset (ℕ × Fin 4 × Finset ℕ × Finset ℕ) := by
  classical
  exact (allWalkCodes N).filter fun c ↦ 1 ≤ c.1 ∧ 1 ≤ #c.2.2.1 ∧ codeEnd z c = w

theorem mem_suffixCodes {N : ℕ} {z w : ℤ × ℤ} {c : ℕ × Fin 4 × Finset ℕ × Finset ℕ} :
    c ∈ suffixCodes N z w ↔ c ∈ allWalkCodes N ∧ 1 ≤ c.1 ∧ 1 ≤ #c.2.2.1 ∧ codeEnd z c = w := by
  classical
  simp [suffixCodes]

private lemma stepHoriz_add_dirVec_iff (u : ℤ × ℤ) (d : Fin 4) :
    StepHoriz u (u + dirVec d) ↔ isHorizDir d = true := by
  rw [stepHoriz_def]
  fin_cases d <;> simp [dirVec, isHorizDir]

private lemma stepVert_add_dirVec_iff (u : ℤ × ℤ) (d : Fin 4) :
    StepVert u (u + dirVec d) ↔ isHorizDir d = false := by
  rw [stepVert_def]
  fin_cases d <;> simp [dirVec, isHorizDir]

/-- Every unit-step reversal-free lattice path `q` of length `≤ N` is faithfully encoded by a walk
code `c ∈ allWalkCodes N` whose `codeEnd` matches `q.getLast` and whose `codeTurnVerts` lists the
turn vertices of `q` in strictly increasing index order. -/
theorem exists_walkCode_of_unit_path {N : ℕ} {q : List (ℤ × ℤ)} (hq : q ≠ [])
    (hstep : ∀ k (hk : k + 1 < q.length), IsUnitStep (q[k]'(by omega)) (q[k + 1]'hk))
    (hnorev : HasNoReversal q) (hlen : q.length - 1 ≤ N) :
    ∃ c ∈ allWalkCodes N, c.1 = q.length - 1 ∧
      codeEnd (q.head hq) c = q.getLast hq ∧
      ∃ tIdx : List ℕ, tIdx.Nodup ∧
        (∀ i, IsTurnAt q i ↔ i ∈ tIdx) ∧
        ∃ htlen : tIdx.length = (codeTurnVerts (q.head hq) c).length,
          ∀ (j : ℕ) (hj : j < tIdx.length),
            ∃ hqlt : tIdx[j]'hj < q.length,
              (codeTurnVerts (q.head hq) c)[j]'(htlen ▸ hj) = q[tIdx[j]'hj]'hqlt := by
  classical
  set n := q.length - 1 with hn_def
  have hqlen_pos : 0 < q.length := List.length_pos_of_ne_nil hq
  by_cases hn0 : n = 0
  · have hq1 : q.length = 1 := by omega
    refine ⟨(0, ⟨0, by omega⟩, ∅, ∅), mem_allWalkCodes.mpr ⟨by omega, by simp, by simp⟩,
      hn0.symm, ?_, [], List.nodup_nil, ?_, ?_, fun j hj ↦ by simp at hj⟩
    · change walkVerts (q.head hq) 0 ⟨0, by omega⟩ _ _ (Fin.last 1) = q.getLast hq
      have hhead : q.head hq = q[0]'hqlen_pos := List.head_eq_getElem_zero hq
      have hlast : q.getLast hq = q[0]'hqlen_pos := by
        rw [List.getLast_eq_getElem]
        simp [hq1]
      have hv : walkVerts (q.head hq) 0 ⟨0, by omega⟩ (sortedTurns ∅ rfl)
          (walkCodeBools ∅ ∅) ⟨1, by omega⟩ = q.head hq := by
        change q.head hq + ((walkIdx 0 (sortedTurns ∅ rfl) ⟨1, by omega⟩ -
          walkIdx 0 (sortedTurns ∅ rfl) ⟨0, by omega⟩ : ℕ) : ℤ) • _ = q.head hq
        simp [walkIdx]
      simpa [hhead, hlast] using hv
    · intro i
      simp only [List.not_mem_nil, iff_false]
      rw [isTurnAt_def]
      rintro ⟨h1, h2, _⟩; omega
    · simp [codeTurnVerts, walkTurnVerts]
  · have hn_pos : 1 ≤ n := by omega
    let dir : ℕ → Fin 4 := fun m ↦
      if hm : m + 1 < q.length then
        Classical.choose (exists_dirVec_of_unitStep (hstep m hm))
      else ⟨0, by omega⟩
    have hdir_spec : ∀ m (hm : m + 1 < q.length),
        q[m + 1]'hm = q[m]'(by omega) + dirVec (dir m) := fun m hm ↦ by
      simp only [dir, hm, ↓reduceDIte]
      exact Classical.choose_spec (exists_dirVec_of_unitStep (hstep m hm))
    have hturn_iff : ∀ i (h1 : 1 ≤ i) (h2 : i + 1 < q.length),
        IsTurnAt q i ↔ isHorizDir (dir (i - 1)) ≠ isHorizDir (dir i) := by
      intro i h1 h2
      have hqi : q[i]'(by omega) = q[i - 1]'(by omega) + dirVec (dir (i - 1)) := by
        simpa [show i - 1 + 1 = i by omega] using hdir_spec (i - 1) (by omega)
      have hqi1 : q[i + 1]'h2 = q[i]'(by omega) + dirVec (dir i) := hdir_spec i h2
      rw [isTurnAt_def]
      constructor
      · rintro ⟨_, _, ⟨hh, hv⟩ | ⟨hv, hh⟩⟩
        · rw [hqi, stepHoriz_add_dirVec_iff] at hh
          rw [hqi1, stepVert_add_dirVec_iff] at hv
          simp [hh, hv]
        · rw [hqi, stepVert_add_dirVec_iff] at hv
          rw [hqi1, stepHoriz_add_dirVec_iff] at hh
          simp [hh, hv]
      · intro hne
        refine ⟨h1, h2, ?_⟩
        cases h1b : isHorizDir (dir (i - 1)) <;> cases h2b : isHorizDir (dir i)
        · exact (hne (h1b.trans h2b.symm)).elim
        · exact Or.inr ⟨hqi ▸ (stepVert_add_dirVec_iff _ _).mpr h1b,
            hqi1 ▸ (stepHoriz_add_dirVec_iff _ _).mpr h2b⟩
        · exact Or.inl ⟨hqi ▸ (stepHoriz_add_dirVec_iff _ _).mpr h1b,
            hqi1 ▸ (stepVert_add_dirVec_iff _ _).mpr h2b⟩
        · exact (hne (h1b.trans h2b.symm)).elim
    have hdir_eq_of_not_turn : ∀ i (h1 : 1 ≤ i) (h2 : i + 1 < q.length),
        ¬ IsTurnAt q i → dir i = dir (i - 1) := by
      intro i h1 h2 hnt
      have hax : isHorizDir (dir (i - 1)) = isHorizDir (dir i) :=
        by_contra fun hne ↦ hnt ((hturn_iff i h1 h2).mpr hne)
      rcases dir_eq_or_negDir_of_same_axis hax with heq | hneg
      · exact heq
      · exfalso
        have hqi : q[i]'(by omega) = q[i - 1]'(by omega) + dirVec (dir (i - 1)) := by
          simpa [show i - 1 + 1 = i by omega] using hdir_spec (i - 1) (by omega)
        have hqi1 : q[i + 1]'h2 = q[i]'(by omega) + dirVec (dir i) := hdir_spec i h2
        have hrev : q[i - 1]'(by omega) = q[i + 1]'h2 := by
          rw [hqi1, hqi, hneg, dirVec_negDir]; abel
        exact (hasNoReversal_def q).mp hnorev i h1 h2 hrev
    let T : Finset ℕ := (Finset.Ico 1 n).filter fun i ↦ IsTurnAt q i
    let k : ℕ := #T
    let ts : Fin k → ℕ := sortedTurns T rfl
    have hTsub : T ⊆ Finset.Ico 1 n := Finset.filter_subset _ _
    have hts_turn : ∀ r : Fin k, IsTurnAt q (ts r) := fun r ↦
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T rfl r)).2
    have hts_mem_Ico : ∀ r : Fin k, 1 ≤ ts r ∧ ts r < n := fun r ↦
      Finset.mem_Ico.mp (hTsub (Finset.orderEmbOfFin_mem T rfl r))
    have hturn_bool : ∀ r : Fin k, ∃ b : Bool, dir (ts r) = turnDir (dir (ts r - 1)) b := by
      intro r
      have ⟨h1, h2⟩ := hts_mem_Ico r
      exact exists_turnDir_of_ne_axis ((hturn_iff (ts r) h1 (by omega)).mp (hts_turn r))
    let bfun : Fin k → Bool := fun r ↦ Classical.choose (hturn_bool r)
    have hbfun : ∀ r : Fin k, dir (ts r) = turnDir (dir (ts r - 1)) (bfun r) := fun r ↦
      Classical.choose_spec (hturn_bool r)
    let B : Finset ℕ := (Finset.univ.filter fun r : Fin k ↦ bfun r = true).image ts
    have hBsub : B ⊆ T := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨r, _, rfl⟩ := hx
      exact Finset.orderEmbOfFin_mem T rfl r
    have hbs_eq : walkCodeBools T B = bfun := by
      funext r
      simp only [walkCodeBools, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have hinj : Function.Injective ts := (T.orderEmbOfFin rfl).injective
      cases hbr : bfun r
      · rw [decide_eq_false_iff_not]
        rintro ⟨r', hr', heq⟩
        have := hinj heq; subst this; rw [hbr] at hr'; simp at hr'
      · rw [decide_eq_true_iff]
        exact ⟨r, hbr, rfl⟩
    have hno_turn_between : ∀ (j : Fin (k + 1)) (m : ℕ),
        walkIdx n ts j.castSucc < m → m < walkIdx n ts j.succ → ¬ IsTurnAt q m := by
      intro ⟨j, hj⟩ m hlo hhi htm
      have hm_mem : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, htm⟩
      · have hrange : m ∈ Set.range (T.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hm_mem
        obtain ⟨r, hr⟩ := hrange
        have hr_eq : ts r = m := hr
        cases j with
        | zero =>
          by_cases hk0 : 0 < k
          · have hhi' : m < ts ⟨0, hk0⟩ := by
              change m < walkIdx n ts ⟨1, by omega⟩ at hhi
              simpa [walkIdx, hk0] using hhi
            have hle : ts ⟨0, hk0⟩ ≤ ts r :=
              (T.orderEmbOfFin rfl).monotone (Nat.zero_le r.val)
            omega
          · have : r.val < k := r.isLt; omega
        | succ j' =>
          have hj'k : j' < k := by omega
          have hlo' : ts ⟨j', hj'k⟩ < ts r := by
            simpa [Fin.castSucc_mk, walkIdx, hj'k, hr_eq] using hlo
          have hlt_idx : j' < r.val := (T.orderEmbOfFin rfl).lt_iff_lt.mp hlo'
          by_cases hj'1 : j' + 1 < k
          · have hhi' : ts r < ts ⟨j' + 1, hj'1⟩ := by
              simpa [Fin.succ_mk, walkIdx, hj'1, hr_eq] using hhi
            have hlt_idx2 : r.val < j' + 1 := (T.orderEmbOfFin rfl).lt_iff_lt.mp hhi'
            omega
          · have := r.isLt; omega
      · have hle_n : walkIdx n ts ⟨j + 1, by omega⟩ ≤ n := by
          by_cases hjk : j < k
          · simp only [walkIdx, hjk, ↓reduceDIte]; exact (hts_mem_Ico ⟨j, hjk⟩).2.le
          · simp [walkIdx, hjk]
        exact lt_of_lt_of_le hhi hle_n
    have hdir_const : ∀ (j : Fin (k + 1)) (m : ℕ),
        walkIdx n ts j.castSucc ≤ m → m < walkIdx n ts j.succ →
        dir m = dir (walkIdx n ts j.castSucc) := by
      intro j m hlo hhi
      have hhi_le_n : walkIdx n ts j.succ ≤ n := by
        rcases j with ⟨j, hj⟩
        by_cases hjk : j < k
        · simp only [Fin.succ_mk, walkIdx, hjk, ↓reduceDIte]; exact (hts_mem_Ico ⟨j, hjk⟩).2.le
        · simp [walkIdx, hjk]
      induction m with
      | zero =>
        have : walkIdx n ts j.castSucc = 0 := by omega
        rw [this]
      | succ m ih =>
        by_cases heq : walkIdx n ts j.castSucc = m + 1
        · rw [heq]
        · have hlo' : walkIdx n ts j.castSucc < m + 1 := by omega
          have hnt : ¬ IsTurnAt q (m + 1) := hno_turn_between j (m + 1) hlo' hhi
          have h1 := hdir_eq_of_not_turn (m + 1) (by omega) (by omega) hnt
          simpa using h1.trans (ih (by omega) (by omega))
    have hdirs_eq : ∀ j : Fin (k + 1),
        walkDirs (dir 0) bfun j = dir (walkIdx n ts j.castSucc) := by
      intro ⟨j, hj⟩
      induction j with
      | zero => rfl
      | succ j' ih =>
        have hj'k : j' < k := by omega
        let r : Fin k := ⟨j', hj'k⟩
        have hstep_d : walkDirs (dir 0) bfun ⟨j' + 1, hj⟩ =
            turnDir (walkDirs (dir 0) bfun ⟨j', by omega⟩) (bfun r) := rfl
        have hidx_r : walkIdx n ts ⟨j' + 1, by omega⟩ = ts r := by simp [walkIdx, hj'k, r]
        have hmono_r : walkIdx n ts ⟨j', by omega⟩ < ts r := by
          cases j' with
          | zero =>
            have h1 := (hts_mem_Ico r).1
            simpa [walkIdx] using (by omega : 0 < ts r)
          | succ j'' =>
            have hj''k : j'' < k := by omega
            simp only [walkIdx, hj''k, ↓reduceDIte]
            exact (T.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def, r])
        have hprev : dir (ts r - 1) = dir (walkIdx n ts (⟨j', by omega⟩ : Fin (k + 1)).castSucc) :=
          hdir_const ⟨j', by omega⟩ (ts r - 1)
            (by simpa [Fin.castSucc_mk] using (by omega : walkIdx n ts ⟨j', by omega⟩ ≤ ts r - 1))
            (by simpa [Fin.succ_mk, hidx_r] using (by omega : ts r - 1 < ts r))
        have hcast_r : walkIdx n ts (⟨j' + 1, hj⟩ : Fin (k + 1)).castSucc = ts r := by
          simpa [Fin.castSucc_mk] using hidx_r
        rw [hstep_d, ih (by omega), ← hprev, ← hbfun r, hcast_r]
    have hverts_eq : ∀ j : Fin (k + 2),
        ∃ hlt : walkIdx n ts j < q.length,
          walkVerts (q.head hq) n (dir 0) ts bfun j = q[walkIdx n ts j]'hlt := by
      intro ⟨j, hj⟩
      induction j with
      | zero =>
        refine ⟨hqlen_pos, ?_⟩
        change q.head hq = q[0]'hqlen_pos
        exact List.head_eq_getElem_zero hq
      | succ j' ih =>
        obtain ⟨hlt_prev, hprev⟩ := ih (by omega)
        have hle_n : walkIdx n ts ⟨j' + 1, hj⟩ ≤ n := by
          by_cases hj'k : j' < k
          · simp only [walkIdx, hj'k, ↓reduceDIte]; exact (hts_mem_Ico ⟨j', hj'k⟩).2.le
          · simp [walkIdx, hj'k]
        refine ⟨by omega, ?_⟩
        have hstep_v : walkVerts (q.head hq) n (dir 0) ts bfun ⟨j' + 1, hj⟩ =
            walkVerts (q.head hq) n (dir 0) ts bfun ⟨j', by omega⟩ +
              ((walkIdx n ts ⟨j' + 1, hj⟩ - walkIdx n ts ⟨j', by omega⟩ : ℕ) : ℤ) •
                dirVec (walkDirs (dir 0) bfun ⟨j', by omega⟩) := rfl
        rw [hstep_v, hprev, hdirs_eq ⟨j', by omega⟩]
        set a := walkIdx n ts ⟨j', by omega⟩
        set b := walkIdx n ts ⟨j' + 1, hj⟩
        have hab : a ≤ b := sortedTurns_mono_walkIdx hTsub rfl ⟨j', by omega⟩
        suffices ∀ d (hd : a + d ≤ b),
            q[a]'hlt_prev + (d : ℤ) • dirVec (dir a) = q[a + d]'(by omega) by
          have h := this (b - a) (by omega)
          simpa [Nat.add_sub_of_le hab] using h
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have hstep_q := hdir_spec (a + d) (by omega)
          have hdir_ad : dir (a + d) = dir a :=
            hdir_const ⟨j', by omega⟩ (a + d)
              (by simp [Fin.castSucc_mk, a])
              (by simpa [Fin.succ_mk, b] using (by omega : a + d < b))
          have h1 := ihd (by omega)
          have hget_eq : q[a + (d + 1)]'(by omega) = q[a + d + 1]'(by omega) := by
            congr 1
          rw [hget_eq, hstep_q, hdir_ad, ← h1]
          push_cast; rw [add_smul, one_smul]; abel
    let c : ℕ × Fin 4 × Finset ℕ × Finset ℕ := (n, dir 0, T, B)
    have hc_mem : c ∈ allWalkCodes N := mem_allWalkCodes.mpr ⟨hlen, hTsub, hBsub⟩
    have hc_end : codeEnd (q.head hq) c = q.getLast hq := by
      simp only [codeEnd, c, hbs_eq, walkEnd]
      obtain ⟨hlt, heq⟩ := hverts_eq (Fin.last (k + 1))
      rw [heq, List.getLast_eq_getElem]
      have hidx : walkIdx n ts (Fin.last (k + 1)) = n := by simp [walkIdx, Fin.last]
      congr 1
    let tIdx : List ℕ := List.ofFn ts
    have htIdx_nd : tIdx.Nodup := List.nodup_ofFn.mpr (T.orderEmbOfFin rfl).injective
    have htIdx_iff : ∀ i, IsTurnAt q i ↔ i ∈ tIdx := by
      intro i
      rw [List.mem_ofFn]
      constructor
      · intro hti
        have ⟨h1, h2, _⟩ := (isTurnAt_def q i).mp hti
        have himem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, by omega⟩, hti⟩
        have hrange : i ∈ Set.range (T.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact himem
        exact hrange
      · rintro ⟨r, rfl⟩
        exact hts_turn r
    have htlen : tIdx.length = (codeTurnVerts (q.head hq) c).length := by
      simp [tIdx, codeTurnVerts_length, c, k]
    refine ⟨c, hc_mem, rfl, hc_end, tIdx, htIdx_nd, htIdx_iff, htlen, fun j hj ↦ ?_⟩
    have hjk : j < k := by simpa [tIdx] using hj
    have hget_tIdx : tIdx[j]'hj = ts ⟨j, hjk⟩ := by simp [tIdx]
    have hget_vert : (codeTurnVerts (q.head hq) c)[j]'(htlen ▸ hj) =
        walkVerts (q.head hq) n (dir 0) ts bfun ⟨j + 1, by omega⟩ := by
      simp [codeTurnVerts, walkTurnVerts, c, hbs_eq, ts]
    obtain ⟨hlt, hveq⟩ := hverts_eq ⟨j + 1, by omega⟩
    have hidx_j : walkIdx n ts ⟨j + 1, by omega⟩ = ts ⟨j, hjk⟩ := by simp [walkIdx, hjk]
    refine ⟨by omega, ?_⟩
    rw [hget_vert, hveq]
    congr 1
    exact hidx_j.trans hget_tIdx.symm

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith

/-- Weighted sum bound over all turn-coded walks of length `≤ N`. -/
theorem sum_allWalkCodes_le (N : ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ n k, 0 ≤ g n k) :
    ∑ c ∈ allWalkCodes N, g c.1 #c.2.2.1 ≤
      ∑ n ∈ Finset.range (N + 1),
        4 * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 : ℝ) ^ k * g n k := by
  classical
  have h1 : ∑ c ∈ allWalkCodes N, g c.1 #c.2.2.1 ≤
      ∑ n ∈ Finset.range (N + 1),
        ∑ d₀ : Fin 4,
          ∑ T ∈ (Finset.Ico 1 n).powerset,
            ∑ B ∈ T.powerset, g n #T := by
    refine le_trans (sum_biUnion_le_of_nonneg fun c ↦ hg c.1 #c.2.2.1)
      (Finset.sum_le_sum fun n _ ↦ ?_)
    refine le_trans (sum_biUnion_le_of_nonneg fun c ↦ hg c.1 #c.2.2.1)
      (Finset.sum_le_sum fun d₀ _ ↦ ?_)
    refine le_trans (sum_biUnion_le_of_nonneg fun c ↦ hg c.1 #c.2.2.1)
      (Finset.sum_le_sum fun T _ ↦ ?_)
    exact Finset.sum_image_le_of_nonneg (fun c _ ↦ hg c.1 #c.2.2.1)
  refine h1.trans (Finset.sum_le_sum fun n _ ↦ ?_)
  have hinner : ∀ d₀ : Fin 4,
      ∑ T ∈ (Finset.Ico 1 n).powerset, ∑ B ∈ T.powerset, g n #T ≤
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 : ℝ) ^ k * g n k := by
    intro _
    have hpow : ∀ T ∈ (Finset.Ico 1 n).powerset,
        ∑ _B ∈ T.powerset, g n #T = (2 : ℝ) ^ #T * g n #T := fun T _ ↦ by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hpow]
    have hmaps : ∀ T ∈ (Finset.Ico 1 n).powerset, #T ∈ Finset.range (n + 1) := fun T hT ↦ by
      rw [Finset.mem_range]
      have hcard := Finset.card_le_card (Finset.mem_powerset.mp hT)
      rw [Nat.card_Ico] at hcard; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hfilt : (Finset.Ico 1 n).powerset.filter (fun T ↦ #T = k) =
        (Finset.Ico 1 n).powersetCard k := by
      ext T; simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hconst : ∑ T ∈ (Finset.Ico 1 n).powersetCard k, (2 : ℝ) ^ #T * g n #T =
        (#((Finset.Ico 1 n).powersetCard k) : ℝ) * ((2 : ℝ) ^ k * g n k) := by
      rw [Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst, Finset.card_powersetCard, Nat.card_Ico, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose k (Nat.sub_le n 1)))
        (by positivity)) (hg n k)
  calc
    ∑ d₀ : Fin 4, ∑ T ∈ (Finset.Ico 1 n).powerset, ∑ B ∈ T.powerset, g n #T
      ≤ ∑ _d₀ : Fin 4, ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (2 : ℝ) ^ k * g n k := Finset.sum_le_sum fun d₀ _ ↦ hinner d₀
    _ = 4 * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 : ℝ) ^ k * g n k := by
        simp

private lemma suffixTargets_weight_le (ρ : ℕ) (z : ℤ × ℤ)
    (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) (p : unitInterval) :
    ((suffixTargets ρ z c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod ≤
      ((8 * (ρ : ℝ) + 2) * (p : ℝ)) ^ #c.2.2.1 := by
  rw [suffixTargets_def, List.map_map]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hbound : ∀ L : List (ℤ × ℤ),
      (L.map fun v ↦ (#(crossNhd (2 * ρ) v) : ℝ) * (p : ℝ)).prod ≤
        ((8 * (ρ : ℝ) + 2) * (p : ℝ)) ^ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons v L ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      have hcard : (#(crossNhd (2 * ρ) v) : ℝ) ≤ 8 * (ρ : ℝ) + 2 := by
        have h := card_crossNhd_le (2 * ρ) v
        exact_mod_cast (by omega : #(crossNhd (2 * ρ) v) ≤ 8 * ρ + 2)
      have hv : (#(crossNhd (2 * ρ) v) : ℝ) * (p : ℝ) ≤ (8 * (ρ : ℝ) + 2) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hcard hp
      exact mul_le_mul hv ih (List.prod_nonneg fun x hx ↦ by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; positivity) (by positivity)
  simpa [Function.comp_def, codeTurnVerts_length] using hbound (codeTurnVerts z c)

private noncomputable def suffixMkCode (n : ℕ) (d₀ : Fin 4) (k : ℕ) (bs : Fin k → Bool)
    (T : Finset ℕ) : ℕ × Fin 4 × Finset ℕ × Finset ℕ := by
  classical
  exact (n, d₀, T, if hT : #T = k then
    (Finset.univ.filter fun r : Fin k ↦ bs r = true).image (sortedTurns T hT) else ∅)

private noncomputable def suffixValidT (z w : ℤ × ℤ) (n : ℕ) (d₀ : Fin 4) (k : ℕ)
    (bs : Fin k → Bool) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.Ico 1 n).powersetCard k).filter fun T ↦
    if hT : #T = k then walkEnd z n d₀ (sortedTurns T hT) bs = w else False

private noncomputable def suffixLayer (z w : ℤ × ℤ) (n : ℕ) :
    Finset (ℕ × Fin 4 × Finset ℕ × Finset ℕ) := by
  classical
  exact (Finset.univ : Finset (Fin 4)).biUnion fun d₀ ↦
    (Finset.Icc 1 n).biUnion fun k ↦
      (Finset.univ : Finset (Fin k → Bool)).biUnion fun bs ↦
        (suffixValidT z w n d₀ k bs).image (suffixMkCode n d₀ k bs)

private lemma sum_suffixLayer_le (z w : ℤ × ℤ) (n : ℕ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ∑ c ∈ suffixLayer z w n, r₀ ^ #c.2.2.1 ≤
      ∑ d₀ : Fin 4, ∑ k ∈ Finset.Icc 1 n, ∑ bs : Fin k → Bool,
        (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k := by
  classical
  refine le_trans (sum_biUnion_le_of_nonneg fun _ ↦ by positivity)
    (Finset.sum_le_sum fun d₀ _ ↦ ?_)
  refine le_trans (sum_biUnion_le_of_nonneg fun _ ↦ by positivity)
    (Finset.sum_le_sum fun k _ ↦ ?_)
  refine le_trans (sum_biUnion_le_of_nonneg fun _ ↦ by positivity)
    (Finset.sum_le_sum fun bs _ ↦ ?_)
  refine (Finset.sum_image_le_of_nonneg (fun _ _ ↦ by positivity)).trans_eq ?_
  have hconst : ∑ T ∈ suffixValidT z w n d₀ k bs, r₀ ^ #(suffixMkCode n d₀ k bs T).2.2.1 =
      ∑ _T ∈ suffixValidT z w n d₀ k bs, r₀ ^ k := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hcard : #T = k :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    simp [suffixMkCode, hcard]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

private lemma sum_suffixLayer_geodesic_le (z w : ℤ × ℤ) (n : ℕ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ∑ c ∈ suffixLayer z w n, r₀ ^ #c.2.2.1 ≤
      4 * (2 * r₀) * Real.exp ((n : ℝ) * (2 * r₀)) := by
  classical
  set Q : ℝ := 2 * r₀
  have hQ : 0 ≤ Q := by positivity
  have hd_le : ∀ d₀ : Fin 4,
      ∑ k ∈ Finset.Icc 1 n, ∑ bs : Fin k → Bool,
          (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k ≤
        Q * Real.exp ((n : ℝ) * Q) := by
    intro d₀
    have hk_le : ∀ k ∈ Finset.Icc 1 n,
        ∑ bs : Fin k → Bool, (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k ≤
          Q * ((Nat.choose n (k - 1) : ℝ) * Q ^ (k - 1)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hbs : ∀ bs : Fin k → Bool,
          (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k ≤
            (Nat.choose n (k - 1) : ℝ) * r₀ ^ k := fun bs ↦
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_geodesic_turns_le z w n k hk1 d₀ bs)) (by positivity)
      have hQpow : Q ^ k = Q * Q ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      calc
        ∑ bs : Fin k → Bool, (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k
          ≤ ∑ _bs : Fin k → Bool, (Nat.choose n (k - 1) : ℝ) * r₀ ^ k :=
              Finset.sum_le_sum fun bs _ ↦ hbs bs
        _ = (2 : ℝ) ^ k * ((Nat.choose n (k - 1) : ℝ) * r₀ ^ k) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = (Nat.choose n (k - 1) : ℝ) * Q ^ k := by
            rw [show Q ^ k = (2 : ℝ) ^ k * r₀ ^ k by rw [← mul_pow]]; ring
        _ = Q * ((Nat.choose n (k - 1) : ℝ) * Q ^ (k - 1)) := by rw [hQpow]; ring
    have hsum_k : ∑ k ∈ Finset.Icc 1 n, Q * ((Nat.choose n (k - 1) : ℝ) * Q ^ (k - 1)) ≤
        Q * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * Q ^ j := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hQ
      have himg : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, h⟩ ↦ by omega⟩
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      simp only [Nat.add_sub_cancel]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
        (fun _ _ _ ↦ by positivity)
    calc
      ∑ k ∈ Finset.Icc 1 n, ∑ bs : Fin k → Bool,
          (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k
        ≤ ∑ k ∈ Finset.Icc 1 n, Q * ((Nat.choose n (k - 1) : ℝ) * Q ^ (k - 1)) :=
            Finset.sum_le_sum hk_le
      _ ≤ Q * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * Q ^ j := hsum_k
      _ ≤ Q * Real.exp ((n : ℝ) * Q) :=
          mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le_exp n hQ) hQ
  calc
    ∑ c ∈ suffixLayer z w n, r₀ ^ #c.2.2.1
      ≤ ∑ _d₀ : Fin 4, Q * Real.exp ((n : ℝ) * Q) :=
          (sum_suffixLayer_le z w n hr₀).trans (Finset.sum_le_sum fun d₀ _ ↦ hd_le d₀)
    _ = 4 * Q * Real.exp ((n : ℝ) * Q) := by simp [mul_assoc]

private lemma sum_suffixLayer_detour_le (z w : ℤ × ℤ) (n : ℕ) (hnlt : l1Dist z w < n)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ∑ c ∈ suffixLayer z w n, r₀ ^ #c.2.2.1 ≤
      4 * (2 * r₀) ^ 2 * Real.exp ((n : ℝ) * (2 * r₀)) := by
  classical
  set Q : ℝ := 2 * r₀
  have hQ : 0 ≤ Q := by positivity
  have hd_le : ∀ d₀ : Fin 4,
      ∑ k ∈ Finset.Icc 1 n, ∑ bs : Fin k → Bool,
          (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k ≤
        Q ^ 2 * Real.exp ((n : ℝ) * Q) := by
    intro d₀
    have hk_le : ∀ k ∈ Finset.Icc 1 n,
        ∑ bs : Fin k → Bool, (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k ≤
          if 2 ≤ k then Q ^ 2 * ((Nat.choose n (k - 2) : ℝ) * Q ^ (k - 2)) else 0 := by
      intro k _
      by_cases hk2 : 2 ≤ k
      · simp only [hk2, ↓reduceIte]
        have hbs : ∀ bs : Fin k → Bool,
            (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k ≤
              (Nat.choose n (k - 2) : ℝ) * r₀ ^ k := by
          intro bs
          by_cases hne : (suffixValidT z w n d₀ k bs).Nonempty
          · obtain ⟨T₀, hT₀⟩ := hne
            simp only [suffixValidT, Finset.mem_filter, Finset.mem_powersetCard] at hT₀
            obtain ⟨⟨hsub₀, hcard₀⟩, hend₀⟩ := hT₀
            simp only [hcard₀, ↓reduceDIte] at hend₀
            obtain ⟨_, r₁, huturn⟩ := exists_uturn_of_l1Dist_lt z n d₀
              (sortedTurns T₀ hcard₀) bs (sortedTurns_mono_walkIdx hsub₀ hcard₀)
              (hend₀.symm ▸ hnlt)
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_uturn_turns_le z w n k hk2 d₀ bs r₁ huturn))
              (by positivity)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
            simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
            positivity
        have hQpow : Q ^ k = Q ^ 2 * Q ^ (k - 2) := by
          rw [← pow_add, show 2 + (k - 2) = k by omega]
        calc
          ∑ bs : Fin k → Bool, (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k
            ≤ ∑ _bs : Fin k → Bool, (Nat.choose n (k - 2) : ℝ) * r₀ ^ k :=
                Finset.sum_le_sum fun bs _ ↦ hbs bs
          _ = (2 : ℝ) ^ k * ((Nat.choose n (k - 2) : ℝ) * r₀ ^ k) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          _ = (Nat.choose n (k - 2) : ℝ) * Q ^ k := by
              rw [show Q ^ k = (2 : ℝ) ^ k * r₀ ^ k by rw [← mul_pow]]; ring
          _ = Q ^ 2 * ((Nat.choose n (k - 2) : ℝ) * Q ^ (k - 2)) := by rw [hQpow]; ring
      · simp only [hk2, ↓reduceIte]
        have hempty : ∀ bs : Fin k → Bool, suffixValidT z w n d₀ k bs = ∅ := fun bs ↦ by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro T hT
          simp only [suffixValidT, Finset.mem_filter, Finset.mem_powersetCard] at hT
          obtain ⟨⟨hsubT, hcardT⟩, hendT⟩ := hT
          simp only [hcardT, ↓reduceDIte] at hendT
          have ⟨h2k, _⟩ := exists_uturn_of_l1Dist_lt z n d₀ (sortedTurns T hcardT) bs
            (sortedTurns_mono_walkIdx hsubT hcardT) (hendT.symm ▸ hnlt)
          omega
        simp [hempty]
    have hsum_k : ∑ k ∈ Finset.Icc 1 n,
        (if 2 ≤ k then Q ^ 2 * ((Nat.choose n (k - 2) : ℝ) * Q ^ (k - 2)) else 0) ≤
        Q ^ 2 * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * Q ^ j := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hfilt : (Finset.Icc 1 n).filter (fun k ↦ 2 ≤ k) =
          (Finset.range (n - 1)).image (· + 2) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨k - 2, by omega, by omega⟩, fun ⟨j, hj, h⟩ ↦ by omega⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      simp only [Nat.add_sub_cancel]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ ↦ by positivity)
    calc
      ∑ k ∈ Finset.Icc 1 n, ∑ bs : Fin k → Bool,
          (#(suffixValidT z w n d₀ k bs) : ℝ) * r₀ ^ k
        ≤ ∑ k ∈ Finset.Icc 1 n,
            (if 2 ≤ k then Q ^ 2 * ((Nat.choose n (k - 2) : ℝ) * Q ^ (k - 2)) else 0) :=
            Finset.sum_le_sum hk_le
      _ ≤ Q ^ 2 * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * Q ^ j := hsum_k
      _ ≤ Q ^ 2 * Real.exp ((n : ℝ) * Q) :=
          mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le_exp n hQ) (by positivity)
  calc
    ∑ c ∈ suffixLayer z w n, r₀ ^ #c.2.2.1
      ≤ ∑ _d₀ : Fin 4, Q ^ 2 * Real.exp ((n : ℝ) * Q) :=
          (sum_suffixLayer_le z w n hr₀).trans (Finset.sum_le_sum fun d₀ _ ↦ hd_le d₀)
    _ = 4 * Q ^ 2 * Real.exp ((n : ℝ) * Q) := by simp [mul_assoc]

private lemma sum_suffixLayer_short_le (z w : ℤ × ℤ) (n : ℕ) (hlt : n < l1Dist z w)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ∑ c ∈ suffixLayer z w n, r₀ ^ #c.2.2.1 ≤ 0 := by
  classical
  have hempty : ∀ d₀ k bs, suffixValidT z w n d₀ k bs = ∅ := fun d₀ k bs ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hT
    simp only [suffixValidT, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨hsubT, hcardT⟩, hendT⟩ := hT
    simp only [hcardT, ↓reduceDIte] at hendT
    have hle := l1Dist_walkEnd_le z n d₀ (sortedTurns T hcardT) bs
      (sortedTurns_mono_walkIdx hsubT hcardT)
    rw [hendT] at hle; omega
  refine (sum_suffixLayer_le z w n hr₀).trans_eq ?_
  simp [hempty]

/-- Step 4 suffix-walk weight bound over all suffix codes connecting `z` to `w` of length
`1 ≤ n ≤ N` with at least one turn, separating Manhattan geodesics (`n = l1Dist z w`) from
detours (`l1Dist z w < n`). -/
theorem sum_suffixTargets_weight_le (ρ N : ℕ) (z w : ℤ × ℤ) (p : unitInterval) :
    ∑ c ∈ suffixCodes N z w, ((suffixTargets ρ z c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod ≤
      4 * (2 * (8 * (ρ : ℝ) + 2) * (p : ℝ) +
          ((N : ℝ) + 1) * (2 * (8 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2) *
        Real.exp ((N : ℝ) * (2 * (8 * (ρ : ℝ) + 2) * (p : ℝ))) := by
  classical
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  set r₀ : ℝ := (8 * (ρ : ℝ) + 2) * (p : ℝ)
  set Q : ℝ := 2 * r₀
  have hr₀ : 0 ≤ r₀ := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hQ_eq : Q = 2 * (8 * (ρ : ℝ) + 2) * (p : ℝ) := by dsimp only [Q, r₀]; ring
  rw [← hQ_eq]
  have h1 : ∑ c ∈ suffixCodes N z w, ((suffixTargets ρ z c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod ≤
      ∑ c ∈ suffixCodes N z w, r₀ ^ #c.2.2.1 :=
    Finset.sum_le_sum fun c _ ↦ suffixTargets_weight_le ρ z c p
  have hsub : suffixCodes N z w ⊆ (Finset.range (N + 1)).biUnion (suffixLayer z w) := by
    intro c hc
    rw [mem_suffixCodes, mem_allWalkCodes] at hc
    rcases c with ⟨n, d₀, T, B⟩
    obtain ⟨⟨hn, hTsub, hBsub⟩, _, hk1, hend⟩ := hc
    dsimp only at hn hTsub hBsub hk1 hend
    have hk_le : #T ≤ n := by
      have := Finset.card_le_card hTsub; rw [Nat.card_Ico] at this; omega
    refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨d₀, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨#T, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨walkCodeBools T B, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨T, ?_, ?_⟩
    · simp only [suffixValidT, Finset.mem_filter, Finset.mem_powersetCard, hTsub, true_and,
        ↓reduceDIte]
      exact hend
    · simp only [suffixMkCode, ↓reduceDIte, Prod.mk.injEq, true_and]
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, walkCodeBools,
        decide_eq_true_eq]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hxB
        have hxT : x ∈ Set.range (T.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hBsub hxB
        obtain ⟨r, rfl⟩ := hxT
        exact ⟨r, hxB, rfl⟩
  have hsum_layer : ∀ n ∈ Finset.range (N + 1),
      ∑ c ∈ suffixLayer z w n, r₀ ^ #c.2.2.1 ≤
        (if n = l1Dist z w then 4 * Q * Real.exp ((N : ℝ) * Q) else 0) +
          4 * Q ^ 2 * Real.exp ((N : ℝ) * Q) := by
    intro n hn
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by
      have := Finset.mem_range.mp hn; exact_mod_cast (by omega : n ≤ N)
    have hexp : Real.exp ((n : ℝ) * Q) ≤ Real.exp ((N : ℝ) * Q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn_le hQ)
    by_cases hneq : n = l1Dist z w
    · simp only [hneq, ↓reduceIte]
      have hgeo : ∑ c ∈ suffixLayer z w n, r₀ ^ #c.2.2.1 ≤ 4 * Q * Real.exp ((N : ℝ) * Q) := by
        simpa [Q] using (sum_suffixLayer_geodesic_le z w n hr₀).trans
          (mul_le_mul_of_nonneg_left hexp (by positivity))
      rw [hneq] at hgeo
      linarith [show 0 ≤ 4 * Q ^ 2 * Real.exp ((N : ℝ) * Q) by positivity]
    · simp only [hneq, ↓reduceIte, zero_add]
      by_cases hnlt : l1Dist z w < n
      · exact (sum_suffixLayer_detour_le z w n hnlt hr₀).trans
          (mul_le_mul_of_nonneg_left hexp (by positivity))
      · exact (sum_suffixLayer_short_le z w n (by omega) hr₀).trans (by positivity)
  calc
    ∑ c ∈ suffixCodes N z w, ((suffixTargets ρ z c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod
      ≤ ∑ c ∈ suffixCodes N z w, r₀ ^ #c.2.2.1 := h1
    _ ≤ ∑ c ∈ (Finset.range (N + 1)).biUnion (suffixLayer z w), r₀ ^ #c.2.2.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ n ∈ Finset.range (N + 1), ∑ c ∈ suffixLayer z w n, r₀ ^ #c.2.2.1 :=
        sum_biUnion_le_of_nonneg fun _ ↦ by positivity
    _ ≤ ∑ n ∈ Finset.range (N + 1),
          ((if n = l1Dist z w then 4 * Q * Real.exp ((N : ℝ) * Q) else 0) +
            4 * Q ^ 2 * Real.exp ((N : ℝ) * Q)) := Finset.sum_le_sum hsum_layer
    _ = (∑ n ∈ Finset.range (N + 1),
            if n = l1Dist z w then 4 * Q * Real.exp ((N : ℝ) * Q) else 0) +
          ∑ _n ∈ Finset.range (N + 1), 4 * Q ^ 2 * Real.exp ((N : ℝ) * Q) :=
        Finset.sum_add_distrib
    _ ≤ 4 * Q * Real.exp ((N : ℝ) * Q) + ((N : ℝ) + 1) * (4 * Q ^ 2 * Real.exp ((N : ℝ) * Q)) := by
        refine add_le_add ?_ ?_
        · rw [Finset.sum_ite_eq']; split_ifs
          · exact le_rfl
          · positivity
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ = 4 * (Q + ((N : ℝ) + 1) * Q ^ 2) * Real.exp ((N : ℝ) * Q) := by ring

end WalkCodesAndWeights

end Papers.arxiv_2305_04378
