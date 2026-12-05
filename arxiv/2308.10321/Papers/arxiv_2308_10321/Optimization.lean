module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Sonnleitner, "Unlocking Your Bike
   the Easy Way", arXiv:2308.10321 (v1), https://arxiv.org/abs/2308.10321, DOI:
   https://doi.org/10.1080/00029890.2024.2346070. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10321.CostVariation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Optimal Combination-Lock Formula, Lemmas 6–7, Theorem 1, and Backtracking Construction

Formalizes the main optimization analysis from Mathias Sonnleitner, *Unlocking Your Bike the Easy
Way* (`arXiv:2308.10321v1`, Section 2):

- Equivalence between single-step rotation sequences (`IsRotationSeq`) and aggregated interval-move
  lists (`IsFeasibleP1`).
- Reformulations `(P1)` ↔ `(P2)` (`eq:P2`, `eq:P2'`) ↔ `(P3)` (`eq:P3`) ↔ `(P4)` (`eq:P4`).
- Lemma 6 (`lem:k-abs-one`): any optimal `k'` for `(P3)` satisfies `|k'(i)| ≤ 1` for all
  `i ∈ [0, n]`.
- Lemma 7 (`lem:G-positive`, `eq:G-pos-neg`): sign characterization and closed form
  `G(i^+, i^-) = 2(|Δf^{\mathrm{diff}}(i^+)| + |Δf^{\mathrm{diff}}(i^-)| - N)` on `Δ_+ × Δ_-`.
- Greedy pairing optimality (`eq:P-opt`, `eq:gains`) and explicit backtracking construction of an
  optimal interval-move sequence and rotation sequence (`eq:optimal-rep`).
- Theorem 1 (`thm:main`, `eq:formula`) and Remark 8 (equality of the real-relaxed optimum with the
  integer optimum).

## Source correspondence

- `eq:P1`, `eq:P2`, `eq:P2'`, `eq:P3`, `eq:P4` (`UnlockingYourBikeTheEasyWay.tex:101-379`):
  `isFeasibleP1_iff_exists_intComb`, `p2Objective`, `p3Objective`, `cumulPrefix`,
  `fwdDiff_cumulPrefix_of_sum_eq_zero`, `sum_natAbs_add_pairsToK'_eq`.
- `lem:k-abs-one` (`UnlockingYourBikeTheEasyWay.tex:344`): `abs_le_one_of_minimizes_p3`.
- `lem:G-positive`, `eq:G-pos-neg` (`UnlockingYourBikeTheEasyWay.tex:387`):
  `pairGain_neg_of_not_pos_neg`, `pairGain_eq_two_mul_of_pos_neg`.
- `thm:main`, `eq:formula` (`UnlockingYourBikeTheEasyWay.tex:130-421`):
  `optimalFormula_le_moveSeqCost`, `optimalFormula_le_rotation_length`,
  `sInf_feasibleP1_eq_optimalFormula`, `sInf_rotationSeq_eq_optimalFormula`,
  `sInf_feasibleP1_cast_real_eq`.
- Remark at `UnlockingYourBikeTheEasyWay.tex:423`: `optimalFormula_le_realMoveSeqCost`.
- Backtracking optimal solution `eq:optimal-rep` (`UnlockingYourBikeTheEasyWay.tex:429-453`):
  `optimalPairs`, `optimalK'`, `optimalK`, `optimalTargetG`, `optimalIntervalMoves`,
  `optimalRotations`, `isFeasibleP1_optimalIntervalMoves`, `moveSeqCost_optimalIntervalMoves`,
  `isRotationSeq_optimalRotations`, `length_optimalRotations`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2308_10321

public section

/-- Expand an interval-move list `ms` into single `±1` rotations. -/
def movesToRotations {n : ℕ} : List (IntervalMove n) → List (Rotation n)
  | [] => []
  | t :: ts =>
    let step : Rotation n :=
      if 0 ≤ t.coeff then ⟨t.a, t.b, t.hab, 1, Or.inl rfl⟩
      else ⟨t.a, t.b, t.hab, -1, Or.inr rfl⟩
    List.replicate t.coeff.natAbs step ++ movesToRotations ts

/-- View a single-step rotation list `rs` as an interval-move list with weights `±1`. -/
def rotationsToMoves {n : ℕ} (rs : List (Rotation n)) : List (IntervalMove n) :=
  rs.map (fun r ↦ ⟨r.a, r.b, r.hab, r.dir⟩)

theorem length_movesToRotations {n : ℕ} (ms : List (IntervalMove n)) :
    (movesToRotations ms).length = moveSeqCost ms := by
  induction ms with
  | nil => simp [movesToRotations]
  | cons t ts ih =>
    simp [movesToRotations, moveSeqCost_cons, ih]

theorem movesToRotations_eval_sum {n : ℕ} (ms : List (IntervalMove n)) (i : Fin n) :
    ((movesToRotations ms).map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum =
      moveSeqEval ms i := by
  induction ms with
  | nil => simp [movesToRotations]
  | cons t ts ih =>
    simp only [movesToRotations, List.map_append, List.sum_append, ih, moveSeqEval_cons]
    congr 1
    split_ifs with h0
    · have hnat : (t.coeff.natAbs : ℤ) = t.coeff := Int.natAbs_of_nonneg h0
      simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, one_mul, hnat]
    · have hlt : t.coeff < 0 := by omega
      have hnat : (t.coeff.natAbs : ℤ) = -t.coeff := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
      simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, hnat]
      ring

theorem isRotationSeq_movesToRotations_of_isFeasibleP1 {n N : ℕ} [NeZero N]
    {fUnlock fLock : Combination n N} {ms : List (IntervalMove n)}
    (h : IsFeasibleP1 fUnlock fLock ms) :
    IsRotationSeq fUnlock fLock (movesToRotations ms) := by
  rw [isRotationSeq_iff]
  ext i
  have hval := applyRotations_val (movesToRotations ms) fLock i
  rw [movesToRotations_eval_sum] at hval
  have hp := (isFeasibleP1_iff _ _ _).mp h i
  have hlt : 0 ≤ (fUnlock i : ℤ) ∧ (fUnlock i : ℤ) < N :=
    ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (fUnlock i).isLt⟩
  have hmod_eq : ((fLock i : ℤ) + moveSeqEval ms i).emod N = (fUnlock i : ℤ) := by
    have h2 : ((fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i)).emod N +
        (N : ℤ) * (((fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i)) / N) =
        (fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i) :=
      Int.emod_add_mul_ediv _ _
    rw [hp, zero_add] at h2
    have h3 : (fLock i : ℤ) + moveSeqEval ms i =
        (fUnlock i : ℤ) +
          (N : ℤ) * (-(((fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i)) / N)) := by
      linarith
    rw [h3]
    exact (Int.add_mul_emod_self_left _ _ _).trans (Int.emod_eq_of_lt hlt.1 hlt.2)
  have hcast :
      ((applyRotations (movesToRotations ms) fLock i : ℕ) : ℤ) = ((fUnlock i : ℕ) : ℤ) := by
    rw [hval, hmod_eq]
  exact_mod_cast hcast

theorem isFeasibleP1_rotationsToMoves_of_isRotationSeq {n N : ℕ} [NeZero N]
    {fUnlock fLock : Combination n N} {rs : List (Rotation n)}
    (h : IsRotationSeq fUnlock fLock rs) :
    IsFeasibleP1 fUnlock fLock (rotationsToMoves rs) ∧
      moveSeqCost (rotationsToMoves rs) = rs.length := by
  refine ⟨?_, ?_⟩
  · rw [isFeasibleP1_iff]
    intro i
    have happ : applyRotations rs fLock i = fUnlock i := congrFun ((isRotationSeq_iff _ _ _).mp h) i
    have hval := applyRotations_val rs fLock i
    rw [happ] at hval
    have heval : moveSeqEval (rotationsToMoves rs) i =
        (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum := by
      simp [rotationsToMoves, moveSeqEval_def, List.map_map, Function.comp_def]
    rw [heval]
    have h2 : ((fLock i : ℤ) + (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum).emod N +
        (N : ℤ) *
          (((fLock i : ℤ) + (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum) / N) =
        (fLock i : ℤ) + (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum :=
      Int.emod_add_mul_ediv _ _
    rw [← hval] at h2
    have hsub :
        (fUnlock i : ℤ) - ((fLock i : ℤ) + (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum) =
        (N : ℤ) *
          (-(((fLock i : ℤ) + (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum) / N)) := by
      linarith
    rw [hsub]
    exact Int.mul_emod_right _ _
  · clear h
    simp only [rotationsToMoves, moveSeqCost_def, List.map_map, Function.comp_def]
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rcases r.dir_mem with h1 | h2
      · simp [h1, Nat.add_comm]
      · simp [h2, Nat.add_comm]

/-- Equivalence between `(P1)` feasibility and representing `f^{\mathrm{diff}} + N k` (`eq:P2`). -/
theorem isFeasibleP1_iff_exists_intComb {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) (ms : List (IntervalMove n)) :
    IsFeasibleP1 fUnlock fLock ms ↔
      ∃ k : Fin n → ℤ,
        RepresentsInt (fun i ↦ combToInt (diffComb fUnlock fLock) i + (N : ℤ) * k i) ms := by
  rw [isFeasibleP1_iff]
  constructor
  · intro h
    have hex : ∀ i : Fin n, ∃ ki : ℤ,
        combToInt (diffComb fUnlock fLock) i + (N : ℤ) * ki = moveSeqEval ms i := by
      intro i
      have h1 := h i
      have hdiv1 : ((fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i)).emod N +
          (N : ℤ) * (((fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i)) / N) =
          (fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i) :=
        Int.emod_add_mul_ediv _ _
      rw [h1, zero_add] at hdiv1
      have hdiv2 : ((fUnlock i : ℤ) - (fLock i : ℤ)).emod N +
          (N : ℤ) * (((fUnlock i : ℤ) - (fLock i : ℤ)) / N) =
          (fUnlock i : ℤ) - (fLock i : ℤ) :=
        Int.emod_add_mul_ediv _ _
      rw [← diffComb_val] at hdiv2
      refine ⟨(((fUnlock i : ℤ) - (fLock i : ℤ)) / N) -
        (((fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i)) / N), ?_⟩
      rw [combToInt_apply]
      linarith
    choose k hk using hex
    exact ⟨k, (representsInt_iff _ _).mpr hk⟩
  · rintro ⟨k, hk⟩ i
    have hki := (representsInt_iff _ _).mp hk i
    have hdiv2 : ((fUnlock i : ℤ) - (fLock i : ℤ)).emod N +
        (N : ℤ) * (((fUnlock i : ℤ) - (fLock i : ℤ)) / N) =
        (fUnlock i : ℤ) - (fLock i : ℤ) :=
      Int.emod_add_mul_ediv _ _
    rw [← diffComb_val] at hdiv2
    rw [combToInt_apply] at hki
    have hsub : (fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i) =
        (N : ℤ) * ((((fUnlock i : ℤ) - (fLock i : ℤ)) / N) - k i) := by
      linarith
    rw [hsub]
    exact Int.mul_emod_right _ _

/-- Objective `C(f^{\mathrm{diff}} + N k)` of Problem `(P2)` (`eq:P2`). -/
noncomputable def p2Objective (n N : ℕ) [NeZero N]
    (fUnlock fLock : Combination n N) (k : Fin n → ℤ) : ℕ :=
  intCost n (fun i ↦ combToInt (diffComb fUnlock fLock) i + (N : ℤ) * k i)

/-- Objective `(1/2) ∑_{i=0}^n |d(i) + N k'(i)|` of Problem `(P3)` (`eq:P3`). -/
def p3Objective (n N : ℕ) (d : Fin (n + 1) → ℤ) (k' : Fin (n + 1) → ℤ) : ℕ :=
  (∑ i : Fin (n + 1), (d i + (N : ℤ) * k' i).natAbs) / 2

theorem even_sum_natAbs_of_sum_eq_zero {m : ℕ} {u : Fin m → ℤ} (hsum : ∑ i : Fin m, u i = 0) :
    2 ∣ ∑ i : Fin m, (u i).natAbs := by
  have hz : ((∑ i : Fin m, (u i).natAbs : ℕ) : ℤ) =
      2 * ∑ i : Fin m, (intPosPart (u i) : ℤ) := by
    have h1 : ∀ i : Fin m, ((u i).natAbs : ℤ) = 2 * (intPosPart (u i) : ℤ) - u i := by
      intro i
      rw [intPosPart_def]
      omega
    rw [Nat.cast_sum]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, hsum, sub_zero, ← Finset.mul_sum]
  omega

theorem p2Objective_eq_p3Objective (n N : ℕ) [NeZero N]
    (fUnlock fLock : Combination n N) (k : Fin n → ℤ) :
    p2Objective n N fUnlock fLock k =
      p3Objective n N (fwdDiff n (combToInt (diffComb fUnlock fLock))) (fwdDiff n k) := by
  dsimp [p2Objective, p3Objective]
  rw [intCost_eq_sum_intPosPart]
  set u : Fin (n + 1) → ℤ := fun i ↦
    fwdDiff n (combToInt (diffComb fUnlock fLock)) i + (N : ℤ) * fwdDiff n k i
  have hu_eq : ∀ i : Fin (n + 1),
      fwdDiff n (fun j ↦ combToInt (diffComb fUnlock fLock) j + (N : ℤ) * k j) i = u i := by
    intro i
    rw [fwdDiff_add, fwdDiff_zsmul]
  simp_rw [hu_eq]
  have hsum_u : ∑ i : Fin (n + 1), u i = 0 := by
    simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fwdDiff_eq_zero, mul_zero, add_zero]
  have hz : ((∑ i : Fin (n + 1), (u i).natAbs : ℕ) : ℤ) =
      2 * ((∑ i : Fin (n + 1), intPosPart (u i) : ℕ) : ℤ) := by
    have h1 : ∀ i : Fin (n + 1), ((u i).natAbs : ℤ) = 2 * (intPosPart (u i) : ℤ) - u i := by
      intro i
      rw [intPosPart_def]
      omega
    rw [Nat.cast_sum, Nat.cast_sum]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, hsum_u, sub_zero, ← Finset.mul_sum]
  change ∑ i : Fin (n + 1), intPosPart (u i) = (∑ i : Fin (n + 1), (u i).natAbs) / 2
  omega

/-- Cumulative prefix sums `k(i + 1) = ∑_{r=0}^i k'(r)` inverting `Δ` on zero-sum sequences. -/
def cumulPrefix (n : ℕ) (k' : Fin (n + 1) → ℤ) : Fin n → ℤ :=
  fun i ↦ ∑ r : Fin ((i : ℕ) + 1), k' ⟨(r : ℕ), by omega⟩

theorem fwdDiff_cumulPrefix_of_sum_eq_zero {n : ℕ} {k' : Fin (n + 1) → ℤ}
    (hsum : ∑ r : Fin (n + 1), k' r = 0) (i : Fin (n + 1)) :
    fwdDiff n (cumulPrefix n k') i = k' i := by
  rw [fwdDiff_def]
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = ⟨0, Nat.succ_pos n⟩ := Fin.ext hi0
    rw [hi_eq, Nat.cast_zero, zero_add, extZero_zero, sub_zero]
    cases n with
    | zero =>
      have h1 : (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 := rfl
      rw [h1, extZero_succ_last]
      simpa using hsum.symm
    | succ m =>
      have h1 : (1 : ℤ) = ((⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) : ℤ) + 1 := rfl
      rw [h1, extZero_fin]
      simp [cumulPrefix]
  · by_cases hin : (i : ℕ) < n
    · let iCur : Fin n := ⟨(i : ℕ), hin⟩
      let iPrev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hcast1 : (i : ℤ) + 1 = (iCur : ℤ) + 1 := rfl
      have hcast0 : (i : ℤ) = (iPrev : ℤ) + 1 := by dsimp [iPrev]; omega
      rw [hcast1, extZero_fin, hcast0, extZero_fin]
      dsimp [cumulPrefix, iCur, iPrev]
      have hsucc : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
      have hcast_sum :
          (∑ r : Fin ((i : ℕ) + 1), k' ⟨(r : ℕ), by omega⟩) =
          (∑ r : Fin ((i : ℕ) - 1 + 1), k' ⟨(r : ℕ), by omega⟩) + k' i := by
        have h1 :
            (∑ r : Fin ((i : ℕ) + 1), k' ⟨(r : ℕ), by omega⟩) =
            (∑ r : Fin (i : ℕ), k' ⟨(r : ℕ), by omega⟩) + k' ⟨(i : ℕ), by omega⟩ :=
          Fin.sum_univ_castSucc (fun r : Fin ((i : ℕ) + 1) ↦ k' ⟨(r : ℕ), by omega⟩)
        have h2 :
            (∑ r : Fin ((i : ℕ) - 1 + 1), k' ⟨(r : ℕ), by omega⟩) =
            ∑ r : Fin (i : ℕ), k' ⟨(r : ℕ), by omega⟩ := by
          refine Finset.sum_bij (fun r _ ↦ ⟨(r : ℕ), by omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun b _ ↦ ⟨⟨(b : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        have hfin : (⟨(i : ℕ), by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
        rw [h1, h2, hfin]
      omega
    · have hi_last : (i : ℕ) = n := by omega
      have hn_pos : 0 < n := by omega
      let iPrev : Fin n := ⟨n - 1, by omega⟩
      have hcast1 : (i : ℤ) + 1 = (n : ℤ) + 1 := by omega
      have hcast0 : (i : ℤ) = (iPrev : ℤ) + 1 := by dsimp [iPrev]; omega
      rw [hcast1, extZero_succ_last, hcast0, extZero_fin, zero_sub]
      dsimp [cumulPrefix, iPrev]
      have h1 :
          (∑ r : Fin (n + 1), k' ⟨(r : ℕ), by omega⟩) =
          (∑ r : Fin n, k' ⟨(r : ℕ), by omega⟩) + k' ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.sum_univ_castSucc (fun r : Fin (n + 1) ↦ k' ⟨(r : ℕ), by omega⟩)
      have h2 :
          (∑ r : Fin (n - 1 + 1), k' ⟨(r : ℕ), by omega⟩) =
          ∑ r : Fin n, k' ⟨(r : ℕ), by omega⟩ := by
        refine Finset.sum_bij (fun r _ ↦ ⟨(r : ℕ), by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b _ ↦ ⟨⟨(b : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      have h3 : (∑ r : Fin (n + 1), k' ⟨(r : ℕ), by omega⟩) = ∑ r : Fin (n + 1), k' r := rfl
      have hfin : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i := Fin.ext hi_last.symm
      rw [h3, hsum, hfin] at h1
      rw [h2]
      omega

private theorem exists_neg_of_sum_eq_zero_of_pos {m : ℕ} {u : Fin m → ℤ}
    (hsum : ∑ i : Fin m, u i = 0) {i₁ : Fin m} (hpos : 0 < u i₁) :
    ∃ i₂ : Fin m, u i₂ < 0 := by
  by_contra hno
  push Not at hno
  have h_pos_sum : 0 < ∑ i : Fin m, u i :=
    Finset.sum_pos' (fun i _ ↦ hno i) ⟨i₁, Finset.mem_univ i₁, hpos⟩
  omega

private theorem exists_pos_of_sum_eq_zero_of_neg {m : ℕ} {u : Fin m → ℤ}
    (hsum : ∑ i : Fin m, u i = 0) {i₁ : Fin m} (hneg : u i₁ < 0) :
    ∃ i₂ : Fin m, 0 < u i₂ := by
  by_contra hno
  push Not at hno
  have h_neg_sum : ∑ i : Fin m, u i < 0 := by
    have h1 := Finset.sum_pos' (f := fun i : Fin m ↦ -u i)
      (fun i _ ↦ neg_nonneg.mpr (hno i)) ⟨i₁, Finset.mem_univ i₁, neg_pos.mpr hneg⟩
    rw [Finset.sum_neg_distrib] at h1
    omega
  omega

/-- Lemma 6 (`lem:k-abs-one`): any minimizer `k'` of `(P3)` satisfies `|k'(i)| ≤ 1` for all `i`. -/
theorem abs_le_one_of_minimizes_p3 {n N : ℕ} (hN : 1 ≤ N) {d : Fin (n + 1) → ℤ}
    (hd_sum : ∑ i : Fin (n + 1), d i = 0) (hd_bound : ∀ i : Fin (n + 1), |d i| ≤ (N : ℤ) - 1)
    {k' : Fin (n + 1) → ℤ} (hk_sum : ∑ i : Fin (n + 1), k' i = 0)
    (hmin : ∀ k'' : Fin (n + 1) → ℤ,
      ∑ i : Fin (n + 1), k'' i = 0 → p3Objective n N d k' ≤ p3Objective n N d k'')
    (i₁ : Fin (n + 1)) :
    |k' i₁| ≤ 1 := by
  have hd1 := hd_bound i₁
  rw [abs_le] at hd1 ⊢
  constructor
  · by_contra hlt
    have hk1_le : k' i₁ ≤ -2 := by omega
    obtain ⟨i₂, hk2_pos⟩ := exists_pos_of_sum_eq_zero_of_neg hk_sum (by omega : k' i₁ < 0)
    have hne : i₁ ≠ i₂ := fun h ↦ by subst h; omega
    have hd2 := hd_bound i₂
    rw [abs_le] at hd2
    let k'' : Fin (n + 1) → ℤ :=
      Function.update (Function.update k' i₁ (k' i₁ + 1)) i₂ (k' i₂ - 1)
    have hsplit : ∀ f : Fin (n + 1) → ℤ,
        ∑ i : Fin (n + 1), f i =
          f i₂ + (f i₁ + ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i) := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
    have hrest_k :
        ∑ i ∈ (Finset.univ.erase i₂).erase i₁, k'' i =
        ∑ i ∈ (Finset.univ.erase i₂).erase i₁, k' i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      dsimp only [k'']
      rw [Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
    have hk''1 : k'' i₁ = k' i₁ + 1 := by simp [k'', hne]
    have hk''2 : k'' i₂ = k' i₂ - 1 := by simp [k'']
    have hk''_sum : ∑ i : Fin (n + 1), k'' i = 0 := by
      have hs1 := hsplit k''
      have hs2 := hsplit k'
      rw [hk''1, hk''2, hrest_k] at hs1
      omega
    have h_even1 := even_sum_natAbs_of_sum_eq_zero (u := fun i ↦ d i + (N : ℤ) * k' i) (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, hk_sum, mul_zero, add_zero])
    have h_even2 := even_sum_natAbs_of_sum_eq_zero (u := fun i ↦ d i + (N : ℤ) * k'' i) (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, hk''_sum, mul_zero, add_zero])
    have h_pair_drop :
        ((d i₁ + (N : ℤ) * (k' i₁ + 1)).natAbs + (d i₂ + (N : ℤ) * (k' i₂ - 1)).natAbs : ℤ) + 2 ≤
        ((d i₁ + (N : ℤ) * k' i₁).natAbs + (d i₂ + (N : ℤ) * k' i₂).natAbs : ℤ) := by
      have hN1 : (N : ℤ) * (k' i₁ + 1) = (N : ℤ) * k' i₁ + (N : ℤ) := by ring
      have hN2 : (N : ℤ) * (k' i₂ - 1) = (N : ℤ) * k' i₂ - (N : ℤ) := by ring
      have hle1 : (N : ℤ) * k' i₁ ≤ (N : ℤ) * (-2) :=
        mul_le_mul_of_nonneg_left hk1_le (Nat.cast_nonneg N)
      have hge2 : (N : ℤ) * 1 ≤ (N : ℤ) * k' i₂ :=
        mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ k' i₂) (Nat.cast_nonneg N)
      omega
    have h_total_drop :
        ∑ i : Fin (n + 1), (d i + (N : ℤ) * k'' i).natAbs + 2 ≤
        ∑ i : Fin (n + 1), (d i + (N : ℤ) * k' i).natAbs := by
      have hsplitN : ∀ f : Fin (n + 1) → ℕ,
          ∑ i : Fin (n + 1), f i =
            f i₂ + (f i₁ + ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i) := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
      rw [hsplitN (fun i ↦ (d i + (N : ℤ) * k'' i).natAbs),
        hsplitN (fun i ↦ (d i + (N : ℤ) * k' i).natAbs)]
      have hrest :
          ∑ i ∈ (Finset.univ.erase i₂).erase i₁, (d i + (N : ℤ) * k'' i).natAbs =
          ∑ i ∈ (Finset.univ.erase i₂).erase i₁, (d i + (N : ℤ) * k' i).natAbs := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        dsimp only [k'']
        rw [Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
      rw [hk''1, hk''2, hrest]
      omega
    have hobj := hmin k'' hk''_sum
    dsimp [p3Objective] at hobj
    omega
  · by_contra hgt
    have hk1_ge : 2 ≤ k' i₁ := by omega
    obtain ⟨i₂, hk2_neg⟩ := exists_neg_of_sum_eq_zero_of_pos hk_sum (by omega : 0 < k' i₁)
    have hne : i₁ ≠ i₂ := fun h ↦ by subst h; omega
    have hd2 := hd_bound i₂
    rw [abs_le] at hd2
    let k'' : Fin (n + 1) → ℤ :=
      Function.update (Function.update k' i₁ (k' i₁ - 1)) i₂ (k' i₂ + 1)
    have hsplit : ∀ f : Fin (n + 1) → ℤ,
        ∑ i : Fin (n + 1), f i =
          f i₂ + (f i₁ + ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i) := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
    have hrest_k :
        ∑ i ∈ (Finset.univ.erase i₂).erase i₁, k'' i =
        ∑ i ∈ (Finset.univ.erase i₂).erase i₁, k' i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      dsimp only [k'']
      rw [Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
    have hk''1 : k'' i₁ = k' i₁ - 1 := by simp [k'', hne]
    have hk''2 : k'' i₂ = k' i₂ + 1 := by simp [k'']
    have hk''_sum : ∑ i : Fin (n + 1), k'' i = 0 := by
      have hs1 := hsplit k''
      have hs2 := hsplit k'
      rw [hk''1, hk''2, hrest_k] at hs1
      omega
    have h_even1 := even_sum_natAbs_of_sum_eq_zero (u := fun i ↦ d i + (N : ℤ) * k' i) (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, hk_sum, mul_zero, add_zero])
    have h_even2 := even_sum_natAbs_of_sum_eq_zero (u := fun i ↦ d i + (N : ℤ) * k'' i) (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, hk''_sum, mul_zero, add_zero])
    have h_pair_drop :
        ((d i₁ + (N : ℤ) * (k' i₁ - 1)).natAbs + (d i₂ + (N : ℤ) * (k' i₂ + 1)).natAbs : ℤ) + 2 ≤
        ((d i₁ + (N : ℤ) * k' i₁).natAbs + (d i₂ + (N : ℤ) * k' i₂).natAbs : ℤ) := by
      have hN1 : (N : ℤ) * (k' i₁ - 1) = (N : ℤ) * k' i₁ - (N : ℤ) := by ring
      have hN2 : (N : ℤ) * (k' i₂ + 1) = (N : ℤ) * k' i₂ + (N : ℤ) := by ring
      have hge1 : (N : ℤ) * 2 ≤ (N : ℤ) * k' i₁ :=
        mul_le_mul_of_nonneg_left hk1_ge (Nat.cast_nonneg N)
      have hle2 : (N : ℤ) * k' i₂ ≤ (N : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega : k' i₂ ≤ -1) (Nat.cast_nonneg N)
      omega
    have h_total_drop :
        ∑ i : Fin (n + 1), (d i + (N : ℤ) * k'' i).natAbs + 2 ≤
        ∑ i : Fin (n + 1), (d i + (N : ℤ) * k' i).natAbs := by
      have hsplitN : ∀ f : Fin (n + 1) → ℕ,
          ∑ i : Fin (n + 1), f i =
            f i₂ + (f i₁ + ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i) := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
      rw [hsplitN (fun i ↦ (d i + (N : ℤ) * k'' i).natAbs),
        hsplitN (fun i ↦ (d i + (N : ℤ) * k' i).natAbs)]
      have hrest :
          ∑ i ∈ (Finset.univ.erase i₂).erase i₁, (d i + (N : ℤ) * k'' i).natAbs =
          ∑ i ∈ (Finset.univ.erase i₂).erase i₁, (d i + (N : ℤ) * k' i).natAbs := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        dsimp only [k'']
        rw [Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
      rw [hk''1, hk''2, hrest]
      omega
    have hobj := hmin k'' hk''_sum
    dsimp [p3Objective] at hobj
    omega

/-- Lemma 7 (`lem:G-positive`, first part):
if `i^+ ∉ Δ_+` or `i^- ∉ Δ_-`, then `G(i^+, i^-) < 0`. -/
theorem pairGain_neg_of_not_pos_neg {n N : ℕ} (hN : 1 ≤ N) {d : Fin (n + 1) → ℤ}
    (hd_bound : ∀ i : Fin (n + 1), |d i| ≤ (N : ℤ) - 1)
    {iPos iNeg : Fin (n + 1)} (hnot : ¬ (0 < d iPos ∧ d iNeg < 0)) :
    pairGain N d iPos iNeg ≤ -2 := by
  rw [pairGain_def]
  have hN' : (1 : ℤ) ≤ N := Nat.cast_le.mpr hN
  have hp := hd_bound iPos
  have hn := hd_bound iNeg
  rw [abs_le] at hp hn
  by_cases h1 : d iPos ≤ 0
  · have ha1 : |d iPos| = -d iPos := abs_of_nonpos h1
    have ha2 : |d iPos - (N : ℤ)| = (N : ℤ) - d iPos := by
      rw [abs_of_nonpos (by linarith : d iPos - (N : ℤ) ≤ 0)]
      ring
    have ha3 : |d iNeg + (N : ℤ)| = d iNeg + (N : ℤ) :=
      abs_of_nonneg (by omega : 0 ≤ d iNeg + (N : ℤ))
    have ha4 : |d iNeg| ≤ (N : ℤ) - 1 := abs_le.mpr hn
    rw [ha1, ha2, ha3]
    linarith
  · have h2 : 0 ≤ d iNeg := by omega
    have ha1 : |d iNeg| = d iNeg := abs_of_nonneg h2
    have ha2 : |d iNeg + (N : ℤ)| = d iNeg + (N : ℤ) :=
      abs_of_nonneg (by omega : 0 ≤ d iNeg + (N : ℤ))
    have ha3 : |d iPos - (N : ℤ)| = (N : ℤ) - d iPos := by
      rw [abs_of_nonpos (by omega : d iPos - (N : ℤ) ≤ 0)]
      ring
    have ha4 : |d iPos| ≤ (N : ℤ) - 1 := abs_le.mpr hp
    rw [ha1, ha2, ha3]
    linarith

/-- Lemma 7 (`lem:G-positive`, `eq:G-pos-neg`): for `(i^+, i^-) ∈ Δ_+ × Δ_-`,
`G(i^+, i^-) = 2(|Δf(i^+)| + |Δf(i^-)| - N)`. -/
theorem pairGain_eq_two_mul_of_pos_neg {n N : ℕ} {d : Fin (n + 1) → ℤ}
    (hd_bound : ∀ i : Fin (n + 1), |d i| ≤ (N : ℤ) - 1)
    {iPos iNeg : Fin (n + 1)} (hpos : 0 < d iPos) (hneg : d iNeg < 0) :
    pairGain N d iPos iNeg = 2 * (|d iPos| + |d iNeg| - (N : ℤ)) := by
  rw [pairGain_def]
  have hp := abs_le.mp (hd_bound iPos)
  have hn := abs_le.mp (hd_bound iNeg)
  rw [abs_of_pos hpos, abs_of_neg hneg,
    abs_of_nonpos (by omega : d iPos - (N : ℤ) ≤ 0),
    abs_of_nonneg (by omega : 0 ≤ d iNeg + (N : ℤ))]
  omega

/-- Indicator function `k' ∈ {-1, 0, 1}^{n+1}` induced by a pair set `P`. -/
def pairsToK' {n : ℕ} (P : Finset (Fin (n + 1) × Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  ∑ p ∈ P, ((if i = p.2 then 1 else 0) - (if i = p.1 then 1 else 0))

theorem sum_pairsToK'_eq_zero {n : ℕ} (P : Finset (Fin (n + 1) × Fin (n + 1))) :
    ∑ i : Fin (n + 1), pairsToK' P i = 0 := by
  dsimp [pairsToK']
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Finset.sum_sub_distrib]
  simp

private theorem pairsToK'_eq_zero_of_not_mem_endpoints {n : ℕ}
    {P : Finset (Fin (n + 1) × Fin (n + 1))} {i : Fin (n + 1)}
    (h : ∀ q ∈ P, i ≠ q.1 ∧ i ≠ q.2) :
    pairsToK' P i = 0 := by
  dsimp [pairsToK']
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  obtain ⟨h1, h2⟩ := h q hq
  simp [h1, h2]

private theorem isDisjointPairSet_insert_iff {n : ℕ}
    {P : Finset (Fin (n + 1) × Fin (n + 1))} {p : Fin (n + 1) × Fin (n + 1)}
    (hp : p ∉ P) :
    IsDisjointPairSet (insert p P) ↔
      IsDisjointPairSet P ∧ ∀ q ∈ P, Disjoint ({p.1, p.2} : Finset (Fin (n + 1))) {q.1, q.2} := by
  simp only [isDisjointPairSet_iff, Finset.mem_insert]
  constructor
  · intro h
    refine ⟨fun q₁ hq₁ q₂ hq₂ hne ↦ h q₁ (Or.inr hq₁) q₂ (Or.inr hq₂) hne,
      fun q hq ↦ h p (Or.inl rfl) q (Or.inr hq) (fun heq ↦ hp (heq ▸ hq))⟩
  · rintro ⟨hP, hpP⟩ q₁ (rfl | hq₁) q₂ (rfl | hq₂) hne
    · exact False.elim (hne rfl)
    · exact hpP q₂ hq₂
    · exact (hpP q₁ hq₁).symm
    · exact hP q₁ hq₁ q₂ hq₂ hne

/-- Objective identity relating `(P3)` and `(P4)` (`eq:P4`) on off-diagonal disjoint pair sets. -/
theorem sum_natAbs_add_pairsToK'_eq {n N : ℕ} (d : Fin (n + 1) → ℤ)
    {P : Finset (Fin (n + 1) × Fin (n + 1))}
    (hP : IsDisjointPairSet P) (hoff : ∀ p ∈ P, p.1 ≠ p.2) :
    ((∑ i : Fin (n + 1), (d i + (N : ℤ) * pairsToK' P i).natAbs : ℕ) : ℤ) =
      ((∑ i : Fin (n + 1), (d i).natAbs : ℕ) : ℤ) - ∑ p ∈ P, pairGain N d p.1 p.2 := by
  induction P using Finset.induction_on with
  | empty =>
    simp [pairsToK']
  | @insert p P hp ih =>
    obtain ⟨hP', hp_disj⟩ := (isDisjointPairSet_insert_iff hp).mp hP
    have hoff' : ∀ q ∈ P, q.1 ≠ q.2 := fun q hq ↦ hoff q (Finset.mem_insert_of_mem hq)
    have hp12 : p.1 ≠ p.2 := hoff p (Finset.mem_insert_self p P)
    have hp1_not : ∀ q ∈ P, p.1 ≠ q.1 ∧ p.1 ≠ q.2 := by
      intro q hq
      have hd := Finset.disjoint_left.mp (hp_disj q hq) (Finset.mem_insert_self p.1 {p.2})
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact hd
    have hp2_not : ∀ q ∈ P, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
      intro q hq
      have hd := Finset.disjoint_left.mp (hp_disj q hq)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact hd
    have hk_ins : ∀ i : Fin (n + 1),
        pairsToK' (insert p P) i =
          pairsToK' P i + ((if i = p.2 then 1 else 0) - (if i = p.1 then 1 else 0)) := by
      intro i
      dsimp [pairsToK']
      rw [Finset.sum_insert hp]
      ring
    have hk_p1 : pairsToK' P p.1 = 0 := pairsToK'_eq_zero_of_not_mem_endpoints hp1_not
    have hk_p2 : pairsToK' P p.2 = 0 := pairsToK'_eq_zero_of_not_mem_endpoints hp2_not
    have hk_ins_p1 : pairsToK' (insert p P) p.1 = -1 := by
      rw [hk_ins, hk_p1]; simp [hp12]
    have hk_ins_p2 : pairsToK' (insert p P) p.2 = 1 := by
      rw [hk_ins, hk_p2]; simp [hp12.symm]
    have hsplit : ∀ f : Fin (n + 1) → ℕ,
        ∑ i : Fin (n + 1), f i =
          f p.2 + (f p.1 + ∑ i ∈ (Finset.univ.erase p.2).erase p.1, f i) := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.2),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp12, Finset.mem_univ p.1⟩)]
    have hrest :
        ∑ i ∈ (Finset.univ.erase p.2).erase p.1, (d i + (N : ℤ) * pairsToK' (insert p P) i).natAbs =
        ∑ i ∈ (Finset.univ.erase p.2).erase p.1, (d i + (N : ℤ) * pairsToK' P i).natAbs := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      rw [hk_ins]
      simp [hi.1, hi.2.1]
    rw [hsplit (fun i ↦ (d i + (N : ℤ) * pairsToK' (insert p P) i).natAbs),
      hk_ins_p1, hk_ins_p2, hrest]
    have hP_split := hsplit (fun i ↦ (d i + (N : ℤ) * pairsToK' P i).natAbs)
    rw [hk_p1, hk_p2, mul_zero, add_zero, add_zero] at hP_split
    rw [Finset.sum_insert hp, pairGain_def]
    have h_ih := ih hP' hoff'
    have h_abs1 : ((d p.1 + (N : ℤ) * (-1)).natAbs : ℤ) = |d p.1 - (N : ℤ)| := by
      have : d p.1 + (N : ℤ) * (-1) = d p.1 - (N : ℤ) := by ring
      rw [this, Int.natCast_natAbs]
    have h_abs2 : ((d p.2 + (N : ℤ) * 1).natAbs : ℤ) = |d p.2 + (N : ℤ)| := by
      have : d p.2 + (N : ℤ) * 1 = d p.2 + (N : ℤ) := by ring
      rw [this, Int.natCast_natAbs]
    have h_abs01 : ((d p.1).natAbs : ℤ) = |d p.1| := Int.natCast_natAbs _
    have h_abs02 : ((d p.2).natAbs : ℤ) = |d p.2| := Int.natCast_natAbs _
    omega

/-- Convert any zero-sum `k' : Fin (n + 1) → {-1, 0, 1}` into an off-diagonal disjoint pair set. -/
noncomputable def k'ToPairs {n : ℕ} (k' : Fin (n + 1) → ℤ) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  let lNeg := (Finset.univ.filter (fun i : Fin (n + 1) ↦ k' i = -1)).toList
  let lPos := (Finset.univ.filter (fun i : Fin (n + 1) ↦ k' i = 1)).toList
  (lNeg.zip lPos).toFinset

theorem k'ToPairs_spec {n : ℕ} {k' : Fin (n + 1) → ℤ}
    (hsum : ∑ i : Fin (n + 1), k' i = 0) (hb : ∀ i : Fin (n + 1), |k' i| ≤ 1) :
    IsDisjointPairSet (k'ToPairs k') ∧
      (∀ p ∈ k'ToPairs k', p.1 ≠ p.2) ∧
      pairsToK' (k'ToPairs k') = k' := by
  dsimp [k'ToPairs]
  set sNeg := Finset.univ.filter (fun i : Fin (n + 1) ↦ k' i = -1)
  set sPos := Finset.univ.filter (fun i : Fin (n + 1) ↦ k' i = 1)
  set lNeg := sNeg.toList
  set lPos := sPos.toList
  have hlen_eq : lNeg.length = lPos.length := by
    dsimp [lNeg, lPos]
    rw [Finset.length_toList, Finset.length_toList]
    have h1 : ∀ i : Fin (n + 1), k' i =
        (if i ∈ sPos then (1 : ℤ) else 0) - (if i ∈ sNeg then (1 : ℤ) else 0) := by
      intro i
      have hbi := abs_le.mp (hb i)
      simp only [sPos, sNeg, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    have hz : ((sPos.card : ℕ) : ℤ) - ((sNeg.card : ℕ) : ℤ) = 0 := by
      have hsum_eq : ∑ i : Fin (n + 1), k' i =
          ∑ i : Fin (n + 1),
            ((if i ∈ sPos then (1 : ℤ) else 0) - (if i ∈ sNeg then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl (fun i _ ↦ h1 i)
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_eq
      omega
    omega
  have hnodup_neg : lNeg.Nodup := Finset.nodup_toList sNeg
  have hnodup_pos : lPos.Nodup := Finset.nodup_toList sPos
  have hdisj_np : ∀ x ∈ lNeg, ∀ y ∈ lPos, x ≠ y := by
    intro x hx y hy heq
    subst heq
    have hx' : k' x = -1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
    have hy' : k' x = 1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
    omega
  have hzip_mem : ∀ p : Fin (n + 1) × Fin (n + 1),
      p ∈ (lNeg.zip lPos).toFinset ↔
        ∃ (idx : ℕ) (h1 : idx < lNeg.length) (h2 : idx < lPos.length),
          p = (lNeg[idx], lPos[idx]) := by
    intro p
    rw [List.mem_toFinset, List.mem_iff_getElem]
    simp only [List.length_zip, List.getElem_zip]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      exact ⟨idx, by omega, by omega, rfl⟩
    · rintro ⟨idx, h1, h2, rfl⟩
      exact ⟨idx, by omega, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isDisjointPairSet_iff]
    intro p hp q hq hpq
    obtain ⟨i₁, h1a, h1b, rfl⟩ := (hzip_mem p).mp hp
    obtain ⟨i₂, h2a, h2b, rfl⟩ := (hzip_mem q).mp hq
    have hi_ne : i₁ ≠ i₂ := fun heq ↦ by subst heq; exact hpq rfl
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hi_ne (hnodup_neg.getElem_inj_iff.mp h)
    · exact hdisj_np _ (List.getElem_mem h1a) _ (List.getElem_mem h2b) h
    · exact hdisj_np _ (List.getElem_mem h2a) _ (List.getElem_mem h1b) h.symm
    · exact hi_ne (hnodup_pos.getElem_inj_iff.mp h)
  · intro p hp
    obtain ⟨idx, h1, h2, rfl⟩ := (hzip_mem p).mp hp
    exact hdisj_np _ (List.getElem_mem h1) _ (List.getElem_mem h2)
  · ext i
    dsimp [pairsToK']
    have hbi := abs_le.mp (hb i)
    by_cases him1 : k' i = -1
    · have hi_neg : i ∈ lNeg :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, him1⟩)
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hi_neg
      have hidx_pos : idx < lPos.length := hlen_eq ▸ hidx
      let p₀ : Fin (n + 1) × Fin (n + 1) := (lNeg[idx], lPos[idx])
      have hp₀_mem : p₀ ∈ (lNeg.zip lPos).toFinset := (hzip_mem p₀).mpr ⟨idx, hidx, hidx_pos, rfl⟩
      rw [Finset.sum_eq_single p₀]
      · simp [p₀, hget, him1, hdisj_np i hi_neg _ (List.getElem_mem hidx_pos)]
      · intro q hq hqne
        obtain ⟨j, hj1, hj2, rfl⟩ := (hzip_mem q).mp hq
        have hj_ne : j ≠ idx := fun heq ↦ by subst heq; exact hqne rfl
        have hne1 : i ≠ lNeg[j] :=
          fun heq ↦ hj_ne (hnodup_neg.getElem_inj_iff.mp (hget.trans heq)).symm
        have hne2 : i ≠ lPos[j] := hdisj_np i hi_neg _ (List.getElem_mem hj2)
        simp [hne1, hne2]
      · intro hnot; exact False.elim (hnot hp₀_mem)
    · by_cases hi1 : k' i = 1
      · have hi_pos : i ∈ lPos :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩)
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hi_pos
        have hidx_neg : idx < lNeg.length := hlen_eq.symm ▸ hidx
        let p₀ : Fin (n + 1) × Fin (n + 1) := (lNeg[idx], lPos[idx])
        have hp₀_mem : p₀ ∈ (lNeg.zip lPos).toFinset := (hzip_mem p₀).mpr ⟨idx, hidx_neg, hidx, rfl⟩
        rw [Finset.sum_eq_single p₀]
        · simp [p₀, hget, hi1, (hdisj_np _ (List.getElem_mem hidx_neg) i hi_pos).symm]
        · intro q hq hqne
          obtain ⟨j, hj1, hj2, rfl⟩ := (hzip_mem q).mp hq
          have hj_ne : j ≠ idx := fun heq ↦ by subst heq; exact hqne rfl
          have hne1 : i ≠ lNeg[j] := (hdisj_np _ (List.getElem_mem hj1) i hi_pos).symm
          have hne2 : i ≠ lPos[j] :=
            fun heq ↦ hj_ne (hnodup_pos.getElem_inj_iff.mp (hget.trans heq)).symm
          simp [hne1, hne2]
        · intro hnot; exact False.elim (hnot hp₀_mem)
      · have hi0 : k' i = 0 := by omega
        rw [hi0]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        obtain ⟨j, hj1, hj2, rfl⟩ := (hzip_mem q).mp hq
        have h1m : k' lNeg[j] = -1 :=
          (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hj1))).2
        have h2m : k' lPos[j] = 1 :=
          (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hj2))).2
        have hne1 : i ≠ lNeg[j] := fun heq ↦ by subst heq; omega
        have hne2 : i ≠ lPos[j] := fun heq ↦ by subst heq; omega
        simp [hne1, hne2]

private theorem sum_sublist_le_sum_take_sorted {α : Type*} (w : α → ℕ) :
    ∀ (S A : List α),
      S.Pairwise (fun x y ↦ w y ≤ w x) →
      A.Nodup →
      (∀ a ∈ A, a ∈ S) →
      (A.map w).sum ≤ ((S.take A.length).map w).sum
  | [], A, _, _, hsub => by
    cases A with
    | nil => simp
    | cons a _ => exact False.elim (List.not_mem_nil (hsub a (List.mem_cons_self ..)))
  | x :: xs, [], _, _, _ => by simp
  | x :: xs, a :: as, hpw, hnodup, hsub => by
    rw [List.pairwise_cons] at hpw
    by_cases hxA : x ∈ a :: as
    · obtain ⟨A₁, A₂, hsplit⟩ := List.append_of_mem hxA
      have hnodup' : (A₁ ++ A₂).Nodup := by
        rw [hsplit] at hnodup
        exact hnodup.sublist (by simp)
      have hx_not_mem : x ∉ A₁ ++ A₂ := by
        rw [hsplit] at hnodup
        exact (List.nodup_cons.mp (List.nodup_middle.mp hnodup)).1
      have hsub' : ∀ y ∈ A₁ ++ A₂, y ∈ xs := by
        intro y hy
        have hyA : y ∈ a :: as := by
          rw [hsplit, List.mem_append, List.mem_cons]
          rcases List.mem_append.mp hy with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        rcases List.mem_cons.mp (hsub y hyA) with rfl | hyxs
        · exact False.elim (hx_not_mem hy)
        · exact hyxs
      have ih := sum_sublist_le_sum_take_sorted w xs (A₁ ++ A₂) hpw.2 hnodup' hsub'
      have hlen : (a :: as).length = (A₁ ++ A₂).length + 1 := by
        rw [hsplit]
        simp
        omega
      have hsum_A : ((a :: as).map w).sum = w x + ((A₁ ++ A₂).map w).sum := by
        rw [hsplit]
        simp
        omega
      rw [hsum_A, hlen, List.take_succ_cons, List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left ih (w x)
    · rw [List.nodup_cons] at hnodup
      have hsub_as : ∀ y ∈ as, y ∈ xs := by
        intro y hy
        have hyA : y ∈ a :: as := List.mem_cons_of_mem a hy
        rcases List.mem_cons.mp (hsub y hyA) with rfl | hyxs
        · exact False.elim (hxA hyA)
        · exact hyxs
      have ha_xs : a ∈ xs := by
        rcases List.mem_cons.mp (hsub a (List.mem_cons_self ..)) with rfl | haxs
        · exact False.elim (hxA (List.mem_cons_self ..))
        · exact haxs
      have ih := sum_sublist_le_sum_take_sorted w xs as hpw.2 hnodup.2 hsub_as
      simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hpw.1 a ha_xs) ih

private theorem sum_range_getD_eq_take_nat {α : Type*} (l : List α) (w : α → ℕ) (x₀ : α)
    {K : ℕ} (hK : K ≤ l.length) :
    ∑ k ∈ Finset.range K, w (l.getD k x₀) = ((l.take K).map w).sum := by
  induction K with
  | zero => simp
  | succ m ih =>
    have hm : m < l.length := Nat.lt_of_succ_le hK
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hK),
      List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp [List.getD_eq_getElem?_getD, hm]

/-- Greedy pairing upper bound on total gain `∑_{p ∈ P} G(p.1, p.2)` (`eq:P-opt`, `eq:gains`). -/
theorem sum_pairGain_le_optimal_greedy {n N : ℕ} (hN : 1 ≤ N) (g : Fin n → ℤ)
    (hd_bound : ∀ i : Fin (n + 1), |fwdDiff n g i| ≤ (N : ℤ) - 1)
    {P : Finset (Fin (n + 1) × Fin (n + 1))} (hP : IsDisjointPairSet P) :
    ∑ p ∈ P, pairGain N (fwdDiff n g) p.1 p.2 ≤
      2 * ((∑ k ∈ Finset.range (min (sortedPosJumps n g).length (sortedNegJumps n g).length),
        (((fwdDiff n g ((sortedPosJumps n g).getD k 0)).natAbs +
          (fwdDiff n g ((sortedNegJumps n g).getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat : ℕ) : ℤ) := by
  set d := fwdDiff n g
  set ps := sortedPosJumps n g
  set ns := sortedNegJumps n g
  set K := min ps.length ns.length
  let P' := P.filter (fun p ↦ 0 < d p.1 ∧ d p.2 < 0)
  let P'' := P'.filter (fun p ↦ (N : ℤ) ≤ |d p.1| + |d p.2|)
  have h1 : ∑ p ∈ P, pairGain N d p.1 p.2 ≤ ∑ p ∈ P', pairGain N d p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p ↦ 0 < d p.1 ∧ d p.2 < 0)]
    have hnonpos :
        ∑ p ∈ P.filter (fun p ↦ ¬ (0 < d p.1 ∧ d p.2 < 0)), pairGain N d p.1 p.2 ≤ 0 := by
      refine Finset.sum_nonpos fun p hp ↦ ?_
      have hnot := (Finset.mem_filter.mp hp).2
      have hneg := pairGain_neg_of_not_pos_neg hN hd_bound hnot
      omega
    linarith
  have h2 : ∑ p ∈ P', pairGain N d p.1 p.2 ≤ ∑ p ∈ P'', pairGain N d p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not P' (fun p ↦ (N : ℤ) ≤ |d p.1| + |d p.2|)]
    have hnonpos : ∑ p ∈ P'.filter (fun p ↦ ¬ ((N : ℤ) ≤ |d p.1| + |d p.2|)),
        pairGain N d p.1 p.2 ≤ 0 := by
      refine Finset.sum_nonpos fun p hp ↦ ?_
      obtain ⟨hp', hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hpos, hneg⟩ := Finset.mem_filter.mp hp'
      rw [pairGain_eq_two_mul_of_pos_neg hd_bound hpos hneg]
      omega
    linarith
  have hP''_sub_P : P'' ⊆ P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hP''_props : ∀ p ∈ P'',
      p.1 ∈ posJumps n g ∧ p.2 ∈ negJumps n g ∧
      (N : ℤ) ≤ ((d p.1).natAbs + (d p.2).natAbs : ℤ) ∧
      pairGain N d p.1 p.2 = 2 * (((d p.1).natAbs + (d p.2).natAbs : ℤ) - (N : ℤ)) := by
    intro p hp
    obtain ⟨hp', hge⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpos, hneg⟩ := Finset.mem_filter.mp hp'
    refine ⟨mem_posJumps.mpr hpos, mem_negJumps.mpr hneg, ?_, ?_⟩
    · rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hge
      exact hge
    · rw [pairGain_eq_two_mul_of_pos_neg hd_bound hpos hneg,
        ← Int.natCast_natAbs, ← Int.natCast_natAbs]
  have hP''_disj : IsDisjointPairSet P'' := by
    rw [isDisjointPairSet_iff]
    intro p hp q hq hpq
    exact (isDisjointPairSet_iff P).mp hP p (hP''_sub_P hp) q (hP''_sub_P hq) hpq
  let L := P''.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList P''
  have hL_fst_nodup : (L.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on hL_nodup]
    intro p hp q hq hfsteq
    by_contra hpq
    have hdisj := (isDisjointPairSet_iff P'').mp hP''_disj
      p (Finset.mem_toList.mp hp) q (Finset.mem_toList.mp hq) hpq
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self p.1 {p.2})
      (hfsteq ▸ Finset.mem_insert_self q.1 {q.2})
  have hL_snd_nodup : (L.map Prod.snd).Nodup := by
    rw [List.nodup_map_iff_inj_on hL_nodup]
    intro p hp q hq hsndeq
    by_contra hpq
    have hdisj := (isDisjointPairSet_iff P'').mp hP''_disj
      p (Finset.mem_toList.mp hp) q (Finset.mem_toList.mp hq) hpq
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2))
      (hsndeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2))
  have hL_fst_mem : ∀ x ∈ L.map Prod.fst, x ∈ ps := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [(sortedPosJumps_perm n g).mem_iff, Finset.mem_toList]
    exact (hP''_props p (Finset.mem_toList.mp hp)).1
  have hL_snd_mem : ∀ x ∈ L.map Prod.snd, x ∈ ns := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [(sortedNegJumps_perm n g).mem_iff, Finset.mem_toList]
    exact (hP''_props p (Finset.mem_toList.mp hp)).2.1
  have hL_len_le : L.length ≤ K := by
    have h1 : (L.map Prod.fst).length ≤ ps.length :=
      hL_fst_nodup.length_le_of_subset hL_fst_mem
    have h2 : (L.map Prod.snd).length ≤ ns.length :=
      hL_snd_nodup.length_le_of_subset hL_snd_mem
    simp only [List.length_map] at h1 h2
    exact le_min h1 h2
  have h_fst_bound := sum_sublist_le_sum_take_sorted (fun i ↦ (d i).natAbs) ps (L.map Prod.fst)
    (sortedPosJumps_pairwise n g) hL_fst_nodup hL_fst_mem
  have h_snd_bound := sum_sublist_le_sum_take_sorted (fun i ↦ (d i).natAbs) ns (L.map Prod.snd)
    (sortedNegJumps_pairwise n g) hL_snd_nodup hL_snd_mem
  simp only [List.length_map, List.map_map, Function.comp_def] at h_fst_bound h_snd_bound
  have hsum_P'' : ∑ p ∈ P'', pairGain N d p.1 p.2 =
      2 * (((L.map (fun p ↦ (d p.1).natAbs)).sum + (L.map (fun p ↦ (d p.2).natAbs)).sum : ℕ) : ℤ) -
        2 * (N : ℤ) * (L.length : ℤ) := by
    have h_eq : ∑ p ∈ P'', pairGain N d p.1 p.2 =
        (L.map (fun p ↦ 2 * (((d p.1).natAbs + (d p.2).natAbs : ℤ) - (N : ℤ)))).sum := by
      rw [← Finset.sum_map_toList]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      exact (hP''_props p (Finset.mem_toList.mp hp)).2.2.2
    rw [h_eq]
    have h_list_alg : ∀ (l : List (Fin (n + 1) × Fin (n + 1))),
        (l.map (fun p ↦ 2 * (((d p.1).natAbs + (d p.2).natAbs : ℤ) - (N : ℤ)))).sum =
        2 * (((l.map (fun p ↦ (d p.1).natAbs)).sum +
            (l.map (fun p ↦ (d p.2).natAbs)).sum : ℕ) : ℤ) -
          2 * (N : ℤ) * (l.length : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons p ls ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
    exact h_list_alg L
  have h_take_K :
      (((L.map (fun p ↦ (d p.1).natAbs)).sum + (L.map (fun p ↦ (d p.2).natAbs)).sum : ℕ) : ℤ) -
        (N : ℤ) * (L.length : ℤ) ≤
      ((∑ k ∈ Finset.range K,
        (((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat : ℕ) : ℤ) := by
    have hps_sum := sum_range_getD_eq_take_nat ps (fun i ↦ (d i).natAbs) 0
      (le_trans hL_len_le (min_le_left _ _))
    have hns_sum := sum_range_getD_eq_take_nat ns (fun i ↦ (d i).natAbs) 0
      (le_trans hL_len_le (min_le_right _ _))
    have h_le_m :
        (((L.map (fun p ↦ (d p.1).natAbs)).sum + (L.map (fun p ↦ (d p.2).natAbs)).sum : ℕ) : ℤ) -
          (N : ℤ) * (L.length : ℤ) ≤
        ((∑ k ∈ Finset.range L.length,
          (((d (ps.getD k 0)).natAbs +
            (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat : ℕ) : ℤ) := by
      have h_each_le :
          ∑ k ∈ Finset.range L.length,
            (((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)) ≤
          ((∑ k ∈ Finset.range L.length,
            (((d (ps.getD k 0)).natAbs +
              (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact Int.self_le_toNat _
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
        hps_sum, hns_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] at h_each_le
      omega
    have h_mono :
        ∑ k ∈ Finset.range L.length,
          (((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat ≤
        ∑ k ∈ Finset.range K,
          (((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hL_len_le)
    omega
  linarith

/-- Lower bound in Theorem 1 (`thm:main`, `eq:formula`): every feasible interval-move list `ms`
has cost at least `optimalFormula fUnlock fLock`. -/
theorem optimalFormula_le_moveSeqCost {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) (ms : List (IntervalMove n))
    (h : IsFeasibleP1 fUnlock fLock ms) :
    optimalFormula fUnlock fLock ≤ moveSeqCost ms := by
  obtain ⟨k, hk⟩ := (isFeasibleP1_iff_exists_intComb fUnlock fLock ms).mp h
  have hcost_ge : p2Objective n N fUnlock fLock k ≤ moveSeqCost ms :=
    intCost_le_of_represents hk
  rw [p2Objective_eq_p3Objective] at hcost_ge
  let g := combToInt (diffComb fUnlock fLock)
  let d := fwdDiff n g
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hd_sum : ∑ i : Fin (n + 1), d i = 0 := sum_fwdDiff_eq_zero n g
  have hd_bound : ∀ i : Fin (n + 1), |d i| ≤ (N : ℤ) - 1 :=
    abs_fwdDiff_le (combToInt_nonneg (diffComb fUnlock fLock))
      (combToInt_lt (diffComb fUnlock fLock))
  let S_p3 := Set.range (fun p : { k' : Fin (n + 1) → ℤ // ∑ i, k' i = 0 } ↦
    p3Objective n N d p.1)
  have hS_ne : S_p3.Nonempty := ⟨p3Objective n N d 0, ⟨0, by simp⟩, rfl⟩
  obtain ⟨⟨k'₀, hk'₀_sum⟩, hk'₀_min⟩ := Nat.sInf_mem hS_ne
  have hmin_k'₀ : p3Objective n N d k'₀ = sInf S_p3 := hk'₀_min
  have hsInf_le : sInf S_p3 ≤ p3Objective n N d (fwdDiff n k) :=
    Nat.sInf_le ⟨⟨fwdDiff n k, sum_fwdDiff_eq_zero n k⟩, rfl⟩
  have hk'₀_abs : ∀ i : Fin (n + 1), |k'₀ i| ≤ 1 :=
    abs_le_one_of_minimizes_p3 hN1 hd_sum hd_bound hk'₀_sum
      (fun k'' hk'' ↦ hmin_k'₀.symm ▸ Nat.sInf_le ⟨⟨k'', hk''⟩, rfl⟩)
  obtain ⟨hP_disj, hP_off, hP_eq⟩ := k'ToPairs_spec hk'₀_sum hk'₀_abs
  have h_gain_bound := sum_pairGain_le_optimal_greedy hN1 g hd_bound hP_disj
  have h_obj_id := sum_natAbs_add_pairsToK'_eq (N := N) d hP_disj hP_off
  rw [hP_eq] at h_obj_id
  have h_even_d : 2 ∣ ∑ i : Fin (n + 1), (d i).natAbs := even_sum_natAbs_of_sum_eq_zero hd_sum
  have h_even_dk : 2 ∣ ∑ i : Fin (n + 1), (d i + (N : ℤ) * k'₀ i).natAbs :=
    even_sum_natAbs_of_sum_eq_zero (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, hk'₀_sum, mul_zero, add_zero])
  dsimp only [d, g] at h_obj_id h_even_d h_even_dk h_gain_bound
  have h_opt_le : optimalFormula fUnlock fLock ≤
      p3Objective n N (fwdDiff n (combToInt (diffComb fUnlock fLock))) k'₀ := by
    dsimp [p3Objective]
    rw [optimalFormula_def]
    dsimp only
    omega
  have h_p3_le : p3Objective n N d (fwdDiff n k) ≤ moveSeqCost ms := hcost_ge
  dsimp only [d, g] at hsInf_le h_p3_le
  rw [← hk'₀_min] at hsInf_le
  dsimp only [d, g] at hsInf_le
  omega

/-- Lower bound in Theorem 1 (`thm:main`) for sequential single rotations. -/
theorem optimalFormula_le_rotation_length {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) (rs : List (Rotation n))
    (h : IsRotationSeq fUnlock fLock rs) :
    optimalFormula fUnlock fLock ≤ rs.length := by
  obtain ⟨hfeas, hcost⟩ := isFeasibleP1_rotationsToMoves_of_isRotationSeq h
  rw [← hcost]
  exact optimalFormula_le_moveSeqCost fUnlock fLock (rotationsToMoves rs) hfeas

/-- Optimal greedy pair set `P = {(i_1^+, i_1^-), …, (i_K^+, i_K^-)}` (`eq:gains`). -/
noncomputable def optimalPairs {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  let g := combToInt (diffComb fUnlock fLock)
  let d := fwdDiff n g
  let ps := sortedPosJumps n g
  let ns := sortedNegJumps n g
  let K := min ps.length ns.length
  ((Finset.range K).filter (fun k ↦
    (N : ℤ) ≤ ((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ))).image
    (fun k ↦ (ps.getD k 0, ns.getD k 0))

/-- Optimal difference vector `k' : Fin (n + 1) → {-1, 0, 1}` induced by `optimalPairs`. -/
noncomputable def optimalK' {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) :
    Fin (n + 1) → ℤ :=
  pairsToK' (optimalPairs fUnlock fLock)

/-- Optimal multiplier vector `k(i) = ∑_{j=0}^{i-1} k'(j)`
(`UnlockingYourBikeTheEasyWay.tex:435`). -/
noncomputable def optimalK {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) : Fin n → ℤ :=
  cumulPrefix n (optimalK' fUnlock fLock)

/-- Target integer function `g = f^{\mathrm{diff}} + N k`
(`UnlockingYourBikeTheEasyWay.tex:439`). -/
noncomputable def optimalTargetG {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) :
    Fin n → ℤ :=
  fun i ↦ combToInt (diffComb fUnlock fLock) i + (N : ℤ) * optimalK fUnlock fLock i

/-- Constructive optimal interval-move sequence (`eq:optimal-rep`). -/
noncomputable def optimalIntervalMoves {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) :
    List (IntervalMove n) :=
  canonicalIntervalMoves n (optimalTargetG fUnlock fLock)

/-- Constructive optimal sequence of single rotations. -/
noncomputable def optimalRotations {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) :
    List (Rotation n) :=
  movesToRotations (optimalIntervalMoves fUnlock fLock)

theorem optimalPairs_spec {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) :
    IsDisjointPairSet (optimalPairs fUnlock fLock) ∧
      (∀ p ∈ optimalPairs fUnlock fLock, p.1 ≠ p.2) ∧
      ∑ p ∈ optimalPairs fUnlock fLock,
        pairGain N (fwdDiff n (combToInt (diffComb fUnlock fLock))) p.1 p.2 =
      2 * ((∑ k ∈ Finset.range
          (min (sortedPosJumps n (combToInt (diffComb fUnlock fLock))).length
            (sortedNegJumps n (combToInt (diffComb fUnlock fLock))).length),
        (((fwdDiff n (combToInt (diffComb fUnlock fLock))
              ((sortedPosJumps n (combToInt (diffComb fUnlock fLock))).getD k 0)).natAbs +
            (fwdDiff n (combToInt (diffComb fUnlock fLock))
              ((sortedNegJumps n (combToInt (diffComb fUnlock fLock))).getD k 0)).natAbs : ℤ) -
          (N : ℤ)).toNat : ℕ) : ℤ) := by
  dsimp [optimalPairs]
  set g := combToInt (diffComb fUnlock fLock)
  set d := fwdDiff n g
  set ps := sortedPosJumps n g
  set ns := sortedNegJumps n g
  set K := min ps.length ns.length
  set S := (Finset.range K).filter (fun k ↦
    (N : ℤ) ≤ ((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ))
  have hd_bound : ∀ i : Fin (n + 1), |d i| ≤ (N : ℤ) - 1 :=
    abs_fwdDiff_le (combToInt_nonneg (diffComb fUnlock fLock))
      (combToInt_lt (diffComb fUnlock fLock))
  have h_pos_mem : ∀ k < K, ps.getD k 0 ∈ posJumps n g := by
    intro k hk
    have hk_ps : k < ps.length := lt_of_lt_of_le hk (min_le_left _ _)
    rw [← Finset.mem_toList, ← (sortedPosJumps_perm n g).mem_iff]
    have hget : ps.getD k 0 = ps[k] := by simp [List.getD_eq_getElem?_getD, hk_ps]
    rw [hget]
    exact List.getElem_mem hk_ps
  have h_neg_mem : ∀ k < K, ns.getD k 0 ∈ negJumps n g := by
    intro k hk
    have hk_ns : k < ns.length := lt_of_lt_of_le hk (min_le_right _ _)
    rw [← Finset.mem_toList, ← (sortedNegJumps_perm n g).mem_iff]
    have hget : ns.getD k 0 = ns[k] := by simp [List.getD_eq_getElem?_getD, hk_ns]
    rw [hget]
    exact List.getElem_mem hk_ns
  have h_disj_pn : ∀ k₁ < K, ∀ k₂ < K, ps.getD k₁ 0 ≠ ns.getD k₂ 0 := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := mem_posJumps.mp (h_pos_mem k₁ hk₁)
    have h2 := mem_negJumps.mp (h_neg_mem k₂ hk₂)
    rw [heq] at h1
    omega
  have h_inj_ps : ∀ k₁ < K, ∀ k₂ < K, ps.getD k₁ 0 = ps.getD k₂ 0 → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ < ps.length := lt_of_lt_of_le hk₁ (min_le_left _ _)
    have h2 : k₂ < ps.length := lt_of_lt_of_le hk₂ (min_le_left _ _)
    have hg1 : ps.getD k₁ 0 = ps[k₁] := by simp [List.getD_eq_getElem?_getD, h1]
    have hg2 : ps.getD k₂ 0 = ps[k₂] := by simp [List.getD_eq_getElem?_getD, h2]
    rw [hg1, hg2] at heq
    exact (sortedPosJumps_nodup n g).getElem_inj_iff.mp heq
  have h_inj_ns : ∀ k₁ < K, ∀ k₂ < K, ns.getD k₁ 0 = ns.getD k₂ 0 → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ < ns.length := lt_of_lt_of_le hk₁ (min_le_right _ _)
    have h2 : k₂ < ns.length := lt_of_lt_of_le hk₂ (min_le_right _ _)
    have hg1 : ns.getD k₁ 0 = ns[k₁] := by simp [List.getD_eq_getElem?_getD, h1]
    have hg2 : ns.getD k₂ 0 = ns[k₂] := by simp [List.getD_eq_getElem?_getD, h2]
    rw [hg1, hg2] at heq
    exact (sortedNegJumps_nodup n g).getElem_inj_iff.mp heq
  refine ⟨?_, ?_, ?_⟩
  · rw [isDisjointPairSet_iff]
    intro p hp q hq hpq
    obtain ⟨k₁, hk₁S, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k₂, hk₂S, rfl⟩ := Finset.mem_image.mp hq
    have hk₁ : k₁ < K := Finset.mem_range.mp (Finset.mem_filter.mp hk₁S).1
    have hk₂ : k₂ < K := Finset.mem_range.mp (Finset.mem_filter.mp hk₂S).1
    have hne : k₁ ≠ k₂ := fun h ↦ by subst h; exact hpq rfl
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hne (h_inj_ps k₁ hk₁ k₂ hk₂ h)
    · exact h_disj_pn k₁ hk₁ k₂ hk₂ h
    · exact h_disj_pn k₂ hk₂ k₁ hk₁ h.symm
    · exact hne (h_inj_ns k₁ hk₁ k₂ hk₂ h)
  · intro p hp
    obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hp
    have hk : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
    exact h_disj_pn k hk k hk
  · rw [Finset.sum_image]
    · have h_each : ∀ k ∈ S,
          pairGain N d (ps.getD k 0) (ns.getD k 0) =
          2 * ((((d (ps.getD k 0)).natAbs +
            (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat : ℕ) := by
        intro k hkS
        obtain ⟨hkR, hge⟩ := Finset.mem_filter.mp hkS
        have hk : k < K := Finset.mem_range.mp hkR
        rw [pairGain_eq_two_mul_of_pos_neg hd_bound
          (mem_posJumps.mp (h_pos_mem k hk)) (mem_negJumps.mp (h_neg_mem k hk)),
          ← Int.natCast_natAbs, ← Int.natCast_natAbs]
        have htoNat : ((((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ) -
            (N : ℤ)).toNat : ℤ) =
            ((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        omega
      rw [Finset.sum_congr rfl h_each, ← Finset.mul_sum, ← Nat.cast_sum]
      congr 2
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K)
        (fun k ↦ (N : ℤ) ≤ ((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ))]
      have hzero : ∑ k ∈ (Finset.range K).filter (fun k ↦
          ¬ ((N : ℤ) ≤ ((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ))),
          (((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot := (Finset.mem_filter.mp hk).2
        exact Int.toNat_eq_zero.mpr (by omega)
      rw [hzero, add_zero]
    · intro k₁ hk₁S k₂ hk₂S heq
      have hk₁ : k₁ < K := Finset.mem_range.mp (Finset.mem_filter.mp hk₁S).1
      have hk₂ : k₂ < K := Finset.mem_range.mp (Finset.mem_filter.mp hk₂S).1
      exact h_inj_ps k₁ hk₁ k₂ hk₂ (congrArg Prod.fst heq)

theorem isFeasibleP1_optimalIntervalMoves {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) :
    IsFeasibleP1 fUnlock fLock (optimalIntervalMoves fUnlock fLock) := by
  rw [isFeasibleP1_iff_exists_intComb]
  exact ⟨optimalK fUnlock fLock,
    representsInt_canonicalIntervalMoves n (optimalTargetG fUnlock fLock)⟩

theorem moveSeqCost_optimalIntervalMoves {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) :
    moveSeqCost (optimalIntervalMoves fUnlock fLock) = optimalFormula fUnlock fLock := by
  dsimp [optimalIntervalMoves]
  rw [moveSeqCost_canonicalIntervalMoves, ← intCost_eq_sum_intPosPart]
  change p2Objective n N fUnlock fLock (optimalK fUnlock fLock) = optimalFormula fUnlock fLock
  rw [p2Objective_eq_p3Objective]
  have hsum_k' : ∑ i : Fin (n + 1), optimalK' fUnlock fLock i = 0 :=
    sum_pairsToK'_eq_zero (optimalPairs fUnlock fLock)
  have hfwd : fwdDiff n (optimalK fUnlock fLock) = optimalK' fUnlock fLock := by
    ext i
    exact fwdDiff_cumulPrefix_of_sum_eq_zero hsum_k' i
  rw [hfwd]
  obtain ⟨hP_disj, hP_off, hP_gain⟩ := optimalPairs_spec fUnlock fLock
  set g := combToInt (diffComb fUnlock fLock)
  set d := fwdDiff n g
  have h_obj := sum_natAbs_add_pairsToK'_eq (N := N) d hP_disj hP_off
  change ((∑ i : Fin (n + 1), (d i + (N : ℤ) * optimalK' fUnlock fLock i).natAbs : ℕ) : ℤ) =
    ((∑ i : Fin (n + 1), (d i).natAbs : ℕ) : ℤ) -
      ∑ p ∈ optimalPairs fUnlock fLock, pairGain N d p.1 p.2 at h_obj
  rw [hP_gain] at h_obj
  have h_even_f :=
    even_sum_natAbs_of_sum_eq_zero (sum_fwdDiff_eq_zero n (combToInt (diffComb fUnlock fLock)))
  subst d g
  dsimp [p3Objective]
  rw [optimalFormula_def]
  dsimp only
  omega

theorem isRotationSeq_optimalRotations {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) :
    IsRotationSeq fUnlock fLock (optimalRotations fUnlock fLock) :=
  isRotationSeq_movesToRotations_of_isFeasibleP1 (isFeasibleP1_optimalIntervalMoves fUnlock fLock)

theorem length_optimalRotations {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) :
    (optimalRotations fUnlock fLock).length = optimalFormula fUnlock fLock := by
  dsimp [optimalRotations]
  rw [length_movesToRotations, moveSeqCost_optimalIntervalMoves]

/-- Theorem 1 (`thm:main`, `eq:formula`): minimum interval-move cost for `(P1)` equals
`optimalFormula fUnlock fLock`. -/
theorem sInf_feasibleP1_eq_optimalFormula {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) :
    sInf (Set.range (fun p : { ms : List (IntervalMove n) // IsFeasibleP1 fUnlock fLock ms } ↦
      moveSeqCost p.1)) = optimalFormula fUnlock fLock := by
  apply le_antisymm
  · rw [← moveSeqCost_optimalIntervalMoves fUnlock fLock]
    exact Nat.sInf_le ⟨⟨optimalIntervalMoves fUnlock fLock,
      isFeasibleP1_optimalIntervalMoves fUnlock fLock⟩, rfl⟩
  · refine le_csInf ⟨moveSeqCost (optimalIntervalMoves fUnlock fLock),
      ⟨optimalIntervalMoves fUnlock fLock, isFeasibleP1_optimalIntervalMoves fUnlock fLock⟩, rfl⟩ ?_
    rintro _ ⟨⟨ms, hms⟩, rfl⟩
    exact optimalFormula_le_moveSeqCost fUnlock fLock ms hms

/-- Theorem 1 (`thm:main`): minimum number of sequential single rotations transforming `fLock` into
`fUnlock` equals `optimalFormula fUnlock fLock`. -/
theorem sInf_rotationSeq_eq_optimalFormula {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) :
    sInf (Set.range (fun p : { rs : List (Rotation n) // IsRotationSeq fUnlock fLock rs } ↦
      p.1.length)) = optimalFormula fUnlock fLock := by
  apply le_antisymm
  · rw [← length_optimalRotations fUnlock fLock]
    exact Nat.sInf_le ⟨⟨optimalRotations fUnlock fLock,
      isRotationSeq_optimalRotations fUnlock fLock⟩, rfl⟩
  · refine le_csInf ⟨(optimalRotations fUnlock fLock).length,
      ⟨optimalRotations fUnlock fLock, isRotationSeq_optimalRotations fUnlock fLock⟩, rfl⟩ ?_
    rintro _ ⟨⟨rs, hrs⟩, rfl⟩
    exact optimalFormula_le_rotation_length fUnlock fLock rs hrs

/-- Real-valued display formula (`eq:formula`) for the optimal value of `(P1)`. -/
theorem sInf_feasibleP1_cast_real_eq {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) :
    ((sInf (Set.range (fun p : { ms : List (IntervalMove n) // IsFeasibleP1 fUnlock fLock ms } ↦
        moveSeqCost p.1)) : ℕ) : ℝ) =
      (1 / 2 : ℝ) * ∑ i : Fin (n + 1), |(fwdDiff n (combToInt (diffComb fUnlock fLock)) i : ℝ)| -
        ∑ k ∈ Finset.range
          (min (posJumps n (combToInt (diffComb fUnlock fLock))).card
            (negJumps n (combToInt (diffComb fUnlock fLock))).card),
          max ((|(fwdDiff n (combToInt (diffComb fUnlock fLock))
                ((sortedPosJumps n (combToInt (diffComb fUnlock fLock))).getD k 0) : ℝ)| +
              |(fwdDiff n (combToInt (diffComb fUnlock fLock))
                ((sortedNegJumps n (combToInt (diffComb fUnlock fLock))).getD k 0) : ℝ)|) -
            (N : ℝ)) 0 := by
  rw [sInf_feasibleP1_eq_optimalFormula, optimalFormula_cast_real]

/-- Remark 8 (`UnlockingYourBikeTheEasyWay.tex:423`): allowing real-valued rotation weights
`c_j ∈ ℝ` does not decrease the optimal cost below `optimalFormula fUnlock fLock`. -/
theorem optimalFormula_le_realMoveSeqCost {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) (ms : List (RealIntervalMove n))
    (h : IsFeasibleRealP1 fUnlock fLock ms) :
    ((optimalFormula fUnlock fLock : ℕ) : ℝ) ≤ realMoveSeqCost ms := by
  rw [isFeasibleRealP1_iff] at h
  obtain ⟨k, hk⟩ := h
  let q₀ : Fin n → ℤ := fun i ↦ ((fUnlock i : ℤ) - (fLock i : ℤ)) / (N : ℤ)
  let g : Fin n → ℤ := fun i ↦ combToInt (diffComb fUnlock fLock) i + (N : ℤ) * (q₀ i + k i)
  have hrep : RepresentsReal (fun i ↦ (g i : ℝ)) ms := by
    rw [representsReal_iff]
    intro i
    have hdiv : ((fUnlock i : ℤ) - (fLock i : ℤ)).emod N +
        (N : ℤ) * (((fUnlock i : ℤ) - (fLock i : ℤ)) / N) =
        (fUnlock i : ℤ) - (fLock i : ℤ) :=
      Int.emod_add_mul_ediv _ _
    rw [← diffComb_val] at hdiv
    have hg_eq : (g i : ℝ) = ((fUnlock i : ℝ) - (fLock i : ℝ)) + (N : ℝ) * (k i : ℝ) := by
      dsimp [g, q₀]
      rw [combToInt_apply]
      have hcast : ((diffComb fUnlock fLock i : ℕ) : ℤ) +
          (N : ℤ) * ((((fUnlock i : ℤ) - (fLock i : ℤ)) / (N : ℤ)) + k i) =
          (fUnlock i : ℤ) - (fLock i : ℤ) + (N : ℤ) * k i := by
        linarith
      exact_mod_cast hcast
    rw [hg_eq, hk i]
  have hreal_lb := sum_intPosPart_fwdDiff_le_realCost n g ms hrep
  have hint_lb : optimalFormula fUnlock fLock ≤ ∑ i : Fin (n + 1), intPosPart (fwdDiff n g i) := by
    rw [← intCost_eq_sum_intPosPart]
    change optimalFormula fUnlock fLock ≤ p2Objective n N fUnlock fLock (fun i ↦ q₀ i + k i)
    dsimp [p2Objective]
    rw [← sInf_feasibleP1_eq_optimalFormula]
    obtain ⟨ms_int, hms_rep, hms_cost⟩ := exists_min_representsInt n g
    rw [← hms_cost]
    have hfeas : IsFeasibleP1 fUnlock fLock ms_int :=
      (isFeasibleP1_iff_exists_intComb fUnlock fLock ms_int).mpr ⟨fun i ↦ q₀ i + k i, hms_rep⟩
    exact Nat.sInf_le ⟨⟨ms_int, hfeas⟩, rfl⟩
  have hint_lb_real : ((optimalFormula fUnlock fLock : ℕ) : ℝ) ≤
      ((∑ i : Fin (n + 1), intPosPart (fwdDiff n g i) : ℕ) : ℝ) := by
    exact_mod_cast hint_lb
  exact le_trans hint_lb_real hreal_lb

end

end Papers.arxiv_2308_10321
