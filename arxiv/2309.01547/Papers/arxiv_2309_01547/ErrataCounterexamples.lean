module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_01547.LevEquivalence

import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity Witness and Counterexamples for Source Discrepancies 1 and 2

This module provides:
1. A non-degenerate two-dimensional non-vacuity witness `nonvacuity_2d_witness` inhabiting
   `PeriodicPointSet 2` with three distinct torus residues and strictly positive $L_\infty$ and
   shifted $L_q$ discrepancies satisfying the repaired Main Identity, Lemma 1, Lemma 2, Lemma 3,
   and Lev's equivalence.
2. `erratum1_noAbs_counterexample`: a three-point one-dimensional periodic distribution showing
   that omitting the absolute value in the definition of $\lambda_J^*[\mathscr{D}]$ (`main.tex`,
   line 322) makes $\lambda^*[\mathscr{D}]$ strictly smaller than $\sup_Z |\lambda[\mathscr{D}+Z]|$
   and refutes the literal upper bound in Lemma 1.
3. `erratum2_lemma2_counterexample`: the three-dimensional integer lattice $\mathbb{Z}^3$ showing
   that the literal exponent $2^{d - |J|}$ in Lemma 2 (`\label{eq:22}`, `main.tex` line 376) fails
   for all $0 < q \le \infty$.

## Main declarations

* `Papers.arxiv_2309_01547.nonvacuity_2d_witness`
* `Papers.arxiv_2309_01547.erratum1_noAbs_counterexample`
* `Papers.arxiv_2309_01547.erratum2_lemma2_counterexample`

## Source correspondence

Tests and refutes the un-repaired literal statements on lines 322, 348, and
376 of M. M. Skriganov, *Discrepancies and their means*, `arXiv:2309.01547v1`.

## Formalization Notes

See `Papers/arxiv_2309_01547/README.md` (`## Formalization Notes`) for full documentation of the
first two statement discrepancies (and `LevPaperCounterexample.lean` for the third).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 1. Non-Degenerate Two-Dimensional Non-Vacuity Witness -/

private noncomputable def witness2DPts : Fin 3 → Fin 2 → ℝ :=
  ![![0, 0], ![1 / 2, 1 / 3], ![1 / 4, 3 / 4]]

private lemma witness2DPts_inj :
    Function.Injective (fun k ↦ toUnitTorus (witness2DPts k)) := by
  intro i j hij
  rw [toUnitTorus_eq_iff_fract_eq] at hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have h := hij 0
    simp [witness2DPts] at h
    norm_num at h

private noncomputable def witness2DDist : PeriodicPointSet 2 := by
  classical exact PeriodicPointSet.ofFinset (Finset.univ.image witness2DPts)

private lemma witness2DDist_residues_eq [DecidableEq (UnitAddTorus (Fin 2))] :
    witness2DDist.residues = Finset.univ.image (fun k ↦ toUnitTorus (witness2DPts k)) := by
  classical
  change (PeriodicPointSet.ofFinset (Finset.univ.image witness2DPts)).residues = _
  rw [PeriodicPointSet.residues_ofFinset, Finset.image_image]
  rfl

private lemma witness2DDist_linf_ge : (61 / 64 : ℝ) ≤ linfDiscrepancy witness2DDist := by
  classical
  let Y : Fin 2 → ℝ := ![1 / 8, 1 / 8]
  have hY : Y ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [Y], fun i ↦ by fin_cases i <;> norm_num [Y]⟩
  have hsum : distLocalDiscrepancy witness2DDist Y = 61 / 64 := by
    rw [distLocalDiscrepancy_def, witness2DDist_residues_eq,
      Finset.sum_image (fun k₁ _ k₂ _ h ↦ witness2DPts_inj h)]
    simp_rw [torusPointDiscrepancy_toUnitTorus, pointDiscrepancy_def, boxInd_def,
      partialBoxInd_def, boxVol_def, partialBoxVol_def, Fin.sum_univ_three, Fin.prod_univ_two,
      witness2DPts, Y]
    simp [fractBoxInd_def]
    norm_num
  calc (61 / 64 : ℝ) = |distLocalDiscrepancy witness2DDist Y| := by rw [hsum]; norm_num
    _ ≤ linfDiscrepancy witness2DDist :=
      abs_distLocalDiscrepancy_le_linfDiscrepancy witness2DDist hY

/-- Non-degenerate 2D non-vacuity witness: the three-point configuration
`{(0, 0), (1/2, 1/3), (1/4, 3/4)} + ℤ²` has `3` distinct residues on `𝕋²`, strictly positive
`linfDiscrepancy` and `shiftedLpDiscrepancy` for both `q = 1/2` and `q = 2`, and jointly inhabits
the Main Identity, Lemma 1, repaired Lemma 2, Lemma 3, and Lev's equivalence. -/
theorem nonvacuity_2d_witness :
    ∃ D : PeriodicPointSet 2,
      D.residues.card = 3 ∧
      0 < linfDiscrepancy D ∧
      0 < shiftedLpDiscrepancy (1 / 2) D ∧
      0 < shiftedLpDiscrepancy 2 D ∧
      linfDiscrepancy D ≤ ∑ J : Finset (Fin 2), (2 : ℝ) ^ J.card * shiftedPartialMean J D ∧
      ((2 : ℝ) ^ ((({0} : Finset (Fin 2)).card : ℤ) - (2 : ℤ)) *
        shiftedPartialMean {0} D ≤ shiftedLpDiscrepancy 2 D) ∧
      (3 : ℝ) ^ (-(2 : ℤ)) * shiftedLpDiscrepancy (1 / 2) D ≤ linfDiscrepancy D ∧
      linfDiscrepancy D ≤ levEquivSharpConst 2 (1 / 2) * shiftedLpDiscrepancy (1 / 2) D := by
  classical
  have hLpos : 0 < linfDiscrepancy witness2DDist :=
    lt_of_lt_of_le (by norm_num) witness2DDist_linf_ge
  refine ⟨witness2DDist, ?_, hLpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witness2DDist_residues_eq, Finset.card_image_of_injective _ witness2DPts_inj,
      Finset.card_fin]
  · have hup := (lev_equivalence_sharp (d := 2) (q := 1 / 2) (by norm_num) witness2DDist).2
    by_contra hle
    have h0 : shiftedLpDiscrepancy (1 / 2) witness2DDist = 0 :=
      le_antisymm (not_lt.mp hle) (shiftedLpDiscrepancy_nonneg (by norm_num) witness2DDist)
    rw [h0, mul_zero] at hup
    linarith
  · have hup := (lev_equivalence_sharp (d := 2) (q := 2) (by norm_num) witness2DDist).2
    by_contra hle
    have h0 : shiftedLpDiscrepancy 2 witness2DDist = 0 :=
      le_antisymm (not_lt.mp hle) (shiftedLpDiscrepancy_nonneg (by norm_num) witness2DDist)
    rw [h0, mul_zero] at hup
    linarith
  · exact linfDiscrepancy_le_sum_two_pow_mul_shiftedPartialMean witness2DDist
  · exact two_zpow_mul_shiftedPartialMean_le_shiftedLpDiscrepancy (by norm_num) witness2DDist {0}
  · exact (lev_equivalence_sharp (d := 2) (q := 1 / 2) (by norm_num) witness2DDist).1
  · exact (lev_equivalence_sharp (d := 2) (q := 1 / 2) (by norm_num) witness2DDist).2

/-! ### 2. Erratum 1 Counterexample (Un-Absoluted `λ_J^*` on `main.tex:322` and Lemma 1) -/

private noncomputable def erratum1Pts : Fin 3 → Fin 1 → ℝ :=
  ![![0], ![1 / 4], ![1 / 3]]

private lemma erratum1Pts_inj :
    Function.Injective (fun k ↦ toUnitTorus (erratum1Pts k)) := by
  intro i j hij
  rw [toUnitTorus_eq_iff_fract_eq] at hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have h := hij 0
    simp [erratum1Pts] at h
    norm_num at h

private noncomputable def erratum1Dist : PeriodicPointSet 1 := by
  classical exact PeriodicPointSet.ofFinset (Finset.univ.image erratum1Pts)

private lemma erratum1Dist_residues_eq [DecidableEq (UnitAddTorus (Fin 1))] :
    erratum1Dist.residues = Finset.univ.image (fun k ↦ toUnitTorus (erratum1Pts k)) := by
  classical
  change (PeriodicPointSet.ofFinset (Finset.univ.image erratum1Pts)).residues = _
  rw [PeriodicPointSet.residues_ofFinset, Finset.image_image]
  rfl

private lemma erratum1Dist_mean_shift (Z : Fin 1 → ℝ) :
    distPartialMean Finset.univ (erratum1Dist.shift Z) =
      (1 - Int.fract (Z 0)) + (1 - Int.fract (1 / 4 + Z 0)) +
        (1 - Int.fract (1 / 3 + Z 0)) - 3 / 2 := by
  classical
  rw [distPartialMean_def, PeriodicPointSet.shift_def, erratum1Dist.sum_residues_torusShift,
    erratum1Dist_residues_eq, Finset.sum_image (fun k₁ _ k₂ _ h ↦ erratum1Pts_inj h)]
  have hterm (k : Fin 3) :
      torusPartialPointMean Finset.univ (toUnitTorus (erratum1Pts k) + toUnitTorus Z) =
        1 - Int.fract (erratum1Pts k 0 + Z 0) - 2⁻¹ := by
    rw [← map_add, torusPartialPointMean_toUnitTorus, partialPointMean_eq_prod_sub]
    simp
  simp_rw [hterm, Fin.sum_univ_three, erratum1Pts]
  norm_num
  ring

private lemma erratum1Dist_mean_shift_le {Z : Fin 1 → ℝ} (hZ : Z ∈ Set.Icc (0 : Fin 1 → ℝ) 1) :
    distPartialMean Finset.univ (erratum1Dist.shift Z) ≤ 11 / 12 := by
  rw [erratum1Dist_mean_shift]
  set z := Z 0
  have hz0 : 0 ≤ z := hZ.1 0
  have hz1 : z ≤ 1 := hZ.2 0
  rcases eq_or_lt_of_le hz1 with hz_eq | hz_lt
  · rw [hz_eq, Int.fract_one]
    have h1 : Int.fract (1 / 4 + (1 : ℝ)) = 1 / 4 := by
      rw [Int.fract_add_one, Int.fract_eq_self.mpr (by norm_num)]
    have h2 : Int.fract (1 / 3 + (1 : ℝ)) = 1 / 3 := by
      rw [Int.fract_add_one, Int.fract_eq_self.mpr (by norm_num)]
    rw [h1, h2]
    norm_num
  · have hfz : Int.fract z = z := Int.fract_eq_self.mpr ⟨hz0, hz_lt⟩
    rw [hfz]
    by_cases h23 : z < 2 / 3
    · have hf1 : Int.fract (1 / 4 + z) = 1 / 4 + z :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      have hf2 : Int.fract (1 / 3 + z) = 1 / 3 + z :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hf1, hf2]
      linarith
    · push Not at h23
      have hf2 : Int.fract (1 / 3 + z) = z - 2 / 3 := by
        rw [show (1 / 3 : ℝ) + z = (z - 2 / 3) + 1 by ring, Int.fract_add_one,
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hf2]
      by_cases h34 : z < 3 / 4
      · have hf1 : Int.fract (1 / 4 + z) = 1 / 4 + z :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hf1]
        linarith
      · push Not at h34
        have hf1 : Int.fract (1 / 4 + z) = z - 3 / 4 := by
          rw [show (1 / 4 : ℝ) + z = (z - 3 / 4) + 1 by ring, Int.fract_add_one,
            Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hf1]
        linarith

/-- Counterexample for Erratum 1 (`main.tex` line 322 and Lemma 1 `\label{eq:21}`): on the
three-point 1D periodic distribution `{0, 1/4, 1/3} + ℤ`, the literal un-absoluted supremum
`shiftedPartialMeanNoAbs` is strictly smaller than the repaired `shiftedPartialMean`, and the
literal Lemma 1 upper bound `L_∞[D] ≤ ∑_J 2^{|J|} λ_J^*[D]` fails without absolute values. -/
theorem erratum1_noAbs_counterexample :
    ∃ D : PeriodicPointSet 1,
      D.residues.Nonempty ∧
      shiftedPartialMeanNoAbs Finset.univ D < shiftedPartialMean Finset.univ D ∧
      ∑ J : Finset (Fin 1), (2 : ℝ) ^ J.card * shiftedPartialMeanNoAbs J D <
        linfDiscrepancy D := by
  classical
  refine ⟨erratum1Dist, ?_, ?_, ?_⟩
  · refine ⟨toUnitTorus (erratum1Pts 0), ?_⟩
    rw [erratum1Dist_residues_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  · have hnoabs : shiftedPartialMeanNoAbs Finset.univ erratum1Dist ≤ 11 / 12 := by
      rw [shiftedPartialMeanNoAbs_def]
      refine csSup_le ⟨distPartialMean Finset.univ (erratum1Dist.shift 0), 0,
        ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨Z, hZ, rfl⟩
      exact erratum1Dist_mean_shift_le hZ
    have habs : (23 / 24 : ℝ) ≤ shiftedPartialMean Finset.univ erratum1Dist := by
      let Z : Fin 1 → ℝ := ![5 / 8]
      have hval : distPartialMean Finset.univ (erratum1Dist.shift Z) = -(23 / 24) := by
        rw [erratum1Dist_mean_shift]
        simp only [Z, Matrix.cons_val_zero]
        have hf0 : Int.fract (5 / 8 : ℝ) = 5 / 8 := Int.fract_eq_self.mpr (by norm_num)
        have hf1 : Int.fract (1 / 4 + (5 / 8 : ℝ)) = 7 / 8 := by
          rw [show (1 / 4 : ℝ) + 5 / 8 = 7 / 8 by norm_num, Int.fract_eq_self.mpr (by norm_num)]
        have hf2 : Int.fract (1 / 3 + (5 / 8 : ℝ)) = 23 / 24 := by
          rw [show (1 / 3 : ℝ) + 5 / 8 = 23 / 24 by norm_num, Int.fract_eq_self.mpr (by norm_num)]
        rw [hf0, hf1, hf2]
        norm_num
      calc (23 / 24 : ℝ) = |distPartialMean Finset.univ (erratum1Dist.shift Z)| := by
            rw [hval]; norm_num
        _ ≤ shiftedPartialMean Finset.univ erratum1Dist :=
            abs_distPartialMean_shift_le_shiftedPartialMean Finset.univ erratum1Dist Z
    linarith
  · have hnoabs : shiftedPartialMeanNoAbs Finset.univ erratum1Dist ≤ 11 / 12 := by
      rw [shiftedPartialMeanNoAbs_def]
      refine csSup_le ⟨distPartialMean Finset.univ (erratum1Dist.shift 0), 0,
        ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨Z, hZ, rfl⟩
      exact erratum1Dist_mean_shift_le hZ
    have h0 : shiftedPartialMeanNoAbs (∅ : Finset (Fin 1)) erratum1Dist = 0 := by
      have hne : (Set.Icc (0 : Fin 1 → ℝ) 1).Nonempty := ⟨0, le_rfl, fun _ ↦ zero_le_one⟩
      simp [shiftedPartialMeanNoAbs_def, Set.Nonempty.image_const hne]
    have hsum_noabs :
        ∑ J : Finset (Fin 1), (2 : ℝ) ^ J.card * shiftedPartialMeanNoAbs J erratum1Dist ≤
          11 / 6 := by
      have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
      rw [huniv, Finset.sum_pair (by decide), h0, mul_zero, zero_add]
      have hcard : (Finset.univ : Finset (Fin 1)).card = 1 := by decide
      rw [hcard, pow_one]
      linarith
    have hlinf : (39 / 20 : ℝ) ≤ linfDiscrepancy erratum1Dist := by
      let Y : Fin 1 → ℝ := ![7 / 20]
      have hY : Y ∈ Set.Icc (0 : Fin 1 → ℝ) 1 :=
        ⟨fun i ↦ by fin_cases i; norm_num [Y], fun i ↦ by fin_cases i; norm_num [Y]⟩
      have hval : distLocalDiscrepancy erratum1Dist Y = 39 / 20 := by
        rw [distLocalDiscrepancy_def, erratum1Dist_residues_eq,
          Finset.sum_image (fun k₁ _ k₂ _ h ↦ erratum1Pts_inj h)]
        simp_rw [torusPointDiscrepancy_toUnitTorus, pointDiscrepancy_def, boxInd_def,
          partialBoxInd_def, boxVol_def, partialBoxVol_def, Fin.sum_univ_three, Fin.prod_univ_one,
          erratum1Pts, Y]
        simp [fractBoxInd_def]
        norm_num
      calc (39 / 20 : ℝ) = |distLocalDiscrepancy erratum1Dist Y| := by rw [hval]; norm_num
        _ ≤ linfDiscrepancy erratum1Dist :=
            abs_distLocalDiscrepancy_le_linfDiscrepancy erratum1Dist hY
    linarith

/-! ### 3. Erratum 2 Counterexample (Lemma 2 Literal Exponent `2^{d - |J|}` on `main.tex:376`) -/

/-- Counterexample for Erratum 2 (`main.tex` line 376): on the 3D integer
lattice `ℤ³` with `J = {0}`, the literal Lemma 2 bound `2^{d - |J|} λ_J^*[D] ≤ L_q^*[D]` fails
for every `0 < q < ∞` and for `q = ∞` (even with `shiftedPartialMeanNoAbs`), because
`2^{3 - 1} · (1/2) = 2 > 1 ≥ L_q^*[ℤ³]`. -/
theorem erratum2_lemma2_counterexample :
    ∃ (D : PeriodicPointSet 3) (J : Finset (Fin 3)),
      D.residues.Nonempty ∧
      J.Nonempty ∧
      (∀ q : ℝ, 0 < q →
        shiftedLpDiscrepancy q D < (2 : ℝ) ^ (3 - J.card) * shiftedPartialMean J D) ∧
      shiftedLinfDiscrepancy D < (2 : ℝ) ^ (3 - J.card) * shiftedPartialMean J D ∧
      (∀ q : ℝ, 0 < q →
        shiftedLpDiscrepancy q D < (2 : ℝ) ^ (3 - J.card) * shiftedPartialMeanNoAbs J D) := by
  refine ⟨PeriodicPointSet.intLattice 3, {0}, ⟨0, by simp⟩, Finset.singleton_nonempty 0, ?_, ?_, ?_⟩
  · intro q hq
    have hmean : (1 / 2 : ℝ) ≤ shiftedPartialMean {0} (PeriodicPointSet.intLattice 3) := by
      have h0 : distPartialMean {0} ((PeriodicPointSet.intLattice 3).shift 0) = 1 / 2 := by
        rw [PeriodicPointSet.shift_zero, distPartialMean_def,
          PeriodicPointSet.residues_intLattice, Finset.sum_singleton, torusPartialPointMean_def,
          fromUnitTorus_zero, partialPointMean_eq_prod_sub]
        norm_num
      calc (1 / 2 : ℝ) = |distPartialMean {0} ((PeriodicPointSet.intLattice 3).shift 0)| := by
            rw [h0]; norm_num
        _ ≤ shiftedPartialMean {0} (PeriodicPointSet.intLattice 3) :=
            abs_distPartialMean_shift_le_shiftedPartialMean {0} (PeriodicPointSet.intLattice 3) 0
    have hLq : shiftedLpDiscrepancy q (PeriodicPointSet.intLattice 3) ≤ 1 := by
      rw [shiftedLpDiscrepancy_def]
      refine csSup_le ⟨lpDiscrepancy q ((PeriodicPointSet.intLattice 3).torusShift 0), 0, rfl⟩ ?_
      rintro _ ⟨w, rfl⟩
      simpa using lpDiscrepancy_le_card hq ((PeriodicPointSet.intLattice 3).torusShift w)
    have hcard : ({0} : Finset (Fin 3)).card = 1 := by decide
    rw [hcard]
    norm_num at *
    linarith
  · have hmean : (1 / 2 : ℝ) ≤ shiftedPartialMean {0} (PeriodicPointSet.intLattice 3) := by
      have h0 : distPartialMean {0} ((PeriodicPointSet.intLattice 3).shift 0) = 1 / 2 := by
        rw [PeriodicPointSet.shift_zero, distPartialMean_def,
          PeriodicPointSet.residues_intLattice, Finset.sum_singleton, torusPartialPointMean_def,
          fromUnitTorus_zero, partialPointMean_eq_prod_sub]
        norm_num
      calc (1 / 2 : ℝ) = |distPartialMean {0} ((PeriodicPointSet.intLattice 3).shift 0)| := by
            rw [h0]; norm_num
        _ ≤ shiftedPartialMean {0} (PeriodicPointSet.intLattice 3) :=
            abs_distPartialMean_shift_le_shiftedPartialMean {0} (PeriodicPointSet.intLattice 3) 0
    have hLinf : shiftedLinfDiscrepancy (PeriodicPointSet.intLattice 3) ≤ 1 := by
      rw [shiftedLinfDiscrepancy_def]
      refine csSup_le ⟨linfDiscrepancy ((PeriodicPointSet.intLattice 3).torusShift 0), 0, rfl⟩ ?_
      rintro _ ⟨w, rfl⟩
      simpa using linfDiscrepancy_le_card ((PeriodicPointSet.intLattice 3).torusShift w)
    have hcard : ({0} : Finset (Fin 3)).card = 1 := by decide
    rw [hcard]
    norm_num at *
    linarith
  · intro q hq
    have hmean : (1 / 2 : ℝ) ≤ shiftedPartialMeanNoAbs {0} (PeriodicPointSet.intLattice 3) := by
      have h0 : distPartialMean {0} ((PeriodicPointSet.intLattice 3).shift 0) = 1 / 2 := by
        rw [PeriodicPointSet.shift_zero, distPartialMean_def,
          PeriodicPointSet.residues_intLattice, Finset.sum_singleton, torusPartialPointMean_def,
          fromUnitTorus_zero, partialPointMean_eq_prod_sub]
        norm_num
      rw [← h0, shiftedPartialMeanNoAbs_def]
      exact le_csSup (bddAbove_distPartialMean_image {0} (PeriodicPointSet.intLattice 3))
        ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩
    have hLq : shiftedLpDiscrepancy q (PeriodicPointSet.intLattice 3) ≤ 1 := by
      rw [shiftedLpDiscrepancy_def]
      refine csSup_le ⟨lpDiscrepancy q ((PeriodicPointSet.intLattice 3).torusShift 0), 0, rfl⟩ ?_
      rintro _ ⟨w, rfl⟩
      simpa using lpDiscrepancy_le_card hq ((PeriodicPointSet.intLattice 3).torusShift w)
    have hcard : ({0} : Finset (Fin 3)).card = 1 := by decide
    rw [hcard]
    norm_num at *
    linarith

end Papers.arxiv_2309_01547
