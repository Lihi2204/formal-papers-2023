module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.Discrepancy.Basic
public import Papers.arxiv_2309_01547.BoxDiscrepancy
public import Papers.arxiv_2309_01547.MainIdentity
public import Papers.arxiv_2309_01547.PeriodicPointSet

import Mathlib.MeasureTheory.Function.Floor

/-!
# Distribution Discrepancies, Shifted Means, and Bridge to Geometric Discrepancies

This module defines $L_q$ and $L_\infty$ discrepancies, shifted discrepancies, and sub-torus mean
values for $\mathbb{Z}^d$-periodic point distributions $\mathscr{D} \subseteq \mathbb{R}^d$ with
finitely many residues modulo $\mathbb{Z}^d$, and bridges them to the geometric discrepancy
definitions on $[0, 1)^d$ from `PaperLib.NumberTheory.Discrepancy.Basic`.

## Main declarations

* `Papers.arxiv_2309_01547.torusPointDiscrepancy`,
  `Papers.arxiv_2309_01547.torusPartialPointMean`,
  `Papers.arxiv_2309_01547.torusAlternantPartialMean`: torus lifts of single-point discrepancy,
  partial means, and alternants.
* `Papers.arxiv_2309_01547.distLocalDiscrepancy`, `Papers.arxiv_2309_01547.lpDiscrepancy`,
  `Papers.arxiv_2309_01547.linfDiscrepancy`,
  `Papers.arxiv_2309_01547.shiftedLpDiscrepancy`,
  `Papers.arxiv_2309_01547.shiftedLinfDiscrepancy`: local discrepancy $L[\mathscr{D}, Y]$,
  $L_q[\mathscr{D}]$, $L_\infty[\mathscr{D}]$, and shifted discrepancies $L_q^*[\mathscr{D}]$,
  $L_\infty^*[\mathscr{D}]$.
* `Papers.arxiv_2309_01547.distPartialMean`, `Papers.arxiv_2309_01547.distMean`,
  `Papers.arxiv_2309_01547.shiftedPartialMean`,
  `Papers.arxiv_2309_01547.shiftedPartialMeanNoAbs`, `Papers.arxiv_2309_01547.shiftedMean`,
  `Papers.arxiv_2309_01547.distAlternantMean`: distribution mean values
  $\lambda_J[\mathscr{D}]$, $\lambda[\mathscr{D}]$, $\lambda_J^*[\mathscr{D}]$ (repaired with
  $|\cdot|$ and literal un-absoluted version), $\lambda^*[\mathscr{D}]$, and alternants
  $\lambda_J^{(\mathrm{alt})}[\mathscr{D} \mid Y_J]$.
* `Papers.arxiv_2309_01547.distLocalDiscrepancy_ofFinset_eq_localDiscrepancy`,
  `Papers.arxiv_2309_01547.linfDiscrepancy_ofFinset_eq_linfStarDiscrepancy`,
  `Papers.arxiv_2309_01547.lpDiscrepancy_two_ofFinset_eq_l2StarDiscrepancy`: bridge to
  `NumberTheory.Discrepancy.localDiscrepancy`, `linfStarDiscrepancy`, and `l2StarDiscrepancy`.

## Source correspondence

Formalizes lines 286–324 of M. M. Skriganov, *Discrepancies and their means*,
`arXiv:2309.01547v1`.

## Formalization Notes

Line 322 defines $\lambda_J^*[\mathscr{D}] = \sup_{Z \in \mathbb{K}^d} \lambda_J[\mathscr{D} +
Z]$ without absolute-value bars, whereas lines 386 and 392–397 use $|\lambda[\mathscr{D} + Z]|$
and line 357 bounds $|\lambda_J^{(\mathrm{alt})}[\mathscr{D} \mid Y_J]|$ by
$2^{|J|} \lambda_J^*[\mathscr{D}]$. Here `shiftedPartialMean` includes $|\cdot|$ and
`shiftedPartialMeanNoAbs` records the literal line-322 formula.
-/

@[expose] public section

open MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 1. Torus Lifts, Distribution Discrepancies, and Means -/

private lemma fromUnitTorus_toUnitTorus_sub_eq_int {d : ℕ} (X : Fin d → ℝ) :
    ∃ m : Fin d → ℤ, fromUnitTorus (toUnitTorus X) = X + intVecCast m := by
  refine ⟨fun j ↦ -⌊X j⌋, funext fun j ↦ ?_⟩
  simp only [fromUnitTorus_toUnitTorus, Pi.add_apply, intVecCast_apply, Int.cast_neg, Int.fract]
  ring

private lemma cubeVertexShift_add_intVecCast {d : ℕ} (J : Finset (Fin d)) (θ : J → Fin 2)
    (X : Fin d → ℝ) (m : Fin d → ℤ) (Y : Fin d → ℝ) :
    cubeVertexShift J θ (X + intVecCast m) Y = cubeVertexShift J θ X Y + intVecCast m := by
  ext j
  by_cases hj : j ∈ J
  · simp only [cubeVertexShift_of_mem θ _ Y hj, Pi.add_apply, intVecCast_apply]; ring
  · simp only [cubeVertexShift_of_notMem θ _ Y hj, Pi.add_apply]

private lemma alternant_partialPointMean_add_intVecCast {d : ℕ} (J : Finset (Fin d))
    (X : Fin d → ℝ) (m : Fin d → ℤ) (Y : Fin d → ℝ) :
    alternant J (partialPointMean J) (X + intVecCast m) Y =
      alternant J (partialPointMean J) X Y := by
  simp only [alternant_def, cubeVertexShift_add_intVecCast]
  exact Finset.sum_congr rfl fun θ _ ↦ congrArg _ (partialPointMean_add_intCast J _ m)

/-- Torus lift of the single-point discrepancy $L(X, Y)$ to $z \in \mathbb{T}^d$. -/
noncomputable def torusPointDiscrepancy {d : ℕ} (z : UnitAddTorus (Fin d)) (Y : Fin d → ℝ) : ℝ :=
  pointDiscrepancy (fromUnitTorus z) Y

/-- Definitional unfolding of `torusPointDiscrepancy`. -/
theorem torusPointDiscrepancy_def {d : ℕ} (z : UnitAddTorus (Fin d)) (Y : Fin d → ℝ) :
    torusPointDiscrepancy z Y = pointDiscrepancy (fromUnitTorus z) Y := rfl
/-- Evaluating `torusPointDiscrepancy` on `toUnitTorus X` recovers `pointDiscrepancy X Y`. -/
@[simp, grind =] theorem torusPointDiscrepancy_toUnitTorus {d : ℕ} (X Y : Fin d → ℝ) :
    torusPointDiscrepancy (toUnitTorus X) Y = pointDiscrepancy X Y := by
  obtain ⟨m, hm⟩ := fromUnitTorus_toUnitTorus_sub_eq_int X
  rw [torusPointDiscrepancy_def, hm]; exact pointDiscrepancy_add_intCast X m Y

/-- Torus lift of the partial single-point mean $\lambda_J(X)$ to $z \in \mathbb{T}^d$. -/
noncomputable def torusPartialPointMean {d : ℕ} (J : Finset (Fin d))
    (z : UnitAddTorus (Fin d)) : ℝ :=
  partialPointMean J (fromUnitTorus z)
/-- Definitional unfolding of `torusPartialPointMean`. -/
theorem torusPartialPointMean_def {d : ℕ} (J : Finset (Fin d)) (z : UnitAddTorus (Fin d)) :
    torusPartialPointMean J z = partialPointMean J (fromUnitTorus z) := rfl
/-- Evaluating `torusPartialPointMean` on `toUnitTorus X` recovers `partialPointMean J X`. -/
@[simp, grind =] theorem torusPartialPointMean_toUnitTorus {d : ℕ} (J : Finset (Fin d))
    (X : Fin d → ℝ) :
    torusPartialPointMean J (toUnitTorus X) = partialPointMean J X := by
  obtain ⟨m, hm⟩ := fromUnitTorus_toUnitTorus_sub_eq_int X
  rw [torusPartialPointMean_def, hm]; exact partialPointMean_add_intCast J X m

/-- Torus lift of the partial-mean alternant $\lambda_J^{(\mathrm{alt})}(X \mid Y_J)$ to
$z \in \mathbb{T}^d$. -/
noncomputable def torusAlternantPartialMean {d : ℕ} (J : Finset (Fin d))
    (z : UnitAddTorus (Fin d)) (Y : Fin d → ℝ) : ℝ :=
  alternant J (partialPointMean J) (fromUnitTorus z) Y
/-- Definitional unfolding of `torusAlternantPartialMean`. -/
theorem torusAlternantPartialMean_def {d : ℕ} (J : Finset (Fin d)) (z : UnitAddTorus (Fin d))
    (Y : Fin d → ℝ) :
    torusAlternantPartialMean J z Y = alternant J (partialPointMean J) (fromUnitTorus z) Y := rfl
/-- Evaluating `torusAlternantPartialMean` on `toUnitTorus X` recovers
`alternant J (partialPointMean J) X Y`. -/
@[simp, grind =] theorem torusAlternantPartialMean_toUnitTorus {d : ℕ} (J : Finset (Fin d))
    (X Y : Fin d → ℝ) :
    torusAlternantPartialMean J (toUnitTorus X) Y = alternant J (partialPointMean J) X Y := by
  obtain ⟨m, hm⟩ := fromUnitTorus_toUnitTorus_sub_eq_int X
  rw [torusAlternantPartialMean_def, hm]; exact alternant_partialPointMean_add_intVecCast J X m Y

/-- Local discrepancy $L[\mathscr{D}, Y] = \sum_{X \in \mathscr{D} / \mathbb{Z}^d} L(X, Y)$ of a
periodic point distribution $\mathscr{D}$. -/
noncomputable def distLocalDiscrepancy {d : ℕ} (D : PeriodicPointSet d) (Y : Fin d → ℝ) : ℝ :=
  ∑ z ∈ D.residues, torusPointDiscrepancy z Y
/-- Definitional unfolding of `distLocalDiscrepancy`. -/
theorem distLocalDiscrepancy_def {d : ℕ} (D : PeriodicPointSet d) (Y : Fin d → ℝ) :
    distLocalDiscrepancy D Y = ∑ z ∈ D.residues, torusPointDiscrepancy z Y := rfl
/-- Summation form of `distLocalDiscrepancy` over $\mathscr{D} \cap [0, 1)^d$. -/
theorem distLocalDiscrepancy_eq_sum_unitCubeReps {d : ℕ} (D : PeriodicPointSet d)
    (Y : Fin d → ℝ) :
    distLocalDiscrepancy D Y = ∑ X ∈ D.unitCubeReps, pointDiscrepancy X Y := by
  rw [distLocalDiscrepancy_def, D.sum_residues_eq_sum_unitCubeReps]
  exact Finset.sum_congr rfl fun X _ ↦ torusPointDiscrepancy_toUnitTorus X Y
/-- The empty periodic point distribution has zero local discrepancy. -/
@[simp] theorem distLocalDiscrepancy_empty {d : ℕ} (Y : Fin d → ℝ) :
    distLocalDiscrepancy (∅ : PeriodicPointSet d) Y = 0 := by simp [distLocalDiscrepancy_def]
/-- Local discrepancy of a torus-translated distribution $\mathscr{D} + w$. -/
theorem distLocalDiscrepancy_torusShift {d : ℕ} (D : PeriodicPointSet d)
    (w : UnitAddTorus (Fin d)) (Y : Fin d → ℝ) :
    distLocalDiscrepancy (D.torusShift w) Y =
      ∑ z ∈ D.residues, torusPointDiscrepancy (z + w) Y := by
  rw [distLocalDiscrepancy_def, D.sum_residues_torusShift]
/-- Local discrepancy of a translated distribution $\mathscr{D} + Z$ expressed over
$\mathscr{D} \cap [0, 1)^d$. -/
theorem distLocalDiscrepancy_shift {d : ℕ} (D : PeriodicPointSet d) (Z Y : Fin d → ℝ) :
    distLocalDiscrepancy (D.shift Z) Y =
      ∑ X ∈ D.unitCubeReps, pointDiscrepancy (X + Z) Y := by
  rw [PeriodicPointSet.shift_def, distLocalDiscrepancy_torusShift,
    D.sum_residues_eq_sum_unitCubeReps]
  exact Finset.sum_congr rfl fun X _ ↦ by rw [← map_add, torusPointDiscrepancy_toUnitTorus]

/-- Pointwise bound $|L[\mathscr{D}, Y]| \le |\mathscr{D} / \mathbb{Z}^d|$ for
$Y \in [0, 1]^d$. -/
theorem abs_distLocalDiscrepancy_le_card {d : ℕ} (D : PeriodicPointSet d) {Y : Fin d → ℝ}
    (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |distLocalDiscrepancy D Y| ≤ D.residues.card := by
  rw [distLocalDiscrepancy_def]
  calc |∑ z ∈ D.residues, torusPointDiscrepancy z Y|
      ≤ ∑ z ∈ D.residues, |torusPointDiscrepancy z Y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ D.residues, (1 : ℝ) :=
        Finset.sum_le_sum fun z _ ↦ abs_pointDiscrepancy_le_one (fromUnitTorus z) hY
    _ = D.residues.card := by simp

/-- Borel measurability of $Y \mapsto L[\mathscr{D}, Y]$. -/
@[fun_prop] theorem measurable_distLocalDiscrepancy {d : ℕ} (D : PeriodicPointSet d) :
    Measurable (distLocalDiscrepancy D) := by
  change Measurable fun Y ↦ ∑ z ∈ D.residues, pointDiscrepancy (fromUnitTorus z) Y
  exact Finset.measurable_sum D.residues fun z _ ↦ measurable_pointDiscrepancy (fromUnitTorus z)

private lemma volume_Icc_zero_one_pi' (ι : Type*) [Fintype ι] :
    volume (Set.Icc (0 : ι → ℝ) 1) = 1 := by
  rw [show Set.Icc (0 : ι → ℝ) 1 = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 from by
    ext y; simp [Set.mem_Icc, Pi.le_def], volume_pi_pi]
  simp [Real.volume_Icc]

private lemma measurableSet_Icc_zero_one (ι : Type*) [Countable ι] :
    MeasurableSet (Set.Icc (0 : ι → ℝ) 1) := by
  rw [show Set.Icc (0 : ι → ℝ) 1 = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 from by
    ext y; simp [Set.mem_Icc, Pi.le_def]]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Lebesgue integrability of $Y \mapsto L[\mathscr{D}, Y]$ over $[0, 1]^d$. -/
theorem integrableOn_distLocalDiscrepancy {d : ℕ} (D : PeriodicPointSet d) :
    IntegrableOn (distLocalDiscrepancy D) (Set.Icc (0 : Fin d → ℝ) 1) := by
  have hvol : volume (Set.Icc (0 : Fin d → ℝ) 1) < ⊤ := by
    rw [volume_Icc_zero_one_pi']; exact ENNReal.one_lt_top
  refine IntegrableOn.of_bound hvol (measurable_distLocalDiscrepancy D).aestronglyMeasurable
    (D.residues.card : ℝ) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc_zero_one (Fin d))] with Y hY
  rw [Real.norm_eq_abs]
  exact abs_distLocalDiscrepancy_le_card D hY

/-- Lebesgue integrability of $Y \mapsto |L[\mathscr{D}, Y]|^q$ over $[0, 1]^d$ for $q > 0$. -/
theorem integrableOn_rpow_abs_distLocalDiscrepancy {d : ℕ} {q : ℝ} (hq : 0 < q)
    (D : PeriodicPointSet d) :
    IntegrableOn (fun Y ↦ |distLocalDiscrepancy D Y| ^ q)
      (Set.Icc (0 : Fin d → ℝ) 1) volume := by
  have hvol : volume (Set.Icc (0 : Fin d → ℝ) 1) < ⊤ := by
    rw [volume_Icc_zero_one_pi']; exact ENNReal.one_lt_top
  have hm : Measurable (fun Y ↦ |distLocalDiscrepancy D Y| ^ q) :=
    ((measurable_distLocalDiscrepancy D).norm).pow_const q
  refine IntegrableOn.of_bound hvol hm.aestronglyMeasurable ((D.residues.card : ℝ) ^ q) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc_zero_one (Fin d))] with Y hY
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_distLocalDiscrepancy_le_card D hY) hq.le

/-- Distribution $L_q$-discrepancy $L_q[\mathscr{D}] = (\int_{[0, 1]^d} |L[\mathscr{D},
Y]|^q\, dY)^{1/q}$. -/
noncomputable def lpDiscrepancy {d : ℕ} (q : ℝ) (D : PeriodicPointSet d) : ℝ :=
  (∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy D Y| ^ q) ^ (1 / q)

/-- Distribution $L_\infty$-discrepancy $L_\infty[\mathscr{D}] = \sup_{Y \in [0, 1]^d}
|L[\mathscr{D}, Y]|$. -/
noncomputable def linfDiscrepancy {d : ℕ} (D : PeriodicPointSet d) : ℝ :=
  sSup ((fun Y ↦ |distLocalDiscrepancy D Y|) '' Set.Icc (0 : Fin d → ℝ) 1)

/-- Definitional unfolding of `lpDiscrepancy`. -/
theorem lpDiscrepancy_def {d : ℕ} (q : ℝ) (D : PeriodicPointSet d) :
    lpDiscrepancy q D =
      (∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy D Y| ^ q) ^ (1 / q) := rfl
/-- Definitional unfolding of `linfDiscrepancy`. -/
theorem linfDiscrepancy_def {d : ℕ} (D : PeriodicPointSet d) :
    linfDiscrepancy D =
      sSup ((fun Y ↦ |distLocalDiscrepancy D Y|) '' Set.Icc (0 : Fin d → ℝ) 1) := rfl
/-- Boundedness from above of $\{|L[\mathscr{D}, Y]| : Y \in [0, 1]^d\}$. -/
theorem bddAbove_abs_distLocalDiscrepancy_image {d : ℕ} (D : PeriodicPointSet d) :
    BddAbove ((fun Y ↦ |distLocalDiscrepancy D Y|) '' Set.Icc (0 : Fin d → ℝ) 1) :=
  ⟨D.residues.card, by rintro _ ⟨Y, hY, rfl⟩; exact abs_distLocalDiscrepancy_le_card D hY⟩
/-- Pointwise bound $|L[\mathscr{D}, Y]| \le L_\infty[\mathscr{D}]$ for $Y \in [0, 1]^d$. -/
theorem abs_distLocalDiscrepancy_le_linfDiscrepancy {d : ℕ} (D : PeriodicPointSet d)
    {Y : Fin d → ℝ} (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |distLocalDiscrepancy D Y| ≤ linfDiscrepancy D :=
  le_csSup (bddAbove_abs_distLocalDiscrepancy_image D) ⟨Y, hY, rfl⟩
/-- Nonnegativity of `linfDiscrepancy`. -/
theorem linfDiscrepancy_nonneg {d : ℕ} (D : PeriodicPointSet d) : 0 ≤ linfDiscrepancy D :=
  (abs_nonneg _).trans
    (abs_distLocalDiscrepancy_le_linfDiscrepancy D ⟨le_rfl, fun _ ↦ zero_le_one⟩)
/-- Nonnegativity of `lpDiscrepancy`. -/
theorem lpDiscrepancy_nonneg {d : ℕ} (q : ℝ) (D : PeriodicPointSet d) : 0 ≤ lpDiscrepancy q D :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
/-- At $q = 1$, $L_1[\mathscr{D}] = \int_{[0, 1]^d} |L[\mathscr{D}, Y]|\, dY$. -/
theorem lpDiscrepancy_one_eq_integral {d : ℕ} (D : PeriodicPointSet d) :
    lpDiscrepancy 1 D = ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy D Y| := by
  simp [lpDiscrepancy_def]
/-- For $q > 0$, $(L_q[\mathscr{D}])^q = \int_{[0, 1]^d} |L[\mathscr{D}, Y]|^q\, dY$. -/
theorem lpDiscrepancy_rpow_eq_integral {d : ℕ} {q : ℝ} (hq : 0 < q) (D : PeriodicPointSet d) :
    lpDiscrepancy q D ^ q = ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy D Y| ^ q := by
  rw [lpDiscrepancy_def,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hq.ne', Real.rpow_one]
/-- Cardinality bound $L_q[\mathscr{D}] \le |\mathscr{D} / \mathbb{Z}^d|$ for $q > 0$. -/
theorem lpDiscrepancy_le_card {d : ℕ} {q : ℝ} (hq : 0 < q) (D : PeriodicPointSet d) :
    lpDiscrepancy q D ≤ D.residues.card := by
  rw [lpDiscrepancy_def]
  have hint : ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy D Y| ^ q ≤
      (D.residues.card : ℝ) ^ q := by
    have hconst : (D.residues.card : ℝ) ^ q =
        ∫ _ in Set.Icc (0 : Fin d → ℝ) 1, (D.residues.card : ℝ) ^ q := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_Icc_zero_one_pi',
        ENNReal.toReal_one, one_mul]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_rpow_abs_distLocalDiscrepancy hq D)
      (integrableOn_const (hs := by rw [volume_Icc_zero_one_pi']; simp))
      (measurableSet_Icc_zero_one (Fin d)) fun Y hY ↦
        Real.rpow_le_rpow (abs_nonneg _) (abs_distLocalDiscrepancy_le_card D hY) hq.le
  calc (∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy D Y| ^ q) ^ (1 / q)
      ≤ ((D.residues.card : ℝ) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint
          (div_nonneg zero_le_one hq.le)
    _ = D.residues.card := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one]
/-- Cardinality bound $L_\infty[\mathscr{D}] \le |\mathscr{D} / \mathbb{Z}^d|$. -/
theorem linfDiscrepancy_le_card {d : ℕ} (D : PeriodicPointSet d) :
    linfDiscrepancy D ≤ D.residues.card := by
  rw [linfDiscrepancy_def]
  refine csSup_le ⟨|distLocalDiscrepancy D 0|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩; exact abs_distLocalDiscrepancy_le_card D hY
/-- In dimension zero (`IsEmpty (Fin d)`), `linfDiscrepancy D` vanishes identically. -/
@[simp] theorem linfDiscrepancy_of_isEmpty {d : ℕ} [IsEmpty (Fin d)] (D : PeriodicPointSet d) :
    linfDiscrepancy D = 0 := by
  rw [linfDiscrepancy_def]
  refine le_antisymm (csSup_le ⟨|distLocalDiscrepancy D 0|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩
    ?_) ((abs_nonneg _).trans (le_csSup (bddAbove_abs_distLocalDiscrepancy_image D)
      ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩))
  rintro _ ⟨Y, _, rfl⟩
  have h0 : distLocalDiscrepancy D Y = 0 := by
    rw [distLocalDiscrepancy_def]
    exact Finset.sum_eq_zero fun z _ ↦ by
      rw [torusPointDiscrepancy_def, pointDiscrepancy_def, boxInd_def, partialBoxInd_def,
        boxVol_def, partialBoxVol_def, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_empty,
        sub_self]
  dsimp only; rw [h0, abs_zero]

/-- Shifted $L_q$-discrepancy $L_q^*[\mathscr{D}] = \sup_{Z \in \mathbb{T}^d}
L_q[\mathscr{D} + Z]$. -/
noncomputable def shiftedLpDiscrepancy {d : ℕ} (q : ℝ) (D : PeriodicPointSet d) : ℝ :=
  sSup (Set.range fun w : UnitAddTorus (Fin d) ↦ lpDiscrepancy q (D.torusShift w))
/-- Shifted $L_\infty$-discrepancy $L_\infty^*[\mathscr{D}] = \sup_{Z \in \mathbb{T}^d}
L_\infty[\mathscr{D} + Z]$. -/
noncomputable def shiftedLinfDiscrepancy {d : ℕ} (D : PeriodicPointSet d) : ℝ :=
  sSup (Set.range fun w : UnitAddTorus (Fin d) ↦ linfDiscrepancy (D.torusShift w))
/-- Definitional unfolding of `shiftedLpDiscrepancy`. -/
theorem shiftedLpDiscrepancy_def {d : ℕ} (q : ℝ) (D : PeriodicPointSet d) :
    shiftedLpDiscrepancy q D =
      sSup (Set.range fun w : UnitAddTorus (Fin d) ↦ lpDiscrepancy q (D.torusShift w)) := rfl
/-- Definitional unfolding of `shiftedLinfDiscrepancy`. -/
theorem shiftedLinfDiscrepancy_def {d : ℕ} (D : PeriodicPointSet d) :
    shiftedLinfDiscrepancy D =
      sSup (Set.range fun w : UnitAddTorus (Fin d) ↦ linfDiscrepancy (D.torusShift w)) := rfl
/-- Boundedness from above of $\{L_q[\mathscr{D} + w] : w \in \mathbb{T}^d\}$ for $q > 0$. -/
theorem bddAbove_range_lpDiscrepancy_torusShift {d : ℕ} {q : ℝ} (hq : 0 < q)
    (D : PeriodicPointSet d) :
    BddAbove (Set.range fun w : UnitAddTorus (Fin d) ↦ lpDiscrepancy q (D.torusShift w)) :=
  ⟨D.residues.card, by rintro _ ⟨w, rfl⟩; simpa [D.card_residues_torusShift w] using
    lpDiscrepancy_le_card hq (D.torusShift w)⟩
/-- Boundedness from above of $\{L_\infty[\mathscr{D} + w] : w \in \mathbb{T}^d\}$. -/
theorem bddAbove_range_linfDiscrepancy_torusShift {d : ℕ} (D : PeriodicPointSet d) :
    BddAbove (Set.range fun w : UnitAddTorus (Fin d) ↦ linfDiscrepancy (D.torusShift w)) :=
  ⟨D.residues.card, by rintro _ ⟨w, rfl⟩; simpa [D.card_residues_torusShift w] using
    linfDiscrepancy_le_card (D.torusShift w)⟩
/-- Supremum characterization of `shiftedLpDiscrepancy` over $Z \in [0, 1]^d$. -/
theorem shiftedLpDiscrepancy_eq_sSup_Icc {d : ℕ} (q : ℝ) (D : PeriodicPointSet d) :
    shiftedLpDiscrepancy q D =
      sSup ((fun Z ↦ lpDiscrepancy q (D.shift Z)) '' Set.Icc (0 : Fin d → ℝ) 1) := by
  rw [shiftedLpDiscrepancy_def, D.range_torusShift_eq_image_Icc (lpDiscrepancy q)]
/-- Supremum characterization of `shiftedLpDiscrepancy` over $Z \in \mathbb{R}^d$. -/
theorem shiftedLpDiscrepancy_eq_sSup_shift {d : ℕ} (q : ℝ) (D : PeriodicPointSet d) :
    shiftedLpDiscrepancy q D =
      sSup (Set.range fun Z : Fin d → ℝ ↦ lpDiscrepancy q (D.shift Z)) := by
  rw [shiftedLpDiscrepancy_def, D.range_torusShift_eq_range_shift (lpDiscrepancy q)]
/-- Supremum characterization of `shiftedLinfDiscrepancy` over $Z \in [0, 1]^d$. -/
theorem shiftedLinfDiscrepancy_eq_sSup_Icc {d : ℕ} (D : PeriodicPointSet d) :
    shiftedLinfDiscrepancy D =
      sSup ((fun Z ↦ linfDiscrepancy (D.shift Z)) '' Set.Icc (0 : Fin d → ℝ) 1) := by
  rw [shiftedLinfDiscrepancy_def, D.range_torusShift_eq_image_Icc linfDiscrepancy]
/-- Supremum characterization of `shiftedLinfDiscrepancy` over $Z \in \mathbb{R}^d$. -/
theorem shiftedLinfDiscrepancy_eq_sSup_shift {d : ℕ} (D : PeriodicPointSet d) :
    shiftedLinfDiscrepancy D =
      sSup (Set.range fun Z : Fin d → ℝ ↦ linfDiscrepancy (D.shift Z)) := by
  rw [shiftedLinfDiscrepancy_def, D.range_torusShift_eq_range_shift linfDiscrepancy]
/-- Every shifted $L_q$-discrepancy $L_q[\mathscr{D} + Z]$ is at most $L_q^*[\mathscr{D}]$. -/
theorem lpDiscrepancy_shift_le_shiftedLpDiscrepancy {d : ℕ} {q : ℝ} (hq : 0 < q)
    (D : PeriodicPointSet d) (Z : Fin d → ℝ) :
    lpDiscrepancy q (D.shift Z) ≤ shiftedLpDiscrepancy q D := by
  rw [shiftedLpDiscrepancy_def, PeriodicPointSet.shift_def]
  exact le_csSup (bddAbove_range_lpDiscrepancy_torusShift hq D) ⟨toUnitTorus Z, rfl⟩
/-- Every shifted $L_\infty$-discrepancy $L_\infty[\mathscr{D} + Z]$ is at most
$L_\infty^*[\mathscr{D}]$. -/
theorem linfDiscrepancy_shift_le_shiftedLinfDiscrepancy {d : ℕ} (D : PeriodicPointSet d)
    (Z : Fin d → ℝ) :
    linfDiscrepancy (D.shift Z) ≤ shiftedLinfDiscrepancy D := by
  rw [shiftedLinfDiscrepancy_def, PeriodicPointSet.shift_def]
  exact le_csSup (bddAbove_range_linfDiscrepancy_torusShift D) ⟨toUnitTorus Z, rfl⟩
/-- Nonnegativity of `shiftedLpDiscrepancy` for $q > 0$. -/
theorem shiftedLpDiscrepancy_nonneg {d : ℕ} {q : ℝ} (hq : 0 < q) (D : PeriodicPointSet d) :
    0 ≤ shiftedLpDiscrepancy q D :=
  (lpDiscrepancy_nonneg q (D.shift 0)).trans (lpDiscrepancy_shift_le_shiftedLpDiscrepancy hq D 0)
/-- Nonnegativity of `shiftedLinfDiscrepancy`. -/
theorem shiftedLinfDiscrepancy_nonneg {d : ℕ} (D : PeriodicPointSet d) :
    0 ≤ shiftedLinfDiscrepancy D :=
  (linfDiscrepancy_nonneg (D.shift 0)).trans (linfDiscrepancy_shift_le_shiftedLinfDiscrepancy D 0)
/-- Translation invariance of `shiftedLpDiscrepancy`. -/
@[simp] theorem shiftedLpDiscrepancy_shift {d : ℕ} (q : ℝ) (D : PeriodicPointSet d)
    (Z : Fin d → ℝ) :
    shiftedLpDiscrepancy q (D.shift Z) = shiftedLpDiscrepancy q D := by
  rw [shiftedLpDiscrepancy_eq_sSup_shift, shiftedLpDiscrepancy_eq_sSup_shift]
  congr 1; ext y; simp only [Set.mem_range, ← PeriodicPointSet.shift_add]
  exact ⟨fun ⟨W, hW⟩ ↦ ⟨Z + W, hW⟩, fun ⟨W, hW⟩ ↦ ⟨W - Z, by simpa [add_sub_cancel] using hW⟩⟩
/-- Translation invariance of `shiftedLinfDiscrepancy`. -/
@[simp] theorem shiftedLinfDiscrepancy_shift {d : ℕ} (D : PeriodicPointSet d) (Z : Fin d → ℝ) :
    shiftedLinfDiscrepancy (D.shift Z) = shiftedLinfDiscrepancy D := by
  rw [shiftedLinfDiscrepancy_eq_sSup_shift, shiftedLinfDiscrepancy_eq_sSup_shift]
  congr 1; ext y; simp only [Set.mem_range, ← PeriodicPointSet.shift_add]
  exact ⟨fun ⟨W, hW⟩ ↦ ⟨Z + W, hW⟩, fun ⟨W, hW⟩ ↦ ⟨W - Z, by simpa [add_sub_cancel] using hW⟩⟩

/-- Partial distribution mean value
$\lambda_J[\mathscr{D}] = \sum_{X \in \mathscr{D} / \mathbb{Z}^d} \lambda_J(X)$. -/
noncomputable def distPartialMean {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d) : ℝ :=
  ∑ z ∈ D.residues, torusPartialPointMean J z
/-- Full distribution mean value $\lambda[\mathscr{D}] = \lambda_{[d]}[\mathscr{D}]$. -/
noncomputable def distMean {d : ℕ} (D : PeriodicPointSet d) : ℝ := distPartialMean Finset.univ D
/-- Shifted partial distribution mean value
$\lambda_J^*[\mathscr{D}] = \sup_{Z \in [0, 1]^d} |\lambda_J[\mathscr{D} + Z]|$. -/
noncomputable def shiftedPartialMean {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d) : ℝ :=
  sSup ((fun Z ↦ |distPartialMean J (D.shift Z)|) '' Set.Icc (0 : Fin d → ℝ) 1)
/-- Shifted full distribution mean value $\lambda^*[\mathscr{D}] = \lambda_{[d]}^*[\mathscr{D}]$. -/
noncomputable def shiftedMean {d : ℕ} (D : PeriodicPointSet d) : ℝ :=
  shiftedPartialMean Finset.univ D
/-- Distribution partial-mean alternant
$\lambda_J^{(\mathrm{alt})}[\mathscr{D} \mid Y_J] =
\sum_{X \in \mathscr{D} / \mathbb{Z}^d} \lambda_J^{(\mathrm{alt})}(X \mid Y_J)$. -/
noncomputable def distAlternantMean {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d)
    (Y : Fin d → ℝ) : ℝ :=
  ∑ z ∈ D.residues, torusAlternantPartialMean J z Y
/-- Definitional unfolding of `distPartialMean`. -/
theorem distPartialMean_def {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d) :
    distPartialMean J D = ∑ z ∈ D.residues, torusPartialPointMean J z := rfl
/-- Definitional unfolding of `distMean`. -/
theorem distMean_def {d : ℕ} (D : PeriodicPointSet d) :
    distMean D = distPartialMean Finset.univ D := rfl
/-- Definitional unfolding of `shiftedPartialMean`. -/
theorem shiftedPartialMean_def {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d) :
    shiftedPartialMean J D =
      sSup ((fun Z ↦ |distPartialMean J (D.shift Z)|) '' Set.Icc (0 : Fin d → ℝ) 1) := rfl
/-- Definitional unfolding of `shiftedMean`. -/
theorem shiftedMean_def {d : ℕ} (D : PeriodicPointSet d) :
    shiftedMean D = shiftedPartialMean Finset.univ D := rfl
/-- Definitional unfolding of `distAlternantMean`. -/
theorem distAlternantMean_def {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d)
    (Y : Fin d → ℝ) :
    distAlternantMean J D Y = ∑ z ∈ D.residues, torusAlternantPartialMean J z Y := rfl
/-- On the empty coordinate set, `distPartialMean ∅ D` vanishes identically. -/
@[simp] theorem distPartialMean_empty {d : ℕ} (D : PeriodicPointSet d) :
    distPartialMean ∅ D = 0 := by simp [distPartialMean_def, torusPartialPointMean_def]
/-- On the full coordinate set, `distPartialMean Finset.univ D` coincides with `distMean D`. -/
@[simp] theorem distPartialMean_univ {d : ℕ} (D : PeriodicPointSet d) :
    distPartialMean Finset.univ D = distMean D := rfl
/-- On the empty coordinate set, `shiftedPartialMean ∅ D` vanishes identically. -/
@[simp] theorem shiftedPartialMean_empty {d : ℕ} (D : PeriodicPointSet d) :
    shiftedPartialMean ∅ D = 0 := by
  have hne : (Set.Icc (0 : Fin d → ℝ) 1).Nonempty := ⟨0, le_rfl, fun _ ↦ zero_le_one⟩
  simp [shiftedPartialMean_def, Set.Nonempty.image_const hne]
/-- On the full coordinate set, `shiftedPartialMean Finset.univ D` coincides with
`shiftedMean D`. -/
@[simp] theorem shiftedPartialMean_univ {d : ℕ} (D : PeriodicPointSet d) :
    shiftedPartialMean Finset.univ D = shiftedMean D := rfl

/-- Integral representation $\lambda[\mathscr{D}] = \int_{[0, 1]^d} L[\mathscr{D}, Y]\, dY$. -/
theorem distMean_eq_integral_distLocalDiscrepancy {d : ℕ} (D : PeriodicPointSet d) :
    distMean D = ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, distLocalDiscrepancy D Y := by
  simp_rw [distMean_def, distPartialMean_def, torusPartialPointMean_def, partialPointMean_univ,
    pointMean_def, distLocalDiscrepancy_def, torusPointDiscrepancy_def]
  rw [integral_finsetSum D.residues fun z _ ↦ integrableOn_pointDiscrepancy (fromUnitTorus z)]

/-- Summation formula for `distPartialMean J (D.shift Z)` over `D.unitCubeReps`. -/
theorem distPartialMean_shift_eq_sum_unitCubeReps {d : ℕ} (J : Finset (Fin d))
    (D : PeriodicPointSet d) (Z : Fin d → ℝ) :
    distPartialMean J (D.shift Z) = ∑ X ∈ D.unitCubeReps, partialPointMean J (X + Z) := by
  rw [distPartialMean_def, PeriodicPointSet.shift_def, D.sum_residues_torusShift,
    D.sum_residues_eq_sum_unitCubeReps]
  exact Finset.sum_congr rfl fun X _ ↦ by rw [← map_add, torusPartialPointMean_toUnitTorus]

/-- Boundedness from above of $\{|\lambda_J[\mathscr{D} + Z]| : Z \in [0, 1]^d\}$. -/
theorem bddAbove_abs_distPartialMean_image {d : ℕ} (J : Finset (Fin d))
    (D : PeriodicPointSet d) :
    BddAbove ((fun Z ↦ |distPartialMean J (D.shift Z)|) '' Set.Icc (0 : Fin d → ℝ) 1) := by
  refine ⟨D.residues.card, ?_⟩
  rintro _ ⟨Z, _, rfl⟩; dsimp only; rw [distPartialMean_def]
  calc |∑ z ∈ (D.shift Z).residues, torusPartialPointMean J z|
      ≤ ∑ z ∈ (D.shift Z).residues, |torusPartialPointMean J z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ (D.shift Z).residues, (1 : ℝ) :=
        Finset.sum_le_sum fun z _ ↦ abs_partialPointMean_le_one J (fromUnitTorus z)
    _ = D.residues.card := by simp [D.card_residues_shift Z]
/-- Supremum characterization of `shiftedPartialMean` over $w \in \mathbb{T}^d$. -/
theorem shiftedPartialMean_eq_sSup_torus {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d) :
    shiftedPartialMean J D =
      sSup (Set.range fun w : UnitAddTorus (Fin d) ↦ |distPartialMean J (D.torusShift w)|) := by
  rw [shiftedPartialMean_def, D.range_torusShift_eq_image_Icc (fun D' ↦ |distPartialMean J D'|)]
/-- For every $Z \in \mathbb{R}^d$, $|\lambda_J[\mathscr{D} + Z]| \le \lambda_J^*[\mathscr{D}]$. -/
theorem abs_distPartialMean_shift_le_shiftedPartialMean {d : ℕ} (J : Finset (Fin d))
    (D : PeriodicPointSet d) (Z : Fin d → ℝ) :
    |distPartialMean J (D.shift Z)| ≤ shiftedPartialMean J D := by
  rw [shiftedPartialMean_eq_sSup_torus, PeriodicPointSet.shift_def]
  refine le_csSup ?_ ⟨toUnitTorus Z, rfl⟩
  rw [D.range_torusShift_eq_image_Icc (fun D' ↦ |distPartialMean J D'|)]
  exact bddAbove_abs_distPartialMean_image J D
/-- Nonnegativity of `shiftedPartialMean`. -/
theorem shiftedPartialMean_nonneg {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d) :
    0 ≤ shiftedPartialMean J D :=
  (abs_nonneg _).trans (abs_distPartialMean_shift_le_shiftedPartialMean J D 0)
/-- Expresses the distribution alternant $\lambda_J^{(\mathrm{alt})}[\mathscr{D} \mid Y_J]$ as an
alternating sum of translated distribution mean values $\lambda_J[\mathscr{D} + \dots]$. -/
theorem distAlternantMean_eq_sum_cubeVertexShift {d : ℕ} (J : Finset (Fin d))
    (D : PeriodicPointSet d) (Y : Fin d → ℝ) :
    distAlternantMean J D Y =
      ∑ θ : J → Fin 2, (-1 : ℝ) ^ (∑ j : J, (θ j).val) *
        distPartialMean J (D.shift (cubeVertexShift J θ 0 Y)) := by
  rw [distAlternantMean_def, D.sum_residues_eq_sum_unitCubeReps]
  have h1 : ∑ X ∈ D.unitCubeReps, torusAlternantPartialMean J (toUnitTorus X) Y =
      ∑ X ∈ D.unitCubeReps, alternant J (partialPointMean J) X Y :=
    Finset.sum_congr rfl fun X _ ↦ torusAlternantPartialMean_toUnitTorus J X Y
  rw [h1]; simp_rw [alternant_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [distPartialMean_shift_eq_sum_unitCubeReps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ congrArg _ (partialPointMean_congr fun j hj ↦ ?_)
  rw [Pi.add_apply, cubeVertexShift_of_mem θ X Y hj, cubeVertexShift_of_mem θ 0 Y hj,
    Pi.zero_apply]; ring

/-! ### 2. Bridge to Geometric Discrepancies on `[0, 1)^d` -/

private lemma fract_vec_mem_axisBox_iff {d : ℕ} {P_k Y : Fin d → ℝ} :
    (fun j ↦ Int.fract (P_k j)) ∈ axisBox 0 Y ↔ ∀ j : Fin d, Int.fract (P_k j) < Y j := by
  rw [mem_axisBox]
  refine forall_congr' fun j ↦ ?_
  simp only [Set.mem_Ico, Pi.zero_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Int.fract_nonneg _, h⟩⟩

/-- For an $N$-point configuration $P : \mathrm{Fin}\,N \to \mathbb{R}^d$ with pairwise distinct
residues modulo $\mathbb{Z}^d$, the local discrepancy of the periodic extension
$\mathscr{D} = P + \mathbb{Z}^d$ equals the unnormalized geometric local discrepancy of
$\{P\} \in [0, 1)^d$ on anchored boxes $[0, Y)$ ($Y \in [0, 1]^d$). -/
theorem distLocalDiscrepancy_ofFinset_eq_localDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (hP_inj : Function.Injective (fun k ↦ toUnitTorus (P k)))
    {Y : Fin d → ℝ} (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) [DecidableEq (Fin d → ℝ)] :
    distLocalDiscrepancy (PeriodicPointSet.ofFinset (Finset.univ.image P)) Y =
      localDiscrepancy (fun k j ↦ Int.fract (P k j)) (axisBox 0 Y) := by
  classical
  have hres : (PeriodicPointSet.ofFinset (Finset.univ.image P)).residues =
      Finset.univ.image (fun k ↦ toUnitTorus (P k)) := by
    rw [PeriodicPointSet.residues_ofFinset, Finset.image_image]; rfl
  rw [distLocalDiscrepancy_def, hres, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hP_inj h)]
  have hsum : ∑ k : Fin N, torusPointDiscrepancy (toUnitTorus (P k)) Y =
      (∑ k : Fin N, boxInd (P k) Y) - (N : ℝ) * boxVol Y := by
    simp_rw [torusPointDiscrepancy_toUnitTorus, pointDiscrepancy_def, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, localDiscrepancy_def, cast_pointCount_eq_sum_indicator,
    volume_real_axisBox_zero fun j ↦ hY.1 j, boxVol_def, partialBoxVol_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [boxInd_def, partialBoxInd_def]
  by_cases hk : (fun j ↦ Int.fract (P k j)) ∈ axisBox 0 Y
  · rw [Set.indicator_of_mem hk, Pi.one_apply]
    exact Finset.prod_eq_one fun j _ ↦ fractBoxInd_of_lt (fract_vec_mem_axisBox_iff.mp hk j)
  · rw [Set.indicator_of_notMem hk]
    have hnot : ¬ ∀ j : Fin d, Int.fract (P k j) < Y j :=
      fun hall ↦ hk (fract_vec_mem_axisBox_iff.mpr hall)
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ j) (fractBoxInd_of_le hj)

/-- Under the residue-injectivity hypothesis, the distribution $L_\infty$-discrepancy of
$P + \mathbb{Z}^d$ equals the unnormalized $L_\infty$ star discrepancy of $\{P\}$. -/
theorem linfDiscrepancy_ofFinset_eq_linfStarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (hP_inj : Function.Injective (fun k ↦ toUnitTorus (P k))) [DecidableEq (Fin d → ℝ)] :
    linfDiscrepancy (PeriodicPointSet.ofFinset (Finset.univ.image P)) =
      linfStarDiscrepancy (fun k j ↦ Int.fract (P k j)) := by
  rw [linfDiscrepancy_def, linfStarDiscrepancy_def]
  exact congrArg sSup <| Set.image_congr fun Y hY ↦
    congrArg abs (distLocalDiscrepancy_ofFinset_eq_localDiscrepancy P hP_inj hY)

private lemma restrict_unitCube_eq_restrict_Icc (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (PaperLib.MeasureTheory.unitCube d) =
      (volume : Measure (Fin d → ℝ)).restrict (Set.Icc (0 : Fin d → ℝ) 1) := by
  rw [PaperLib.MeasureTheory.unitCube_def,
    show Set.Icc (0 : Fin d → ℝ) 1 = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 from by
      ext y; simp [Set.mem_Icc, Pi.le_def],
    volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  exact congrArg Measure.pi <| funext fun _ ↦ Measure.restrict_congr_set Ico_ae_eq_Icc

/-- Under the residue-injectivity hypothesis, the distribution $L_2$-discrepancy of
$P + \mathbb{Z}^d$ equals the unnormalized $L_2$ star discrepancy of $\{P\}$. -/
theorem lpDiscrepancy_two_ofFinset_eq_l2StarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (hP_inj : Function.Injective (fun k ↦ toUnitTorus (P k))) [DecidableEq (Fin d → ℝ)] :
    lpDiscrepancy 2 (PeriodicPointSet.ofFinset (Finset.univ.image P)) =
      l2StarDiscrepancy (fun k j ↦ Int.fract (P k j)) := by
  rw [lpDiscrepancy_def, l2StarDiscrepancy_def, l2StarDiscrepancySq_def, Real.sqrt_eq_rpow]
  norm_num
  rw [← restrict_unitCube_eq_restrict_Icc d]
  congr 1
  refine setIntegral_congr_fun (PaperLib.MeasureTheory.measurableSet_unitCube d) fun Y hY ↦ ?_
  have hYIcc : Y ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun j ↦ (PaperLib.MeasureTheory.mem_unitCube.mp hY j).1,
      fun j ↦ (PaperLib.MeasureTheory.mem_unitCube.mp hY j).2.le⟩
  rw [distLocalDiscrepancy_ofFinset_eq_localDiscrepancy P hP_inj hYIcc, ← sq_abs]


/-- Literal shifted partial distribution mean without absolute-value bars,
$\sup_{Z \in [0, 1]^d} \lambda_J[\mathscr{D} + Z]$, matching `main.tex` line 322. -/
noncomputable def shiftedPartialMeanNoAbs {d : ℕ} (J : Finset (Fin d))
    (D : PeriodicPointSet d) : ℝ :=
  sSup ((fun Z ↦ distPartialMean J (D.shift Z)) '' Set.Icc (0 : Fin d → ℝ) 1)

/-- Definitional unfolding of `shiftedPartialMeanNoAbs`. -/
theorem shiftedPartialMeanNoAbs_def {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d) :
    shiftedPartialMeanNoAbs J D =
      sSup ((fun Z ↦ distPartialMean J (D.shift Z)) '' Set.Icc (0 : Fin d → ℝ) 1) := rfl

/-- Boundedness from above of $\{\lambda_J[\mathscr{D} + Z] : Z \in [0, 1]^d\}$. -/
theorem bddAbove_distPartialMean_image {d : ℕ} (J : Finset (Fin d))
    (D : PeriodicPointSet d) :
    BddAbove ((fun Z ↦ distPartialMean J (D.shift Z)) '' Set.Icc (0 : Fin d → ℝ) 1) := by
  refine ⟨D.residues.card, ?_⟩
  rintro _ ⟨Z, _, rfl⟩; dsimp only
  refine (le_abs_self _).trans ?_
  rw [distPartialMean_def]
  calc |∑ z ∈ (D.shift Z).residues, torusPartialPointMean J z|
      ≤ ∑ z ∈ (D.shift Z).residues, |torusPartialPointMean J z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ (D.shift Z).residues, (1 : ℝ) :=
        Finset.sum_le_sum fun z _ ↦ abs_partialPointMean_le_one J (fromUnitTorus z)
    _ = D.residues.card := by simp [D.card_residues_shift Z]

/-- `shiftedPartialMeanNoAbs J D` is always bounded above by `shiftedPartialMean J D`. -/
theorem shiftedPartialMeanNoAbs_le_shiftedPartialMean {d : ℕ} (J : Finset (Fin d))
    (D : PeriodicPointSet d) :
    shiftedPartialMeanNoAbs J D ≤ shiftedPartialMean J D := by
  rw [shiftedPartialMeanNoAbs_def, shiftedPartialMean_def]
  refine csSup_le ⟨distPartialMean J (D.shift 0), 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨Z, hZ, rfl⟩
  exact (le_abs_self _).trans (le_csSup (bddAbove_abs_distPartialMean_image J D) ⟨Z, hZ, rfl⟩)

end Papers.arxiv_2309_01547
