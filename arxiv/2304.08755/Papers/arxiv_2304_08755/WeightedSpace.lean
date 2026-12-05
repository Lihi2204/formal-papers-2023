module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.Group
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Weighted-Type Spaces $H^\infty_\alpha(\mathbb{H}^n)$ and Korányi Polar Integration

Formalization of the Section 1 setup (`main.tex`, lines 70–127)
and the extremal power functions (`main.tex`, lines 190–199),
proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Homogeneous dimension and unit Korányi ball volume**: `homDim` ($Q = 2n + 2$),
   `unitBallVolFormula`, `paperUnitBallVolFormula` (recording the extra factor of `2` printed in
   equation `(111)` of `main.tex`), `sphereMeasureFormula` ($\omega_Q = Q\,\Omega_Q$), the exact
   Fubini/Beta/Gamma computation `unitKoranyiBallVol_real_eq`, and the `n = 1` evaluations
   `unitKoranyiBallVol_real_one` ($\pi^2 / 2$) and `paperUnitBallVolFormula_one` ($\pi^2$).
2. **Korányi polar radial integration**: `map_koranyiNorm_volume`,
   `lintegral_comp_koranyiNorm`, `integral_comp_koranyiNorm`, and
   `integrable_comp_koranyiNorm_iff`.
3. **Weighted-type Banach space $H^\infty_\alpha(\mathbb{H}^n)$**: Definition 1 (`main.tex`,
   lines 121–127), formalized via `MemHeisenbergWeightedInfty`, `heisenbergWeightedNorm`, and
   the Banach space `HeisenbergWeightedInfty n α` isometrically isomorphic to
   `Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))` via `toLpEquiv`.
4. **Extremal power functions**: `extremalPowerFun`,
   `memHeisenbergWeightedInfty_extremalPowerFun`, and `heisenbergWeightedNorm_extremalPowerFun`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

public section

/-! ### 1. Homogeneous Dimension and Unit Korányi Ball Volume -/

/-- The homogeneous dimension `Q = 2 * n + 2` of the Heisenberg group `HeisenbergGroupN n`. -/
@[expose] def homDim (n : ℕ) : ℝ :=
  2 * (n : ℝ) + 2

/-- Definitional unfolding of `homDim`. -/
theorem homDim_def (n : ℕ) : homDim n = 2 * (n : ℝ) + 2 :=
  rfl

/-- `homDim n` is strictly positive for every `n : ℕ`. -/
@[simp]
theorem homDim_pos (n : ℕ) : 0 < homDim n := by
  unfold homDim
  positivity

/-- Agreement between `homDim n` and `HeisenbergGroupN.homDimNat n`. -/
theorem homDim_eq_natCast (n : ℕ) :
    homDim n = (HeisenbergGroupN.homDimNat n : ℝ) := by
  change 2 * (n : ℝ) + 2 = ((2 * n + 2 : ℕ) : ℝ)
  push_cast
  ring

/-- The exact Lebesgue volume of the unit Korányi ball `{η ∈ ℍⁿ : |η|_h ≤ 1}` for `1 ≤ n`:
`π^{n + 1/2} Γ(n/2) / ((n + 1) Γ(n) Γ((n + 1)/2))`. -/
@[expose] noncomputable def unitBallVolFormula (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2) /
    (((n : ℝ) + 1) * Real.Gamma (n : ℝ) * Real.Gamma (((n : ℝ) + 1) / 2))

/-- Definitional unfolding of `unitBallVolFormula`. -/
theorem unitBallVolFormula_def (n : ℕ) :
    unitBallVolFormula n =
      Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2) /
        (((n : ℝ) + 1) * Real.Gamma (n : ℝ) * Real.Gamma (((n : ℝ) + 1) / 2)) :=
  rfl

/-- The formula printed for `Ω_Q` in Section 1 of `arXiv:2304.08755v1`, which exceeds the true
unit Korányi ball volume `unitBallVolFormula n` by a factor of `2`. -/
@[expose] noncomputable def paperUnitBallVolFormula (n : ℕ) : ℝ :=
  2 * unitBallVolFormula n

/-- Definitional unfolding of `paperUnitBallVolFormula`. -/
theorem paperUnitBallVolFormula_def (n : ℕ) :
    paperUnitBallVolFormula n = 2 * unitBallVolFormula n :=
  rfl

/-- The Korányi unit sphere surface measure constant `ω_Q = Q * Ω_Q`. -/
@[expose] noncomputable def sphereMeasureFormula (n : ℕ) : ℝ :=
  homDim n * unitBallVolFormula n

/-- Definitional unfolding of `sphereMeasureFormula`. -/
theorem sphereMeasureFormula_def (n : ℕ) :
    sphereMeasureFormula n = homDim n * unitBallVolFormula n :=
  rfl

section UnitBallVolume

private theorem continuous_koranyiNorm {n : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) =
      fun η ↦ dist η 1 := by
    ext η
    rw [HeisenbergGroupN.dist_one_right]
  rw [heq]
  exact continuous_id.dist continuous_const

private noncomputable def measurableEquivXY (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ EuclideanSpace ℝ (Fin (2 * n)) :=
  let eL : Fin n ≃ {i : Fin (2 * n) // i.val < n} :=
    ⟨fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩, fun i ↦ ⟨i.1.val, i.2⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  let eR : Fin n ≃ {i : Fin (2 * n) // ¬ i.val < n} :=
    ⟨fun j ↦ ⟨⟨n + j.val, by omega⟩, by dsimp; omega⟩,
      fun i ↦ ⟨i.1.val - n, by have := i.1.isLt; have := i.2; omega⟩,
      fun _ ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; have := i.2; omega⟩
  (((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.prodCongr
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
    ((MeasurableEquiv.arrowCongr' eL (.refl ℝ)).prodCongr
      (MeasurableEquiv.arrowCongr' eR (.refl ℝ)))).trans
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * n) ↦ ℝ)
        (fun i ↦ i.val < n)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (2 * n) → ℝ)))

private theorem measurePreserving_measurableEquivXY (n : ℕ) :
    MeasurePreserving (measurableEquivXY n) volume volume := by
  let eL : Fin n ≃ {i : Fin (2 * n) // i.val < n} :=
    ⟨fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩, fun i ↦ ⟨i.1.val, i.2⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  let eR : Fin n ≃ {i : Fin (2 * n) // ¬ i.val < n} :=
    ⟨fun j ↦ ⟨⟨n + j.val, by omega⟩, by dsimp; omega⟩,
      fun i ↦ ⟨i.1.val - n, by have := i.1.isLt; have := i.2; omega⟩,
      fun _ ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; have := i.2; omega⟩
  have h1 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.prodCongr
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm) volume volume :=
    (PiLp.volume_preserving_toLp (Fin n)).symm.prod
      (PiLp.volume_preserving_toLp (Fin n)).symm
  have h2 : MeasurePreserving
      ((MeasurableEquiv.arrowCongr' eL (.refl ℝ)).prodCongr
        (MeasurableEquiv.arrowCongr' eR (.refl ℝ))) volume volume :=
    (volume_preserving_arrowCongr' eL (.refl ℝ) (MeasurePreserving.id volume)).prod
      (volume_preserving_arrowCongr' eR (.refl ℝ) (MeasurePreserving.id volume))
  have h3 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * n) ↦ ℝ)
        (fun i ↦ i.val < n)).symm volume volume :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (2 * n) ↦ ℝ)
      (fun i ↦ i.val < n)).symm
  have h4 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (2 * n) → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (2 * n))
  exact h4.comp (h3.comp (h2.comp h1))

private theorem measurableEquivXY_apply_lt {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    measurableEquivXY n (x, y) ⟨j.val, by omega⟩ = x j := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * n) ↦ ℝ)
    (fun i ↦ i.val < n)).symm
    (fun i : {i : Fin (2 * n) // i.val < n} ↦ x (⟨i.1.val, i.2⟩ : Fin n),
     fun i : {i : Fin (2 * n) // ¬ i.val < n} ↦ y (⟨i.1.val - n, by
       have := i.1.isLt; have := i.2; omega⟩ : Fin n)) ⟨j.val, by omega⟩ = x j
  simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

private theorem measurableEquivXY_apply_add {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    measurableEquivXY n (x, y) ⟨n + j.val, by omega⟩ = y j := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * n) ↦ ℝ)
    (fun i ↦ i.val < n)).symm
    (fun i : {i : Fin (2 * n) // i.val < n} ↦ x (⟨i.1.val, i.2⟩ : Fin n),
     fun i : {i : Fin (2 * n) // ¬ i.val < n} ↦ y (⟨i.1.val - n, by
       have := i.1.isLt; have := i.2; omega⟩ : Fin n)) ⟨n + j.val, by omega⟩ = y j
  simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  split_ifs with h
  · omega
  · exact congr_arg y.1 (Fin.ext (by dsimp; omega))

private theorem norm_sq_measurableEquivXY {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖measurableEquivXY n (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsplit : ∑ i : Fin (2 * n), (measurableEquivXY n (x, y) i) ^ 2 =
      (∑ i : {i : Fin (2 * n) // i.val < n}, (measurableEquivXY n (x, y) i.1) ^ 2) +
      (∑ i : {i : Fin (2 * n) // ¬ i.val < n}, (measurableEquivXY n (x, y) i.1) ^ 2) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun i : Fin (2 * n) ↦ i.val < n)]
  rw [hsplit]
  congr 1
  · let eL : Fin n ≃ {i : Fin (2 * n) // i.val < n} :=
      ⟨fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩, fun i ↦ ⟨i.1.val, i.2⟩,
        fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
    let gL : {i : Fin (2 * n) // i.val < n} → ℝ :=
      fun i ↦ (measurableEquivXY n (x, y) i.1) ^ 2
    change ∑ i : {i : Fin (2 * n) // i.val < n}, gL i = ∑ j : Fin n, x j ^ 2
    rw [← Fintype.sum_equiv eL (fun j ↦ gL (eL j)) gL fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [gL, eL, Equiv.coe_fn_mk]
    rw [measurableEquivXY_apply_lt]
  · let eR : Fin n ≃ {i : Fin (2 * n) // ¬ i.val < n} :=
      ⟨fun j ↦ ⟨⟨n + j.val, by omega⟩, by dsimp; omega⟩,
        fun i ↦ ⟨i.1.val - n, by have := i.1.isLt; have := i.2; omega⟩,
        fun _ ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; have := i.2; omega⟩
    let gR : {i : Fin (2 * n) // ¬ i.val < n} → ℝ :=
      fun i ↦ (measurableEquivXY n (x, y) i.1) ^ 2
    change ∑ i : {i : Fin (2 * n) // ¬ i.val < n}, gR i = ∑ j : Fin n, y j ^ 2
    rw [← Fintype.sum_equiv eR (fun j ↦ gR (eR j)) gR fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [gR, eR, Equiv.coe_fn_mk]
    rw [measurableEquivXY_apply_add]

private noncomputable def measurableEquivCoord (n : ℕ) :
    HeisenbergGroupN n ≃ᵐ EuclideanSpace ℝ (Fin (2 * n)) × ℝ :=
  HeisenbergGroupN.measurableEquivProd.trans
    (MeasurableEquiv.prodAssoc.symm.trans
      ((measurableEquivXY n).prodCongr (.refl ℝ)))

private theorem volume_heisenberg_eq_map_coord (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)) =
      Measure.map (measurableEquivCoord n).symm volume := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm.trans ((measurableEquivXY n).prodCongr (.refl ℝ)))
      volume volume :=
    ((measurePreserving_measurableEquivXY n).prod (MeasurePreserving.id volume)).comp
      volume_preserving_prodAssoc.symm
  rw [HeisenbergGroupN.volume_def]
  have hcomp : ((measurableEquivCoord n).symm :
      EuclideanSpace ℝ (Fin (2 * n)) × ℝ → HeisenbergGroupN n) =
      HeisenbergGroupN.measurableEquivProd.symm ∘
        (MeasurableEquiv.prodAssoc.symm.trans ((measurableEquivXY n).prodCongr (.refl ℝ))).symm :=
    rfl
  rw [hcomp, ← Measure.map_map HeisenbergGroupN.measurableEquivProd.symm.measurable
    hmp.symm.measurable, hmp.symm.map_eq]

private theorem norm_pow_four_coord {n : ℕ} (η : HeisenbergGroupN n) :
    HeisenbergGroupN.koranyiNorm η ^ 4 =
      ‖(measurableEquivCoord n η).1‖ ^ 4 + (measurableEquivCoord n η).2 ^ 2 := by
  rw [HeisenbergGroupN.koranyiNorm_pow_four]
  have h1 : (measurableEquivCoord n η).1 = measurableEquivXY n (η.x, η.y) := rfl
  have h2 : (measurableEquivCoord n η).2 = η.τ := rfl
  rw [h1, h2]
  have hsq := norm_sq_measurableEquivXY η.x η.y
  calc (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2
      = (‖measurableEquivXY n (η.x, η.y)‖ ^ 2) ^ 2 + η.τ ^ 2 := by rw [hsq]
    _ = ‖measurableEquivXY n (η.x, η.y)‖ ^ 4 + η.τ ^ 2 := by ring

private theorem unitKoranyiBallVol_real_eq_integral (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).real
        (Metric.closedBall (1 : HeisenbergGroupN n) 1) =
      ∫ z : EuclideanSpace ℝ (Fin (2 * n)),
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).indicator
          (fun z ↦ 2 * Real.sqrt (1 - ‖z‖ ^ 4)) z := by
  let S : Set (EuclideanSpace ℝ (Fin (2 * n)) × ℝ) :=
    {p | ‖p.1‖ ^ 4 + p.2 ^ 2 ≤ 1}
  have hS_closed : IsClosed S :=
    isClosed_le ((continuous_norm.comp continuous_fst).pow 4 |>.add
      (continuous_snd.pow 2)) continuous_const
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hpre : (measurableEquivCoord n).symm ⁻¹'
      Metric.closedBall (1 : HeisenbergGroupN n) 1 = S := by
    ext p
    simp only [mem_preimage, Metric.mem_closedBall, HeisenbergGroupN.dist_one_right, S,
      mem_ofPred_eq]
    have h4 : HeisenbergGroupN.koranyiNorm ((measurableEquivCoord n).symm p) ^ 4 =
        ‖p.1‖ ^ 4 + p.2 ^ 2 := by
      have h := norm_pow_four_coord ((measurableEquivCoord n).symm p)
      simpa using h
    constructor
    · intro hle
      rw [← h4]
      calc HeisenbergGroupN.koranyiNorm ((measurableEquivCoord n).symm p) ^ 4
          ≤ (1 : ℝ) ^ 4 := by
            gcongr
            exact HeisenbergGroupN.koranyiNorm_nonneg _
        _ = 1 := by norm_num
    · intro hle
      rw [← h4] at hle
      by_contra hgt
      push Not at hgt
      have h1 : (1 : ℝ) ^ 4 <
          HeisenbergGroupN.koranyiNorm ((measurableEquivCoord n).symm p) ^ 4 := by
        gcongr
      norm_num at h1
      linarith
  have hvol_eq : volume (Metric.closedBall (1 : HeisenbergGroupN n) 1) = volume S := by
    rw [volume_heisenberg_eq_map_coord,
      Measure.map_apply (measurableEquivCoord n).symm.measurable measurableSet_closedBall, hpre]
  have hS_prod : volume S =
      ∫⁻ z : EuclideanSpace ℝ (Fin (2 * n)),
        ENNReal.ofReal ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).indicator
          (fun z ↦ 2 * Real.sqrt (1 - ‖z‖ ^ 4)) z) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1
    · rw [indicator_of_mem hz]
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
      have h1z : 0 ≤ 1 - ‖z‖ ^ 4 := by
        have : ‖z‖ ^ 4 ≤ 1 := by
          calc ‖z‖ ^ 4 ≤ (1 : ℝ) ^ 4 := by gcongr
            _ = 1 := by norm_num
        linarith
      let a := Real.sqrt (1 - ‖z‖ ^ 4)
      have hsec : Prod.mk z ⁻¹' S = Icc (-a) a := by
        ext τ
        simp only [mem_preimage, S, mem_ofPred_eq, mem_Icc, a]
        constructor
        · intro hτ
          have hτsq : τ ^ 2 ≤ (Real.sqrt (1 - ‖z‖ ^ 4)) ^ 2 := by
            rw [Real.sq_sqrt h1z]
            linarith
          have habs : |τ| ≤ Real.sqrt (1 - ‖z‖ ^ 4) := by
            nlinarith [abs_nonneg τ, sq_abs τ, Real.sqrt_nonneg (1 - ‖z‖ ^ 4)]
          exact abs_le.mp habs
        · intro hτ
          have habs : |τ| ≤ Real.sqrt (1 - ‖z‖ ^ 4) := abs_le.mpr hτ
          have hτsq : τ ^ 2 ≤ (Real.sqrt (1 - ‖z‖ ^ 4)) ^ 2 := by
            nlinarith [abs_nonneg τ, sq_abs τ, Real.sqrt_nonneg (1 - ‖z‖ ^ 4)]
          rw [Real.sq_sqrt h1z] at hτsq
          linarith
      rw [hsec, Real.volume_Icc]
      congr 1
      ring
    · rw [indicator_of_notMem hz, ENNReal.ofReal_zero]
      have hz1 : 1 < ‖z‖ := by simpa [Metric.mem_closedBall, not_le] using hz
      have hsec : Prod.mk z ⁻¹' S = ∅ := by
        ext τ
        simp only [mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        have h4 : 1 < ‖z‖ ^ 4 := by
          calc (1 : ℝ) = 1 ^ 4 := by norm_num
            _ < ‖z‖ ^ 4 := by gcongr
        nlinarith [sq_nonneg τ]
      rw [hsec, measure_empty]
  let g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).indicator
      (fun z ↦ 2 * Real.sqrt (1 - ‖z‖ ^ 4))
  have hg_cont : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
      2 * Real.sqrt (1 - ‖z‖ ^ 4)) := by
    fun_prop
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hg_nn : 0 ≤ᵐ[volume] g := by
    refine Eventually.of_forall fun z ↦ ?_
    dsimp only [Pi.zero_apply, g]
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1
    · rw [indicator_of_mem hz]
      positivity
    · rw [indicator_of_notMem hz]
  rw [Measure.real, hvol_eq, hS_prod, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)]

private theorem beta_radial_integral_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ r in (0 : ℝ)..1, r ^ (2 * n - 1) * Real.sqrt (1 - r ^ 4) =
      (1 / 4 : ℝ) *
        (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (3 / 2) / Real.Gamma (((n : ℝ) + 3) / 2)) := by
  let φ : ℝ → ℝ := fun r ↦ r ^ 4
  let ψ : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ ((3 : ℝ) / 2 - 1))
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      refine ⟨pow_pos hr0 4, ?_⟩
      calc r ^ 4 < (1 : ℝ) ^ 4 := by gcongr
        _ = 1 := by norm_num
    · rintro ⟨ht0, ht1⟩
      refine ⟨t ^ ((1 : ℝ) / 4), ⟨Real.rpow_pos_of_pos ht0 _, ?_⟩, ?_⟩
      · calc t ^ ((1 : ℝ) / 4) < (1 : ℝ) ^ ((1 : ℝ) / 4) :=
              Real.rpow_lt_rpow ht0.le ht1 (by norm_num)
          _ = 1 := Real.one_rpow _
      · rw [← Real.rpow_natCast (t ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul ht0.le]
        norm_num
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (4 * r ^ 3) (Ioo 0 1) r := by
    intro r _
    simpa [φ] using (hasDerivAt_pow 4 r).hasDerivWithinAt
  have hinj : InjOn φ (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    dsimp only [φ] at hxy
    have hx0 : 0 ≤ x := hx.1.le
    have hy0 : 0 ≤ y := hy.1.le
    have h2 : (x ^ 2) ^ 2 = (y ^ 2) ^ 2 := by
      calc (x ^ 2) ^ 2 = x ^ 4 := by ring
        _ = y ^ 4 := hxy
        _ = (y ^ 2) ^ 2 := by ring
    have hsq : x ^ 2 = y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
    nlinarith
  have hchg : ∫ t in Ioo (0 : ℝ) 1, ψ t =
      ∫ r in Ioo (0 : ℝ) 1, |4 * r ^ 3| • ψ (φ r) := by
    calc ∫ t in Ioo (0 : ℝ) 1, ψ t
        = ∫ t in φ '' Ioo (0 : ℝ) 1, ψ t := by rw [himg]
      _ = ∫ r in Ioo (0 : ℝ) 1, |4 * r ^ 3| • ψ (φ r) :=
          integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj ψ
  have hlhs : ∫ r in (0 : ℝ)..1, r ^ (2 * n - 1) * Real.sqrt (1 - r ^ 4) =
      ∫ r in Ioo (0 : ℝ) 1, |4 * r ^ 3| • ψ (φ r) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_pos : 0 < r := hr.1
    have habs : |4 * r ^ 3| = 4 * r ^ 3 := abs_of_pos (by positivity)
    have hsqrt : (1 - r ^ 4) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt (1 - r ^ 4) := by
      have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
      rw [hexp, Real.sqrt_eq_rpow]
    have hrpow : (r ^ 4) ^ ((n : ℝ) / 2 - 1) * r ^ 3 = r ^ (2 * n - 1) := by
      rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r 3,
        ← Real.rpow_add hr_pos, ← Real.rpow_natCast r (2 * n - 1)]
      congr 1
      have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]
      ring
    simp only [smul_eq_mul, habs, ψ, φ, hsqrt]
    calc r ^ (2 * n - 1) * Real.sqrt (1 - r ^ 4)
        = ((r ^ 4) ^ ((n : ℝ) / 2 - 1) * r ^ 3) * Real.sqrt (1 - r ^ 4) := by rw [hrpow]
      _ = 4 * r ^ 3 * (1 / 4 * ((r ^ 4) ^ ((n : ℝ) / 2 - 1) * Real.sqrt (1 - r ^ 4))) := by ring
  rw [hlhs, ← hchg]
  have hrhs : ∫ t in Ioo (0 : ℝ) 1, ψ t =
      (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ ((3 : ℝ) / 2 - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_const_mul]
  rw [hrhs]
  congr 1
  let u : ℂ := ((n : ℝ) / 2 : ℝ)
  let v : ℂ := ((3 / 2 : ℝ) : ℝ)
  have hu_re : 0 < u.re := by
    change 0 < (n : ℝ) / 2
    positivity
  have hv_re : 0 < v.re := by
    change 0 < (3 / 2 : ℝ)
    norm_num
  have hconv := Complex.betaIntegral_convergent hu_re hv_re
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div u v hu_re hv_re
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hconv
  have hre_beta : (Complex.betaIntegral u v).re =
      ∫ t in (0 : ℝ)..1, t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ ((3 : ℝ) / 2 - 1) := by
    calc (Complex.betaIntegral u v).re
        = Complex.reCLM (∫ x : ℝ in (0 : ℝ)..1,
            (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) := rfl
      _ = ∫ x : ℝ in (0 : ℝ)..1,
            Complex.reCLM ((x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) := hcomm.symm
      _ = ∫ t in (0 : ℝ)..1, t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ ((3 : ℝ) / 2 - 1) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have ht0 : 0 < t := ht.1
          have h1t : 0 < 1 - t := sub_pos.mpr ht.2
          simp only [Complex.reCLM_apply, u, v]
          have hcp1 : ((t : ℂ) ^ ((((n : ℝ) / 2 : ℝ) : ℂ) - 1)) =
              ((t ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0.le]
          have hcp2 : ((1 - (t : ℂ)) ^ ((((3 / 2 : ℝ) : ℝ) : ℂ) - 1)) =
              (((1 - t) ^ ((3 : ℝ) / 2 - 1) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
              Complex.ofReal_cpow h1t.le]
          rw [hcp1, hcp2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre_beta, hbeta]
  have huv : u + v = (((n : ℝ) + 3) / 2 : ℝ) := by
    simp only [u, v]
    push_cast
    ring
  rw [huv, Complex.Gamma_ofReal ((n : ℝ) / 2), Complex.Gamma_ofReal (3 / 2 : ℝ),
    Complex.Gamma_ofReal (((n : ℝ) + 3) / 2), ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_re]

end UnitBallVolume

/-- **Exact unit Korányi ball volume** (`1 ≤ n`): the Lebesgue volume of the closed unit Korányi
ball `{η ∈ ℍⁿ : |η|_h ≤ 1}` equals `unitBallVolFormula n`. -/
theorem unitKoranyiBallVol_real_eq {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (HeisenbergGroupN n)).real
        (Metric.closedBall (1 : HeisenbergGroupN n) 1) =
      unitBallVolFormula n := by
  rw [unitKoranyiBallVol_real_eq_integral]
  let f : ℝ → ℝ :=
    (Metric.closedBall (0 : ℝ) 1).indicator (fun r ↦ 2 * Real.sqrt (1 - r ^ 4))
  have hcomp : (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).indicator
        (fun z ↦ 2 * Real.sqrt (1 - ‖z‖ ^ 4)) z) = fun z ↦ f ‖z‖ := by
    ext z
    by_cases hz : ‖z‖ ≤ 1
    · have hz1 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1 := by
        simpa [Metric.mem_closedBall] using hz
      have hz2 : ‖z‖ ∈ Metric.closedBall (0 : ℝ) 1 := by
        simpa [Metric.mem_closedBall, abs_of_nonneg (norm_nonneg z)] using hz
      simp [f, hz1, hz2]
    · have hz1 : z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1 := by
        simpa [Metric.mem_closedBall] using hz
      have hz2 : ‖z‖ ∉ Metric.closedBall (0 : ℝ) 1 := by
        simpa [Metric.mem_closedBall, abs_of_nonneg (norm_nonneg z)] using hz
      simp [f, hz1, hz2]
  have hne_zero : NeZero (2 * n) := ⟨by omega⟩
  rw [hcomp, MeasureTheory.integral_fun_norm_addHaar]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by
    simp [finrank_euclideanSpace]
  have hball_vol :
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) =
        Real.pi ^ n / (Nat.factorial n : ℝ) := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even hfinrank]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ n / (Nat.factorial n : ℝ))]
  rw [hfinrank, hball_vol]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (2 * n - 1) • f r =
      2 * ∫ r in (0 : ℝ)..1, r ^ (2 * n - 1) * Real.sqrt (1 - r ^ 4) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi_same
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi ?_ ?_]
    · have hzero : ∫ r in Ioi (1 : ℝ), r ^ (2 * n - 1) • f r = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        have hr1 : 1 < r := hr
        have hnot : r ∉ Metric.closedBall (0 : ℝ) 1 := by
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le]
          exact hr1.trans_le (le_abs_self r)
        simp [f, hnot]
      rw [hzero, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hmem : r ∈ Metric.closedBall (0 : ℝ) 1 := by
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hr.1]
        exact hr.2
      simp only [f, indicator_of_mem hmem, smul_eq_mul]
      ring
    · have hsub_ball : Ioc (0 : ℝ) 1 ⊆ Metric.closedBall 0 1 := fun r hr ↦ by
        simp [Metric.mem_closedBall, abs_of_pos hr.1, hr.2]
      refine IntegrableOn.mono_set (t := Metric.closedBall 0 1) ?_ hsub_ball
      have heq : (fun r : ℝ ↦ r ^ (2 * n - 1) • f r) =
          (Metric.closedBall (0 : ℝ) 1).indicator
            (fun r ↦ r ^ (2 * n - 1) * (2 * Real.sqrt (1 - r ^ 4))) := by
        ext r
        by_cases hr : r ∈ Metric.closedBall (0 : ℝ) 1 <;> simp [f, hr]
      rw [heq]
      have hcont : Continuous (fun r : ℝ ↦
          r ^ (2 * n - 1) * (2 * Real.sqrt (1 - r ^ 4))) := by
        fun_prop
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall |>.integrableOn
    · have heq0 : EqOn (fun r : ℝ ↦ r ^ (2 * n - 1) • f r) 0 (Ioi 1) := by
        intro r hr
        have hr1 : 1 < r := hr
        have hnot : r ∉ Metric.closedBall (0 : ℝ) 1 := by
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le]
          exact hr1.trans_le (le_abs_self r)
        simp [f, hnot]
      exact (integrableOn_zero (μ := volume) (s := Ioi 1)).congr_fun heq0.symm measurableSet_Ioi
  rw [hrad, beta_radial_integral_eq hn, nsmul_eq_mul, smul_eq_mul]
  have hGamma_n : (n : ℝ) * Real.Gamma (n : ℝ) = (Nat.factorial n : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hGamma_half : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [h32, Real.Gamma_one_half_eq] at h
    exact h
  have hGamma_n3 : Real.Gamma (((n : ℝ) + 3) / 2) =
      (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
    have hne : ((n : ℝ) + 1) / 2 ≠ 0 := by positivity
    have h := Real.Gamma_add_one hne
    have heq : ((n : ℝ) + 1) / 2 + 1 = ((n : ℝ) + 3) / 2 := by ring
    rw [heq] at h
    exact h
  have hpi : Real.pi ^ n * √Real.pi = Real.pi ^ ((n : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi n, ← Real.rpow_add Real.pi_pos]
  rw [hGamma_half, hGamma_n3, unitBallVolFormula]
  have hGn_ne : Real.Gamma (n : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hn)).ne'
  have hGn1_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← hGamma_n]
  calc ↑(2 * n) * ((Real.pi ^ n / ((n : ℝ) * Real.Gamma (n : ℝ))) *
        (2 * ((1 / 4 : ℝ) *
          (Real.Gamma ((n : ℝ) / 2) * ((1 / 2 : ℝ) * √Real.pi) /
            ((((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2))))))
      = ((Real.pi ^ n * √Real.pi) * Real.Gamma ((n : ℝ) / 2)) /
          (((n : ℝ) + 1) * Real.Gamma (n : ℝ) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
        push_cast
        field_simp [hGn_ne, hGn1_ne, hn1_ne, (Nat.cast_pos.mpr hn).ne']
        norm_num
    _ = Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2) /
          (((n : ℝ) + 1) * Real.Gamma (n : ℝ) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
        rw [hpi]

/-- Exact value `π^2 / 2` of the unit Korányi ball volume in `n = 1`. -/
theorem unitKoranyiBallVol_real_one :
    (volume : Measure (HeisenbergGroupN 1)).real
        (Metric.closedBall (1 : HeisenbergGroupN 1) 1) =
      Real.pi ^ 2 / 2 := by
  rw [unitKoranyiBallVol_real_eq le_rfl, unitBallVolFormula]
  have h1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [h1]
  have hhalf : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [hhalf, Real.Gamma_one, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    ← Real.rpow_add Real.pi_pos]
  have hexp : (1 : ℝ) + 1 / 2 + 1 / 2 = 2 := by norm_num
  rw [hexp, Real.rpow_two]
  ring

/-- Evaluation of the paper's printed formula `paperUnitBallVolFormula 1 = π^2`, showing it
differs from the true unit ball volume `π^2 / 2` in `n = 1`. -/
theorem paperUnitBallVolFormula_one :
    paperUnitBallVolFormula 1 = Real.pi ^ 2 := by
  rw [paperUnitBallVolFormula_def]
  have h := unitKoranyiBallVol_real_one
  rw [unitKoranyiBallVol_real_eq le_rfl] at h
  rw [h]
  ring

/-- Positivity of `unitBallVolFormula n` for `1 ≤ n`. -/
theorem unitBallVolFormula_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < unitBallVolFormula n := by
  rw [← unitKoranyiBallVol_real_eq hn, Measure.real]
  exact ENNReal.toReal_pos (HeisenbergGroupN.unitKoranyiBallVol_pos n).ne'
    (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne

/-- Positivity of `sphereMeasureFormula n` for `1 ≤ n`. -/
theorem sphereMeasureFormula_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < sphereMeasureFormula n :=
  mul_pos (homDim_pos n) (unitBallVolFormula_pos hn)

/-! ### 2. Polar Radial Integration on `HeisenbergGroupN n` -/

section PolarIntegration

private theorem map_koranyiNorm_Iic {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    Measure.map (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) volume (Iic r) =
      ENNReal.ofReal (unitBallVolFormula n * r ^ (2 * n + 2)) := by
  have hmeas : Measurable (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) :=
    continuous_koranyiNorm.measurable
  have hpre : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) ⁻¹' Iic r =
      Metric.closedBall (1 : HeisenbergGroupN n) r := by
    ext η
    simp [Metric.mem_closedBall, HeisenbergGroupN.dist_one_right]
  rw [Measure.map_apply hmeas measurableSet_Iic, hpre, HeisenbergGroupN.volume_closedBall_eq 1 hr]
  have hvol : HeisenbergGroupN.unitKoranyiBallVol n =
      ENNReal.ofReal (unitBallVolFormula n) := by
    have hreal := unitKoranyiBallVol_real_eq hn
    rw [Measure.real, ← HeisenbergGroupN.unitKoranyiBallVol_def] at hreal
    rw [← hreal, ENNReal.ofReal_toReal (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne]
  rw [hvol, ← ENNReal.ofReal_mul (unitBallVolFormula_pos hn).le]

private theorem map_koranyiNorm_Iic_zero (n : ℕ) :
    Measure.map (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) volume (Iic 0) = 0 := by
  have hmeas : Measurable (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) :=
    continuous_koranyiNorm.measurable
  have hpre : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) ⁻¹' Iic 0 =
      {(1 : HeisenbergGroupN n)} := by
    ext η
    simp only [mem_preimage, mem_Iic, mem_singleton_iff, ← HeisenbergGroupN.koranyiNorm_eq_zero_iff]
    exact ⟨fun h ↦ le_antisymm h (HeisenbergGroupN.koranyiNorm_nonneg η), fun h ↦ h.le⟩
  rw [Measure.map_apply hmeas measurableSet_Iic, hpre, measure_singleton]

private theorem map_koranyiNorm_Ioc_nonneg {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Measure.map (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) volume (Ioc a b) =
      ENNReal.ofReal (unitBallVolFormula n * (b ^ (2 * n + 2) - a ^ (2 * n + 2))) := by
  have hdiff : Ioc a b = Iic b \ Iic a := by
    ext x
    simp [and_comm]
  rw [hdiff,
    measure_sdiff (Iic_subset_Iic.mpr hab) nullMeasurableSet_Iic
      (by rw [map_koranyiNorm_Iic hn ha]; exact ENNReal.ofReal_ne_top),
    map_koranyiNorm_Iic hn (ha.trans hab), map_koranyiNorm_Iic hn ha,
    ← ENNReal.ofReal_sub _ (mul_nonneg (unitBallVolFormula_pos hn).le (pow_nonneg ha _)),
    mul_sub]

private theorem withDensity_radial_Ioc {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun r ↦ ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1)))) (Ioc a b) =
      ENNReal.ofReal (unitBallVolFormula n * (b ^ (2 * n + 2) - a ^ (2 * n + 2))) := by
  have hmeas : Measurable
      (fun r : ℝ ↦ ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1))) := by
    fun_prop
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioi, max_eq_left ha]
  have hint : IntegrableOn
      (fun r : ℝ ↦ sphereMeasureFormula n * r ^ (2 * n + 1)) (Ioc a b) volume := by
    refine IntegrableOn.mono_set (t := Icc a b) ?_ Ioc_subset_Icc_self
    exact (by fun_prop : Continuous fun r : ℝ ↦
      sphereMeasureFormula n * r ^ (2 * n + 1)).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)]
      fun r : ℝ ↦ sphereMeasureFormula n * r ^ (2 * n + 1) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr ↦ ?_)
    exact mul_nonneg (sphereMeasureFormula_pos hn).le (pow_nonneg (ha.trans hr.1.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul, integral_pow]
  congr 1
  have hQ : (2 * n + 1 + 1 : ℕ) = 2 * n + 2 := by omega
  have hQ_real : ((2 * n + 1 : ℕ) : ℝ) + 1 = homDim n := by
    rw [homDim_def]
    push_cast
    ring
  rw [hQ, hQ_real, sphereMeasureFormula_def]
  have hQ_ne : homDim n ≠ 0 := (homDim_pos n).ne'
  field_simp [hQ_ne]

end PolarIntegration

/-- Pushforward of Haar `volume` on `HeisenbergGroupN n` (`1 ≤ n`) under `koranyiNorm` is the
weighted radial Lebesgue measure `ω_Q r^{2n+1} dr` on `(0, ∞)`. -/
theorem map_koranyiNorm_volume {n : ℕ} (hn : 1 ≤ n) :
    Measure.map (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) volume =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r ↦ ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1))) := by
  refine Measure.ext_of_Ioc' _ _ (fun a b hab ↦ ?_) (fun a b hab ↦ ?_)
  · by_cases hb : b ≤ 0
    · have hsub : Ioc a b ⊆ Iic 0 := Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hb)
      have h0 := measure_mono_null hsub (map_koranyiNorm_Iic_zero n)
      rw [h0]
      exact ENNReal.zero_ne_top
    · push Not at hb
      have hsub : Ioc a b ⊆ Iic b := Ioc_subset_Iic_self
      exact ((measure_mono hsub).trans_lt (by
        rw [map_koranyiNorm_Iic hn hb.le]
        exact ENNReal.ofReal_lt_top)).ne
  · by_cases hb : b ≤ 0
    · have hsub : Ioc a b ⊆ Iic 0 := Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hb)
      have h1 : Measure.map (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) volume
          (Ioc a b) = 0 :=
        measure_mono_null hsub (map_koranyiNorm_Iic_zero n)
      have hdisj : Ioc a b ∩ Ioi (0 : ℝ) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        intro ⟨_, hxb⟩ hx0
        linarith
      rw [h1, withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        hdisj, Measure.restrict_empty, lintegral_zero_measure]
    · push Not at hb
      by_cases ha : a ≤ 0
      · have hsplit : Ioc a b = Ioc a 0 ∪ Ioc 0 b := (Ioc_union_Ioc_eq_Ioc ha hb.le).symm
        have hdisj : Disjoint (Ioc a 0) (Ioc 0 b) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
        have hleft : Measure.map (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) volume
            (Ioc a 0) = 0 :=
          measure_mono_null Ioc_subset_Iic_self (map_koranyiNorm_Iic_zero n)
        have hleft2 : ((volume.restrict (Ioi (0 : ℝ))).withDensity
            (fun r ↦ ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1)))) (Ioc a 0) = 0 := by
          rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            Ioc_inter_Ioi, max_eq_right ha, Ioc_self, Measure.restrict_empty,
            lintegral_zero_measure]
        rw [hsplit, measure_union hdisj measurableSet_Ioc, measure_union hdisj measurableSet_Ioc,
          hleft, hleft2, zero_add, zero_add, map_koranyiNorm_Ioc_nonneg hn le_rfl hb.le,
          withDensity_radial_Ioc hn le_rfl hb.le]
      · push Not at ha
        rw [map_koranyiNorm_Ioc_nonneg hn ha.le hab.le, withDensity_radial_Ioc hn ha.le hab.le]

/-- Polar Lebesgue integration of radial functions on `HeisenbergGroupN n` (`1 ≤ n`). -/
theorem lintegral_comp_koranyiNorm {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ η : HeisenbergGroupN n, f (HeisenbergGroupN.koranyiNorm η) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        f r * ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1)) := by
  have hmeas_norm : Measurable (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) :=
    continuous_koranyiNorm.measurable
  have hmeas_dens : Measurable
      (fun r : ℝ ↦ ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1))) := by
    fun_prop
  rw [← lintegral_map hf hmeas_norm, map_koranyiNorm_volume hn,
    lintegral_withDensity_eq_lintegral_mul _ hmeas_dens hf]
  refine lintegral_congr fun r ↦ ?_
  simp [mul_comm]

/-- Polar Bochner integration of radial functions on `HeisenbergGroupN n` (`1 ≤ n`). -/
theorem integral_comp_koranyiNorm {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ η : HeisenbergGroupN n, f (HeisenbergGroupN.koranyiNorm η) =
      ∫ r in Set.Ioi (0 : ℝ), (sphereMeasureFormula n * r ^ (2 * n + 1)) * f r := by
  have hmeas_norm : Measurable (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) :=
    continuous_koranyiNorm.measurable
  let dens : ℝ → ℝ≥0 := fun r ↦ (sphereMeasureFormula n * r ^ (2 * n + 1)).toNNReal
  have hdens_meas : Measurable dens :=
    (by fun_prop : Continuous fun r : ℝ ↦
      sphereMeasureFormula n * r ^ (2 * n + 1)).measurable.real_toNNReal
  have hdens_eq : (fun r : ℝ ↦ ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1))) =
      fun r : ℝ ↦ (dens r : ℝ≥0∞) := rfl
  rw [← integral_map hmeas_norm.aemeasurable hf.aestronglyMeasurable,
    map_koranyiNorm_volume hn, hdens_eq, integral_withDensity_eq_integral_smul hdens_meas]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hnn : 0 ≤ sphereMeasureFormula n * r ^ (2 * n + 1) :=
    mul_nonneg (sphereMeasureFormula_pos hn).le (pow_nonneg hr.out.le _)
  rw [NNReal.smul_def, Real.coe_toNNReal _ hnn, smul_eq_mul]

/-- Integrability criterion for radial functions on `HeisenbergGroupN n` (`1 ≤ n`). -/
theorem integrable_comp_koranyiNorm_iff {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : Measurable f) :
    Integrable (fun η : HeisenbergGroupN n ↦ f (HeisenbergGroupN.koranyiNorm η)) volume ↔
      IntegrableOn (fun r : ℝ ↦ (sphereMeasureFormula n * r ^ (2 * n + 1)) * f r)
        (Set.Ioi (0 : ℝ)) volume := by
  have hmeas_norm : Measurable (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) :=
    continuous_koranyiNorm.measurable
  let dens : ℝ → ℝ≥0 := fun r ↦ (sphereMeasureFormula n * r ^ (2 * n + 1)).toNNReal
  have hdens_meas : Measurable dens :=
    (by fun_prop : Continuous fun r : ℝ ↦
      sphereMeasureFormula n * r ^ (2 * n + 1)).measurable.real_toNNReal
  have hdens_eq : (fun r : ℝ ↦ ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1))) =
      fun r : ℝ ↦ (dens r : ℝ≥0∞) := rfl
  change Integrable (f ∘ HeisenbergGroupN.koranyiNorm) volume ↔ _
  rw [← integrable_map_measure hf.aestronglyMeasurable hmeas_norm.aemeasurable,
    map_koranyiNorm_volume hn, hdens_eq,
    integrable_withDensity_iff_integrable_smul hdens_meas]
  refine integrableOn_congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  have hnn : 0 ≤ sphereMeasureFormula n * r ^ (2 * n + 1) :=
    mul_nonneg (sphereMeasureFormula_pos hn).le (pow_nonneg hr.out.le _)
  rw [NNReal.smul_def, Real.coe_toNNReal _ hnn, smul_eq_mul]

/-! ### 3. Weighted-Type Space `H^\infty_\alpha(\mathbb{H}^n)` (Definition 1) -/

/-- Membership predicate for `H^\infty_\alpha(\mathbb{H}^n)` (Definition 1 of `arXiv:2304.08755v1`):
`f` is a.e.-measurable and `η ↦ |η|_h^α * f η` belongs to `L^∞(ℍⁿ)`. -/
@[expose] def MemHeisenbergWeightedInfty (n : ℕ) (α : ℝ)
    (f : HeisenbergGroupN n → ℝ) : Prop :=
  MemLp (fun η : HeisenbergGroupN n ↦ HeisenbergGroupN.koranyiNorm η ^ α * f η) ⊤ volume

/-- The weighted `H^\infty_\alpha(\mathbb{H}^n)` norm
`‖f‖_{H^\infty_\alpha} = ess sup |x|_h^α |f(x)|`. -/
@[expose] noncomputable def heisenbergWeightedNorm (n : ℕ) (α : ℝ)
    (f : HeisenbergGroupN n → ℝ) : ℝ :=
  (eLpNormEssSup (fun η : HeisenbergGroupN n ↦
    HeisenbergGroupN.koranyiNorm η ^ α * f η) volume).toReal

/-- Definitional unfolding of `heisenbergWeightedNorm`. -/
theorem heisenbergWeightedNorm_def (n : ℕ) (α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    heisenbergWeightedNorm n α f =
      (eLpNormEssSup (fun η : HeisenbergGroupN n ↦
        HeisenbergGroupN.koranyiNorm η ^ α * f η) volume).toReal :=
  rfl

/-- Characterization of `heisenbergWeightedNorm` as `essSup |x|_h^α |f(x)|` (`main.tex:124`). -/
theorem heisenbergWeightedNorm_eq_essSup (n : ℕ) (α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    heisenbergWeightedNorm n α f =
      (essSup (fun η : HeisenbergGroupN n ↦
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ α * |f η|)) volume).toReal := by
  rw [heisenbergWeightedNorm_def, eLpNormEssSup_eq_essSup_eNorm]
  congr 2
  ext η
  rw [Real.eNorm_eq_ofReal_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) α)]

/-- Characterization of `MemHeisenbergWeightedInfty` (`main.tex:122-125`). -/
theorem memHeisenbergWeightedInfty_iff (n : ℕ) (α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    MemHeisenbergWeightedInfty n α f ↔
      AEStronglyMeasurable f volume ∧
        essSup (fun η : HeisenbergGroupN n ↦
          ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ α * |f η|)) volume < ⊤ := by
  have hmeas_w : Measurable (fun η : HeisenbergGroupN n ↦ HeisenbergGroupN.koranyiNorm η ^ α) :=
    continuous_koranyiNorm.measurable.pow_const α
  have hmeas_winv : Measurable
      (fun η : HeisenbergGroupN n ↦ HeisenbergGroupN.koranyiNorm η ^ (-α)) :=
    continuous_koranyiNorm.measurable.pow_const (-α)
  have hae_ne : ∀ᵐ η : HeisenbergGroupN n ∂volume, η ≠ 1 := by
    rw [ae_iff]
    have hset : {a : HeisenbergGroupN n | ¬a ≠ 1} = {1} := by
      ext η
      simp
    rw [hset, measure_singleton]
  have heq_enorm : (fun η : HeisenbergGroupN n ↦
      ‖HeisenbergGroupN.koranyiNorm η ^ α * f η‖ₑ) =
      fun η : HeisenbergGroupN n ↦
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ α * |f η|) := by
    ext η
    rw [Real.eNorm_eq_ofReal_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) α)]
  constructor
  · intro h
    have hwf : AEStronglyMeasurable
        (fun η : HeisenbergGroupN n ↦ HeisenbergGroupN.koranyiNorm η ^ α * f η) volume :=
      h.aestronglyMeasurable
    have hlt : eLpNorm (fun η : HeisenbergGroupN n ↦
        HeisenbergGroupN.koranyiNorm η ^ α * f η) ⊤ volume < ⊤ := h
    rw [eLpNorm_exponent_top hwf, eLpNormEssSup_eq_essSup_eNorm, heq_enorm] at hlt
    refine ⟨?_, hlt⟩
    have hprod : AEStronglyMeasurable
        (fun η : HeisenbergGroupN n ↦
          HeisenbergGroupN.koranyiNorm η ^ (-α) * (HeisenbergGroupN.koranyiNorm η ^ α * f η))
        volume :=
      hmeas_winv.aemeasurable.aestronglyMeasurable.mul hwf
    refine hprod.congr ?_
    filter_upwards [hae_ne] with η hη
    have hpos : 0 < HeisenbergGroupN.koranyiNorm η :=
      lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
        (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hη))
    rw [← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_mul]
  · rintro ⟨hf, hlt⟩
    have hwf : AEStronglyMeasurable
        (fun η : HeisenbergGroupN n ↦ HeisenbergGroupN.koranyiNorm η ^ α * f η) volume :=
      hmeas_w.aemeasurable.aestronglyMeasurable.mul hf
    rw [MemHeisenbergWeightedInfty, MemLp, eLpNorm_exponent_top hwf,
      eLpNormEssSup_eq_essSup_eNorm, heq_enorm]
    exact hlt

/-- Nonnegativity of `heisenbergWeightedNorm`. -/
theorem heisenbergWeightedNorm_nonneg (n : ℕ) (α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    0 ≤ heisenbergWeightedNorm n α f :=
  ENNReal.toReal_nonneg

/-- Upper bound on `heisenbergWeightedNorm` from an a.e. pointwise bound. -/
theorem heisenbergWeightedNorm_le_of_ae {n : ℕ} {α : ℝ} {f : HeisenbergGroupN n → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ η : HeisenbergGroupN n ∂volume,
      HeisenbergGroupN.koranyiNorm η ^ α * |f η| ≤ C) :
    heisenbergWeightedNorm n α f ≤ C := by
  rw [heisenbergWeightedNorm_eq_essSup]
  have hess : essSup (fun η : HeisenbergGroupN n ↦
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ α * |f η|)) volume ≤
      ENNReal.ofReal C := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with η hη
    exact ENNReal.ofReal_le_ofReal hη
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq (ENNReal.toReal_ofReal hC)

/-- A.e. pointwise bound `|η|_h^α * |f η| ≤ ‖f‖_{H^\infty_\alpha}` for `f ∈ H^\infty_\alpha`. -/
theorem ae_mul_abs_le_heisenbergWeightedNorm {n : ℕ} {α : ℝ} {f : HeisenbergGroupN n → ℝ}
    (hf : MemHeisenbergWeightedInfty n α f) :
    ∀ᵐ η : HeisenbergGroupN n ∂volume,
      HeisenbergGroupN.koranyiNorm η ^ α * |f η| ≤ heisenbergWeightedNorm n α f := by
  have hlt : eLpNormEssSup (fun η : HeisenbergGroupN n ↦
      HeisenbergGroupN.koranyiNorm η ^ α * f η) volume < ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf
  filter_upwards [eNorm_ae_le_eLpNormEssSup
    (fun η : HeisenbergGroupN n ↦ HeisenbergGroupN.koranyiNorm η ^ α * f η) volume] with η hη
  rw [Real.eNorm_eq_ofReal_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) α)] at hη
  rw [heisenbergWeightedNorm_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hη

/-- A.e. pointwise decay `|f η| ≤ ‖f‖_{H^\infty_\alpha} * |η|_h^{-α}` for
`f ∈ H^\infty_\alpha`. -/
theorem ae_abs_le_heisenbergWeightedNorm_mul_rpow {n : ℕ} {α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hf : MemHeisenbergWeightedInfty n α f) :
    ∀ᵐ η : HeisenbergGroupN n ∂volume,
      |f η| ≤ heisenbergWeightedNorm n α f * HeisenbergGroupN.koranyiNorm η ^ (-α) := by
  have hae_ne : ∀ᵐ η : HeisenbergGroupN n ∂volume, η ≠ 1 := by
    rw [ae_iff]
    have hset : {a : HeisenbergGroupN n | ¬a ≠ 1} = {1} := by
      ext η
      simp
    rw [hset, measure_singleton]
  filter_upwards [ae_mul_abs_le_heisenbergWeightedNorm hf, hae_ne] with η hη hne
  have hpos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hne))
  have hmul := mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg hpos.le (-α))
  have hcancel : (HeisenbergGroupN.koranyiNorm η ^ α * |f η|) *
      HeisenbergGroupN.koranyiNorm η ^ (-α) = |f η| := by
    calc (HeisenbergGroupN.koranyiNorm η ^ α * |f η|) * HeisenbergGroupN.koranyiNorm η ^ (-α)
        = (HeisenbergGroupN.koranyiNorm η ^ α * HeisenbergGroupN.koranyiNorm η ^ (-α)) * |f η| := by
          ring
      _ = HeisenbergGroupN.koranyiNorm η ^ (α + -α) * |f η| := by
          rw [← Real.rpow_add hpos]
      _ = |f η| := by simp
  rwa [hcancel] at hmul

/-- Congruence of `heisenbergWeightedNorm` under a.e. equality. -/
theorem heisenbergWeightedNorm_congr_ae {n : ℕ} {α : ℝ}
    {f g : HeisenbergGroupN n → ℝ} (h : f =ᵐ[volume] g) :
    heisenbergWeightedNorm n α f = heisenbergWeightedNorm n α g := by
  rw [heisenbergWeightedNorm_def, heisenbergWeightedNorm_def]
  congr 1
  refine eLpNormEssSup_congr_ae ?_
  filter_upwards [h] with η hη
  rw [hη]

/-- Congruence of `MemHeisenbergWeightedInfty` under a.e. equality. -/
theorem memHeisenbergWeightedInfty_congr_ae {n : ℕ} {α : ℝ}
    {f g : HeisenbergGroupN n → ℝ} (h : f =ᵐ[volume] g) :
    MemHeisenbergWeightedInfty n α f ↔ MemHeisenbergWeightedInfty n α g := by
  refine memLp_congr_ae ?_
  filter_upwards [h] with η hη
  rw [hη]

/-- The weighted Banach space `H^\infty_\alpha(\mathbb{H}^n)` of a.e.-equivalent measurable
functions `f : HeisenbergGroupN n → ℝ` with finite weighted essential supremum
`‖f‖_{H^\infty_\alpha} = ess sup |x|_h^α |f(x)| < ∞`, represented via its isometric weighted `L^∞`
image `toLp : Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))`. -/
@[ext]
structure HeisenbergWeightedInfty (n : ℕ) (α : ℝ) where
  /-- Construct an element of `HeisenbergWeightedInfty n α` from its weighted `L^∞` image. -/
  ofLp ::
  /-- The weighted `L^∞(ℍⁿ)` equivalence class `η ↦ |η|_h^α * f η`. -/
  toLp : Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))

namespace HeisenbergWeightedInfty

section BanachSpace
variable {n : ℕ} {α : ℝ}

/-- Unwrapping `ofLp g` recovers `g`. -/
@[simp]
theorem toLp_ofLp (g : Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))) :
    (ofLp g : HeisenbergWeightedInfty n α).toLp = g :=
  rfl

/-- Wrapping `F.toLp` via `ofLp` recovers `F`. -/
@[simp]
theorem ofLp_toLp (F : HeisenbergWeightedInfty n α) :
    ofLp F.toLp = F :=
  rfl

/-- `toLp` is injective on `HeisenbergWeightedInfty n α`. -/
theorem toLp_injective :
    Function.Injective (toLp : HeisenbergWeightedInfty n α →
      Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))) :=
  fun _ _ ↦ HeisenbergWeightedInfty.ext

variable (n α) in
/-- Equivalence between `HeisenbergWeightedInfty n α` and
`Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))`. -/
@[expose] noncomputable def equiv :
    HeisenbergWeightedInfty n α ≃ Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n)) :=
  ⟨toLp, ofLp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `equiv n α` is `toLp`. -/
@[simp]
theorem equiv_apply (F : HeisenbergWeightedInfty n α) :
    equiv n α F = F.toLp :=
  rfl

/-- Inverse evaluation of `equiv n α` is `ofLp`. -/
@[simp]
theorem equiv_symm_apply (g : Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))) :
    (equiv n α).symm g = ofLp g :=
  rfl

/-- Additive commutative group structure on `HeisenbergWeightedInfty n α`. -/
noncomputable instance instAddCommGroup : AddCommGroup (HeisenbergWeightedInfty n α) :=
  (equiv n α).addCommGroup

variable (n α) in
/-- Additive equivalence between `HeisenbergWeightedInfty n α` and
`Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))`. -/
@[expose] noncomputable def addEquiv :
    HeisenbergWeightedInfty n α ≃+ Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n)) :=
  { equiv n α with map_add' _ _ := rfl }

/-- Forward evaluation of `addEquiv n α` is `toLp`. -/
@[simp]
theorem addEquiv_apply (F : HeisenbergWeightedInfty n α) :
    addEquiv n α F = F.toLp :=
  rfl

/-- Inverse evaluation of `addEquiv n α` is `ofLp`. -/
@[simp]
theorem addEquiv_symm_apply (g : Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))) :
    (addEquiv n α).symm g = ofLp g :=
  rfl

/-- Real vector space structure on `HeisenbergWeightedInfty n α`. -/
noncomputable instance instModule : Module ℝ (HeisenbergWeightedInfty n α) :=
  (addEquiv n α).module ℝ

@[simp]
theorem toLp_zero : (0 : HeisenbergWeightedInfty n α).toLp = 0 :=
  rfl

@[simp]
theorem toLp_add (F G : HeisenbergWeightedInfty n α) :
    (F + G).toLp = F.toLp + G.toLp :=
  rfl

@[simp]
theorem toLp_neg (F : HeisenbergWeightedInfty n α) :
    (-F).toLp = -F.toLp :=
  rfl

@[simp]
theorem toLp_sub (F G : HeisenbergWeightedInfty n α) :
    (F - G).toLp = F.toLp - G.toLp :=
  rfl

@[simp]
theorem toLp_smul (c : ℝ) (F : HeisenbergWeightedInfty n α) :
    (c • F).toLp = c • F.toLp :=
  rfl

variable (n α) in
/-- Real linear equivalence between `HeisenbergWeightedInfty n α` and
`Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))`. -/
@[expose] noncomputable def linearEquiv :
    HeisenbergWeightedInfty n α ≃ₗ[ℝ] Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n)) :=
  { addEquiv n α with map_smul' _ _ := rfl }

/-- Forward evaluation of `linearEquiv n α` is `toLp`. -/
@[simp]
theorem linearEquiv_apply (F : HeisenbergWeightedInfty n α) :
    linearEquiv n α F = F.toLp :=
  rfl

/-- Inverse evaluation of `linearEquiv n α` is `ofLp`. -/
@[simp]
theorem linearEquiv_symm_apply (g : Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))) :
    (linearEquiv n α).symm g = ofLp g :=
  rfl

/-- Normed additive commutative group structure on `HeisenbergWeightedInfty n α`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (HeisenbergWeightedInfty n α) :=
  NormedAddCommGroup.induced _ _ (linearEquiv n α : HeisenbergWeightedInfty n α ≃ₗ[ℝ] _)
    (linearEquiv n α).injective

/-- Normed real vector space structure on `HeisenbergWeightedInfty n α`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (HeisenbergWeightedInfty n α) :=
  NormedSpace.induced ℝ _ _ (linearEquiv n α : HeisenbergWeightedInfty n α ≃ₗ[ℝ] _)

/-- Definitional norm identity `‖F‖ = ‖F.toLp‖`. -/
theorem norm_def (F : HeisenbergWeightedInfty n α) : ‖F‖ = ‖F.toLp‖ :=
  rfl

/-- The `L^∞` norm of `F.toLp` equals `‖F‖`. -/
@[simp]
theorem norm_toLp (F : HeisenbergWeightedInfty n α) : ‖F.toLp‖ = ‖F‖ :=
  rfl

/-- The norm of `ofLp g` equals `‖g‖`. -/
@[simp]
theorem norm_ofLp (g : Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))) :
    ‖(ofLp g : HeisenbergWeightedInfty n α)‖ = ‖g‖ :=
  rfl

variable (n α) in
/-- Real linear isometric equivalence between `HeisenbergWeightedInfty n α` and
`Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))`. -/
@[expose] noncomputable def toLpEquiv :
    HeisenbergWeightedInfty n α ≃ₗᵢ[ℝ] Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n)) :=
  { linearEquiv n α with norm_map' := norm_toLp }

/-- Forward evaluation of `toLpEquiv n α` is `toLp`. -/
@[simp]
theorem toLpEquiv_apply (F : HeisenbergWeightedInfty n α) :
    toLpEquiv n α F = F.toLp :=
  rfl

/-- Inverse evaluation of `toLpEquiv n α` is `ofLp`. -/
@[simp]
theorem toLpEquiv_symm_apply (g : Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))) :
    (toLpEquiv n α).symm g = ofLp g :=
  rfl

/-- Completeness of `HeisenbergWeightedInfty n α` inherited isometrically from
`Lp ℝ ⊤ (volume : Measure (HeisenbergGroupN n))`. -/
noncomputable instance instCompleteSpace : CompleteSpace (HeisenbergWeightedInfty n α) :=
  (toLpEquiv n α).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Canonical a.e.-representative function `η ↦ |η|_h^{-α} * F.toLp η` of an element
`F : HeisenbergWeightedInfty n α`. -/
noncomputable instance instCoeFun :
    CoeFun (HeisenbergWeightedInfty n α) (fun _ ↦ HeisenbergGroupN n → ℝ) where
  coe F η := HeisenbergGroupN.koranyiNorm η ^ (-α) * (F.toLp : HeisenbergGroupN n → ℝ) η

/-- Pointwise evaluation of the coercion `(F : HeisenbergGroupN n → ℝ) η`. -/
@[simp]
theorem coe_apply (F : HeisenbergWeightedInfty n α) (η : HeisenbergGroupN n) :
    (F : HeisenbergGroupN n → ℝ) η =
      HeisenbergGroupN.koranyiNorm η ^ (-α) * (F.toLp : HeisenbergGroupN n → ℝ) η :=
  rfl

/-- Embed a function `f` satisfying `MemHeisenbergWeightedInfty n α f` into
`HeisenbergWeightedInfty n α`. -/
@[expose] noncomputable def ofMem (f : HeisenbergGroupN n → ℝ)
    (hf : MemHeisenbergWeightedInfty n α f) : HeisenbergWeightedInfty n α :=
  ofLp (hf.toLp _)

/-- The norm of `ofMem f hf` in `HeisenbergWeightedInfty n α` equals
`heisenbergWeightedNorm n α f`. -/
@[simp]
theorem norm_ofMem (f : HeisenbergGroupN n → ℝ)
    (hf : MemHeisenbergWeightedInfty n α f) :
    ‖ofMem f hf‖ = heisenbergWeightedNorm n α f := by
  rw [ofMem, norm_ofLp, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_exponent_top hf.aestronglyMeasurable, heisenbergWeightedNorm_def]

/-- Coercing `ofMem f hf` to a function recovers `f` almost everywhere. -/
theorem coe_ofMem (f : HeisenbergGroupN n → ℝ)
    (hf : MemHeisenbergWeightedInfty n α f) :
    (ofMem f hf : HeisenbergGroupN n → ℝ) =ᵐ[volume] f := by
  have hae_ne : ∀ᵐ η : HeisenbergGroupN n ∂volume, η ≠ 1 := by
    rw [ae_iff]
    have hset : {a : HeisenbergGroupN n | ¬a ≠ 1} = {1} := by
      ext η
      simp
    rw [hset, measure_singleton]
  filter_upwards [hf.coeFn_toLp, hae_ne] with η hη hne
  have hpos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hne))
  change HeisenbergGroupN.koranyiNorm η ^ (-α) * (ofMem f hf).toLp η = f η
  rw [ofMem, toLp_ofLp, hη, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel,
    Real.rpow_zero, one_mul]

/-- The coerced representative of `F : HeisenbergWeightedInfty n α` satisfies
`MemHeisenbergWeightedInfty n α`. -/
theorem memHeisenbergWeightedInfty_coe (F : HeisenbergWeightedInfty n α) :
    MemHeisenbergWeightedInfty n α (F : HeisenbergGroupN n → ℝ) := by
  have hae_ne : ∀ᵐ η : HeisenbergGroupN n ∂volume, η ≠ 1 := by
    rw [ae_iff]
    have hset : {a : HeisenbergGroupN n | ¬a ≠ 1} = {1} := by
      ext η
      simp
    rw [hset, measure_singleton]
  refine (Lp.memLp F.toLp).ae_eq ?_
  filter_upwards [hae_ne] with η hne
  have hpos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hne))
  change (F.toLp : HeisenbergGroupN n → ℝ) η =
    HeisenbergGroupN.koranyiNorm η ^ α *
      (HeisenbergGroupN.koranyiNorm η ^ (-α) * (F.toLp : HeisenbergGroupN n → ℝ) η)
  rw [← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Re-embedding the coerced representative of `F` recovers `F`. -/
@[simp]
theorem ofMem_coe (F : HeisenbergWeightedInfty n α) :
    ofMem (F : HeisenbergGroupN n → ℝ) (memHeisenbergWeightedInfty_coe F) = F := by
  ext1
  ext1
  have hae_ne : ∀ᵐ η : HeisenbergGroupN n ∂volume, η ≠ 1 := by
    rw [ae_iff]
    have hset : {a : HeisenbergGroupN n | ¬a ≠ 1} = {1} := by
      ext η
      simp
    rw [hset, measure_singleton]
  filter_upwards [(memHeisenbergWeightedInfty_coe F).coeFn_toLp, hae_ne] with η hη hne
  have hpos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hne))
  rw [ofMem, toLp_ofLp, hη]
  change HeisenbergGroupN.koranyiNorm η ^ α *
    (HeisenbergGroupN.koranyiNorm η ^ (-α) * (F.toLp : HeisenbergGroupN n → ℝ) η) =
    (F.toLp : HeisenbergGroupN n → ℝ) η
  rw [← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Two functions in `H^\infty_\alpha(\mathbb{H}^n)` define the same element of
`HeisenbergWeightedInfty n α` if and only if they are `volume`-almost everywhere equal. -/
theorem ofMem_eq_ofMem_iff {f g : HeisenbergGroupN n → ℝ}
    (hf : MemHeisenbergWeightedInfty n α f) (hg : MemHeisenbergWeightedInfty n α g) :
    ofMem f hf = ofMem g hg ↔ f =ᵐ[volume] g := by
  constructor
  · intro h
    have hcoe : (ofMem f hf : HeisenbergGroupN n → ℝ) = (ofMem g hg : HeisenbergGroupN n → ℝ) :=
      congr_arg (fun x : HeisenbergWeightedInfty n α ↦ (x : HeisenbergGroupN n → ℝ)) h
    exact (coe_ofMem f hf).symm.trans (hcoe ▸ coe_ofMem g hg)
  · intro hae
    ext1
    ext1
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hae] with η hηf hηg hfg
    rw [ofMem, toLp_ofLp, hηf, ofMem, toLp_ofLp, hηg, hfg]

/-- The `heisenbergWeightedNorm` of `(F : HeisenbergGroupN n → ℝ)` equals `‖F‖`. -/
@[simp]
theorem heisenbergWeightedNorm_coe (F : HeisenbergWeightedInfty n α) :
    heisenbergWeightedNorm n α (F : HeisenbergGroupN n → ℝ) = ‖F‖ := by
  rw [← norm_ofMem (F : HeisenbergGroupN n → ℝ) (memHeisenbergWeightedInfty_coe F), ofMem_coe]

end BanachSpace

end HeisenbergWeightedInfty

/-! ### 4. Extremal Power Functions -/

section ExtremalPower

/-- The extremal power function `f_α(η) = |η|_h^{-α}` for `η ≠ 1` and `0` at `η = 1`
(`arXiv:2304.08755v1`, equation `\label{main_6}`, line 190). -/
@[expose] noncomputable def extremalPowerFun (n : ℕ) (α : ℝ) (η : HeisenbergGroupN n) : ℝ :=
  if HeisenbergGroupN.koranyiNorm η = 0 then 0 else HeisenbergGroupN.koranyiNorm η ^ (-α)

/-- Value of `extremalPowerFun` at the identity `1`. -/
@[simp]
theorem extremalPowerFun_one (n : ℕ) (α : ℝ) :
    extremalPowerFun n α 1 = 0 := by
  simp [extremalPowerFun, HeisenbergGroupN.koranyiNorm_one]

/-- Value of `extremalPowerFun` away from the identity `1`. -/
@[simp]
theorem extremalPowerFun_of_ne_one {n : ℕ} {α : ℝ} {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    extremalPowerFun n α η = HeisenbergGroupN.koranyiNorm η ^ (-α) := by
  simp [extremalPowerFun, HeisenbergGroupN.koranyiNorm_eq_zero_iff, hη]

/-- Pointwise weighted magnitude `|η|_h^α * |extremalPowerFun n α η| = 1` away from `1`. -/
theorem koranyiNorm_rpow_mul_abs_extremalPowerFun_of_ne_one {n : ℕ} {α : ℝ}
    {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    HeisenbergGroupN.koranyiNorm η ^ α * |extremalPowerFun n α η| = 1 := by
  have hpos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hη))
  rw [extremalPowerFun_of_ne_one hη, abs_of_nonneg (Real.rpow_nonneg hpos.le (-α)),
    ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]

/-- The extremal power function `extremalPowerFun n α` belongs to
`H^\infty_\alpha(\mathbb{H}^n)`. -/
theorem memHeisenbergWeightedInfty_extremalPowerFun (n : ℕ) (α : ℝ) :
    MemHeisenbergWeightedInfty n α (extremalPowerFun n α) := by
  have hae_ne : ∀ᵐ η : HeisenbergGroupN n ∂volume, η ≠ 1 := by
    rw [ae_iff]
    have hset : {a : HeisenbergGroupN n | ¬a ≠ 1} = {1} := by
      ext η
      simp
    rw [hset, measure_singleton]
  have hmeas_ext : Measurable (extremalPowerFun n α) := by
    change Measurable fun η : HeisenbergGroupN n ↦
      if HeisenbergGroupN.koranyiNorm η = 0 then 0 else HeisenbergGroupN.koranyiNorm η ^ (-α)
    refine Measurable.ite ?_ measurable_const ?_
    · exact continuous_koranyiNorm.measurable (measurableSet_singleton 0)
    · exact continuous_koranyiNorm.measurable.pow_const (-α)
  rw [memHeisenbergWeightedInfty_iff]
  refine ⟨hmeas_ext.aemeasurable.aestronglyMeasurable, ?_⟩
  have hess : essSup (fun η : HeisenbergGroupN n ↦
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ α * |extremalPowerFun n α η|)) volume ≤
      1 := by
    refine essSup_le_of_ae_le 1 ?_
    filter_upwards [hae_ne] with η hη
    rw [koranyiNorm_rpow_mul_abs_extremalPowerFun_of_ne_one hη, ENNReal.ofReal_one]
  exact hess.trans_lt ENNReal.one_lt_top

/-- Exact `H^\infty_\alpha(\mathbb{H}^n)` norm `‖f_α‖_{H^\infty_\alpha} = 1` of the extremal power
function (`arXiv:2304.08755v1`, equation `\label{main_8}`, line 198). -/
theorem heisenbergWeightedNorm_extremalPowerFun (n : ℕ) (α : ℝ) :
    heisenbergWeightedNorm n α (extremalPowerFun n α) = 1 := by
  have hae_ne : ∀ᵐ η : HeisenbergGroupN n ∂volume, η ≠ 1 := by
    rw [ae_iff]
    have hset : {a : HeisenbergGroupN n | ¬a ≠ 1} = {1} := by
      ext η
      simp
    rw [hset, measure_singleton]
  have hae_one : ∀ᵐ η : HeisenbergGroupN n ∂volume,
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ α * |extremalPowerFun n α η|) = 1 := by
    filter_upwards [hae_ne] with η hη
    rw [koranyiNorm_rpow_mul_abs_extremalPowerFun_of_ne_one hη, ENNReal.ofReal_one]
  rw [heisenbergWeightedNorm_eq_essSup, essSup_congr_ae hae_one]
  have hvol_ne : (volume : Measure (HeisenbergGroupN n)) ≠ 0 := by
    intro h0
    have hpos := HeisenbergGroupN.unitKoranyiBallVol_pos n
    rw [HeisenbergGroupN.unitKoranyiBallVol_def, h0] at hpos
    simp at hpos
  rw [essSup_const (1 : ℝ≥0∞) hvol_ne]
  simp

/-- The extremal power function bundled as an element of `HeisenbergWeightedInfty n α`. -/
@[expose] noncomputable def extremalPowerElem (n : ℕ) (α : ℝ) : HeisenbergWeightedInfty n α :=
  HeisenbergWeightedInfty.ofMem (extremalPowerFun n α)
    (memHeisenbergWeightedInfty_extremalPowerFun n α)

/-- Norm `‖extremalPowerElem n α‖ = 1` in `HeisenbergWeightedInfty n α`. -/
@[simp]
theorem norm_extremalPowerElem (n : ℕ) (α : ℝ) :
    ‖extremalPowerElem n α‖ = 1 := by
  rw [extremalPowerElem, HeisenbergWeightedInfty.norm_ofMem,
    heisenbergWeightedNorm_extremalPowerFun]

/-- The coerced representative of `extremalPowerElem n α` equals `extremalPowerFun n α` a.e. -/
theorem coe_extremalPowerElem (n : ℕ) (α : ℝ) :
    (extremalPowerElem n α : HeisenbergGroupN n → ℝ) =ᵐ[volume] extremalPowerFun n α :=
  HeisenbergWeightedInfty.coe_ofMem _ _

end ExtremalPower

end

end Papers.arxiv_2304_08755
