module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275 (v1),
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.ContinuumInterp
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Interface Reduction, Classical Derivative Bounds, Counterexample, and Shift Correction

Interface analysis for Sections 2–3 of Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee,
*Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`), verified under standard Lean axioms:

1. Discrete reduction bridge (`\eqref{RW1}` to `\eqref{RW3}`) and `IsRW1Step` non-vacuity.
2. Classical `deriv` identities for `interpW`/`interpW2`/`interpW3` and repaired `Lemma \ref{misc}`
   bounds on `(0, ∞) × ℝ`.
3. Concrete `C_c^∞(ℝ)` probability counterexample `bumpCounterexampleW0` showing `∂_t w^ε` blows
   up in `L^∞((0, ∞) × ℝ)` as `ε → 0⁺` when `w₀'(0) ≠ 0`.
4. Discrete interface-correction shift (`shiftedDiscreteW` / `shiftedInterpW`) yielding uniform
   `ε`-independent `W^{2,∞}(ℝ)` Lipschitz and interpolation-proximity bounds without `w₀'(0) = 0`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2302_06275

/-! ### Section 1: Discrete Reduction Bridge and `IsRW1Step` Non-Vacuity -/

section DiscreteReductionBridge

/-- Bridges `IsRW1Step` (`\eqref{RW1}`) directly to `markovStep` (`\eqref{RW3}`) on the
even-time invariant subsystem `j ↦ if j < 0 then p (2 * ℓ) (2 * j) else p (2 * ℓ) j`. -/
theorem tildeP_of_isRW1Step_eq_markovStep {p : ℕ → ℤ → ℝ} (hp : IsRW1Step p)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : ℤ) :
    (if j < 0 then p (2 * ℓ) (2 * j) else p (2 * ℓ) j) =
      markovStep
        (fun k ↦ if k < 0 then p (2 * (ℓ - 1)) (2 * k) else p (2 * (ℓ - 1)) k) j := by
  rw [markovStep_def]
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hstep := rw2_of_isRW1Step hp hℓ (j := 2 * j) (Or.inl ⟨by omega, ⟨j, by ring⟩⟩)
    simp only [hj, show 2 * j < 0 by omega, show j - 1 < 0 by omega, ↓reduceIte] at hstep ⊢
    rw [hstep]
    by_cases hj1 : j + 1 < 0
    · simp only [hj1, ↓reduceIte, show 2 * (j - 1) = 2 * j - 2 by ring,
        show 2 * (j + 1) = 2 * j + 2 by ring]; ring
    · have hjval : j = -1 := by omega
      subst hjval; simp only [hj1, ↓reduceIte]; norm_num; ring
  · have hstep := rw2_of_isRW1Step hp hℓ (j := 0) (Or.inr le_rfl)
    simp only [lt_irrefl, ↓reduceIte, show (-1 : ℤ) < 0 by omega,
      show ¬((1 : ℤ) < 0) by omega] at hstep ⊢
    rw [hstep]; norm_num; ring
  · have hstep := rw2_of_isRW1Step hp hℓ (j := j) (Or.inr hj.le)
    simp only [hj.not_gt, hj.ne', show ¬(j - 1 < 0) by omega,
      show ¬(j + 1 < 0) by omega, ↓reduceIte] at hstep ⊢
    rw [hstep]; ring

private def rw1Witness : ℕ → ℤ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | 1, j => if j = -1 then 1 / 2 else if j = 1 then 1 / 2 else 0
  | n + 2, j =>
      if j < 0 then (1 / 2 : ℝ) * (rw1Witness (n + 1) (j - 1) + rw1Witness (n + 1) (j + 1))
      else if j = 0 then (1 / 2 : ℝ) * (rw1Witness (n + 1) (-1) + rw1Witness n 1)
      else (1 / 2 : ℝ) * (rw1Witness n (j - 1) + rw1Witness n (j + 1))

/-- Non-vacuity witness for `IsRW1Step`: a nontrivial solution of `\eqref{RW1}` with
`p 2 0 ≠ 0` and asymmetric values `p 2 (-1) ≠ p 2 1`. -/
theorem exists_nondegenerate_isRW1Step :
    ∃ p : ℕ → ℤ → ℝ, IsRW1Step p ∧ p 2 0 ≠ 0 ∧ p 2 (-1) ≠ p 2 1 := by
  refine ⟨rw1Witness, ?_, by norm_num [rw1Witness], by norm_num [rw1Witness]⟩
  intro n hn j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel_right, show m + 2 - 1 = m + 1 by omega]; rfl

end DiscreteReductionBridge

/-! ### Section 2: Classical `deriv` Identities and `Lemma \ref{misc}` Bounds -/

section ClassicalDerivAndLemmaMisc

private lemma abs_convex_two_le {a b x y M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) : |a * x + b * y| ≤ M := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M := by gcongr
    _ = M := by rw [← add_mul, hab, one_mul]

/-- Piecewise temporal derivative `\partial_t w^\varepsilon(t, y)` of `interpW`. -/
def interpDerivTW (w₀ : ℝ → ℝ) (ε t y : ℝ) : ℝ :=
  cellNu ε y * ((1 / 2 : ℝ) * diffQuotQ w₀ ε (gridIndexT ε t) (gridIndexY ε y + 1)) +
    (1 - cellNu ε y) * ((1 / 2 : ℝ) * diffQuotQ w₀ ε (gridIndexT ε t) (gridIndexY ε y))
/-- Definitional unfolding lemma for `interpDerivTW`. -/
theorem interpDerivTW_def (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpDerivTW w₀ ε t y =
      cellNu ε y * ((1 / 2 : ℝ) * diffQuotQ w₀ ε (gridIndexT ε t) (gridIndexY ε y + 1)) +
        (1 - cellNu ε y) * ((1 / 2 : ℝ) * diffQuotQ w₀ ε (gridIndexT ε t) (gridIndexY ε y)) := by
  unfold interpDerivTW; rfl

private lemma hasDerivAt_affine_const_mul (c a g x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c + (u - a) * g) g x := by
  simpa using (((hasDerivAt_id x).sub_const a).mul_const g).const_add c

/-- Classical spatial derivative of `interpW` on each open spatial cell `(y^j, y^{j+1})`. -/
theorem hasDerivAt_interpW_y (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {j : ℤ} {y : ℝ}
    (hy1 : gridY ε j < y) (hy2 : y < gridY ε (j + 1)) :
    HasDerivAt (interpW w₀ ε t) (interpDerivYW w₀ ε t y) y := by
  have hj : gridIndexY ε y = j := (gridIndexY_eq_iff hε j).mpr ⟨hy1.le, hy2⟩
  set g := cellLambda ε t * diffQuotL w₀ ε (gridIndexT ε t + 1) j +
    (1 - cellLambda ε t) * diffQuotL w₀ ε (gridIndexT ε t) j
  rw [show interpDerivYW w₀ ε t y = g by rw [interpDerivYW_def, hj]]
  refine (hasDerivAt_affine_const_mul (interpW2 w₀ ε t (gridY ε j)) (gridY ε j) g
    y).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hy1 hy2] with z hz
  exact interpW_eq_affine_y_on_Icc w₀ hε t j ⟨hz.1.le, hz.2.le⟩

/-- Classical spatial derivative of `interpW3` on each open spatial cell `(y^j, y^{j+1})`. -/
theorem hasDerivAt_interpW3_y (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {j : ℤ} {y : ℝ}
    (hy1 : gridY ε j < y) (hy2 : y < gridY ε (j + 1)) :
    HasDerivAt (interpW3 w₀ ε t) (interpDerivYW3 w₀ ε t y) y := by
  have hj : gridIndexY ε y = j := (gridIndexY_eq_iff hε j).mpr ⟨hy1.le, hy2⟩
  rw [interpDerivYW3_def, hj]
  refine (hasDerivAt_affine_const_mul (discreteW w₀ ε (gridIndexT ε t) j) (gridY ε j)
    (diffQuotL w₀ ε (gridIndexT ε t) j) y).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hy1 hy2] with z hz
  exact interpW3_eq_affine_on_Icc w₀ hε t j ⟨hz.1.le, hz.2.le⟩

/-- Classical temporal derivative of `interpW` on each open time cell `(t_{2ℓ}, t_{2(ℓ+1)})`. -/
theorem hasDerivAt_interpW_t (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ} {t : ℝ}
    (ht1 : gridTime ε (2 * ℓ) < t) (ht2 : t < gridTime ε (2 * (ℓ + 1))) (y : ℝ) :
    HasDerivAt (fun s ↦ interpW w₀ ε s y) (interpDerivTW w₀ ε t y) t := by
  have hℓ : gridIndexT ε t = ℓ :=
    (gridIndexT_eq_iff hε ((gridTime_nonneg ε (2 * ℓ)).trans ht1.le) ℓ).mpr ⟨ht1.le, ht2⟩
  set g := cellNu ε y * ((1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ (gridIndexY ε y + 1)) +
    (1 - cellNu ε y) * ((1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ (gridIndexY ε y))
  rw [show interpDerivTW w₀ ε t y = g by rw [interpDerivTW_def, hℓ]]
  refine (hasDerivAt_affine_const_mul (interpW3 w₀ ε (gridTime ε (2 * ℓ)) y)
    (gridTime ε (2 * ℓ)) g t).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
  exact interpW_eq_affine_t_on_Icc w₀ hε ℓ y ⟨hs.1.le, hs.2.le⟩

/-- Classical temporal derivative of `interpW2` on each open time cell `(t_{2ℓ}, t_{2(ℓ+1)})`. -/
theorem hasDerivAt_interpW2_t (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ} {t : ℝ}
    (ht1 : gridTime ε (2 * ℓ) < t) (ht2 : t < gridTime ε (2 * (ℓ + 1))) (y : ℝ) :
    HasDerivAt (fun s ↦ interpW2 w₀ ε s y) (interpDerivTW2 w₀ ε t y) t := by
  have hℓ : gridIndexT ε t = ℓ :=
    (gridIndexT_eq_iff hε ((gridTime_nonneg ε (2 * ℓ)).trans ht1.le) ℓ).mpr ⟨ht1.le, ht2⟩
  rw [interpDerivTW2_def, hℓ]
  refine (hasDerivAt_affine_const_mul (discreteW w₀ ε ℓ (gridIndexY ε y))
    (gridTime ε (2 * ℓ)) ((1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ (gridIndexY ε y))
    t).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
  exact interpW2_eq_affine_on_Icc w₀ hε ℓ y ⟨hs.1.le, hs.2.le⟩

private lemma ae_not_mem_range_gridY (ε : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))), p.2 ∉ range (gridY ε) := by
  have h1 : ∀ᵐ y : ℝ ∂volume, y ∉ range (gridY ε) := by
    rw [ae_iff]; simp only [not_not]; exact (Set.countable_range (gridY ε)).measure_zero volume
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae h1)

private lemma ae_not_mem_range_gridTime (ε : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      p.1 ∉ range (fun ℓ : ℕ ↦ gridTime ε (2 * ℓ)) := by
  have h1 : ∀ᵐ t : ℝ ∂volume, t ∉ range (fun ℓ : ℕ ↦ gridTime ε (2 * ℓ)) := by
    rw [ae_iff]; simp only [not_not]
    exact (Set.countable_range (fun ℓ : ℕ ↦ gridTime ε (2 * ℓ))).measure_zero volume
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h1)

/-- Almost-everywhere agreement of `deriv (interpW w₀ ε t)` with `interpDerivYW`. -/
theorem deriv_interpW_y_ae (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      deriv (interpW w₀ ε p.1) p.2 = interpDerivYW w₀ ε p.1 p.2 := by
  filter_upwards [ae_not_mem_range_gridY ε] with p hp
  obtain ⟨hlo, hhi⟩ := gridCellY_step hε p.2
  exact (hasDerivAt_interpW_y w₀ hε p.1 (lt_of_le_of_ne hlo fun h ↦ hp ⟨_, h⟩) hhi).deriv

/-- Almost-everywhere agreement of `deriv (interpW3 w₀ ε t)` with `interpDerivYW3`. -/
theorem deriv_interpW3_y_ae (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      deriv (interpW3 w₀ ε p.1) p.2 = interpDerivYW3 w₀ ε p.1 p.2 := by
  filter_upwards [ae_not_mem_range_gridY ε] with p hp
  obtain ⟨hlo, hhi⟩ := gridCellY_step hε p.2
  exact (hasDerivAt_interpW3_y w₀ hε p.1 (lt_of_le_of_ne hlo fun h ↦ hp ⟨_, h⟩) hhi).deriv

/-- Almost-everywhere agreement of `deriv (fun s ↦ interpW w₀ ε s y)` with `interpDerivTW` on
`(0, ∞) × ℝ`. -/
theorem deriv_interpW_t_ae (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      deriv (fun s ↦ interpW w₀ ε s p.2) p.1 = interpDerivTW w₀ ε p.1 p.2 := by
  have hmem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)
  filter_upwards [hmem, ae_not_mem_range_gridTime ε] with p hpm hp
  obtain ⟨hlo, hhi⟩ := mem_timeCell_gridIndexT hε hpm.1.le
  exact (hasDerivAt_interpW_t w₀ hε (lt_of_le_of_ne hlo fun h ↦ hp ⟨_, h⟩) hhi p.2).deriv

private lemma measurable_gridIndexT (ε : ℝ) : Measurable (gridIndexT ε) := by
  rw [funext (gridIndexT_def ε)]; exact (measurable_id.div_const _).nat_floor

private lemma measurable_gridIndexY (ε : ℝ) : Measurable (gridIndexY ε) := by
  rw [funext (gridIndexY_def ε)]
  exact Measurable.ite measurableSet_Iio (measurable_id.div_const _).floor
    (measurable_id.div_const _).floor

private lemma aestronglyMeasurable_deriv_interpW_y (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (interpW w₀ ε p.1) p.2)
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
  have hT := measurable_gridIndexT ε
  have hY := measurable_gridIndexY ε
  have hidx : Measurable (fun p : ℝ × ℝ ↦ (gridIndexT ε p.1, gridIndexY ε p.2)) :=
    (hT.comp measurable_fst).prodMk (hY.comp measurable_snd)
  have hlam1 : Measurable (cellLambda ε) := by
    rw [funext (cellLambda_def ε)]
    exact (measurable_id.sub
      ((measurable_of_countable (fun ℓ : ℕ ↦ gridTime ε (2 * ℓ))).comp hT)).div_const _
  have hlam : Measurable (fun p : ℝ × ℝ ↦ cellLambda ε p.1) := hlam1.comp measurable_fst
  have hm : Measurable (fun p : ℝ × ℝ ↦ interpDerivYW w₀ ε p.1 p.2) := by
    rw [funext fun p : ℝ × ℝ ↦ interpDerivYW_def w₀ ε p.1 p.2]
    exact (hlam.mul ((measurable_of_countable (fun k : ℕ × ℤ ↦ diffQuotL w₀ ε (k.1 + 1) k.2)).comp
      hidx)).add ((measurable_const.sub hlam).mul
      ((measurable_of_countable (fun k : ℕ × ℤ ↦ diffQuotL w₀ ε k.1 k.2)).comp hidx))
  exact hm.aestronglyMeasurable.congr ((deriv_interpW_y_ae w₀ hε).mono fun _ h ↦ h.symm)

private lemma aestronglyMeasurable_deriv_interpW_t (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ interpW w₀ ε s p.2) p.1)
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
  have hT := measurable_gridIndexT ε; have hY := measurable_gridIndexY ε
  have hidx : Measurable (fun p : ℝ × ℝ ↦ (gridIndexT ε p.1, gridIndexY ε p.2)) :=
    (hT.comp measurable_fst).prodMk (hY.comp measurable_snd)
  have hnu1 : Measurable (cellNu ε) := by
    rw [funext (cellNu_def ε)]
    have hg0 : Measurable (fun y ↦ gridY ε (gridIndexY ε y)) :=
      (measurable_of_countable (gridY ε)).comp hY
    have hg1 : Measurable (fun y ↦ gridY ε (gridIndexY ε y + 1)) :=
      (measurable_of_countable (fun j : ℤ ↦ gridY ε (j + 1))).comp hY
    exact (measurable_id.sub hg0).div (hg1.sub hg0)
  have hnu : Measurable (fun p : ℝ × ℝ ↦ cellNu ε p.2) := hnu1.comp measurable_snd
  have hm : Measurable (fun p : ℝ × ℝ ↦ interpDerivTW w₀ ε p.1 p.2) := by
    rw [funext fun p : ℝ × ℝ ↦ interpDerivTW_def w₀ ε p.1 p.2]
    exact (hnu.mul (measurable_const.mul
      ((measurable_of_countable (fun k : ℕ × ℤ ↦ diffQuotQ w₀ ε k.1 (k.2 + 1))).comp hidx))).add
      ((measurable_const.sub hnu).mul (measurable_const.mul
      ((measurable_of_countable (fun k : ℕ × ℤ ↦ diffQuotQ w₀ ε k.1 k.2)).comp hidx)))
  exact hm.aestronglyMeasurable.congr ((deriv_interpW_t_ae w₀ hε).mono fun _ h ↦ h.symm)

/-- Unconditional a.e. bound `|∂_y w^ε| ≤ C₁` on `(0, ∞) × ℝ` without `w₀'(0) = 0`. -/
theorem ae_abs_deriv_interpW_y_le {w₀ w₀' : ℝ → ℝ} {C₁ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      |deriv (interpW w₀ ε p.1) p.2| ≤ C₁ := by
  have hmem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)
  filter_upwards [deriv_interpW_y_ae w₀ hε, hmem] with p hder hpm
  rw [hder]
  exact abs_interpDerivYW_le hε (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ hε) hpm.1.le p.2

/-- Repaired `Lemma \ref{misc}` bound `|∂_t w^ε| ≤ (3 / 2) * C₂` a.e. under `w₀'(0) = 0`. -/
theorem ae_abs_deriv_interpW_t_le_of_deriv_zero {w₀ w₀' : ℝ → ℝ} {C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (h0 : w₀' 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      |deriv (fun s ↦ interpW w₀ ε s p.2) p.1| ≤ (3 / 2 : ℝ) * C₂ := by
  have hQ : ∀ ℓ : ℕ, ∀ j : ℤ, |diffQuotQ w₀ ε ℓ j| ≤ 3 * C₂ :=
    abs_diffQuotQ_le hε.ne' (abs_diffQuotQ_zero_le_of_deriv_zero hw₀' hC₂ h0 hε)
  filter_upwards [deriv_interpW_t_ae w₀ hε] with p hder
  rw [hder, interpDerivTW_def]
  refine abs_convex_two_le (cellNu_nonneg hε p.2) (one_sub_cellNu_nonneg hε p.2)
    (add_sub_cancel _ _) ?_ ?_ <;>
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    linarith [hQ (gridIndexT ε p.1) (gridIndexY ε p.2 + 1),
      hQ (gridIndexT ε p.1) (gridIndexY ε p.2)]

/-- Combined repaired `Lemma \ref{misc}` a.e. and `L^∞` (`eLpNorm ... ⊤`) derivative bounds. -/
theorem lemma_misc_repaired_deriv_bounds {w₀ w₀' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|) (h0 : w₀' 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    (∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      |deriv (interpW w₀ ε p.1) p.2| + |deriv (fun s ↦ interpW w₀ ε s p.2) p.1| ≤
        C₁ + (3 / 2 : ℝ) * C₂) ∧
    eLpNorm (fun p : ℝ × ℝ ↦ deriv (interpW w₀ ε p.1) p.2) ⊤
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ≤ ENNReal.ofReal C₁ ∧
    eLpNorm (fun p : ℝ × ℝ ↦ deriv (fun s ↦ interpW w₀ ε s p.2) p.1) ⊤
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ≤
        ENNReal.ofReal ((3 / 2 : ℝ) * C₂) := by
  have hy := ae_abs_deriv_interpW_y_le hw₀' hC₁ hε
  have ht := ae_abs_deriv_interpW_t_le_of_deriv_zero hw₀' hC₂ h0 hε
  refine ⟨by filter_upwards [hy, ht] with p hpy hpt; linarith, ?_, ?_⟩
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_deriv_interpW_y w₀ hε)]
    exact eLpNormEssSup_le_of_ae_bound (by
      filter_upwards [hy] with p hp; simpa [Real.norm_eq_abs] using hp)
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_deriv_interpW_t w₀ hε)]
    exact eLpNormEssSup_le_of_ae_bound (by
      filter_upwards [ht] with p hp; simpa [Real.norm_eq_abs] using hp)

end ClassicalDerivAndLemmaMisc

/-! ### Section 3: Standing-Hypothesis `C_c^∞(ℝ)` Counterexample to `Lemma \ref{misc}` -/

section SmoothCounterexample

private def bumpAux : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
private def rawBump (x : ℝ) : ℝ := (1 + x / 2) * bumpAux x

private lemma rawBump_nonneg (x : ℝ) : 0 ≤ rawBump x := by
  unfold rawBump
  by_cases hx : |x| < 2
  · exact mul_nonneg (by linarith [(abs_lt.mp hx).1]) bumpAux.nonneg
  · have hdist : bumpAux.rOut ≤ dist x 0 := by simpa [bumpAux, Real.dist_eq] using not_lt.mp hx
    rw [bumpAux.zero_of_le_dist hdist, mul_zero]

private lemma contDiff_rawBump : ContDiff ℝ (⊤ : ℕ∞) rawBump :=
  (contDiff_const.add (contDiff_id.div_const 2)).mul bumpAux.contDiff

private lemma hasCompactSupport_rawBump : HasCompactSupport rawBump :=
  bumpAux.hasCompactSupport.mul_left

private lemma integrable_tau_mul_rawBump : Integrable (fun y ↦ tauSojourn y * rawBump y) := by
  have hraw : Integrable rawBump :=
    contDiff_rawBump.continuous.integrable_of_hasCompactSupport hasCompactSupport_rawBump
  refine hraw.bdd_mul (c := (2 : ℝ)) aestronglyMeasurable_tauSojourn (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (tauSojourn_pos y).le]; exact tauSojourn_le_two y

private lemma integral_tau_mul_rawBump_pos : 0 < ∫ y, tauSojourn y * rawBump y := by
  have h1 : (1 : ℝ) ≤ ∫ y in Ioo (0 : ℝ) 1, tauSojourn y * rawBump y := by
    calc (1 : ℝ) = ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le zero_le_one]
          norm_num
      _ ≤ ∫ y in Ioo (0 : ℝ) 1, tauSojourn y * rawBump y := by
          refine setIntegral_mono_on
            (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            integrable_tau_mul_rawBump.integrableOn measurableSet_Ioo fun y hy ↦ ?_
          have hmem : y ∈ Metric.closedBall (0 : ℝ) bumpAux.rIn := by
            simp only [bumpAux, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hy.1]
            exact hy.2.le
          rw [tauSojourn_of_pos hy.1, rawBump, bumpAux.one_of_mem_closedBall hmem, mul_one]
          linarith [hy.1]
  have h2 : ∫ y in Ioo (0 : ℝ) 1, tauSojourn y * rawBump y ≤
      ∫ y in (univ : Set ℝ), tauSojourn y * rawBump y :=
    setIntegral_mono_set integrable_tau_mul_rawBump.integrableOn
      (ae_of_all _ fun y ↦ mul_nonneg (tauSojourn_pos y).le (rawBump_nonneg y))
      (Eventually.of_forall (subset_univ _))
  rw [setIntegral_univ] at h2; linarith

/-- Smooth compactly supported probability initial datum `w₀ ∈ C_c^∞(ℝ)` with `w₀ ≥ 0`,
`∫ τ w₀ = 1`, and `w₀'(0) > 0`, refuting the unconditioned `Lemma \ref{misc}` bound. -/
def bumpCounterexampleW0 (x : ℝ) : ℝ :=
  (∫ y, tauSojourn y * rawBump y)⁻¹ * rawBump x

/-- Definitional unfolding lemma for `bumpCounterexampleW0`. -/
theorem bumpCounterexampleW0_def (x : ℝ) :
    bumpCounterexampleW0 x =
      (∫ y, tauSojourn y * ((1 + y / 2) *
          (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ)) y))⁻¹ *
        ((1 + x / 2) * (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ)) x) := by
  unfold bumpCounterexampleW0 rawBump bumpAux; rfl

/-- Smoothness `C^∞(ℝ)` of `bumpCounterexampleW0`. -/
theorem contDiff_bumpCounterexampleW0 : ContDiff ℝ (⊤ : ℕ∞) bumpCounterexampleW0 :=
  contDiff_const.mul contDiff_rawBump

/-- Compact support of `bumpCounterexampleW0`. -/
theorem hasCompactSupport_bumpCounterexampleW0 : HasCompactSupport bumpCounterexampleW0 :=
  hasCompactSupport_rawBump.mul_left

/-- Nonnegativity of `bumpCounterexampleW0`. -/
theorem bumpCounterexampleW0_nonneg (x : ℝ) : 0 ≤ bumpCounterexampleW0 x :=
  mul_nonneg (inv_nonneg.mpr integral_tau_mul_rawBump_pos.le) (rawBump_nonneg x)

/-- Unit-mass normalization `∫ τ(y) w₀(y) dy = 1` for `bumpCounterexampleW0`. -/
theorem integral_tau_mul_bumpCounterexampleW0 :
    (∫ y, tauSojourn y * bumpCounterexampleW0 y) = 1 := by
  have hrew : (fun y ↦ tauSojourn y * bumpCounterexampleW0 y) =
      fun y ↦ (∫ z, tauSojourn z * rawBump z)⁻¹ * (tauSojourn y * rawBump y) := by
    ext y; change tauSojourn y * ((∫ z, tauSojourn z * rawBump z)⁻¹ * rawBump y) = _; ring
  rw [hrew, integral_const_mul, inv_mul_cancel₀ integral_tau_mul_rawBump_pos.ne']

private lemma bumpCounterexampleW0_eq_affine_on_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    bumpCounterexampleW0 x = (∫ y, tauSojourn y * rawBump y)⁻¹ * (1 + x / 2) := by
  change (∫ y, tauSojourn y * rawBump y)⁻¹ * ((1 + x / 2) * bumpAux x) = _
  have hmem : x ∈ Metric.closedBall (0 : ℝ) bumpAux.rIn := by
    simp only [bumpAux, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact hx
  rw [bumpAux.one_of_mem_closedBall hmem, mul_one]

/-- Positivity of `bumpCounterexampleW0` at `0`. -/
theorem bumpCounterexampleW0_zero_pos : 0 < bumpCounterexampleW0 0 := by
  rw [bumpCounterexampleW0_eq_affine_on_Icc ⟨by norm_num, by norm_num⟩]
  linarith [inv_pos.mpr integral_tau_mul_rawBump_pos]

/-- Vanishing of `bumpCounterexampleW0` at `3` (outside its compact support). -/
theorem bumpCounterexampleW0_three : bumpCounterexampleW0 3 = 0 := by
  change (∫ y, tauSojourn y * rawBump y)⁻¹ * ((1 + (3 : ℝ) / 2) * bumpAux 3) = 0
  have hdist : bumpAux.rOut ≤ dist (3 : ℝ) 0 := by simp [bumpAux]; norm_num
  rw [bumpAux.zero_of_le_dist hdist, mul_zero, mul_zero]

/-- Strictly positive slope `w₀'(0) > 0` for `bumpCounterexampleW0`. -/
theorem deriv_bumpCounterexampleW0_zero_pos : 0 < deriv bumpCounterexampleW0 0 := by
  set c := (∫ y, tauSojourn y * rawBump y)⁻¹
  have hc : 0 < c := inv_pos.mpr integral_tau_mul_rawBump_pos
  have haff : HasDerivAt (fun x : ℝ ↦ c * (1 + x / 2)) (c * (1 / 2 : ℝ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1).const_mul c
  have hd : HasDerivAt bumpCounterexampleW0 (c * (1 / 2 : ℝ)) 0 := by
    refine haff.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with x hx
    exact bumpCounterexampleW0_eq_affine_on_Icc ⟨hx.1.le, hx.2.le⟩
  rw [hd.deriv]; positivity

private lemma discreteInitW_bump_on_Icc {ε : ℝ} (hε : 0 < ε) {j : ℤ}
    (hlo : -1 ≤ gridY ε j) (hhi : gridY ε (j + 1) ≤ 1) :
    discreteInitW bumpCounterexampleW0 ε j =
      (∫ y, tauSojourn y * rawBump y)⁻¹ * (1 + (gridY ε j + gridY ε (j + 1)) / 4) := by
  set c := (∫ y, tauSojourn y * rawBump y)⁻¹
  set a := gridY ε j; set b := gridY ε (j + 1)
  have hab : a < b := gridY_lt_succ hε j
  have hcongr : ∫ x in a..b, bumpCounterexampleW0 x = ∫ x in a..b, c * (1 + x / 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    exact bumpCounterexampleW0_eq_affine_on_Icc ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  have hint : ∫ x in a..b, c * (1 + x / 2) = c * ((b - a) * (1 + (a + b) / 4)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ c * (x + x * x / 4)) (f' := fun x : ℝ ↦ c * (1 + x / 2))
      (a := a) (b := b)
      (fun x _ ↦ by
        have hd : HasDerivAt (fun u : ℝ ↦ c * (u + u * u / 4))
            (c * (1 + (1 * x + x * 1) / 4)) x :=
          ((hasDerivAt_id x).add
            (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 4)).const_mul c
        convert hd using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) a b)
    rw [hftc]; ring
  rw [discreteInitW_def]
  change (b - a)⁻¹ * ∫ x in a..b, bumpCounterexampleW0 x = c * (1 + (a + b) / 4)
  rw [hcongr, hint]; field_simp [(sub_pos.mpr hab).ne']

private lemma diffQuotQ_bump_zero_one {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) :
    diffQuotQ bumpCounterexampleW0 ε 0 0 =
        (∫ y, tauSojourn y * rawBump y)⁻¹ / (16 * ε) ∧
      diffQuotQ bumpCounterexampleW0 ε 0 1 = 0 := by
  set c := (∫ y, tauSojourn y * rawBump y)⁻¹
  have hw_m1 : discreteW bumpCounterexampleW0 ε 0 (-1) = c * (1 - ε / 2) := by
    rw [discreteW_zero, discreteInitW_bump_on_Icc hε (by rw [gridY_neg_one]; linarith) (by simp),
      gridY_neg_one, show (-1 : ℤ) + 1 = 0 by norm_num, gridY_zero]; ring
  have hw_0 : discreteW bumpCounterexampleW0 ε 0 0 = c * (1 + ε / 4) := by
    rw [discreteW_zero, discreteInitW_bump_on_Icc hε (by simp)
        (by rw [show (0 : ℤ) + 1 = 1 by norm_num, gridY_one]; linarith),
      show (0 : ℤ) + 1 = 1 by norm_num, gridY_zero, gridY_one]; ring
  have hw_1 : discreteW bumpCounterexampleW0 ε 0 1 = c * (1 + 3 * ε / 4) := by
    rw [discreteW_zero, discreteInitW_bump_on_Icc hε (by rw [gridY_one]; linarith)
        (by rw [show (1 : ℤ) + 1 = 2 by norm_num, gridY_of_nonneg (by omega)]; norm_num; linarith),
      gridY_one, show (1 : ℤ) + 1 = 2 by norm_num, gridY_of_nonneg (by omega)]; norm_num; ring
  have hw_2 : discreteW bumpCounterexampleW0 ε 0 2 = c * (1 + 5 * ε / 4) := by
    rw [discreteW_zero, discreteInitW_bump_on_Icc hε
        (by rw [gridY_of_nonneg (by omega)]; norm_num; linarith)
        (by rw [show (2 : ℤ) + 1 = 3 by norm_num, gridY_of_nonneg (by omega)]; norm_num; linarith),
      gridY_of_nonneg (by omega), show (2 : ℤ) + 1 = 3 by norm_num,
      gridY_of_nonneg (by omega)]; norm_num; ring
  have hLm1 : diffQuotL bumpCounterexampleW0 ε 0 (-1) = (3 / 8 : ℝ) * c := by
    rw [diffQuotL_of_neg _ _ _ (by omega), show (-1 : ℤ) + 1 = 0 by norm_num, hw_0, hw_m1]
    field_simp [hε.ne']; ring
  have hL0 : diffQuotL bumpCounterexampleW0 ε 0 0 = (1 / 2 : ℝ) * c := by
    rw [diffQuotL_of_nonneg _ _ _ le_rfl, zero_add, hw_1, hw_0]; field_simp [hε.ne']; ring
  have hL1 : diffQuotL bumpCounterexampleW0 ε 0 1 = (1 / 2 : ℝ) * c := by
    rw [diffQuotL_of_nonneg _ _ _ (by omega), show (1 : ℤ) + 1 = 2 by norm_num, hw_2, hw_1]
    field_simp [hε.ne']; ring
  exact ⟨by rw [diffQuotQ_def, show (0 : ℤ) - 1 = -1 by norm_num, hL0, hLm1]
            field_simp [hε.ne']; ring,
         by rw [diffQuotQ_def, show (1 : ℤ) - 1 = 0 by norm_num, hL1, hL0, sub_self, zero_div]⟩

/-- Pointwise counterexample to `Lemma \ref{misc}` on the standing `C_c^∞(ℝ)` probability datum
`bumpCounterexampleW0`: `|∂_t w^ε|` blows up on `(0, 2ε²) × (0, ε/2)` as `ε → 0⁺`. -/
theorem counterexample_lemma_misc_deriv_t_unbounded :
    ∀ M : ℝ, ∀ ε₀ > 0, ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
      ∀ t ∈ Ioo (0 : ℝ) (2 * ε ^ 2), ∀ y ∈ Ioo (0 : ℝ) (ε / 2),
        DifferentiableAt ℝ (fun s ↦ interpW bumpCounterexampleW0 ε s y) t ∧
          M < |deriv (fun s ↦ interpW bumpCounterexampleW0 ε s y) t| := by
  intro M ε₀ hε₀
  set c := (∫ y, tauSojourn y * rawBump y)⁻¹
  have hc : 0 < c := inv_pos.mpr integral_tau_mul_rawBump_pos
  set B := max M 0 + 1; have hB : 0 < B := by positivity
  set ε := min (min (1 / 3 : ℝ) (ε₀ / 2)) (c / (64 * B))
  have hε_pos : 0 < ε := by positivity
  have hε_le3 : ε ≤ 1 / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_lt : ε < ε₀ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hε_leB : ε ≤ c / (64 * B) := min_le_right _ _
  refine ⟨ε, hε_pos, hε_lt, fun t ht y hy ↦ ?_⟩
  have ht1 : gridTime ε (2 * 0) < t := by simpa [gridTime_zero] using ht.1
  have ht2 : t < gridTime ε (2 * (0 + 1)) := by rw [gridTime_two_mul]; norm_num; exact ht.2
  have hd := hasDerivAt_interpW_t bumpCounterexampleW0 hε_pos ht1 ht2 y
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, interpDerivTW_def]
  have hℓ : gridIndexT ε t = 0 := (gridIndexT_eq_iff hε_pos ht.1.le 0).mpr ⟨ht1.le, ht2⟩
  have hj : gridIndexY ε y = 0 := (gridIndexY_eq_iff hε_pos 0).mpr
    ⟨by rw [gridY_zero]; exact hy.1.le, by rw [zero_add, gridY_one]; linarith [hy.2]⟩
  obtain ⟨hQ0, hQ1⟩ := diffQuotQ_bump_zero_one hε_pos hε_le3
  rw [hℓ, hj, zero_add, hQ0, hQ1, mul_zero, mul_zero, zero_add]
  have hnu_lt : cellNu ε y < 1 / 2 := by
    rw [cellNu_eq_of_eq hj, gridY_zero, zero_add, gridY_one, sub_zero, sub_zero, div_lt_iff₀ hε_pos]
    linarith [hy.2]
  have h1nu : 0 < 1 - cellNu ε y := by linarith
  rw [abs_of_pos (by positivity)]
  have hlow : c / (64 * ε) < (1 - cellNu ε y) * ((1 / 2 : ℝ) * (c / (16 * ε))) := by
    have h1 := mul_lt_mul_of_pos_right (show (1 / 2 : ℝ) < 1 - cellNu ε y by linarith)
      (show 0 < (1 / 2 : ℝ) * (c / (16 * ε)) by positivity)
    linarith [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (c / (16 * ε))) = c / (64 * ε) by ring]
  have hMB : M < c / (64 * ε) := by
    have hmul : 64 * B * ε ≤ c := by
      have := mul_le_mul_of_nonneg_left hε_leB (show (0 : ℝ) ≤ 64 * B by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hB_le : B ≤ c / (64 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [le_max_left M 0]
  exact hMB.trans hlow

/-- `L^∞((0, ∞) × ℝ)` counterexample to `Lemma \ref{misc}` on `bumpCounterexampleW0`. -/
theorem counterexample_lemma_misc_eLpNorm_unbounded :
    ∀ M : ℝ, ∀ ε₀ > 0, ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
      ENNReal.ofReal M <
        eLpNorm (fun p : ℝ × ℝ ↦ deriv (fun s ↦ interpW bumpCounterexampleW0 ε s p.2) p.1) ⊤
          (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
  intro M ε₀ hε₀
  obtain ⟨ε, hε_pos, hε_lt, hpt⟩ :=
    counterexample_lemma_misc_deriv_t_unbounded (max M 0) ε₀ hε₀
  refine ⟨ε, hε_pos, hε_lt, ?_⟩
  set μ : Measure (ℝ × ℝ) := volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
  set f : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ interpW bumpCounterexampleW0 ε s p.2) p.1
  by_contra hle; push Not at hle
  rw [eLpNorm_exponent_top (aestronglyMeasurable_deriv_interpW_t _ hε_pos)] at hle
  have hae : ∀ᵐ p ∂μ, ‖f p‖ₑ ≤ ENNReal.ofReal M :=
    (ae_le_eLpNormEssSup (f := f) (μ := μ)).mono fun p hp ↦ hp.trans hle
  set S : Set (ℝ × ℝ) := Ioo (0 : ℝ) (2 * ε ^ 2) ×ˢ Ioo (0 : ℝ) (ε / 2)
  have hS_meas : μ S ≠ 0 := by
    have hsub : S ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp ↦ ⟨hp.1.1, trivial⟩
    rw [Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo), inter_eq_left.mpr hsub,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
      sub_zero]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine hS_meas (measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae))
  simp only [mem_ofPred_eq, not_le]
  have hgt : max M 0 < |f p| := (hpt p.1 hp.1 p.2 hp.2).2
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right M 0) hgt)).mpr
    ((le_max_left M 0).trans_lt hgt)

end SmoothCounterexample

/-! ### Section 4: Discrete Interface-Correction Shift Eliminating `w₀'(0) = 0` -/

section InterfaceShiftCorrection

/-- Piecewise-constant discrete interface shift `(ε / 2) * c` on `j < 0` and `0` on `0 ≤ j`. -/
def interfaceShift (c ε : ℝ) (j : ℤ) : ℝ := if j < 0 then (ε / 2) * c else 0
/-- Definitional unfolding lemma for `interfaceShift`. -/
theorem interfaceShift_def (c ε : ℝ) (j : ℤ) :
    interfaceShift c ε j = if j < 0 then (ε / 2) * c else 0 := by unfold interfaceShift; rfl

/-- Interface-shifted discrete solution evolved by `markovStep`. -/
def shiftedDiscreteW (w₀ : ℝ → ℝ) (c ε : ℝ) : ℕ → ℤ → ℝ
  | 0, j => discreteInitW w₀ ε j - interfaceShift c ε j
  | ℓ + 1, j => markovStep (shiftedDiscreteW w₀ c ε ℓ) j
@[simp] theorem shiftedDiscreteW_zero (w₀ : ℝ → ℝ) (c ε : ℝ) (j : ℤ) :
    shiftedDiscreteW w₀ c ε 0 j = discreteInitW w₀ ε j - interfaceShift c ε j := by
  unfold shiftedDiscreteW; rfl
/-- One-step Markov recursion for `shiftedDiscreteW`. -/
theorem shiftedDiscreteW_succ (w₀ : ℝ → ℝ) (c ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    shiftedDiscreteW w₀ c ε (ℓ + 1) j = markovStep (shiftedDiscreteW w₀ c ε ℓ) j := by
  unfold shiftedDiscreteW; rfl

/-- First spatial difference quotient of `shiftedDiscreteW`. -/
def shiftedDiffQuotL (w₀ : ℝ → ℝ) (c ε : ℝ) (ℓ : ℕ) (j : ℤ) : ℝ :=
  (shiftedDiscreteW w₀ c ε ℓ (j + 1) - shiftedDiscreteW w₀ c ε ℓ j) /
    (gridY ε (j + 1) - gridY ε j)
/-- Definitional unfolding lemma for `shiftedDiffQuotL`. -/
theorem shiftedDiffQuotL_def (w₀ : ℝ → ℝ) (c ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    shiftedDiffQuotL w₀ c ε ℓ j =
      (shiftedDiscreteW w₀ c ε ℓ (j + 1) - shiftedDiscreteW w₀ c ε ℓ j) /
        (gridY ε (j + 1) - gridY ε j) := by unfold shiftedDiffQuotL; rfl

/-- Second-order spatial difference quotient of `shiftedDiscreteW`. -/
def shiftedDiffQuotQ (w₀ : ℝ → ℝ) (c ε : ℝ) (ℓ : ℕ) (j : ℤ) : ℝ :=
  (shiftedDiffQuotL w₀ c ε ℓ j - shiftedDiffQuotL w₀ c ε ℓ (j - 1)) / (2 * ε)
/-- Definitional unfolding lemma for `shiftedDiffQuotQ`. -/
theorem shiftedDiffQuotQ_def (w₀ : ℝ → ℝ) (c ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    shiftedDiffQuotQ w₀ c ε ℓ j =
      (shiftedDiffQuotL w₀ c ε ℓ j - shiftedDiffQuotL w₀ c ε ℓ (j - 1)) / (2 * ε) := by
  unfold shiftedDiffQuotQ; rfl

/-- Bilinear space-time interpolation of `shiftedDiscreteW`. -/
def shiftedInterpW (w₀ : ℝ → ℝ) (c ε t y : ℝ) : ℝ :=
  let ℓ := gridIndexT ε t; let j := gridIndexY ε y
  let lam := cellLambda ε t; let nu := cellNu ε y
  lam * nu * shiftedDiscreteW w₀ c ε (ℓ + 1) (j + 1) +
    lam * (1 - nu) * shiftedDiscreteW w₀ c ε (ℓ + 1) j +
    (1 - lam) * nu * shiftedDiscreteW w₀ c ε ℓ (j + 1) +
    (1 - lam) * (1 - nu) * shiftedDiscreteW w₀ c ε ℓ j
/-- Definitional unfolding lemma for `shiftedInterpW`. -/
theorem shiftedInterpW_def (w₀ : ℝ → ℝ) (c ε t y : ℝ) :
    shiftedInterpW w₀ c ε t y =
      cellLambda ε t * cellNu ε y *
          shiftedDiscreteW w₀ c ε (gridIndexT ε t + 1) (gridIndexY ε y + 1) +
        cellLambda ε t * (1 - cellNu ε y) *
          shiftedDiscreteW w₀ c ε (gridIndexT ε t + 1) (gridIndexY ε y) +
        (1 - cellLambda ε t) * cellNu ε y *
          shiftedDiscreteW w₀ c ε (gridIndexT ε t) (gridIndexY ε y + 1) +
        (1 - cellLambda ε t) * (1 - cellNu ε y) *
          shiftedDiscreteW w₀ c ε (gridIndexT ε t) (gridIndexY ε y) := by
  unfold shiftedInterpW; rfl

/-- Uniform `O(ε)` discrete proximity between `discreteW` and `shiftedDiscreteW`. -/
theorem abs_discreteW_sub_shiftedDiscreteW_le (w₀ : ℝ → ℝ) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ℓ : ℕ) (j : ℤ) :
    |discreteW w₀ ε ℓ j - shiftedDiscreteW w₀ c ε ℓ j| ≤ (ε / 2) * |c| := by
  induction ℓ generalizing j with
  | zero =>
    rw [discreteW_zero, shiftedDiscreteW_zero, sub_sub_cancel, interfaceShift_def]
    split_ifs
    · rw [abs_mul, abs_of_pos (by positivity : 0 < ε / 2)]
    · rw [abs_zero]; positivity
  | succ ℓ ih =>
    rw [discreteW_succ, shiftedDiscreteW_succ, ← markovStep_sub]; exact abs_markovStep_le ih j

/-- Uniform `O(ε)` continuum proximity between `interpW` and `shiftedInterpW` on `[0, ∞) × ℝ`. -/
theorem abs_interpW_sub_shiftedInterpW_le (w₀ : ℝ → ℝ) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpW w₀ ε t y - shiftedInterpW w₀ c ε t y| ≤ (ε / 2) * |c| := by
  set ℓ := gridIndexT ε t; set j := gridIndexY ε y
  set lam := cellLambda ε t; set nu := cellNu ε y
  have hdiff :
      interpW w₀ ε t y - shiftedInterpW w₀ c ε t y =
        lam * (nu * (discreteW w₀ ε (ℓ + 1) (j + 1) - shiftedDiscreteW w₀ c ε (ℓ + 1) (j + 1)) +
            (1 - nu) * (discreteW w₀ ε (ℓ + 1) j - shiftedDiscreteW w₀ c ε (ℓ + 1) j)) +
          (1 - lam) * (nu * (discreteW w₀ ε ℓ (j + 1) - shiftedDiscreteW w₀ c ε ℓ (j + 1)) +
            (1 - nu) * (discreteW w₀ ε ℓ j - shiftedDiscreteW w₀ c ε ℓ j)) := by
    rw [interpW_def, shiftedInterpW_def]; ring
  rw [hdiff]
  refine abs_convex_two_le (cellLambda_nonneg hε ht) (one_sub_cellLambda_nonneg hε ht)
    (add_sub_cancel _ _) ?_ ?_ <;>
    exact abs_convex_two_le (cellNu_nonneg hε y) (one_sub_cellNu_nonneg hε y)
      (add_sub_cancel _ _) (abs_discreteW_sub_shiftedDiscreteW_le w₀ c hε _ _)
      (abs_discreteW_sub_shiftedDiscreteW_le w₀ c hε _ _)

private lemma shiftedDiffQuotL_zero_eq (w₀ : ℝ → ℝ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    shiftedDiffQuotL w₀ c ε 0 j = diffQuotL w₀ ε 0 j + if j = -1 then c / 4 else 0 := by
  rw [shiftedDiffQuotL_def, diffQuotL_def, shiftedDiscreteW_zero, shiftedDiscreteW_zero,
    discreteW_zero, discreteW_zero, interfaceShift_def, interfaceShift_def]
  rcases lt_trichotomy j (-1) with hlt | rfl | hgt
  · simp only [show j < 0 by omega, show j + 1 < 0 by omega, hlt.ne, ↓reduceIte]; ring
  · simp only [show (-1 : ℤ) + 1 = 0 by norm_num, show (-1 : ℤ) < 0 by omega,
      show ¬((0 : ℤ) < 0) by omega, ↓reduceIte, gridY_zero, gridY_neg_one]
    field_simp [hε.ne']; ring
  · simp only [show ¬(j < 0) by omega, show ¬(j + 1 < 0) by omega, hgt.ne', ↓reduceIte]; ring

/-- Uniform initial first-difference bound `|shiftedDiffQuotL| ≤ (5 / 4) * C₁` without
`w₀'(0) = 0`. -/
theorem abs_shiftedDiffQuotL_zero_le {w₀ w₀' : ℝ → ℝ} {C₁ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    |shiftedDiffQuotL w₀ (w₀' 0) ε 0 j| ≤ (5 / 4 : ℝ) * C₁ := by
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hL := abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ hε j
  rw [shiftedDiffQuotL_zero_eq w₀ (w₀' 0) hε j]
  split_ifs
  · calc |diffQuotL w₀ ε 0 j + w₀' 0 / 4|
        ≤ |diffQuotL w₀ ε 0 j| + |w₀' 0 / 4| := abs_add_le _ _
      _ = |diffQuotL w₀ ε 0 j| + |w₀' 0| / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ (5 / 4 : ℝ) * C₁ := by linarith [hC₁ 0]
  · rw [add_zero]; linarith

private lemma discreteInitW_linear_sub_shift (c : ℝ) {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    discreteInitW (fun x ↦ c * x) ε j - interfaceShift c ε j =
      c * gridY ε j + (ε / 2) * c := by
  set a := gridY ε j; set b := gridY ε (j + 1)
  have hab : a < b := gridY_lt_succ hε j
  have hint : ∫ x in a..b, c * x = c * ((b - a) * (a + b) / 2) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ c * (x * x / 2)) (f' := fun x : ℝ ↦ c * x) (a := a) (b := b)
      (fun x _ ↦ by
        have hd : HasDerivAt (fun u : ℝ ↦ c * (u * u / 2)) (c * ((1 * x + x * 1) / 2)) x :=
          (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2).const_mul c
        convert hd using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) a b)
    rw [hftc]; ring
  have hlin : discreteInitW (fun x ↦ c * x) ε j = c * (a + b) / 2 := by
    rw [discreteInitW_def]
    change (b - a)⁻¹ * ∫ x in a..b, c * x = c * (a + b) / 2
    rw [hint]; field_simp [(sub_pos.mpr hab).ne']
  rw [hlin, interfaceShift_def]
  have hsub : b - a = if j < 0 then 2 * ε else ε := gridY_succ_sub ε j
  by_cases hj : j < 0
  · simp only [hj, ↓reduceIte] at hsub ⊢
    have hb : b = a + 2 * ε := by linarith
    rw [hb]; ring
  · simp only [hj, ↓reduceIte] at hsub ⊢
    have hb : b = a + ε := by linarith
    rw [hb]; ring

/-- Uniform `ε`-independent second-difference bound `|shiftedDiffQuotQ| ≤ 3 * C₂`. -/
theorem abs_shiftedDiffQuotQ_zero_le {w₀ w₀' : ℝ → ℝ} {C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) (j : ℤ) : |shiftedDiffQuotQ w₀ (w₀' 0) ε 0 j| ≤ 3 * C₂ := by
  set c := w₀' 0; set g : ℝ → ℝ := fun x ↦ w₀ x - c * x
  have hg' : ∀ x, HasDerivAt g (w₀' x - c) x := fun x ↦
    (hw₀' x).sub (by simpa using (hasDerivAt_id x).const_mul c)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg' x).continuousAt
  have hsw : ∀ k : ℤ, shiftedDiscreteW w₀ c ε 0 k =
      discreteW g ε 0 k + c * gridY ε k + (ε / 2) * c := fun k ↦ by
    have hsplit : discreteInitW w₀ ε k =
        discreteInitW g ε k + discreteInitW (fun x ↦ c * x) ε k := by
      rw [discreteInitW_def, discreteInitW_def, discreteInitW_def, ← mul_add,
        ← intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp [g]; ring
    rw [shiftedDiscreteW_zero, discreteW_zero, hsplit]
    linarith [discreteInitW_linear_sub_shift c hε k]
  have hL : ∀ k : ℤ, shiftedDiffQuotL w₀ c ε 0 k = diffQuotL g ε 0 k + c := fun k ↦ by
    rw [shiftedDiffQuotL_def, diffQuotL_def, hsw (k + 1), hsw k]
    field_simp [gridY_succ_sub_ne_zero hε.ne' k]; ring
  rw [show shiftedDiffQuotQ w₀ c ε 0 j = diffQuotQ g ε 0 j by
    rw [shiftedDiffQuotQ_def, diffQuotQ_def, hL j, hL (j - 1)]; ring]
  exact abs_diffQuotQ_zero_le_of_deriv_zero hg'
    (fun x y ↦ by simpa [sub_sub_sub_cancel_right] using hC₂ x y) (sub_self c) hε j

private def shiftedInitFn (w₀ : ℝ → ℝ) (c ε : ℝ) (x : ℝ) : ℝ :=
  w₀ x - if x < 0 then (ε / 2) * c else 0

private lemma discreteW_shiftedInitFn {w₀ : ℝ → ℝ} (hw₀ : Continuous w₀) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (j : ℤ) :
    discreteW (shiftedInitFn w₀ c ε) ε ℓ j = shiftedDiscreteW w₀ c ε ℓ j := by
  induction ℓ generalizing j with
  | zero =>
    have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
    have hne : gridY ε (j + 1) - gridY ε j ≠ 0 := gridY_succ_sub_ne_zero hε.ne' j
    rw [discreteW_zero, discreteInitW_def, shiftedDiscreteW_zero, discreteInitW_def,
      interfaceShift_def]
    by_cases hj : j < 0
    · simp only [hj, ↓reduceIte]
      have hcongr : ∫ x in gridY ε j..gridY ε (j + 1), shiftedInitFn w₀ c ε x =
          ∫ x in gridY ε j..gridY ε (j + 1), (w₀ x - (ε / 2) * c) :=
        intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ by
          have hxneg : x < 0 := hx.2.trans_le (by
            simpa [gridY_zero] using (strictMono_gridY hε).monotone (by omega : j + 1 ≤ 0))
          simp [shiftedInitFn, hxneg]
      rw [hcongr, intervalIntegral.integral_sub (hw₀.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_sub]
      congr 1; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    · simp only [hj, ↓reduceIte, sub_zero]
      congr 1
      refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_
      have hxpos : 0 < x := (gridY_nonneg_of_nonneg hε.le (Int.not_lt.mp hj)).trans_lt hx.1
      simp [shiftedInitFn, hxpos.not_gt]
  | succ ℓ ih => rw [discreteW_succ, shiftedDiscreteW_succ]; congr 1; exact funext ih

/-- Uniform bound on `shiftedInterpW` without requiring `w₀'(0) = 0`. -/
theorem abs_shiftedInterpW_le {w₀ w₀' : ℝ → ℝ} {C₀ C₁ : ℝ}
    (hC₀ : ∀ x, |w₀ x| ≤ C₀) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |shiftedInterpW w₀ (w₀' 0) ε t y| ≤ C₀ + (ε / 2) * C₁ := by
  have hw := abs_interpW_le hε (abs_discreteInitW_le_of_bdd hC₀ hε) ht y
  have hdiff := (abs_interpW_sub_shiftedInterpW_le w₀ (w₀' 0) hε ht y).trans
    (mul_le_mul_of_nonneg_left (hC₁ 0) (by positivity))
  have htri := abs_sub_le (shiftedInterpW w₀ (w₀' 0) ε t y) (interpW w₀ ε t y) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at htri; linarith

/-- Uniform `ε`-independent space-time Lipschitz estimate for `shiftedInterpW`. -/
theorem abs_shiftedInterpW_sub_le {w₀ w₀' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (y₁ y₂ : ℝ) :
    |shiftedInterpW w₀ (w₀' 0) ε t₁ y₁ - shiftedInterpW w₀ (w₀' 0) ε t₂ y₂| ≤
      ((3 / 2 : ℝ) * C₂) * |t₁ - t₂| + ((5 / 4 : ℝ) * C₁) * |y₁ - y₂| := by
  have hw₀ : Continuous w₀ := continuous_iff_continuousAt.mpr fun x ↦ (hw₀' x).continuousAt
  have heq : ∀ t y, interpW (shiftedInitFn w₀ (w₀' 0) ε) ε t y = shiftedInterpW w₀ (w₀' 0) ε t y :=
    fun t y ↦ by rw [interpW_def, shiftedInterpW_def]; simp only [discreteW_shiftedInitFn hw₀ _ hε]
  rw [← heq t₁ y₁, ← heq t₂ y₂]
  have hL : ∀ k, |diffQuotL (shiftedInitFn w₀ (w₀' 0) ε) ε 0 k| ≤ (5 / 4 : ℝ) * C₁ := fun k ↦ by
    rw [diffQuotL_def, discreteW_shiftedInitFn hw₀ _ hε, discreteW_shiftedInitFn hw₀ _ hε,
      ← shiftedDiffQuotL_def]; exact abs_shiftedDiffQuotL_zero_le hw₀' hC₁ hε k
  have hQ : ∀ k, |diffQuotQ (shiftedInitFn w₀ (w₀' 0) ε) ε 0 k| ≤ 3 * C₂ := fun k ↦ by
    rw [diffQuotQ_def, diffQuotL_def, diffQuotL_def,
      discreteW_shiftedInitFn hw₀ _ hε, discreteW_shiftedInitFn hw₀ _ hε,
      discreteW_shiftedInitFn hw₀ _ hε, discreteW_shiftedInitFn hw₀ _ hε,
      ← shiftedDiffQuotL_def, ← shiftedDiffQuotL_def, ← shiftedDiffQuotQ_def]
    exact abs_shiftedDiffQuotQ_zero_le hw₀' hC₂ hε k
  have h := abs_interpW_sub_le hε hL hQ ht₁ ht₂ y₁ y₂
  linarith [show (1 / 2 : ℝ) * (3 * C₂) * |t₁ - t₂| = ((3 / 2 : ℝ) * C₂) * |t₁ - t₂| by ring]

/-- Global `LipschitzOnWith` bound for `shiftedInterpW` on `[0, ∞) × ℝ` without `w₀'(0) = 0`. -/
theorem lipschitzOnWith_shiftedInterpW {w₀ w₀' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|) {ε : ℝ} (hε : 0 < ε) :
    LipschitzOnWith (Real.toNNReal ((3 / 2 : ℝ) * C₂ + (5 / 4 : ℝ) * C₁))
      (fun p : ℝ × ℝ ↦ shiftedInterpW w₀ (w₀' 0) ε p.1 p.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hC₂_nonneg : 0 ≤ C₂ := (abs_nonneg _).trans (by simpa using hC₂ 1 0)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p₁ hp₁ p₂ hp₂
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hsub := abs_shiftedInterpW_sub_le hw₀' hC₁ hC₂ hε hp₁.1 hp₂.1 p₁.2 p₂.2
  have ht_le : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hy_le : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  nlinarith

/-- Same-time spatial Lipschitz estimate for `interpW` without `w₀'(0) = 0`. -/
theorem abs_interpW_sub_same_time_le {w₀ w₀' : ℝ → ℝ} {C₁ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (y₁ y₂ : ℝ) :
    |interpW w₀ ε t y₁ - interpW w₀ ε t y₂| ≤ C₁ * |y₁ - y₂| := by
  rw [← intervalIntegral_interpDerivYW w₀ hε t y₂ y₁, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_interpDerivYW_le hε (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ hε) ht y)

private lemma abs_discreteW_step_le_of_w2inf {w₀ w₀' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (k : ℤ) :
    |discreteW w₀ ε (ℓ + 1) k - discreteW w₀ ε ℓ k| ≤ ε * C₁ + 3 * C₂ * ε ^ 2 := by
  have hw₀ : Continuous w₀ := continuous_iff_continuousAt.mpr fun x ↦ (hw₀' x).continuousAt
  set wtilde := shiftedInitFn w₀ (w₀' 0) ε
  have hQ : ∀ j, |diffQuotQ wtilde ε 0 j| ≤ 3 * C₂ := fun j ↦ by
    rw [diffQuotQ_def, diffQuotL_def, diffQuotL_def,
      discreteW_shiftedInitFn hw₀ _ hε, discreteW_shiftedInitFn hw₀ _ hε,
      discreteW_shiftedInitFn hw₀ _ hε, discreteW_shiftedInitFn hw₀ _ hε,
      ← shiftedDiffQuotL_def, ← shiftedDiffQuotL_def, ← shiftedDiffQuotQ_def]
    exact abs_shiftedDiffQuotQ_zero_le hw₀' hC₂ hε j
  have hshift_step : |discreteW wtilde ε (ℓ + 1) k - discreteW wtilde ε ℓ k| ≤ 3 * C₂ * ε ^ 2 := by
    have hq := discreteW_sub_div_sq_eq_diffQuotQ (w₀ := wtilde) hε.ne' ℓ k
    rw [div_eq_iff (sq_pos_of_pos hε).ne'] at hq
    rw [hq, abs_mul, abs_of_pos (sq_pos_of_pos hε)]
    exact mul_le_mul_of_nonneg_right (abs_diffQuotQ_le hε.ne' hQ ℓ k) (sq_nonneg ε)
  have hd : ∀ m : ℕ, |discreteW w₀ ε m k - discreteW wtilde ε m k| ≤ (ε / 2) * C₁ := fun m ↦ by
    rw [discreteW_shiftedInitFn hw₀ (w₀' 0) hε]
    exact (abs_discreteW_sub_shiftedDiscreteW_le w₀ (w₀' 0) hε m k).trans
      (mul_le_mul_of_nonneg_left (hC₁ 0) (by positivity))
  set d1 := discreteW w₀ ε (ℓ + 1) k - discreteW wtilde ε (ℓ + 1) k
  set d2 := discreteW wtilde ε (ℓ + 1) k - discreteW wtilde ε ℓ k
  set d3 := discreteW w₀ ε ℓ k - discreteW wtilde ε ℓ k
  rw [show discreteW w₀ ε (ℓ + 1) k - discreteW w₀ ε ℓ k = d1 + d2 - d3 by dsimp [d1, d2, d3]; ring]
  linarith [abs_sub (d1 + d2) d3, abs_add_le d1 d2, hd (ℓ + 1), hd ℓ]

/-- Uniform proximity `|w_3^ε - w^ε| ≤ ε C₁ + 3 C₂ ε²` without `w₀'(0) = 0`. -/
theorem abs_interpW3_sub_interpW_le_of_w2inf {w₀ w₀' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpW3 w₀ ε t y - interpW w₀ ε t y| ≤ ε * C₁ + 3 * C₂ * ε ^ 2 := by
  have hstep := fun k ↦ abs_discreteW_step_le_of_w2inf hw₀' hC₁ hC₂ hε (gridIndexT ε t) k
  rw [abs_sub_comm, interpW_sub_interpW3, abs_mul, abs_of_nonneg (cellLambda_nonneg hε ht)]
  simpa using mul_le_mul (cellLambda_le_one hε ht)
    (abs_convex_two_le (cellNu_nonneg hε y) (one_sub_cellNu_nonneg hε y)
      (add_sub_cancel _ _) (hstep _) (hstep _))
    (abs_nonneg _) zero_le_one

/-- Uniform proximity `|w_2^ε - w^ε| ≤ 2 ε C₁` without `w₀'(0) = 0`. -/
theorem abs_interpW2_sub_interpW_le_of_w2inf {w₀ w₀' : ℝ → ℝ} {C₁ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpW2 w₀ ε t y - interpW w₀ ε t y| ≤ 2 * ε * C₁ :=
  abs_interpW2_sub_interpW_le hε (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ hε) ht y

/-- Uniform proximity `|w_1^ε - w^ε| ≤ 3 ε C₁ + 3 C₂ ε²` without `w₀'(0) = 0`. -/
theorem abs_interpW1_sub_interpW_le_of_w2inf {w₀ w₀' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpW1 w₀ ε t y - interpW w₀ ε t y| ≤ 3 * ε * C₁ + 3 * C₂ * ε ^ 2 := by
  have h12 : |interpW1 w₀ ε t y - interpW2 w₀ ε t y| ≤ ε * C₁ + 3 * C₂ * ε ^ 2 := by
    rw [abs_sub_comm, interpW2_sub_interpW1, abs_mul, abs_of_nonneg (cellLambda_nonneg hε ht)]
    simpa using mul_le_mul (cellLambda_le_one hε ht)
      (abs_discreteW_step_le_of_w2inf hw₀' hC₁ hC₂ hε (gridIndexT ε t) (gridIndexY ε y))
      (abs_nonneg _) zero_le_one
  have h2 := abs_interpW2_sub_interpW_le_of_w2inf hw₀' hC₁ hε ht y
  linarith [abs_sub_le (interpW1 w₀ ε t y) (interpW2 w₀ ε t y) (interpW w₀ ε t y)]

end InterfaceShiftCorrection

end Papers.arxiv_2302_06275
