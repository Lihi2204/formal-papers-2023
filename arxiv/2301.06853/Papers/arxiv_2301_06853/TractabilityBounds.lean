module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "The
   BMO-discrepancy suffers from the curse of dimensionality", arXiv:2301.06853,
   https://arxiv.org/abs/2301.06853v3, DOI: https://doi.org/10.1016/j.jco.2023.101739. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06853.BasicDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Tractability Hierarchy and Exponential Lower Bounds for $L_2$-Discrepancies

Initial extreme and star $L_2$-discrepancies ($12^{-d/2}$ and $3^{-d/2}$), Fubini symmetry of
extreme $L_2$-discrepancy, regular $m^d$-point grids in $[0, 1)^d$ and attainment-set
nonemptiness, the multivariate tractability hierarchy (polynomial $\Rightarrow$ weak
$\Rightarrow$ tractable), and sharp Warnock exponential lower bounds $(4/3)^d (1 - \varepsilon^2)$
and $(9/8)^d (1 - \varepsilon^2)$ establishing the curse of dimensionality for extreme and star
$L_2$-discrepancies.

## Main declarations

* `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancySq_empty`,
  `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancy_empty`,
  `Papers.arxiv_2301_06853.initialDiscrepancy_normL2ExtremeDiscrepancy`,
  `Papers.arxiv_2301_06853.initialDiscrepancy_normL2StarDiscrepancy`,
  `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancySq_eq_integral_swap`:
  initial extreme and star $L_2$-discrepancies and Fubini symmetry.
* `Papers.arxiv_2301_06853.regularGrid`, `Papers.arxiv_2301_06853.regularGrid_def`,
  `Papers.arxiv_2301_06853.regularGrid_apply`,
  `Papers.arxiv_2301_06853.regularGrid_mem_unitCube`,
  `Papers.arxiv_2301_06853.injective_regularGrid`,
  `Papers.arxiv_2301_06853.normLinfStarDiscrepancy_regularGrid_le`,
  `Papers.arxiv_2301_06853.discAttainmentSet_nonempty_of_le_mul_normLinfStarDiscrepancy`,
  `Papers.arxiv_2301_06853.discAttainmentSet_normLinfStarDiscrepancy_nonempty`,
  `Papers.arxiv_2301_06853.discAttainmentSet_normL2StarDiscrepancy_nonempty`,
  `Papers.arxiv_2301_06853.discAttainmentSet_normL2ExtremeDiscrepancy_nonempty`:
  regular grids, star-discrepancy upper bound $d / m$, and attainment-set nonemptiness.
* `Papers.arxiv_2301_06853.IsPolynomiallyTractable.isWeaklyTractable`,
  `Papers.arxiv_2301_06853.IsWeaklyTractable.isTractable`,
  `Papers.arxiv_2301_06853.IsPolynomiallyTractable.isTractable`:
  multivariate tractability implications.
* `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancySq_ge_sub`,
  `Papers.arxiv_2301_06853.four_thirds_pow_mul_le_inverseL2ExtremeDiscrepancy`,
  `Papers.arxiv_2301_06853.suffersCurseOfDimensionality_normL2ExtremeDiscrepancy`,
  `Papers.arxiv_2301_06853.nine_eighths_pow_mul_le_inverseL2StarDiscrepancy`,
  `Papers.arxiv_2301_06853.suffersCurseOfDimensionality_normL2StarDiscrepancy`:
  Warnock lower bounds and curse of dimensionality for extreme and star $L_2$-discrepancies.

## Source correspondence

* `main.tex` (`arXiv:2301.06853v3`), lines 91–120, 217–222.
-/

public section

namespace Papers.arxiv_2301_06853

open MeasureTheory PaperLib.MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators ENNReal

/-! ### 1. Initial Extreme and Star $L_2$-Discrepancies and Fubini Symmetry -/

private lemma setIntegral_pi_prod_local {d : ℕ} (s : Fin d → Set ℝ) (f : Fin d → ℝ → ℝ) :
    ∫ x in Set.pi Set.univ s, ∏ i, f i (x i) = ∏ i, ∫ t in s i, f i t := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private lemma setIntegral_Ico_eq_interval_local {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Ico a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma setIntegral_Ioo_eq_interval_local {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Ioo a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma volume_Icc_zero_one (d : ℕ) : volume (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
  have hae : unitCube d =ᵐ[volume] Set.Icc (0 : Fin d → ℝ) 1 := by
    rw [unitCube_def, volume_pi]; exact Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)
  rw [← measure_congr hae, volume_unitCube]

private lemma volume_real_Icc_zero_one (d : ℕ) : volume.real (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
  rw [measureReal_def, volume_Icc_zero_one]; simp

private lemma sqrt_zpow_neg_eq_rpow {c : ℝ} (hc : 0 ≤ c) (d : ℕ) :
    Real.sqrt (c ^ (-(d : ℤ))) = c ^ (-(d : ℝ) / 2) := by
  have hcast : c ^ (-(d : ℤ)) = c ^ (-(d : ℝ)) := by rw [← Real.rpow_intCast]; push_cast; rfl
  rw [hcast, Real.sqrt_eq_rpow, ← Real.rpow_mul hc]; congr 1; ring

/-- Squared extreme $L_2$-discrepancy of the empty point set equals $12^{-d}$. -/
@[simp] theorem normL2ExtremeDiscrepancySq_empty {d : ℕ} (P : Fin 0 → Fin d → ℝ) :
    normL2ExtremeDiscrepancySq P = (12 : ℝ) ^ (-(d : ℤ)) := by
  rw [normL2ExtremeDiscrepancySq_eq_unitCube]
  have hinner : Set.EqOn
      (fun x : Fin d → ℝ ↦ ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (normalizedLocalDiscrepancy P (axisBox x y)) ^ 2)
      (fun x ↦ ∏ i : Fin d, (1 - x i) ^ 3 / 3) (unitCube d) := fun x hx ↦ by
    dsimp only
    have hy_eq : Set.EqOn (fun y : Fin d → ℝ ↦ (normalizedLocalDiscrepancy P (axisBox x y)) ^ 2)
        (fun y ↦ ∏ i : Fin d, (y i - x i) ^ 2) (Set.pi Set.univ fun i ↦ Set.Ioo (x i) 1) :=
      fun y hy ↦ by
        dsimp only; rw [normalizedLocalDiscrepancy_zero_pts, neg_sq,
          volume_real_axisBox fun i ↦ (hy i (Set.mem_univ i)).1.le, Finset.prod_pow]
    rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hy_eq,
      setIntegral_pi_prod_local (fun i ↦ Set.Ioo (x i) 1) (fun i v ↦ (v - x i) ^ 2)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [setIntegral_Ioo_eq_interval_local (mem_unitCube.mp hx i).2.le,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) (x i), sub_self, integral_pow]
    ring
  rw [setIntegral_congr_fun (measurableSet_unitCube d) hinner, unitCube_def,
    setIntegral_pi_prod_local (fun _ ↦ Set.Ico (0 : ℝ) 1) (fun _ u ↦ (1 - u) ^ 3 / 3)]
  have h1d : ∫ u in Set.Ico (0 : ℝ) 1, (1 - u) ^ 3 / 3 = (12 : ℝ)⁻¹ := by
    rw [setIntegral_Ico_eq_interval_local zero_le_one,
      show (fun u : ℝ ↦ (1 - u) ^ 3 / 3) = fun u ↦ (1 / 3 : ℝ) * (1 - u) ^ 3 by ext; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 3) 1, integral_pow]; norm_num
  simp_rw [h1d]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg, zpow_natCast, inv_pow]

/-- Extreme $L_2$-discrepancy of the empty point set equals $12^{-d / 2}$. -/
@[simp] theorem normL2ExtremeDiscrepancy_empty {d : ℕ} (P : Fin 0 → Fin d → ℝ) :
    normL2ExtremeDiscrepancy P = (12 : ℝ) ^ (-(d : ℝ) / 2) := by
  rw [normL2ExtremeDiscrepancy_def, normL2ExtremeDiscrepancySq_empty]
  exact sqrt_zpow_neg_eq_rpow (by positivity) d

/-- Initial extreme $L_2$-discrepancy in dimension $d$ equals $12^{-d / 2}$. -/
@[simp] theorem initialDiscrepancy_normL2ExtremeDiscrepancy (d : ℕ) :
    initialDiscrepancy normL2ExtremeDiscrepancy d = (12 : ℝ) ^ (-(d : ℝ) / 2) := by
  rw [initialDiscrepancy_def, normL2ExtremeDiscrepancy_empty]

private lemma normL2StarDiscrepancySq_empty {d : ℕ} (P : Fin 0 → Fin d → ℝ) :
    normL2StarDiscrepancySq P = (3 : ℝ) ^ (-(d : ℤ)) := by
  rw [normL2StarDiscrepancySq_def]
  have hcongr : Set.EqOn (fun t : Fin d → ℝ ↦ (anchoredDiscrepancyFun P t) ^ 2)
      (fun t ↦ ∏ i : Fin d, (t i) ^ 2) (unitCube d) := fun t ht ↦ by
    dsimp only; rw [anchoredDiscrepancyFun_zero_pts P fun i ↦ (mem_unitCube.mp ht i).1,
      neg_sq, Finset.prod_pow]
  rw [setIntegral_congr_fun (measurableSet_unitCube d) hcongr, unitCube_def,
    setIntegral_pi_prod_local (fun _ ↦ Set.Ico (0 : ℝ) 1) (fun _ u ↦ u ^ 2)]
  have h1d : ∫ u in Set.Ico (0 : ℝ) 1, u ^ 2 = (3 : ℝ)⁻¹ := by
    rw [setIntegral_Ico_eq_interval_local zero_le_one, integral_pow]; norm_num
  simp_rw [h1d]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg, zpow_natCast, inv_pow]

/-- Initial star $L_2$-discrepancy in dimension $d$ equals $3^{-d / 2}$. -/
@[simp] theorem initialDiscrepancy_normL2StarDiscrepancy (d : ℕ) :
    initialDiscrepancy normL2StarDiscrepancy d = (3 : ℝ) ^ (-(d : ℝ) / 2) := by
  rw [initialDiscrepancy_def, normL2StarDiscrepancy_def, normL2StarDiscrepancySq_empty]
  exact sqrt_zpow_neg_eq_rpow (by positivity) d

private lemma measurable_indicator_Ico_pair (p : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ (Set.Ico q.1 q.2).indicator (1 : ℝ → ℝ) p := by
  let A : Set (ℝ × ℝ) := {q | q.1 ≤ p} ∩ {q | p < q.2}
  have hEq : (fun q : ℝ × ℝ ↦ (Set.Ico q.1 q.2).indicator (1 : ℝ → ℝ) p) =
      A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨u, v⟩; by_cases h : p ∈ Set.Ico u v
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (u, v) ∈ A from ⟨h.1, h.2⟩)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (u, v) ∉ A from h)]
  rw [hEq]
  exact measurable_const.indicator ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd))

/-- Fubini symmetry of squared extreme $L_2$-discrepancy: integrating first over $x \in [0, y]$
and then over $y \in [0, 1]^d$ yields `normL2ExtremeDiscrepancySq P`. -/
theorem normL2ExtremeDiscrepancySq_eq_integral_swap {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2ExtremeDiscrepancySq P =
      ∫ y in Set.Icc (0 : Fin d → ℝ) 1,
        ∫ x in Set.Icc 0 y, (normalizedLocalDiscrepancy P (axisBox x y)) ^ 2 := by
  let I : Set (Fin d → ℝ) := Set.Icc 0 1
  let μ : Measure (Fin d → ℝ) := volume.restrict I
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_Icc_zero_one]; simp⟩
  let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {q | q.1 ≤ q.2}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin d, {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i ≤ q.2 i} by
      ext; simp [S, Pi.le_def]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  let volProxy (q : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ := ∏ i : Fin d, (q.2 i - q.1 i)
  let cntProxy (q : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
    ∑ k : Fin N, ∏ i : Fin d, (Set.Ico (q.1 i) (q.2 i)).indicator (1 : ℝ → ℝ) (P k i)
  let locProxy (q : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
    (if N = 0 then -volProxy q else cntProxy q / (N : ℝ) - volProxy q) ^ 2
  have hloc_meas : Measurable locProxy := by
    have hv : Measurable volProxy := Finset.measurable_prod _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).sub
        ((measurable_pi_apply i).comp measurable_fst)
    have hc : Measurable cntProxy := Finset.measurable_sum _ fun k _ ↦
      Finset.measurable_prod _ fun i _ ↦ (measurable_indicator_Ico_pair (P k i)).comp
        (show Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (q.1 i, q.2 i) from
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd))
    by_cases hN : N = 0
    · simpa [locProxy, hN] using hv.pow_const 2
    · simpa [locProxy, hN] using ((hc.div_const (N : ℝ)).sub hv).pow_const 2
  let F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
    S.indicator fun q ↦ (normalizedLocalDiscrepancy P (axisBox q.1 q.2)) ^ 2
  have hF_eq : F = S.indicator locProxy := by
    ext q; dsimp only [F]; by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]
      have hc_eq : (pointCount P (axisBox q.1 q.2) : ℝ) = cntProxy q := by
        rw [cast_pointCount_eq_sum_indicator, axisBox_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : P k ∈ Set.pi Set.univ fun i ↦ Set.Ico (q.1 i) (q.2 i)
        · rw [Set.indicator_of_mem hk, Pi.one_apply]
          exact (Finset.prod_eq_one fun i _ ↦ by
            rw [Set.indicator_of_mem (hk i (Set.mem_univ i)), Pi.one_apply]).symm
        · rw [Set.indicator_of_notMem hk]
          obtain ⟨i, hi⟩ : ∃ i, P k i ∉ Set.Ico (q.1 i) (q.2 i) := by simpa [Set.mem_pi] using hk
          exact (Finset.prod_eq_zero (Finset.mem_univ i)
            (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm
      simp only [locProxy, volProxy, normalizedLocalDiscrepancy_def, volume_real_axisBox hq, hc_eq]
    · simp [hq]
  have hmem : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ I ∧ q.2 ∈ I :=
    (Measure.ae_prod_iff_ae_ae (p := fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ q.1 ∈ I ∧ q.2 ∈ I)
      ((measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_Icc.preimage measurable_snd))).mpr
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hx ↦
        (ae_restrict_mem measurableSet_Icc).mono fun _ hy ↦ ⟨hx, hy⟩)
  have hF_int : Integrable F (μ.prod μ) := by
    refine Integrable.of_bound (hF_eq ▸ hloc_meas.indicator hS_meas).aestronglyMeasurable 1
      (hmem.mono fun q ⟨hx, hy⟩ ↦ ?_)
    by_cases hq : q ∈ S
    · simp only [F, Set.indicator_of_mem hq, Real.norm_eq_abs, abs_sq]
      have hvol : volume.real (axisBox q.1 q.2) ≤ 1 := by
        rw [volume_real_axisBox hq]
        refine Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hq i)) fun i _ ↦ ?_
        have h0 : 0 ≤ q.1 i := hx.1 i; have h1 : q.2 i ≤ 1 := hy.2 i; linarith
      have habs := abs_le.mp (abs_normalizedLocalDiscrepancy_le_one P hvol); nlinarith
    · simp [F, hq]
  have hLHS : normL2ExtremeDiscrepancySq P = ∫ x, (∫ y, F (x, y) ∂μ) ∂μ := by
    rw [normL2ExtremeDiscrepancySq_def]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hsub : Set.Icc x 1 ⊆ I := fun y hy ↦ ⟨fun i ↦ (hx.1 i).trans (hy.1 i), hy.2⟩
    rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      by_cases hxy : x ≤ y <;> simp [F, S, Set.mem_Icc, hy.2, hxy]
  have hRHS : (∫ y in I, ∫ x in Set.Icc 0 y, (normalizedLocalDiscrepancy P (axisBox x y)) ^ 2) =
      ∫ y, (∫ x, F (x, y) ∂μ) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hsub : Set.Icc 0 y ⊆ I := fun x hx ↦ ⟨hx.1, fun i ↦ (hx.2 i).trans (hy.2 i)⟩
    rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      by_cases hxy : x ≤ y <;> simp [F, S, Set.mem_Icc, hx.1, hxy]
  rw [hLHS, hRHS]; exact integral_integral_swap (f := fun x y ↦ F (x, y)) hF_int

/-! ### 2. Regular Grid Point Sets and Nonemptiness of Attainment Sets -/

/-- The regular $m^d$-point grid in $[0, 1)^d$, indexing `(Fin d → Fin m)` via `Fintype.equivFin`
and mapping tuple $g$ to $(g_1 / m, \dots, g_d / m)$. -/
@[expose] noncomputable def regularGrid (d m : ℕ) : Fin (m ^ d) → Fin d → ℝ := fun k i ↦
  let g := (Fintype.equivFin (Fin d → Fin m)).symm (Fin.cast (by simp) k)
  ((g i : ℕ) : ℝ) / (m : ℝ)

/-- Definitional unfolding of `regularGrid`. -/
theorem regularGrid_def (d m : ℕ) : regularGrid d m = fun k i ↦
    let g := (Fintype.equivFin (Fin d → Fin m)).symm (Fin.cast (by simp) k)
    ((g i : ℕ) : ℝ) / (m : ℝ) := rfl

@[simp, grind =] theorem regularGrid_apply (d m : ℕ) (k : Fin (m ^ d)) (i : Fin d) :
    regularGrid d m k i =
      (((Fintype.equivFin (Fin d → Fin m)).symm (Fin.cast (by simp) k) i : ℕ) : ℝ) / (m : ℝ) :=
  rfl

/-- For $m \ge 1$, every point of `regularGrid d m` lies in $[0, 1)^d$. -/
theorem regularGrid_mem_unitCube {d m : ℕ} (hm : 1 ≤ m) (k : Fin (m ^ d)) :
    regularGrid d m k ∈ unitCube d := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine mem_unitCube.mpr fun i ↦ ?_; rw [regularGrid_apply]
  set g := (Fintype.equivFin (Fin d → Fin m)).symm (Fin.cast (by simp) k)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
    (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr (g i).isLt)⟩

/-- For $m \ge 1$, the points of `regularGrid d m` are pairwise distinct. -/
theorem injective_regularGrid {d m : ℕ} (hm : 1 ≤ m) : Function.Injective (regularGrid d m) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro k₁ k₂ hk
  have hg : (Fintype.equivFin (Fin d → Fin m)).symm (Fin.cast (by simp) k₁) =
      (Fintype.equivFin (Fin d → Fin m)).symm (Fin.cast (by simp) k₂) := by
    ext i; have hi := congrFun hk i
    rw [regularGrid_apply, regularGrid_apply,
      div_left_inj₀ hm_ne] at hi; exact Nat.cast_injective hi
  exact Fin.cast_injective _ ((Fintype.equivFin (Fin d → Fin m)).symm.injective hg)

private lemma prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ v i) (hle : ∀ i ∈ s, v i ≤ u i) (h1 : ∀ i ∈ s, u i ≤ 1) :
    (∏ i ∈ s, u i) - (∏ i ∈ s, v i) ≤ ∑ i ∈ s, (u i - v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hva : 0 ≤ v a := h0 a (Finset.mem_insert_self a s)
    have hua_le : v a ≤ u a := hle a (Finset.mem_insert_self a s)
    have hva1 : v a ≤ 1 := hua_le.trans (h1 a (Finset.mem_insert_self a s))
    have hpu1 : ∏ i ∈ s, u i ≤ 1 := Finset.prod_le_one₀
      (fun i hi ↦ (h0 i (Finset.mem_insert_of_mem hi)).trans (hle i (Finset.mem_insert_of_mem hi)))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hdiff_nn : 0 ≤ (∏ i ∈ s, u i) - ∏ i ∈ s, v i := sub_nonneg.mpr <|
      Finset.prod_le_prod₀ (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma card_fin_lt_eq {m c : ℕ} (hc : c ≤ m) :
    (Finset.univ.filter fun a : Fin m ↦ (a : ℕ) < c).card = c := by
  let emb : Fin c ↪ Fin m := ⟨fun j ↦ ⟨j.1, j.2.trans_le hc⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hEq : (Finset.univ.filter fun a : Fin m ↦ (a : ℕ) < c) = Finset.univ.map emb := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun ha ↦ ⟨⟨a.1, ha⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Star-discrepancy upper bound for the regular $m^d$-point grid ($m \ge 1$):
$D_{m^d}^*(\Gamma_{d, m}) \le d / m$. -/
theorem normLinfStarDiscrepancy_regularGrid_le {d m : ℕ} (hm : 1 ≤ m) :
    normLinfStarDiscrepancy (regularGrid d m) ≤ (d : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN : 1 ≤ m ^ d := Nat.one_le_pow d m hm
  rw [normLinfStarDiscrepancy_def]
  refine csSup_le ⟨|anchoredDiscrepancyFun (regularGrid d m) 0|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; dsimp only
  let e : (Fin d → Fin m) ≃ Fin (m ^ d) :=
    (Fintype.equivFin (Fin d → Fin m)).trans (finCongr (by simp))
  have he_grid (g : Fin d → Fin m) (i : Fin d) :
      regularGrid d m (e g) i = ((g i : ℕ) : ℝ) / (m : ℝ) := by simp [regularGrid_apply, e]
  let c (i : Fin d) : ℕ := ⌈t i * (m : ℝ)⌉₊
  have hc_le (i : Fin d) : c i ≤ m := by
    have hti1 : t i ≤ 1 := ht.2 i; exact Nat.ceil_le.mpr (by nlinarith)
  have hcnt : pointCount (regularGrid d m) (axisBox 0 t) = ∏ i : Fin d, c i := by
    classical
    rw [pointCount_eq_card_filter]
    let gridSet : Finset (Fin d → Fin m) :=
      Fintype.piFinset fun i : Fin d ↦ Finset.univ.filter fun a : Fin m ↦ (a : ℕ) < c i
    have hmap : (Finset.univ.filter fun k : Fin (m ^ d) ↦ regularGrid d m k ∈ axisBox 0 t) =
        gridSet.map e.toEmbedding := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      refine ⟨fun hk ↦ ⟨e.symm k, ?_, e.apply_symm_apply k⟩, ?_⟩
      · simp only [gridSet, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i; have hki := (mem_axisBox.mp hk i).2
        rw [show k = e (e.symm k) from (e.apply_symm_apply k).symm, he_grid,
          div_lt_iff₀ hm_pos] at hki
        exact Nat.lt_ceil.mpr hki
      · rintro ⟨g, hg, rfl⟩
        simp only [gridSet, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
          true_and] at hg
        exact mem_axisBox.mpr fun i ↦ ⟨by rw [he_grid, Pi.zero_apply]; positivity,
          by rw [he_grid]; exact (div_lt_iff₀ hm_pos).mpr (Nat.lt_ceil.mp (hg i))⟩
    rw [hmap, Finset.card_map, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ ↦ card_fin_lt_eq (hc_le i)
  let u (i : Fin d) : ℝ := (c i : ℝ) / (m : ℝ)
  have ht0 (i : Fin d) : 0 ≤ t i := ht.1 i
  have hu_ge (i : Fin d) : t i ≤ u i := (le_div_iff₀ hm_pos).mpr (Nat.le_ceil _)
  have hu_le_one (i : Fin d) : u i ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (hc_le i))
  have hu_sub (i : Fin d) : u i - t i ≤ 1 / (m : ℝ) := by
    have hlt : (c i : ℝ) < t i * (m : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg (ht0 i) hm_pos.le)
    rw [show u i - t i =
      ((c i : ℝ) - t i * (m : ℝ)) / (m : ℝ) by dsimp [u]; field_simp [hm_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hval : anchoredDiscrepancyFun (regularGrid d m) t =
    (∏ i : Fin d, u i) - ∏ i : Fin d, t i := by
    rw [anchoredDiscrepancyFun_apply, normalizedLocalDiscrepancy_eq_div_sub hN, hcnt,
      volume_real_axisBox_zero ht0, Nat.cast_prod, Nat.cast_pow]
    congr 1; symm; dsimp only [u]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hval, abs_of_nonneg
    (sub_nonneg.mpr (Finset.prod_le_prod₀ (fun i _ ↦ ht0 i) fun i _ ↦ hu_ge i))]
  exact (prod_sub_prod_le_sum Finset.univ u t (fun i _ ↦ ht0 i) (fun i _ ↦ hu_ge i)
    fun i _ ↦ hu_le_one i).trans ((Finset.sum_le_sum fun i _ ↦ hu_sub i).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]))

/-- General criterion for nonemptiness of `discAttainmentSet`: any nonnegative discrepancy with
positive initial discrepancy that is dominated by a constant multiple of the star-discrepancy
admits finite attaining point sets for every $\varepsilon > 0$. -/
theorem discAttainmentSet_nonempty_of_le_mul_normLinfStarDiscrepancy
    {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ} {ε C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hnn : ∀ {N : ℕ} (P : Fin N → Fin d → ℝ), (∀ k, P k ∈ unitCube d) → 0 ≤ disc P)
    (hle : ∀ {N : ℕ} (P : Fin N → Fin d → ℝ), (∀ k, P k ∈ unitCube d) →
      disc P ≤ C * normLinfStarDiscrepancy P)
    (hinit : 0 < initialDiscrepancy disc d) (hε : 0 < ε) :
    (discAttainmentSet disc ε d).Nonempty := by
  let δ : ℝ := ε * initialDiscrepancy disc d; have hδ : 0 < δ := mul_pos hε hinit
  let m : ℕ := ⌈C * (d : ℝ) / δ⌉₊ + 1; have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hCd : C * (d : ℝ) / δ ≤ (m : ℝ) :=
    (Nat.le_ceil (C * (d : ℝ) / δ)).trans (by exact_mod_cast Nat.le_succ _)
  have hgrid_bound : C * ((d : ℝ) / (m : ℝ)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hm_pos]; linarith [(div_le_iff₀ hδ).mp hCd]
  refine ⟨m ^ d, Nat.one_le_pow d m hm, ?_⟩
  have hmin : nthMinimalDiscrepancy disc (m ^ d) d ≤ disc (regularGrid d m) :=
    csInf_le ⟨0, fun _ ⟨Q, hQ, hr⟩ ↦ hr ▸ hnn Q hQ⟩ ⟨regularGrid d m, regularGrid_mem_unitCube hm,
      rfl⟩
  exact hmin.trans <| (hle (regularGrid d m) (regularGrid_mem_unitCube hm)).trans <|
    (mul_le_mul_of_nonneg_left (normLinfStarDiscrepancy_regularGrid_le hm) hC).trans hgrid_bound

private lemma setIntegral_le_mul_const_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : μ S < ⊤) {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ᵐ x ∂μ.restrict S, f x ≤ c) : ∫ x in S, f x ∂μ ≤ μ.real S * c := by
  by_cases hint : IntegrableOn f S μ
  · exact (integral_mono_ae hint (integrableOn_const (hs := hS.ne)) hle).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
  · rw [integral_undef hint]; exact mul_nonneg measureReal_nonneg hc

private lemma initialDiscrepancy_normLinfStarDiscrepancy (d : ℕ) :
    initialDiscrepancy normLinfStarDiscrepancy d = 1 := by
  rw [initialDiscrepancy_def]; refine le_antisymm (normLinfStarDiscrepancy_le_one _) ?_
  have h1 := abs_anchoredDiscrepancyFun_le_normLinfStarDiscrepancy
    (Fin.elim0 : Fin 0 → Fin d → ℝ) (t := 1) ⟨fun _ ↦ zero_le_one, le_rfl⟩
  have hval : anchoredDiscrepancyFun (Fin.elim0 : Fin 0 → Fin d → ℝ) 1 = -1 := by
    rw [anchoredDiscrepancyFun_zero_pts (Fin.elim0 : Fin 0 → Fin d → ℝ) (t := 1)
      (fun _ ↦ zero_le_one)]; simp
  rwa [hval, abs_neg, abs_one] at h1

private lemma normL2StarDiscrepancy_le_normLinfStarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2StarDiscrepancy P ≤ normLinfStarDiscrepancy P := by
  rw [normL2StarDiscrepancy_def, ← Real.sqrt_sq (normLinfStarDiscrepancy_nonneg P)]
  refine Real.sqrt_le_sqrt ?_; rw [normL2StarDiscrepancySq_def]
  have hvol_lt : volume (unitCube d) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
  refine (setIntegral_le_mul_const_of_ae hvol_lt (sq_nonneg _) ?_).trans_eq
    (by rw [volume_real_unitCube, one_mul])
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
  exact sq_le_sq.mpr ((abs_anchoredDiscrepancyFun_le_normLinfStarDiscrepancy P
    ⟨fun i ↦ (mem_unitCube.mp ht i).1, fun i ↦ (mem_unitCube.mp ht i).2.le⟩).trans (le_abs_self _))

private lemma normExtremeSet_le_one {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    ∀ r ∈ {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (∀ i, x i ≤ y i) ∧ r = |normalizedLocalDiscrepancy P (axisBox x y)|}, r ≤ 1 := by
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  refine abs_normalizedLocalDiscrepancy_le_one P ?_; rw [volume_real_axisBox hxy]
  refine Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hxy i)) fun i _ ↦ ?_
  have h0 : 0 ≤ x i := hx.1 i; have h1 : y i ≤ 1 := hy.2 i; linarith

private lemma normExtremeSet_nonempty {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (∀ i, x i ≤ y i) ∧ r = |normalizedLocalDiscrepancy P (axisBox x y)|}.Nonempty :=
  ⟨|normalizedLocalDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩,
    0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩

private lemma normLinfExtremeDiscrepancy_le_two_pow_mul_star {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normLinfExtremeDiscrepancy P ≤ (2 : ℝ) ^ d * normLinfStarDiscrepancy P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [normLinfExtremeDiscrepancy_def]
    have hstar : normLinfStarDiscrepancy P = 1 := by
      rw [Subsingleton.elim P Fin.elim0]; exact initialDiscrepancy_normLinfStarDiscrepancy d
    rw [hstar, mul_one]
    exact (csSup_le (normExtremeSet_nonempty P) (normExtremeSet_le_one P)).trans
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [normLinfExtremeDiscrepancy_def, normLinfStarDiscrepancy_of_pos hN, ← mul_div_assoc]
    refine csSup_le (normExtremeSet_nonempty P) ?_; rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    rw [normalizedLocalDiscrepancy_of_pos hN, abs_div, abs_of_pos hNr]
    exact div_le_div_of_nonneg_right
      ((abs_localDiscrepancy_le_linfExtremeDiscrepancy P hx hy hxy).trans
        (linfExtremeDiscrepancy_le_two_pow_mul_star P)) hNr.le

private lemma normL2ExtremeDiscrepancy_le_normLinfExtremeDiscrepancy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) : normL2ExtremeDiscrepancy P ≤ normLinfExtremeDiscrepancy P := by
  have hb : BddAbove {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (∀ i, x i ≤ y i) ∧ r = |normalizedLocalDiscrepancy P (axisBox x y)|} :=
    ⟨1, normExtremeSet_le_one P⟩
  have hnn : 0 ≤ normLinfExtremeDiscrepancy P := by
    rw [normLinfExtremeDiscrepancy_def]
    exact (abs_nonneg (normalizedLocalDiscrepancy P (axisBox 0 0))).trans <| le_csSup hb
      ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩
  rw [normL2ExtremeDiscrepancy_def, ← Real.sqrt_sq hnn]; refine Real.sqrt_le_sqrt ?_
  rw [normL2ExtremeDiscrepancySq_def]
  have hI_fin : volume (Set.Icc (0 : Fin d → ℝ) 1) < ⊤ := by
    rw [volume_Icc_zero_one]; exact ENNReal.one_lt_top
  refine (setIntegral_le_mul_const_of_ae hI_fin (sq_nonneg _) ?_).trans_eq
    (by rw [volume_real_Icc_zero_one, one_mul])
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hsub : Set.Icc x 1 ⊆ Set.Icc (0 : Fin d → ℝ) 1 :=
    fun y hy ↦ ⟨fun i ↦ (hx.1 i).trans (hy.1 i), hy.2⟩
  refine (setIntegral_le_mul_const_of_ae ((measure_mono hsub).trans_lt hI_fin)
    (c := (normLinfExtremeDiscrepancy P) ^ 2) (sq_nonneg _) ?_).trans
    ((mul_le_mul_of_nonneg_right
      ((measureReal_mono hsub hI_fin.ne).trans_eq (volume_real_Icc_zero_one d))
      (sq_nonneg _)).trans_eq (one_mul _))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hpt : |normalizedLocalDiscrepancy P (axisBox x y)| ≤ normLinfExtremeDiscrepancy P := by
    rw [normLinfExtremeDiscrepancy_def]; exact le_csSup hb ⟨x, hx, y, hsub hy, fun i ↦ hy.1 i, rfl⟩
  exact sq_le_sq.mpr (hpt.trans (le_abs_self _))

/-- Nonemptiness of the attainment set of star $L_\infty$-discrepancy for all $\varepsilon > 0$
and $d \in \mathbb{N}$. -/
theorem discAttainmentSet_normLinfStarDiscrepancy_nonempty {ε : ℝ} {d : ℕ} (hε : 0 < ε) :
    (discAttainmentSet normLinfStarDiscrepancy ε d).Nonempty :=
  discAttainmentSet_nonempty_of_le_mul_normLinfStarDiscrepancy zero_le_one
    (fun P _ ↦ normLinfStarDiscrepancy_nonneg P) (fun _ _ ↦ by rw [one_mul])
    (by rw [initialDiscrepancy_normLinfStarDiscrepancy]; exact zero_lt_one) hε

/-- Nonemptiness of the attainment set of star $L_2$-discrepancy for all $\varepsilon > 0$ and
$d \in \mathbb{N}$. -/
theorem discAttainmentSet_normL2StarDiscrepancy_nonempty {ε : ℝ} {d : ℕ} (hε : 0 < ε) :
    (discAttainmentSet normL2StarDiscrepancy ε d).Nonempty :=
  discAttainmentSet_nonempty_of_le_mul_normLinfStarDiscrepancy zero_le_one
    (fun P _ ↦ normL2StarDiscrepancy_nonneg P)
    (fun P _ ↦ by rw [one_mul]; exact normL2StarDiscrepancy_le_normLinfStarDiscrepancy P)
    (by rw [initialDiscrepancy_normL2StarDiscrepancy]; positivity) hε

/-- Nonemptiness of the attainment set of extreme $L_2$-discrepancy for all $\varepsilon > 0$ and
$d \in \mathbb{N}$. -/
theorem discAttainmentSet_normL2ExtremeDiscrepancy_nonempty {ε : ℝ} {d : ℕ} (hε : 0 < ε) :
    (discAttainmentSet normL2ExtremeDiscrepancy ε d).Nonempty :=
  discAttainmentSet_nonempty_of_le_mul_normLinfStarDiscrepancy (by positivity)
    (fun P _ ↦ normL2ExtremeDiscrepancy_nonneg P)
    (fun P _ ↦ (normL2ExtremeDiscrepancy_le_normLinfExtremeDiscrepancy P).trans
      (normLinfExtremeDiscrepancy_le_two_pow_mul_star P))
    (by rw [initialDiscrepancy_normL2ExtremeDiscrepancy]; positivity) hε

/-! ### 3. Multivariate Tractability Hierarchy -/

/-- Polynomial tractability implies weak tractability. -/
theorem IsPolynomiallyTractable.isWeaklyTractable
    {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ} (h : IsPolynomiallyTractable disc) :
    IsWeaklyTractable disc := by
  obtain ⟨C, hC, τ, hτ, σ, hσ, hbound⟩ := (isPolynomiallyTractable_def disc).mp h
  rw [isWeaklyTractable_def]; refine ⟨fun ε hε d hd ↦ (hbound ε hε d hd).1, ?_⟩
  let S : Set (ℝ × ℕ) := {q | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ q.2}
  let T : ℝ × ℕ → ℝ := fun q ↦ (q.2 : ℝ) + q.1⁻¹
  let g : ℝ → ℝ := fun t ↦ Real.log C / t + (τ + σ) * (Real.log t / t)
  have hg_tend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ t⁻¹) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have h2 : Filter.Tendsto (fun t : ℝ ↦ Real.log t / t) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hC_tend : Filter.Tendsto (fun t : ℝ ↦ Real.log C / t) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1
    simpa [g] using hC_tend.add (by simpa using tendsto_const_nhds.mul h2 :
      Filter.Tendsto (fun t : ℝ ↦ (τ + σ) * (Real.log t / t)) Filter.atTop (nhds 0))
  have hg_comp : Filter.Tendsto (g ∘ T) (Filter.principal S ⊓ Filter.comap T Filter.atTop)
      (nhds 0) := (hg_tend.comp Filter.tendsto_comap).mono_left inf_le_right
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_comp
    ((Filter.eventually_principal.mpr fun q ⟨hε, hd⟩ ↦ ?_).filter_mono inf_le_left)
    ((Filter.eventually_principal.mpr fun q ⟨hε, hd⟩ ↦ ?_).filter_mono inf_le_left)
  · obtain ⟨hne, _⟩ := hbound q.1 hε q.2 hd
    have hN1 : 1 ≤ inverseDiscrepancy disc q.1 q.2 :=
      (mem_discAttainmentSet_iff.mp (inverseDiscrepancy_mem hne)).1
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hN1))
      (add_pos (Nat.cast_pos.mpr hd) (inv_pos.mpr hε.1)).le
  · obtain ⟨hne, hN_le⟩ := hbound q.1 hε q.2 hd
    have hN1 : 1 ≤ inverseDiscrepancy disc q.1 q.2 :=
      (mem_discAttainmentSet_iff.mp (inverseDiscrepancy_mem hne)).1
    have hN_pos : (0 : ℝ) < (inverseDiscrepancy disc q.1 q.2 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
    have hd_pos : (0 : ℝ) < (q.2 : ℝ) := Nat.cast_pos.mpr hd
    have hinv_pos : 0 < q.1⁻¹ := inv_pos.mpr hε.1; have ht_pos : 0 < T q := add_pos hd_pos hinv_pos
    have hrpow_d : (q.2 : ℝ) ^ τ ≤ (T q) ^ τ :=
      Real.rpow_le_rpow hd_pos.le (le_add_of_nonneg_right hinv_pos.le) hτ.le
    have hrpow_e : q.1 ^ (-σ) ≤ (T q) ^ σ := by
      rw [Real.rpow_neg hε.1.le, ← Real.inv_rpow hε.1.le]
      exact Real.rpow_le_rpow hinv_pos.le (le_add_of_nonneg_left hd_pos.le) hσ.le
    have hN_t : (inverseDiscrepancy disc q.1 q.2 : ℝ) ≤ C * (T q) ^ (τ + σ) :=
      hN_le.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hrpow_d hC.le) hrpow_e
        (Real.rpow_nonneg hε.1.le _) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add ht_pos])
    have hlog_le : Real.log (inverseDiscrepancy disc q.1 q.2 : ℝ) ≤
        Real.log C + (τ + σ) * Real.log (T q) :=
      (Real.log_le_log hN_pos hN_t).trans_eq <| by
        rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos ht_pos _).ne', Real.log_rpow ht_pos]
    dsimp only [Function.comp_apply, g, T] at hlog_le ht_pos ⊢
    exact (div_le_div_of_nonneg_right hlog_le ht_pos.le).trans_eq (by rw [add_div, mul_div_assoc])

/-- Weak tractability implies tractability (absence of the curse of dimensionality). -/
theorem IsWeaklyTractable.isTractable
    {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ} (h : IsWeaklyTractable disc) :
    IsTractable disc := by
  obtain ⟨hne, htend⟩ := (isWeaklyTractable_def disc).mp h
  rw [isTractable_def, suffersCurseOfDimensionality_iff_of_nonempty hne]
  rintro ⟨C, hC, τ, hτ, ε₀, hε₀, hinf⟩
  let ε : ℝ := ε₀ / 2
  have hε_ε₀ : ε ∈ Set.Ioo (0 : ℝ) ε₀ :=
    ⟨by dsimp only [ε]; linarith [hε₀.1], by dsimp only [ε]; linarith [hε₀.1]⟩
  have hε_01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_ε₀.1, hε_ε₀.2.trans hε₀.2⟩
  let L : ℝ := Real.log (1 + τ); have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hev := htend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < L / 2))
  rw [inf_comm, Filter.eventually_inf_principal, Filter.eventually_comap,
    Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev; let B : ℝ := max (M - ε⁻¹) (ε⁻¹ - 2 * Real.log C / L)
  refine (hinf ε hε_ε₀) ((Set.finite_Iic ⌈B⌉₊).subset fun d ⟨hd, hexp⟩ ↦ ?_)
  simp only [Set.mem_Iic]
  suffices hd_le : (d : ℝ) ≤ B from Nat.cast_le (α := ℝ).mp (hd_le.trans (Nat.le_ceil B))
  by_cases hMd : M ≤ (d : ℝ) + ε⁻¹
  · have ht_pos : 0 < (d : ℝ) + ε⁻¹ := add_pos (Nat.cast_pos.mpr hd) (inv_pos.mpr hε_01.1)
    have hlog_ub : Real.log (inverseDiscrepancy disc ε d : ℝ) < (L / 2) * ((d : ℝ) + ε⁻¹) :=
      (div_lt_iff₀ ht_pos).mp (hM ((d : ℝ) + ε⁻¹) hMd (ε, d) rfl ⟨hε_01, hd⟩)
    have hpow_pos : 0 < (1 + τ) ^ d := by positivity
    have hlog_lb : Real.log C + (d : ℝ) * L ≤ Real.log (inverseDiscrepancy disc ε d : ℝ) := by
      rw [← Real.log_pow, ← Real.log_mul hC.ne' hpow_pos.ne']
      exact Real.log_le_log (mul_pos hC hpow_pos) hexp
    have h2 := (lt_div_iff₀ hL_pos).mpr (show (d : ℝ) * L < ε⁻¹ * L - 2 * Real.log C by linarith)
    rw [sub_div, mul_div_cancel_right₀ _ hL_pos.ne'] at h2; exact h2.le.trans (le_max_right _ _)
  · exact (show (d : ℝ) ≤ M - ε⁻¹ by linarith).trans (le_max_left _ _)

/-- Polynomial tractability implies tractability. -/
theorem IsPolynomiallyTractable.isTractable
    {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ} (h : IsPolynomiallyTractable disc) :
    IsTractable disc := h.isWeaklyTractable.isTractable

/-! ### 4. Sharp Novak–Woźniakowski and Woźniakowski Lower Bounds -/

private lemma warnock_div_sq_ge_sub {d N : ℕ} (hN : 1 ≤ N) {c₀ α S T : ℝ}
    (hc₀ : 0 < c₀) (hα : 0 ≤ α) (hT_nn : 0 ≤ T)
    (hB_sq : (S / ((N : ℝ) * (2 : ℝ) ^ d)) ^ 2 ≤ α * (T / (N : ℝ) ^ 2)) :
    c₀ ^ (-(d : ℤ)) - α ≤
      ((N : ℝ) ^ 2 / c₀ ^ d - 2 * (N : ℝ) / (2 : ℝ) ^ d * S + T) / (N : ℝ) ^ 2 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let B : ℝ := S / ((N : ℝ) * (2 : ℝ) ^ d); let C : ℝ := T / (N : ℝ) ^ 2
  have hC_nn : 0 ≤ C := div_nonneg hT_nn (sq_nonneg _)
  have hmain : 0 ≤ -2 * B + C + α := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
    · have hB : B = 0 := by dsimp only [B, C] at hB_sq hC0 ⊢; rw [← hC0] at hB_sq; nlinarith
      rw [hB, ← hC0]; linarith
    · have hprod : 0 ≤ (-2 * B + C + α) * C := by nlinarith [sq_nonneg (C - B)]
      nlinarith
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hc₀_ne : c₀ ^ d ≠ 0 := by positivity
  have hEq : ((N : ℝ) ^ 2 / c₀ ^ d - 2 * (N : ℝ) / (2 : ℝ) ^ d * S + T) / (N : ℝ) ^ 2 =
      c₀ ^ (-(d : ℤ)) - 2 * B + C := by
    dsimp only [B, C]; rw [zpow_neg, zpow_natCast]; field_simp [hNr.ne', h2ne, hc₀_ne]
  rw [hEq]; linarith

private lemma min_sub_mul_bounds {u v : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hv : v ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ min u v - u * v ∧ min u v - u * v ≤ 1 := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv]; exact ⟨by nlinarith [hu.1, hv.2], by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩
  · rw [min_eq_right hvu]; exact ⟨by nlinarith [hv.1, hu.2], by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩

/-- Pointwise Warnock lower bound for squared normalized extreme $L_2$-discrepancy ($N \ge 1$):
$(L_{2, N}^{\mathrm{extr}}(\mathcal{P}))^2 \ge 12^{-d} - N \cdot 16^{-d}$. -/
theorem normL2ExtremeDiscrepancySq_ge_sub {d N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) :
    (12 : ℝ) ^ (-(d : ℤ)) - (N : ℝ) * (16 : ℝ) ^ (-(d : ℤ)) ≤ normL2ExtremeDiscrepancySq P := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [normL2ExtremeDiscrepancySq_of_pos hN, l2ExtremeDiscrepancySq_eq_warnock hP]
  let z (k : Fin N) : ℝ := ∏ i : Fin d, P k i * (1 - P k i)
  let S : ℝ := ∑ k : Fin N, z k
  let T : ℝ := ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i)
  have hz_nn (k : Fin N) : 0 ≤ z k := Finset.prod_nonneg fun i _ ↦ by
    have hp := mem_unitCube.mp (hP k) i; exact mul_nonneg hp.1 (by linarith [hp.2])
  have hz_le (k : Fin N) : z k ≤ (4 : ℝ)⁻¹ ^ d := by
    rw [show (4 : ℝ)⁻¹ ^ d = ∏ _ : Fin d, (4 : ℝ)⁻¹ by simp]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ by nlinarith [sq_nonneg (P k i - 1 / 2)]
    have hp := mem_unitCube.mp (hP k) i; exact mul_nonneg hp.1 (by linarith [hp.2])
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hz_nn k
  have hS_le : S ≤ (N : ℝ) * (4 : ℝ)⁻¹ ^ d := (Finset.sum_le_sum fun k _ ↦ hz_le k).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hpair_nn (k l : Fin N) : 0 ≤ ∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i) :=
    Finset.prod_nonneg fun i _ ↦
      (min_sub_mul_bounds (mem_unitCube.mp (hP k) i) (mem_unitCube.mp (hP l) i)).1
  have hST : S ≤ T := Finset.sum_le_sum fun k _ ↦ by
    have heq : z k = ∏ i : Fin d, (min (P k i) (P k i) - P k i * P k i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [min_self]; ring
    rw [heq]; exact Finset.single_le_sum (fun l _ ↦ hpair_nn k l) (Finset.mem_univ k)
  refine warnock_div_sq_ge_sub hN (by norm_num) (by positivity) (hS_nn.trans hST) ?_
  have h4 : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h16 : (16 : ℝ) ^ (-(d : ℤ)) = (4 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹ ^ d := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]; norm_num
  calc (S / ((N : ℝ) * (2 : ℝ) ^ d)) ^ 2
      = (S * (4 : ℝ)⁻¹ ^ d) * (S / (N : ℝ) ^ 2) := by
        rw [div_pow, mul_pow, h4, inv_pow]; field_simp [hNr.ne']
    _ ≤ ((N : ℝ) * (4 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹ ^ d) * (T / (N : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hS_le (by positivity))
          (div_le_div_of_nonneg_right hST (sq_nonneg _)) (div_nonneg hS_nn (sq_nonneg _))
            (by positivity)
    _ = ((N : ℝ) * (16 : ℝ) ^ (-(d : ℤ))) * (T / (N : ℝ) ^ 2) := by rw [h16]; ring

private lemma ratio_pow_mul_le_inverseDiscrepancy
    {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ} {c₀ c₁ : ℝ} (d : ℕ) {ε : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hnn : ∀ {d N : ℕ} (P : Fin N → Fin d → ℝ), (∀ k, P k ∈ unitCube d) → 0 ≤ disc P)
    (hne : (discAttainmentSet disc ε d).Nonempty)
    (hinit : initialDiscrepancy disc d = c₀ ^ (-(d : ℝ) / 2))
    (hsq_lb : ∀ {N : ℕ}, 1 ≤ N → ∀ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) →
      c₀ ^ (-(d : ℤ)) - (N : ℝ) * c₁ ^ d ≤ (disc P) ^ 2) :
    (1 / (c₀ * c₁)) ^ d * (1 - ε ^ 2) ≤ (inverseDiscrepancy disc ε d : ℝ) := by
  let N := inverseDiscrepancy disc ε d
  obtain ⟨hN, hmin⟩ := mem_discAttainmentSet_iff.mp (inverseDiscrepancy_mem hne); rw [hinit] at hmin
  let a : ℝ := c₀ ^ (-(d : ℤ)) - (N : ℝ) * c₁ ^ d
  have hc₀_sq : (c₀ ^ (-(d : ℝ) / 2)) ^ 2 = c₀ ^ (-(d : ℤ)) := by
    rw [← sqrt_zpow_neg_eq_rpow hc₀.le d, Real.sq_sqrt (by positivity)]
  have ha_le : a ≤ ε ^ 2 * c₀ ^ (-(d : ℤ)) := by
    rcases le_or_gt a 0 with ha0 | ha_pos
    · exact ha0.trans (by positivity)
    · have hsqrt_le : Real.sqrt a ≤ nthMinimalDiscrepancy disc N d :=
        (le_nthMinimalDiscrepancy_iff hnn).mpr fun P hP ↦ by
          rw [← Real.sqrt_sq (hnn P hP)]; exact Real.sqrt_le_sqrt (hsq_lb hN P hP)
      calc a = (Real.sqrt a) ^ 2 := (Real.sq_sqrt ha_pos.le).symm
        _ ≤ (ε * c₀ ^ (-(d : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_le.trans hmin) 2
        _ = ε ^ 2 * c₀ ^ (-(d : ℤ)) := by rw [mul_pow, hc₀_sq]
  rw [show (1 / (c₀ * c₁)) ^ d * (1 - ε ^ 2) = ((1 - ε ^ 2) * c₀ ^ (-(d : ℤ))) / c₁ ^ d by
    rw [zpow_neg, zpow_natCast, one_div, mul_inv, mul_pow, inv_pow, inv_pow]; ring]
  exact (div_le_iff₀ (pow_pos hc₁ d)).mpr (by linarith)

private lemma suffersCurseOfDimensionality_of_pow_mul_le
    {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ} {b : ℝ} (hb : 1 < b)
    (hne : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ d : ℕ, 1 ≤ d → (discAttainmentSet disc ε d).Nonempty)
    (hlb : ∀ d : ℕ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      b ^ d * (1 - ε ^ 2) ≤ (inverseDiscrepancy disc ε d : ℝ)) :
    SuffersCurseOfDimensionality disc := by
  rw [suffersCurseOfDimensionality_iff_of_nonempty hne]
  refine ⟨3 / 4, by norm_num, b - 1, sub_pos.mpr hb, 1 / 2, ⟨by norm_num, by norm_num⟩,
    fun ε hε ↦ (Set.Ici_infinite 1).mono fun d hd ↦ ⟨hd, ?_⟩⟩
  have h1 : (3 / 4 : ℝ) ≤ 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
  exact ((by ring : (3 / 4 : ℝ) * (1 + (b - 1)) ^ d = b ^ d * (3 / 4)).le.trans
    (mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) d))).trans
    (hlb d ε ⟨hε.1, hε.2.trans (by norm_num)⟩)

/-- Sharp Novak–Woźniakowski lower bound on the inverse extreme $L_2$-discrepancy:
$N_{L_2^{\mathrm{extr}}}(\varepsilon, d) \ge (4 / 3)^d (1 - \varepsilon^2)$ for all
$d \in \mathbb{N}$ and $\varepsilon \in (0, 1)$. -/
theorem four_thirds_pow_mul_le_inverseL2ExtremeDiscrepancy (d : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (4 / 3 : ℝ) ^ d * (1 - ε ^ 2) ≤ (inverseL2ExtremeDiscrepancy ε d : ℝ) := by
  rw [inverseL2ExtremeDiscrepancy_def]
  have h := ratio_pow_mul_le_inverseDiscrepancy (disc := normL2ExtremeDiscrepancy)
    (c₀ := 12) (c₁ := (16 : ℝ)⁻¹) d (by norm_num) (by norm_num)
    (fun P _ ↦ normL2ExtremeDiscrepancy_nonneg P)
    (discAttainmentSet_normL2ExtremeDiscrepancy_nonempty hε.1)
    (initialDiscrepancy_normL2ExtremeDiscrepancy d) fun hN P hP ↦ by
      rw [normL2ExtremeDiscrepancy_sq, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact normL2ExtremeDiscrepancySq_ge_sub hN hP
  simpa [show (1 / ((12 : ℝ) * (16 : ℝ)⁻¹)) = (4 / 3 : ℝ) by norm_num] using h

/-- The extreme $L_2$-discrepancy suffers from the curse of dimensionality. -/
theorem suffersCurseOfDimensionality_normL2ExtremeDiscrepancy :
    SuffersCurseOfDimensionality normL2ExtremeDiscrepancy :=
  suffersCurseOfDimensionality_of_pow_mul_le (b := 4 / 3) (by norm_num)
    (fun _ hε _ _ ↦ discAttainmentSet_normL2ExtremeDiscrepancy_nonempty hε.1) fun d _ hε ↦ by
      simpa [inverseL2ExtremeDiscrepancy_def] using
        four_thirds_pow_mul_le_inverseL2ExtremeDiscrepancy d hε

private lemma normL2StarDiscrepancySq_ge_sub {d N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) :
    (3 : ℝ) ^ (-(d : ℤ)) - (N : ℝ) * (8 / 27 : ℝ) ^ d ≤ normL2StarDiscrepancySq P := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [normL2StarDiscrepancySq_of_pos hN, l2StarDiscrepancySq_eq_warnock hP]
  let w (k : Fin N) : ℝ := ∏ i : Fin d, (1 - (P k i) ^ 2)
  let W : ℝ := ∑ k : Fin N, w k
  let D : ℝ := ∑ k : Fin N, ∏ i : Fin d, (1 - P k i)
  let T : ℝ := ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, (1 - max (P k i) (P l i))
  have hw_sq (k : Fin N) : (w k) ^ 2 ≤ (32 / 27 : ℝ) ^ d * ∏ i : Fin d, (1 - P k i) := by
    dsimp only [w]; rw [← Finset.prod_pow, show (32 / 27 : ℝ) ^ d = ∏ _ : Fin d, (32 / 27 : ℝ) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
    have hp := mem_unitCube.mp (hP k) i
    have hid : (32 / 27 : ℝ) * (1 - P k i) - (1 - (P k i) ^ 2) ^ 2 =
        (1 - P k i) * ((3 * P k i - 1) ^ 2 * (3 * P k i + 5) / 27) := by ring
    have hnn := mul_nonneg (show 0 ≤ 1 - P k i by linarith [hp.2])
      (div_nonneg (mul_nonneg (sq_nonneg (3 * P k i - 1))
        (show 0 ≤ 3 * P k i + 5 by linarith [hp.1])) (by norm_num : (0 : ℝ) ≤ 27))
    linarith
  have hCS : W ^ 2 ≤ (N : ℝ) * ∑ k : Fin N, (w k) ^ 2 := by
    simpa [W, mul_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) w fun _ ↦ (1 : ℝ)
  have hW_sq : W ^ 2 ≤ (N : ℝ) * (32 / 27 : ℝ) ^ d * D :=
    hCS.trans <| (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hw_sq k) hNr.le).trans_eq
      (by rw [← Finset.mul_sum, mul_assoc])
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun k _ ↦ Finset.prod_nonneg fun i _ ↦ by
    linarith [(mem_unitCube.mp (hP k) i).2]
  have hDT : D ≤ T := Finset.sum_le_sum fun k _ ↦ by
    have heq : (∏ i : Fin d, (1 - P k i)) = ∏ i : Fin d, (1 - max (P k i) (P k i)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [max_self]
    rw [heq]; exact Finset.single_le_sum (fun l _ ↦ Finset.prod_nonneg fun i _ ↦
      sub_nonneg.mpr (max_le (mem_unitCube.mp (hP k) i).2.le (mem_unitCube.mp (hP l) i).2.le))
      (Finset.mem_univ k)
  refine warnock_div_sq_ge_sub hN (by norm_num) (by positivity) (hD_nn.trans hDT) ?_
  have h4 : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h8 : (32 / 27 : ℝ) ^ d / (4 : ℝ) ^ d = (8 / 27 : ℝ) ^ d := by rw [← div_pow]; norm_num
  calc (W / ((N : ℝ) * (2 : ℝ) ^ d)) ^ 2
      = W ^ 2 / ((N : ℝ) ^ 2 * (4 : ℝ) ^ d) := by rw [div_pow, mul_pow, h4]
    _ ≤ ((N : ℝ) * (32 / 27 : ℝ) ^ d * D) / ((N : ℝ) ^ 2 * (4 : ℝ) ^ d) :=
        div_le_div_of_nonneg_right hW_sq (by positivity)
    _ = ((N : ℝ) * (8 / 27 : ℝ) ^ d) * (D / (N : ℝ) ^ 2) := by rw [← h8]; field_simp [hNr.ne']
    _ ≤ ((N : ℝ) * (8 / 27 : ℝ) ^ d) * (T / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDT (sq_nonneg _)) (by positivity)

/-- Woźniakowski's lower bound on the inverse star $L_2$-discrepancy:
$N_{L_2^{\mathrm{star}}}(\varepsilon, d) \ge (9 / 8)^d (1 - \varepsilon^2)$ for all
$d \in \mathbb{N}$ and $\varepsilon \in (0, 1)$. -/
theorem nine_eighths_pow_mul_le_inverseL2StarDiscrepancy (d : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (9 / 8 : ℝ) ^ d * (1 - ε ^ 2) ≤ (inverseDiscrepancy normL2StarDiscrepancy ε d : ℝ) := by
  have h := ratio_pow_mul_le_inverseDiscrepancy (disc := normL2StarDiscrepancy)
    (c₀ := 3) (c₁ := (8 / 27 : ℝ)) d (by norm_num) (by norm_num)
    (fun P _ ↦ normL2StarDiscrepancy_nonneg P)
    (discAttainmentSet_normL2StarDiscrepancy_nonempty hε.1)
    (initialDiscrepancy_normL2StarDiscrepancy d) fun hN P hP ↦ by
      rw [normL2StarDiscrepancy_sq]; exact normL2StarDiscrepancySq_ge_sub hN hP
  simpa [show (1 / ((3 : ℝ) * (8 / 27 : ℝ))) = (9 / 8 : ℝ) by norm_num] using h

/-- The star $L_2$-discrepancy suffers from the curse of dimensionality. -/
theorem suffersCurseOfDimensionality_normL2StarDiscrepancy :
    SuffersCurseOfDimensionality normL2StarDiscrepancy :=
  suffersCurseOfDimensionality_of_pow_mul_le (b := 9 / 8) (by norm_num)
    (fun _ hε _ _ ↦ discAttainmentSet_normL2StarDiscrepancy_nonempty hε.1)
    fun d _ hε ↦ nine_eighths_pow_mul_le_inverseL2StarDiscrepancy d hε

end Papers.arxiv_2301_06853
