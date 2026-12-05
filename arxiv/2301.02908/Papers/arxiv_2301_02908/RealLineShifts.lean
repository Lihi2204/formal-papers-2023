module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ivkovic, Serap Oztop, Seyyed
   Mohammad Tabatabaie, "Dynamical properties and some classes of non-porous subsets",
   arXiv:2301.02908, https://arxiv.org/abs/2301.02908, DOI: https://doi.org/10.11650/tjm/231204.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_02908/README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2301_02908.Porosity
public import Papers.arxiv_2301_02908.RealLineLp

/-!
# Weighted Shift Operators on $L^p(\mathbb{R})$ and Non-$\sigma$-Porous Orbit Sets

This module formalizes the concluding Section 3 applications of Theorem 2.9 to
weighted translation operators $T_{\alpha, w}(f) = w \cdot (f \circ \alpha)$ ($\alpha(t) = t + 1$)
on $L^p(\mathbb{R}, \tau)$ (Theorem 3.19 and the two concluding shift theorems on lines 624–668)
from Ivković, Öztop, and Tabatabaie, *Dynamical Properties and Some Classes of Non-porous Subsets
of Lebesgue Spaces* (`arXiv:2301.02908v1`).

## Main declarations

* `Papers.arxiv_2301_02908.realShift`, `Papers.arxiv_2301_02908.realWeightedShiftLp`:
  the unit shift $\alpha(t) = t + 1$ and the weighted translation operator
  $T_{\alpha, w}(f) = w \cdot (f \circ \alpha)$ on $L^p(\mathbb{R}, \tau)$.
* `Papers.arxiv_2301_02908.realShiftLowerWeight`: the lower-bound envelope function
  $y_{\alpha, w}$ of Theorem 3.19.
* `Papers.arxiv_2301_02908.not_isSigmaPorous_realWeightedShiftLp_of_memLp`: Theorem 3.19
  (lines 624–645).
* `Papers.arxiv_2301_02908.unitIntervalIndicatorLp`: the indicator element $\chi_{[l, l+1]}$ in
  $L^p(\mathbb{R}, \tau)$.
* `Papers.arxiv_2301_02908.not_isSigmaPorous_realWeightedShiftLp_of_inf_pos`: concluding
  non-$\sigma$-porosity theorem under uniform positive lower bound on a single unit interval
  $[l, l+1]$ (lines 647–660).
* `Papers.arxiv_2301_02908.not_isSigmaPorous_realWeightedShiftLp_sub_indicator`: concluding
  aperiodic shift non-$\sigma$-porosity theorem for
  $\|T_{\alpha, w}^n(f) - \chi_{[l, l+1]}\|_p \ge 1$ (lines 662–668).

## Source correspondence

* `main.tex`:
  * Theorem 3.19 (lines 624–645)
  * Concluding shift results on $L^p(\mathbb{R}, \tau)$ (lines 647–668)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02908

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section RealLineShifts

private lemma toReal_enorm_ofReal {c : ℝ} (hc : 0 ≤ c) :
    (‖(c : ℂ)‖ₑ).toReal = c := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc, ENNReal.toReal_ofReal hc]

/-- The unit right shift $\alpha(t) = t + 1$ on $\mathbb{R}$ from Theorem 3.19 (line 625). -/
def realShift (t : ℝ) : ℝ :=
  t + 1

/-- Defining formula for `realShift`. -/
theorem realShift_def (t : ℝ) :
    realShift t = t + 1 :=
  rfl

/-- Evaluation of `realShift`. -/
@[simp]
theorem realShift_apply (t : ℝ) :
    realShift t = t + 1 :=
  rfl

/-- The $n$-th iterate of `realShift` is $t \mapsto t + n$. -/
@[simp]
theorem realShift_iterate (n : ℕ) (t : ℝ) :
    (realShift^[n]) t = t + (n : ℝ) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, realShift_apply, ih]
    push_cast
    ring

/-- The unit shift $\alpha(t) = t + 1$ preserves Lebesgue measure on $\mathbb{R}$. -/
theorem measurePreserving_realShift :
    MeasurePreserving realShift (volume : Measure ℝ) (volume : Measure ℝ) :=
  measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)

/-- Every iterate $\alpha^n(t) = t + n$ preserves Lebesgue measure on $\mathbb{R}$. -/
theorem measurePreserving_realShift_iterate (n : ℕ) :
    MeasurePreserving (realShift^[n]) (volume : Measure ℝ) (volume : Measure ℝ) :=
  measurePreserving_realShift.iterate n

/-- For a measurable weight $w : \mathbb{R} \to \mathbb{R}$ bounded by $M$, if
$f \in L^p(\mathbb{R}, \tau)$, then $t \mapsto w(t) f(t + 1)$ belongs to $L^p(\mathbb{R}, \tau)$
with $\|w \cdot (f \circ \alpha)\|_p \le \max(M, 0) \|f\|_p$. -/
theorem memLp_realWeightedShift {p : ℝ≥0∞} {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_pos : ∀ t : ℝ, 0 < w t) {M : ℝ} (hw_bdd : ∀ t : ℝ, w t ≤ M)
    {f : ℝ → ℂ} (hf : MemLp f p (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ (w t : ℂ) * f (realShift t)) p (volume : Measure ℝ) ∧
      eLpNorm (fun t : ℝ ↦ (w t : ℂ) * f (realShift t)) p (volume : Measure ℝ) ≤
        ENNReal.ofReal (max M 0) * eLpNorm f p (volume : Measure ℝ) := by
  have hcomp : MemLp (f ∘ realShift) p volume :=
    hf.comp_measurePreserving measurePreserving_realShift
  have heq_norm : eLpNorm (f ∘ realShift) p volume = eLpNorm f p volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable measurePreserving_realShift
  have hM_nonneg : 0 ≤ max M 0 := le_max_right _ _
  have hsmul : MemLp (((max M 0 : ℝ) : ℂ) • (f ∘ realShift)) p volume :=
    hcomp.const_smul ((max M 0 : ℝ) : ℂ)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (w t : ℂ) * f (realShift t)) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_meas.aestronglyMeasurable).mul
      hcomp.aestronglyMeasurable
  have hle_point : ∀ t : ℝ,
      ‖(w t : ℂ) * f (realShift t)‖ ≤ ‖(((max M 0 : ℝ) : ℂ) • (f ∘ realShift)) t‖ := by
    intro t
    dsimp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hw_pos t).le, Real.norm_of_nonneg hM_nonneg]
    exact mul_le_mul_of_nonneg_right ((hw_bdd t).trans (le_max_left _ _)) (norm_nonneg _)
  refine ⟨MemLp.mono' hsmul.norm hmeas (Eventually.of_forall hle_point), ?_⟩
  have h1 : eLpNorm (fun t : ℝ ↦ (w t : ℂ) * f (realShift t)) p volume ≤
      eLpNorm (((max M 0 : ℝ) : ℂ) • (f ∘ realShift)) p volume :=
    eLpNorm_mono hmeas hle_point
  rw [eLpNorm_const_smul, heq_norm, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hM_nonneg] at h1
  exact h1

/-- The weighted translation operator $T_{\alpha, w}(f) := w \cdot (f \circ \alpha)$ on
$L^p(\mathbb{R}, \tau)$ from **Theorem 3.19** (line 625). -/
noncomputable def realWeightedShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M) :
    Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ) :=
  let hM : ∀ t : ℝ, w t ≤ Classical.choose hw_bdd := Classical.choose_spec hw_bdd
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp f)).1.toLp
          (fun t : ℝ ↦ (w t : ℂ) * f (realShift t))
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp (f + g))).1.coeFn_toLp,
          Lp.coeFn_add
            ((memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp f)).1.toLp _)
            ((memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp g)).1.toLp _),
          (memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp f)).1.coeFn_toLp,
          (memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp g)).1.coeFn_toLp,
          measurePreserving_realShift.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)]
          with t ht1 ht2 ht3 ht4 ht5
        dsimp only [Function.comp_apply, Pi.add_apply] at ht5
        rw [ht1, ht2, Pi.add_apply, ht3, ht4, ht5, mul_add]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp (c • f))).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp f)).1.toLp _),
          (memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp f)).1.coeFn_toLp,
          measurePreserving_realShift.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)]
          with t ht1 ht2 ht3 ht4
        dsimp only [Function.comp_apply, Pi.smul_apply] at ht4
        rw [ht1, RingHom.id_apply, ht2, Pi.smul_apply, ht3, ht4,
          smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (max (Classical.choose hw_bdd) 0)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle := (memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp f)).2
      have hfin : ENNReal.ofReal (max (Classical.choose hw_bdd) 0) * eLpNorm f p volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
      have h1 := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _)] at h1
      exact h1)

/-- Almost-everywhere evaluation formula for `realWeightedShiftLp`. -/
theorem realWeightedShiftLp_coe_ae (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M) (f : Lp ℂ p (volume : Measure ℝ)) :
    (⇑(realWeightedShiftLp p w hw_meas hw_pos hw_bdd f) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (w t : ℂ) * f (t + 1) := by
  have hM : ∀ t : ℝ, w t ≤ Classical.choose hw_bdd := Classical.choose_spec hw_bdd
  exact (memLp_realWeightedShift hw_meas hw_pos hM (Lp.memLp f)).1.coeFn_toLp

/-- Almost-everywhere evaluation formula for the $n$-th iterate $T_{\alpha, w}^n(f)$ (line 639). -/
theorem realWeightedShiftLp_pow_coe_ae (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M) (n : ℕ) (f : Lp ℂ p (volume : Measure ℝ)) :
    (⇑((realWeightedShiftLp p w hw_meas hw_pos hw_bdd ^ n) f) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦
        ((∏ k ∈ Finset.Icc 1 n, w (t + (n : ℝ) - (k : ℝ)) : ℝ) : ℂ) * f (t + (n : ℝ)) := by
  let T := realWeightedShiftLp p w hw_meas hw_pos hw_bdd
  induction n generalizing f with
  | zero =>
    filter_upwards with t
    simp
  | succ n ih =>
    have hpow : (T ^ (n + 1)) f = T ((T ^ n) f) := by
      rw [pow_succ']
      rfl
    rw [hpow]
    have h1 := realWeightedShiftLp_coe_ae p w hw_meas hw_pos hw_bdd ((T ^ n) f)
    have h2 := measurePreserving_realShift.quasiMeasurePreserving.ae_eq_comp (ih f)
    filter_upwards [h1, h2] with t ht1 ht2
    dsimp only [Function.comp_apply, realShift] at ht2
    rw [ht1, ht2]
    have hprod : w t * ∏ k ∈ Finset.Icc 1 n, w (t + 1 + (n : ℝ) - (k : ℝ)) =
        ∏ k ∈ Finset.Icc 1 (n + 1), w (t + ((n + 1 : ℕ) : ℝ) - (k : ℝ)) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
      push_cast
      have hlast : t + ((n : ℝ) + 1) - ((n : ℝ) + 1) = t := by ring
      rw [hlast, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      ring_nf
    have hf_arg : t + 1 + (n : ℝ) = t + ((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [← mul_assoc, ← Complex.ofReal_mul, hprod, hf_arg]

/-- Change-of-variables identity for $\|T_{\alpha, w}^n(f)\|_p$ (lines 639–640). -/
theorem eLpNorm_realWeightedShiftLp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M) (n : ℕ) (f : Lp ℂ p (volume : Measure ℝ)) :
    eLpNorm ((realWeightedShiftLp p w hw_meas hw_pos hw_bdd ^ n) f) p (volume : Measure ℝ) =
      eLpNorm (fun t : ℝ ↦ ((∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) : ℝ) : ℂ) * f t)
        p (volume : Measure ℝ) := by
  rw [eLpNorm_congr_ae (realWeightedShiftLp_pow_coe_ae p w hw_meas hw_pos hw_bdd n f)]
  let g : ℝ → ℂ := fun t : ℝ ↦ ((∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) : ℝ) : ℂ) * f t
  have hg_meas : AEStronglyMeasurable g volume := by
    refine (Complex.continuous_ofReal.comp_aestronglyMeasurable ?_).mul (Lp.aestronglyMeasurable f)
    exact (Finset.measurable_prod (Finset.Icc 1 n) fun k _ ↦
      hw_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  have hcomp : (fun t : ℝ ↦ ((∏ k ∈ Finset.Icc 1 n, w (t + (n : ℝ) - (k : ℝ)) : ℝ) : ℂ) *
      f (t + (n : ℝ))) = g ∘ (realShift^[n]) := by
    ext t
    simp only [g, Function.comp_apply, realShift_iterate]
  rw [hcomp]
  exact eLpNorm_comp_measurePreserving hg_meas (measurePreserving_realShift_iterate n)

/-- The lower-bound weight function $y_{\alpha, w}$ from **Theorem 3.19** (line 626), equal on
$[n, n+1)$ ($n \ge 1$) to $(\inf_{t \in [n, n+1]} \prod_{k=1}^n w(t - k))^{-1}$ and $0$ for
$t < 1$. -/
noncomputable def realShiftLowerWeight (w : ℝ → ℝ) (t : ℝ) : ℂ :=
  if 1 ≤ ⌊t⌋ then
    (((sInf ((fun s : ℝ ↦ ∏ k ∈ Finset.Icc 1 ⌊t⌋.toNat, w (s - (k : ℝ))) ''
      unitIntervalSet ⌊t⌋))⁻¹ : ℝ) : ℂ)
  else 0

/-- Defining formula for `realShiftLowerWeight`. -/
theorem realShiftLowerWeight_def (w : ℝ → ℝ) (t : ℝ) :
    realShiftLowerWeight w t =
      if 1 ≤ ⌊t⌋ then
        (((sInf ((fun s : ℝ ↦ ∏ k ∈ Finset.Icc 1 ⌊t⌋.toNat, w (s - (k : ℝ))) ''
          unitIntervalSet ⌊t⌋))⁻¹ : ℝ) : ℂ)
      else 0 :=
  rfl

/-- Evaluation of the $L^p$-norm of $y_{\alpha, w}$ on $A_n = [n, n+1]$ for $n \ge 1$. -/
theorem eLpNorm_indicator_realShiftLowerWeight {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hinf_pos : 0 < sInf ((fun s : ℝ ↦ ∏ k ∈ Finset.Icc 1 n, w (s - (k : ℝ))) ''
      unitIntervalSet (n : ℤ))) :
    (eLpNorm ((unitIntervalSet (n : ℤ)).indicator (realShiftLowerWeight w)) p volume).toReal =
      (sInf ((fun s : ℝ ↦ ∏ k ∈ Finset.Icc 1 n, w (s - (k : ℝ))) ''
        unitIntervalSet (n : ℤ)))⁻¹ := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  rw [eLpNorm_indicator_unitIntervalSet_eq_Ico]
  let c : ℝ := (sInf ((fun s : ℝ ↦ ∏ k ∈ Finset.Icc 1 n, w (s - (k : ℝ))) ''
    unitIntervalSet (n : ℤ)))⁻¹
  have heq : (unitIntervalIco (n : ℤ)).indicator (realShiftLowerWeight w) =
      (unitIntervalIco (n : ℤ)).indicator (fun _ ↦ (c : ℂ)) := by
    ext t
    by_cases ht : t ∈ unitIntervalIco (n : ℤ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      rw [unitIntervalIco_def, mem_Ico] at ht
      have hfl : ⌊t⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ht
      have h1 : (1 : ℤ) ≤ ⌊t⌋ := by
        rw [hfl]
        exact_mod_cast hn
      rw [realShiftLowerWeight_def, ite_eq_left h1, hfl, Int.toNat_natCast]
    · simp [ht]
  rw [heq, eLpNorm_indicator_const (measurableSet_unitIntervalIco (n : ℤ)).nullMeasurableSet hp0 hp]
  simp [c, hinf_pos.le]

/-- **Theorem 3.19** (lines 624–645): If $y_{\alpha, w} \in L^p(\mathbb{R}, \tau)$
($1 \le p < \infty$) with $\inf_{t \in [n, n+1]} \prod_{k=1}^n w(t - k) > 0$ for all $n \ge 1$,
then the set
$\{f \in L^p(\mathbb{R}, \tau) : \|T_{\alpha, w}^n(f)\|_p \ge 1 \text{ for all } n \ge 1\}$
is not $\sigma$-porous in $L^p(\mathbb{R}, \tau)$. -/
theorem not_isSigmaPorous_realWeightedShiftLp_of_memLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M)
    (hy_mem : MemLp (realShiftLowerWeight w) p (volume : Measure ℝ))
    (hinf_pos : ∀ n : ℕ, 1 ≤ n →
      0 < sInf ((fun s : ℝ ↦ ∏ k ∈ Finset.Icc 1 n, w (s - (k : ℝ))) ''
        unitIntervalSet (n : ℤ))) :
    ¬ IsSigmaPorous
      {f : Lp ℂ p (volume : Measure ℝ) |
        ∀ n : ℕ, 1 ≤ n → 1 ≤ ‖(realWeightedShiftLp p w hw_meas hw_pos hw_bdd ^ n) f‖} := by
  let y : Lp ℂ p (volume : Measure ℝ) := hy_mem.toLp (realShiftLowerWeight w)
  refine not_isSigmaPorous_of_subset (E := thetaSetRealLp p y) ?_
    (not_isSigmaPorous_thetaSetRealLp p hp y)
  intro f hf n hn
  let β_n : ℝ := sInf ((fun s : ℝ ↦ ∏ k ∈ Finset.Icc 1 n, w (s - (k : ℝ))) ''
    unitIntervalSet (n : ℤ))
  have hβ_pos : 0 < β_n := hinf_pos n hn
  have hbdd_below : BddBelow ((fun s : ℝ ↦ ∏ k ∈ Finset.Icc 1 n, w (s - (k : ℝ))) ''
      unitIntervalSet (n : ℤ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    exact Finset.prod_nonneg fun k _ ↦ (hw_pos (s - (k : ℝ))).le
  have hle_prod : ∀ t ∈ unitIntervalSet (n : ℤ),
      β_n ≤ ∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) :=
    fun t ht ↦ csInf_le hbdd_below ⟨t, ht, rfl⟩
  rw [Lp.norm_def, eLpNorm_realWeightedShiftLp_pow]
  have hbf_meas : AEStronglyMeasurable
      ((unitIntervalSet (n : ℤ)).indicator (fun t : ℝ ↦ (β_n : ℂ) * f t)) volume :=
    (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable f)).indicator
      (measurableSet_unitIntervalSet (n : ℤ))
  have hprod_nonneg (t : ℝ) : 0 ≤ ∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) :=
    Finset.prod_nonneg fun k _ ↦ (hw_pos (t - (k : ℝ))).le
  have hle_eLp : eLpNorm ((unitIntervalSet (n : ℤ)).indicator
      (fun t : ℝ ↦ (β_n : ℂ) * f t)) p volume ≤
      eLpNorm (fun t : ℝ ↦
        ((∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) : ℝ) : ℂ) * f t) p volume := by
    refine eLpNorm_mono hbf_meas fun t ↦ ?_
    by_cases ht : t ∈ unitIntervalSet (n : ℤ)
    · rw [Set.indicator_of_mem ht, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hβ_pos.le, Real.norm_of_nonneg (hprod_nonneg t)]
      exact mul_le_mul_of_nonneg_right (hle_prod t ht) (norm_nonneg _)
    · rw [Set.indicator_of_notMem ht, norm_zero]
      positivity
  have hsmul_eq : (eLpNorm ((unitIntervalSet (n : ℤ)).indicator
      (fun t : ℝ ↦ (β_n : ℂ) * f t)) p volume).toReal =
      β_n * (eLpNorm ((unitIntervalSet (n : ℤ)).indicator (⇑f)) p volume).toReal := by
    have heq : (unitIntervalSet (n : ℤ)).indicator (fun t : ℝ ↦ (β_n : ℂ) * f t) =
        (β_n : ℂ) • (unitIntervalSet (n : ℤ)).indicator (⇑f) := by
      ext t
      by_cases ht : t ∈ unitIntervalSet (n : ℤ) <;> simp [ht]
    rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm_ofReal hβ_pos.le]
  have hy_norm :
      (eLpNorm ((unitIntervalSet (n : ℤ)).indicator (⇑y)) p volume).toReal = β_n⁻¹ := by
    have hcoe : (unitIntervalSet (n : ℤ)).indicator (⇑y) =ᵐ[volume]
        (unitIntervalSet (n : ℤ)).indicator (realShiftLowerWeight w) :=
      hy_mem.coeFn_toLp.mono fun x hx ↦ by
        by_cases hxn : x ∈ unitIntervalSet (n : ℤ)
        · simp only [Set.indicator_of_mem hxn]
          exact hx
        · simp only [Set.indicator_of_notMem hxn]
    rw [eLpNorm_congr_ae hcoe]
    exact eLpNorm_indicator_realShiftLowerWeight hp w hn hβ_pos
  have hf_ge_y :
      β_n⁻¹ ≤ (eLpNorm ((unitIntervalSet (n : ℤ)).indicator (⇑f)) p volume).toReal := by
    rw [← hy_norm]
    exact (mem_thetaSetRealLp_iff_toReal.mp hf) (n : ℤ)
  have hfin : eLpNorm (fun t : ℝ ↦ ((∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) : ℝ) : ℂ) * f t)
      p volume ≠ ⊤ := by
    rw [← eLpNorm_realWeightedShiftLp_pow p w hw_meas hw_pos hw_bdd n f]
    exact Lp.eLpNorm_ne_top _
  have h1 : β_n * (eLpNorm ((unitIntervalSet (n : ℤ)).indicator (⇑f)) p volume).toReal ≤
      (eLpNorm (fun t : ℝ ↦
        ((∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) : ℝ) : ℂ) * f t) p volume).toReal := by
    rw [← hsmul_eq]
    exact ENNReal.toReal_mono hfin hle_eLp
  have h2 : 1 ≤ β_n * (eLpNorm ((unitIntervalSet (n : ℤ)).indicator (⇑f)) p volume).toReal := by
    have := mul_le_mul_of_nonneg_left hf_ge_y hβ_pos.le
    rwa [mul_inv_cancel₀ hβ_pos.ne'] at this
  exact h2.trans h1

/-- The $L^p(\mathbb{R}, \tau)$ indicator element $\chi_{[l, l+1]}$ for $l \in \mathbb{Z}$. -/
noncomputable def unitIntervalIndicatorLp (p : ℝ≥0∞) (l : ℤ) :
    Lp ℂ p (volume : Measure ℝ) :=
  (memLp_indicator_const p (measurableSet_unitIntervalSet l).nullMeasurableSet (1 : ℂ)
    (Or.inr (by simp))).toLp ((unitIntervalSet l).indicator (fun _ ↦ (1 : ℂ)))

/-- Almost-everywhere evaluation formula for `unitIntervalIndicatorLp`. -/
theorem unitIntervalIndicatorLp_coe_ae (p : ℝ≥0∞) (l : ℤ) :
    (⇑(unitIntervalIndicatorLp p l) : ℝ → ℂ) =ᵐ[volume]
      (unitIntervalSet l).indicator (fun _ ↦ (1 : ℂ)) :=
  (memLp_indicator_const p (measurableSet_unitIntervalSet l).nullMeasurableSet (1 : ℂ)
    (Or.inr (by simp))).coeFn_toLp

/-- **Concluding Shift Theorem 1** (lines 647–660): If there exist $l \in \mathbb{Z}$ and
$\beta > 0$ such that $\prod_{k=1}^n w(t - k) \ge \beta$ for all $t \in [l, l+1]$ and all
$n \ge 1$, then
$\{f \in L^p(\mathbb{R}, \tau) : \|T_{\alpha, w}^n(f)\|_p \ge 1 \text{ for all } n \ge 1\}$
is not $\sigma$-porous in $L^p(\mathbb{R}, \tau)$. -/
theorem not_isSigmaPorous_realWeightedShiftLp_of_inf_pos (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M)
    (l : ℤ) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ unitIntervalSet l,
      β ≤ ∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ))) :
    ¬ IsSigmaPorous
      {f : Lp ℂ p (volume : Measure ℝ) |
        ∀ n : ℕ, 1 ≤ n → 1 ≤ ‖(realWeightedShiftLp p w hw_meas hw_pos hw_bdd ^ n) f‖} := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  let g_fn : ℝ → ℂ := (unitIntervalSet l).indicator (fun _ ↦ ((β⁻¹ : ℝ) : ℂ))
  have hg_mem : MemLp g_fn p volume :=
    memLp_indicator_const p (measurableSet_unitIntervalSet l).nullMeasurableSet ((β⁻¹ : ℝ) : ℂ)
      (Or.inr (by simp))
  let g : Lp ℂ p (volume : Measure ℝ) := hg_mem.toLp g_fn
  refine not_isSigmaPorous_of_subset (E := thetaSetRealLp p g) ?_
    (not_isSigmaPorous_thetaSetRealLp p hp g)
  intro f hf n hn
  rw [Lp.norm_def, eLpNorm_realWeightedShiftLp_pow]
  have hbf_meas : AEStronglyMeasurable
      ((unitIntervalSet l).indicator (fun t : ℝ ↦ (β : ℂ) * f t)) volume :=
    (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable f)).indicator
      (measurableSet_unitIntervalSet l)
  have hprod_nonneg (t : ℝ) : 0 ≤ ∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) :=
    Finset.prod_nonneg fun k _ ↦ (hw_pos (t - (k : ℝ))).le
  have hle_eLp : eLpNorm ((unitIntervalSet l).indicator (fun t : ℝ ↦ (β : ℂ) * f t)) p volume ≤
      eLpNorm (fun t : ℝ ↦
        ((∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) : ℝ) : ℂ) * f t) p volume := by
    refine eLpNorm_mono hbf_meas fun t ↦ ?_
    by_cases ht : t ∈ unitIntervalSet l
    · rw [Set.indicator_of_mem ht, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hβ_pos.le, Real.norm_of_nonneg (hprod_nonneg t)]
      exact mul_le_mul_of_nonneg_right (hβ n hn t ht) (norm_nonneg _)
    · rw [Set.indicator_of_notMem ht, norm_zero]
      positivity
  have hsmul_eq : (eLpNorm ((unitIntervalSet l).indicator
      (fun t : ℝ ↦ (β : ℂ) * f t)) p volume).toReal =
      β * (eLpNorm ((unitIntervalSet l).indicator (⇑f)) p volume).toReal := by
    have heq : (unitIntervalSet l).indicator (fun t : ℝ ↦ (β : ℂ) * f t) =
        (β : ℂ) • (unitIntervalSet l).indicator (⇑f) := by
      ext t
      by_cases ht : t ∈ unitIntervalSet l <;> simp [ht]
    rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm_ofReal hβ_pos.le]
  have hg_norm : (eLpNorm ((unitIntervalSet l).indicator (⇑g)) p volume).toReal = β⁻¹ := by
    have hcoe : (unitIntervalSet l).indicator (⇑g) =ᵐ[volume] g_fn :=
      hg_mem.coeFn_toLp.mono fun t ht ↦ by
        by_cases htl : t ∈ unitIntervalSet l
        · simp only [Set.indicator_of_mem htl]
          exact ht
        · simp only [g_fn, Set.indicator_of_notMem htl]
    rw [eLpNorm_congr_ae hcoe,
      eLpNorm_indicator_const (measurableSet_unitIntervalSet l).nullMeasurableSet hp0 hp]
    simp [hβ_pos.le]
  have hf_ge_g : β⁻¹ ≤ (eLpNorm ((unitIntervalSet l).indicator (⇑f)) p volume).toReal := by
    rw [← hg_norm]
    exact (mem_thetaSetRealLp_iff_toReal.mp hf) l
  have hfin : eLpNorm (fun t : ℝ ↦ ((∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) : ℝ) : ℂ) * f t)
      p volume ≠ ⊤ := by
    rw [← eLpNorm_realWeightedShiftLp_pow p w hw_meas hw_pos hw_bdd n f]
    exact Lp.eLpNorm_ne_top _
  have h1 : β * (eLpNorm ((unitIntervalSet l).indicator (⇑f)) p volume).toReal ≤
      (eLpNorm (fun t : ℝ ↦
        ((∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) : ℝ) : ℂ) * f t) p volume).toReal := by
    rw [← hsmul_eq]
    exact ENNReal.toReal_mono hfin hle_eLp
  have h2 : 1 ≤ β * (eLpNorm ((unitIntervalSet l).indicator (⇑f)) p volume).toReal := by
    have := mul_le_mul_of_nonneg_left hf_ge_g hβ_pos.le
    rwa [mul_inv_cancel₀ hβ_pos.ne'] at this
  exact h2.trans h1

/-- Aperiodicity on $\mathbb{R}$ (`main.tex:662`): a map $\alpha : \mathbb{R} \to \mathbb{R}$ is
*aperiodic* if for every compact subset $C \subseteq \mathbb{R}$, there exists $N > 0$ such that
$\alpha^n(C) \cap C = \varnothing$ for all $n \ge N$. -/
def IsAperiodicOnReal (α : ℝ → ℝ) : Prop :=
  ∀ C : Set ℝ, IsCompact C → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, Disjoint ((α^[n]) '' C) C

/-- Defining formula for `IsAperiodicOnReal`. -/
theorem isAperiodicOnReal_def (α : ℝ → ℝ) :
    IsAperiodicOnReal α =
      (∀ C : Set ℝ, IsCompact C → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, Disjoint ((α^[n]) '' C) C) :=
  rfl

/-- Unpacking equivalence for `IsAperiodicOnReal`. -/
@[simp]
theorem isAperiodicOnReal_iff {α : ℝ → ℝ} :
    IsAperiodicOnReal α ↔
      ∀ C : Set ℝ, IsCompact C → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, Disjoint ((α^[n]) '' C) C :=
  Iff.rfl

/-- The unit right shift `realShift` ($t \mapsto t + 1$) is aperiodic on $\mathbb{R}$. -/
theorem isAperiodicOnReal_realShift : IsAperiodicOnReal realShift := by
  intro C hC
  rcases hC.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max R 0 + 1)
  refine ⟨N, ?_, fun n hn ↦ ?_⟩
  · have : (0 : ℝ) < (N : ℝ) := by linarith [le_max_right R 0]
    exact_mod_cast this
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hxC, rfl⟩ hyC
    have hx : |x| ≤ R := by simpa [Real.dist_eq] using hR hxC
    have hy : |x + (n : ℝ)| ≤ R := by simpa [Real.dist_eq, realShift_iterate] using hR hyC
    have hle : |x| ≤ max R 0 := hx.trans (le_max_left R 0)
    have hle2 : |x + (n : ℝ)| ≤ max R 0 := hy.trans (le_max_left R 0)
    rw [abs_le] at hle hle2
    have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-- For a measure-preserving measurable equivalence $\alpha : \mathbb{R} \simeq^m \mathbb{R}$ and a
bounded measurable positive weight $w : \mathbb{R} \to (0, \infty)$, if $f \in L^p(\mathbb{R},
\tau)$, then $t \mapsto w(t) f(\alpha(t))$ belongs to $L^p(\mathbb{R}, \tau)$. -/
theorem memLp_realWeightedComp {p : ℝ≥0∞} (α : ℝ ≃ᵐ ℝ)
    (hα : MeasurePreserving α (volume : Measure ℝ) (volume : Measure ℝ))
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    {M : ℝ} (hw_bdd : ∀ t : ℝ, w t ≤ M)
    {f : ℝ → ℂ} (hf : MemLp f p (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ (w t : ℂ) * f (α t)) p (volume : Measure ℝ) ∧
      eLpNorm (fun t : ℝ ↦ (w t : ℂ) * f (α t)) p (volume : Measure ℝ) ≤
        ENNReal.ofReal (max M 0) * eLpNorm f p (volume : Measure ℝ) := by
  have hcomp : MemLp (f ∘ α) p volume := hf.comp_measurePreserving hα
  have heq_norm : eLpNorm (f ∘ α) p volume = eLpNorm f p volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hα
  have hM_nonneg : 0 ≤ max M 0 := le_max_right _ _
  have hsmul : MemLp (((max M 0 : ℝ) : ℂ) • (f ∘ α)) p volume :=
    hcomp.const_smul ((max M 0 : ℝ) : ℂ)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (w t : ℂ) * f (α t)) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_meas.aestronglyMeasurable).mul
      hcomp.aestronglyMeasurable
  have hle_point : ∀ t : ℝ,
      ‖(w t : ℂ) * f (α t)‖ ≤ ‖(((max M 0 : ℝ) : ℂ) • (f ∘ α)) t‖ := by
    intro t
    dsimp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hw_pos t).le, Real.norm_of_nonneg hM_nonneg]
    exact mul_le_mul_of_nonneg_right ((hw_bdd t).trans (le_max_left _ _)) (norm_nonneg _)
  refine ⟨MemLp.mono' hsmul.norm hmeas (Eventually.of_forall hle_point), ?_⟩
  have h1 : eLpNorm (fun t : ℝ ↦ (w t : ℂ) * f (α t)) p volume ≤
      eLpNorm (((max M 0 : ℝ) : ℂ) • (f ∘ α)) p volume :=
    eLpNorm_mono hmeas hle_point
  rw [eLpNorm_const_smul, heq_norm, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hM_nonneg] at h1
  exact h1

/-- General measure-preserving weighted composition operator $T_{\alpha, w}(f) := w \cdot (f \circ
\alpha)$ on $L^p(\mathbb{R}, \tau)$ for an arbitrary measure-preserving measurable equivalence
$\alpha : \mathbb{R} \simeq^m \mathbb{R}$ (`main.tex:662-668`). -/
noncomputable def realWeightedCompLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ ≃ᵐ ℝ)
    (hα : MeasurePreserving α (volume : Measure ℝ) (volume : Measure ℝ))
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M) :
    Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ) :=
  let hM : ∀ t : ℝ, w t ≤ Classical.choose hw_bdd := Classical.choose_spec hw_bdd
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp f)).1.toLp
          (fun t : ℝ ↦ (w t : ℂ) * f (α t))
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards
          [(memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp (f + g))).1.coeFn_toLp,
          Lp.coeFn_add
            ((memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp f)).1.toLp _)
            ((memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp g)).1.toLp _),
          (memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp f)).1.coeFn_toLp,
          (memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp g)).1.coeFn_toLp,
          hα.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)] with t ht1 ht2 ht3 ht4 ht5
        dsimp only [Function.comp_apply, Pi.add_apply] at ht5
        rw [ht1, ht2, Pi.add_apply, ht3, ht4, ht5, mul_add]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards
          [(memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp (c • f))).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp f)).1.toLp _),
          (memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp f)).1.coeFn_toLp,
          hα.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with t ht1 ht2 ht3 ht4
        dsimp only [Function.comp_apply, Pi.smul_apply] at ht4
        rw [ht1, RingHom.id_apply, ht2, Pi.smul_apply, ht3, ht4,
          smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (max (Classical.choose hw_bdd) 0)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle := (memLp_realWeightedComp α hα hw_meas hw_pos hM (Lp.memLp f)).2
      have hfin : ENNReal.ofReal (max (Classical.choose hw_bdd) 0) * eLpNorm f p volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
      have h1 := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _)] at h1
      exact h1)

/-- Almost-everywhere evaluation formula for `realWeightedCompLp`. -/
theorem realWeightedCompLp_coe_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ ≃ᵐ ℝ)
    (hα : MeasurePreserving α (volume : Measure ℝ) (volume : Measure ℝ))
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M) (f : Lp ℂ p (volume : Measure ℝ)) :
    (⇑(realWeightedCompLp p α hα w hw_meas hw_pos hw_bdd f) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (w t : ℂ) * f (α t) :=
  (memLp_realWeightedComp α hα hw_meas hw_pos
    (Classical.choose_spec hw_bdd) (Lp.memLp f)).1.coeFn_toLp

/-- Almost-everywhere evaluation formula for the $n$-th iterate of `realWeightedCompLp`. -/
theorem realWeightedCompLp_pow_coe_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ ≃ᵐ ℝ)
    (hα : MeasurePreserving α (volume : Measure ℝ) (volume : Measure ℝ))
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M) (n : ℕ) (f : Lp ℂ p (volume : Measure ℝ)) :
    (⇑((realWeightedCompLp p α hα w hw_meas hw_pos hw_bdd ^ n) f) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦
        ((∏ k ∈ Finset.Icc 1 n, w ((α^[n - k]) t) : ℝ) : ℂ) * f ((α^[n]) t) := by
  let T := realWeightedCompLp p α hα w hw_meas hw_pos hw_bdd
  induction n generalizing f with
  | zero =>
    filter_upwards with t
    simp
  | succ n ih =>
    have hpow : (T ^ (n + 1)) f = T ((T ^ n) f) := by
      rw [pow_succ']
      rfl
    rw [hpow]
    have h1 := realWeightedCompLp_coe_ae p α hα w hw_meas hw_pos hw_bdd ((T ^ n) f)
    have h2 := hα.quasiMeasurePreserving.ae_eq_comp (ih f)
    filter_upwards [h1, h2] with t ht1 ht2
    dsimp only [Function.comp_apply] at ht2
    rw [ht1, ht2, ← mul_assoc, ← Complex.ofReal_mul]
    have hprod : w t * ∏ k ∈ Finset.Icc 1 n, w ((α^[n - k]) (α t)) =
        ∏ k ∈ Finset.Icc 1 (n + 1), w ((α^[n + 1 - k]) t) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.sub_self,
        Function.iterate_zero_apply, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply]
    rw [hprod, ← Function.iterate_succ_apply α n t]

private lemma iterate_symm_iterate_cancel (α : ℝ ≃ᵐ ℝ) (n : ℕ) (t : ℝ) :
    (α.symm^[n]) ((α^[n]) t) = t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, α.symm_apply_apply]

private lemma iterate_iterate_symm_cancel (α : ℝ ≃ᵐ ℝ) (n : ℕ) (t : ℝ) :
    (α^[n]) ((α.symm^[n]) t) = t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, α.apply_symm_apply]

private lemma iterate_symm_comp_iterate_sub (α : ℝ ≃ᵐ ℝ) {n k : ℕ} (hk : k ≤ n) (t : ℝ) :
    (α.symm^[k]) ((α^[n]) t) = (α^[n - k]) t := by
  have hsplit : n = k + (n - k) := (Nat.add_sub_of_le hk).symm
  conv_lhs => rw [hsplit, Function.iterate_add_apply]
  exact iterate_symm_iterate_cancel α k ((α^[n - k]) t)

/-- **Concluding Shift Theorem 2** (general measure-preserving map $\alpha : \mathbb{R} \simeq^m
\mathbb{R}$, lines 662–668): Suppose $\alpha : \mathbb{R} \simeq^m \mathbb{R}$ preserves Lebesgue
measure, $N \in \mathbb{N}$ satisfies $\alpha^n([l, l+1]) \cap [l, l+1] = \varnothing$ for all
$n \ge N$, and $\beta > 0$ satisfies $\prod_{k=1}^n (w \circ \alpha^{-k})(t) \ge \beta$ for all
$t \in [l, l+1]$ and $n \ge N$. Then the set
$\{f \in L^p(\mathbb{R}, \tau) :
  \|T_{\alpha, w}^n(f) - \chi_{[l, l+1]}\|_p \ge 1 \text{ for all } n \ge N\}$
is not $\sigma$-porous in $L^p(\mathbb{R}, \tau)$. -/
theorem not_isSigmaPorous_realWeightedCompLp_sub_indicator (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (α : ℝ ≃ᵐ ℝ) (hα : MeasurePreserving α (volume : Measure ℝ) (volume : Measure ℝ))
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M)
    (l : ℤ) {N : ℕ} {β : ℝ} (hβ_pos : 0 < β)
    (hdisj : ∀ n ≥ N, Disjoint ((α^[n]) '' unitIntervalSet l) (unitIntervalSet l))
    (hβ : ∀ n ≥ N, ∀ t ∈ unitIntervalSet l,
      β ≤ ∏ k ∈ Finset.Icc 1 n, w ((α.symm^[k]) t)) :
    ¬ IsSigmaPorous
      {f : Lp ℂ p (volume : Measure ℝ) |
        ∀ n ≥ N,
          1 ≤ ‖(realWeightedCompLp p α hα w hw_meas hw_pos hw_bdd ^ n) f -
            unitIntervalIndicatorLp p l‖} := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  let g_fn : ℝ → ℂ := (unitIntervalSet l).indicator (fun _ ↦ ((β⁻¹ : ℝ) : ℂ))
  have hg_mem : MemLp g_fn p volume :=
    memLp_indicator_const p (measurableSet_unitIntervalSet l).nullMeasurableSet ((β⁻¹ : ℝ) : ℂ)
      (Or.inr (by simp))
  let g : Lp ℂ p (volume : Measure ℝ) := hg_mem.toLp g_fn
  refine not_isSigmaPorous_of_subset (E := thetaSetRealLp p g) ?_
    (not_isSigmaPorous_thetaSetRealLp p hp g)
  intro f hf n hn
  rw [Lp.norm_def]
  have hcoe_sub : (⇑((realWeightedCompLp p α hα w hw_meas hw_pos hw_bdd ^ n) f -
      unitIntervalIndicatorLp p l) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦
        ((∏ k ∈ Finset.Icc 1 n, w ((α^[n - k]) t) : ℝ) : ℂ) * f ((α^[n]) t) -
          (unitIntervalSet l).indicator (fun _ ↦ (1 : ℂ)) t := by
    filter_upwards [Lp.coeFn_sub ((realWeightedCompLp p α hα w hw_meas hw_pos hw_bdd ^ n) f)
      (unitIntervalIndicatorLp p l),
      realWeightedCompLp_pow_coe_ae p α hα w hw_meas hw_pos hw_bdd n f,
      unitIntervalIndicatorLp_coe_ae p l] with t ht1 ht2 ht3
    rw [ht1, Pi.sub_apply, ht2, ht3]
  rw [eLpNorm_congr_ae hcoe_sub]
  let φ : ℝ → ℂ := fun t : ℝ ↦
    ((∏ k ∈ Finset.Icc 1 n, w ((α.symm^[k]) t) : ℝ) : ℂ) * f t -
      (unitIntervalSet l).indicator (fun _ ↦ (1 : ℂ)) ((α.symm^[n]) t)
  have hφ_meas : AEStronglyMeasurable φ volume := by
    refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable ?_).mul
      (Lp.aestronglyMeasurable f)).sub ?_
    · exact (Finset.measurable_prod (Finset.Icc 1 n) fun k _ ↦
        hw_meas.comp (α.symm.measurable.iterate k)).aestronglyMeasurable
    · exact ((measurable_const.indicator (measurableSet_unitIntervalSet l)).comp
        (α.symm.measurable.iterate n)).aestronglyMeasurable
  have hcomp : (fun t : ℝ ↦
      ((∏ k ∈ Finset.Icc 1 n, w ((α^[n - k]) t) : ℝ) : ℂ) * f ((α^[n]) t) -
        (unitIntervalSet l).indicator (fun _ ↦ (1 : ℂ)) t) = φ ∘ (α^[n]) := by
    ext t
    simp only [φ, Function.comp_apply, iterate_symm_iterate_cancel]
    congr 2
    refine congrArg (fun r : ℝ ↦ (r : ℂ)) (Finset.prod_congr rfl fun k hk ↦ ?_)
    rw [iterate_symm_comp_iterate_sub α (Finset.mem_Icc.mp hk).2]
  rw [hcomp, eLpNorm_comp_measurePreserving hφ_meas (hα.iterate n)]
  have hbf_meas : AEStronglyMeasurable
      ((unitIntervalSet l).indicator (fun t : ℝ ↦ (β : ℂ) * f t)) volume :=
    (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable f)).indicator
      (measurableSet_unitIntervalSet l)
  have hprod_nonneg (t : ℝ) : 0 ≤ ∏ k ∈ Finset.Icc 1 n, w ((α.symm^[k]) t) :=
    Finset.prod_nonneg fun k _ ↦ (hw_pos _).le
  have hle_eLp : eLpNorm ((unitIntervalSet l).indicator (fun t : ℝ ↦ (β : ℂ) * f t)) p volume ≤
      eLpNorm φ p volume := by
    refine eLpNorm_mono hbf_meas fun t ↦ ?_
    by_cases ht : t ∈ unitIntervalSet l
    · have hnot : (α.symm^[n]) t ∉ unitIntervalSet l := by
        intro hmem
        have him : t ∈ (α^[n]) '' unitIntervalSet l :=
          ⟨(α.symm^[n]) t, hmem, iterate_iterate_symm_cancel α n t⟩
        exact Set.disjoint_left.mp (hdisj n hn) him ht
      rw [Set.indicator_of_mem ht]
      dsimp only [φ]
      rw [Set.indicator_of_notMem hnot, sub_zero, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le,
        Real.norm_of_nonneg (hprod_nonneg t)]
      exact mul_le_mul_of_nonneg_right (hβ n hn t ht) (norm_nonneg _)
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _
  have hsmul_eq : (eLpNorm ((unitIntervalSet l).indicator
      (fun t : ℝ ↦ (β : ℂ) * f t)) p volume).toReal =
      β * (eLpNorm ((unitIntervalSet l).indicator (⇑f)) p volume).toReal := by
    have heq : (unitIntervalSet l).indicator (fun t : ℝ ↦ (β : ℂ) * f t) =
        (β : ℂ) • (unitIntervalSet l).indicator (⇑f) := by
      ext t
      by_cases ht : t ∈ unitIntervalSet l <;> simp [ht]
    rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm_ofReal hβ_pos.le]
  have hg_norm : (eLpNorm ((unitIntervalSet l).indicator (⇑g)) p volume).toReal = β⁻¹ := by
    have hcoe : (unitIntervalSet l).indicator (⇑g) =ᵐ[volume] g_fn :=
      hg_mem.coeFn_toLp.mono fun t ht ↦ by
        by_cases htl : t ∈ unitIntervalSet l
        · simp only [Set.indicator_of_mem htl]
          exact ht
        · simp only [g_fn, Set.indicator_of_notMem htl]
    rw [eLpNorm_congr_ae hcoe,
      eLpNorm_indicator_const (measurableSet_unitIntervalSet l).nullMeasurableSet hp0 hp]
    simp [hβ_pos.le]
  have hf_ge_g : β⁻¹ ≤ (eLpNorm ((unitIntervalSet l).indicator (⇑f)) p volume).toReal := by
    rw [← hg_norm]
    exact (mem_thetaSetRealLp_iff_toReal.mp hf) l
  have hfin : eLpNorm φ p volume ≠ ⊤ := by
    rw [← eLpNorm_comp_measurePreserving hφ_meas (hα.iterate n),
      ← hcomp, ← eLpNorm_congr_ae hcoe_sub]
    exact Lp.eLpNorm_ne_top _
  have h1 : β * (eLpNorm ((unitIntervalSet l).indicator (⇑f)) p volume).toReal ≤
      (eLpNorm φ p volume).toReal := by
    rw [← hsmul_eq]
    exact ENNReal.toReal_mono hfin hle_eLp
  have h2 : 1 ≤ β * (eLpNorm ((unitIntervalSet l).indicator (⇑f)) p volume).toReal := by
    have := mul_le_mul_of_nonneg_left hf_ge_g hβ_pos.le
    rwa [mul_inv_cancel₀ hβ_pos.ne'] at this
  exact h2.trans h1

/-- **Concluding Shift Theorem 2** (aperiodic form, lines 662–668): If $\alpha : \mathbb{R}
\simeq^m \mathbb{R}$ is measure-preserving and aperiodic (`IsAperiodicOnReal α`) and
$\prod_{k=1}^n (w \circ \alpha^{-k})(t) \ge \beta > 0$ for all $t \in [l, l+1]$ and $n \ge 1$,
then there exists $N > 0$ such that
$\{f \in L^p(\mathbb{R}, \tau) :
  \|T_{\alpha, w}^n(f) - \chi_{[l, l+1]}\|_p \ge 1 \text{ for all } n \ge N\}$
is not $\sigma$-porous in $L^p(\mathbb{R}, \tau)$. -/
theorem not_isSigmaPorous_realWeightedCompLp_sub_indicator_of_aperiodic (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (α : ℝ ≃ᵐ ℝ)
    (hα : MeasurePreserving α (volume : Measure ℝ) (volume : Measure ℝ))
    (haper : IsAperiodicOnReal α) (w : ℝ → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ t : ℝ, 0 < w t) (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M)
    (l : ℤ) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ unitIntervalSet l,
      β ≤ ∏ k ∈ Finset.Icc 1 n, w ((α.symm^[k]) t)) :
    ∃ N : ℕ, 0 < N ∧ ¬ IsSigmaPorous
      {f : Lp ℂ p (volume : Measure ℝ) |
        ∀ n ≥ N,
          1 ≤ ‖(realWeightedCompLp p α hα w hw_meas hw_pos hw_bdd ^ n) f -
            unitIntervalIndicatorLp p l‖} := by
  rcases haper (unitIntervalSet l) isCompact_Icc with ⟨N, hN_pos, hdisj⟩
  refine ⟨N, hN_pos, not_isSigmaPorous_realWeightedCompLp_sub_indicator p hp α hα w hw_meas hw_pos
    hw_bdd l hβ_pos hdisj fun n hn t ht ↦ hβ n (hN_pos.trans_le hn) t ht⟩

/-- **Concluding Shift Theorem 2** (unit-shift specialization $\alpha(t) = t + 1$, lines 662–668):
For $N \ge 2$ (so that $\alpha^n([l, l+1]) \cap [l, l+1] = \varnothing$ for all $n \ge N$) and
$\beta > 0$ with $\prod_{k=1}^n w(t - k) \ge \beta$ for all $t \in [l, l+1]$ and $n \ge N$,
the set
$\{f \in L^p(\mathbb{R}, \tau) :
  \|T_{\alpha, w}^n(f) - \chi_{[l, l+1]}\|_p \ge 1 \text{ for all } n \ge N\}$
is not $\sigma$-porous in $L^p(\mathbb{R}, \tau)$. -/
theorem not_isSigmaPorous_realWeightedShiftLp_sub_indicator (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℝ → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ t : ℝ, 0 < w t)
    (hw_bdd : ∃ M : ℝ, ∀ t : ℝ, w t ≤ M)
    (l : ℤ) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ n ≥ N, ∀ t ∈ unitIntervalSet l,
      β ≤ ∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ))) :
    ¬ IsSigmaPorous
      {f : Lp ℂ p (volume : Measure ℝ) |
        ∀ n ≥ N,
          1 ≤ ‖(realWeightedShiftLp p w hw_meas hw_pos hw_bdd ^ n) f -
            unitIntervalIndicatorLp p l‖} := by
  let α : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (1 : ℝ)
  have hα : MeasurePreserving α (volume : Measure ℝ) (volume : Measure ℝ) :=
    measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
  have hT_eq : realWeightedShiftLp p w hw_meas hw_pos hw_bdd =
      realWeightedCompLp p α hα w hw_meas hw_pos hw_bdd := by
    ext1 f
    rw [Lp.ext_iff]
    filter_upwards [realWeightedShiftLp_coe_ae p w hw_meas hw_pos hw_bdd f,
      realWeightedCompLp_coe_ae p α hα w hw_meas hw_pos hw_bdd f] with t ht1 ht2
    rw [ht1, ht2]
    rfl
  rw [hT_eq]
  have hα_iter : ∀ n : ℕ, ∀ t : ℝ, (α^[n]) t = t + (n : ℝ) := realShift_iterate
  have hα_symm_iter : ∀ k : ℕ, ∀ t : ℝ, (α.symm^[k]) t = t - (k : ℝ) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [Function.iterate_succ_apply', ih]
      change t - (k : ℝ) + -(1 : ℝ) = t - ((k + 1 : ℕ) : ℝ)
      push_cast
      ring
  refine not_isSigmaPorous_realWeightedCompLp_sub_indicator p hp α hα w hw_meas hw_pos hw_bdd l
    hβ_pos ?_ ?_
  · intro n hn
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hy
    rw [unitIntervalSet_def, mem_Icc] at hx hy
    rw [hα_iter] at hy
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN.trans hn
    linarith
  · intro n hn t ht
    have hprod : (∏ k ∈ Finset.Icc 1 n, w ((α.symm^[k]) t)) =
        ∏ k ∈ Finset.Icc 1 n, w (t - (k : ℝ)) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [hα_symm_iter]
    rw [hprod]
    exact hβ n hn t ht

end RealLineShifts

end Papers.arxiv_2301_02908
