module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoe Shapcott, "Approximating the
   distribution of the $L_q$-norm of a random point in a $d$-dimensional cube",
   arXiv:2312.05932, https://arxiv.org/abs/2312.05932. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Cube–$L_q$-ball intersection foundations and symmetry reduction

This module formalizes the foundational definitions, probability-space reductions, Euclidean
volume comparisons, and sub-unit non-convexity results for the intersection of the
$d$-dimensional cube $[-1, 1]^d$ and a centred $L_q$-ball of radius $r$.

## Main declarations

* `Papers.arxiv_2312_05932.lqNorm`, `lqNormPow`: the $L_q$-norm $\|x\|_q$ and its $q$-th power.
* `Papers.arxiv_2312_05932.lqBall`, `unitCube`, `cubeBallFraction`: the centred $L_q$-ball
  $\mathcal{B}_{d,q}(r)$, the cube $[-1, 1]^d$, and the covered cube fraction $C_{d,q,r}$.
* `Papers.arxiv_2312_05932.symmUniformMeasure`, `unitUniformMeasure`, `cubeMeasure`,
  `unitCubeMeasure`, `unitInfiniteMeasure`: canonical uniform probability measures on $[-1, 1]$,
  $[0, 1]$, their $d$-fold products, and the infinite product on $\mathbb{N} \to \mathbb{R}$.
* `Papers.arxiv_2312_05932.cubeBallFraction_eq_cubeMeasure`,
  `identDistrib_abs_symmUniformMeasure`, `cubeBallFraction_eq_unitCubeMeasure`,
  `cubeBallFraction_eq_unitInfiniteMeasure`: symmetry reduction from $[-1, 1]^d$ to $[0, 1]^d$ and
  to the prefix coordinates of an i.i.d. uniform sequence on $[0, 1]$.
* `Papers.arxiv_2312_05932.volume_lqBall_two`, `volume_cubeBallIntersection_lt_chatgpt`,
  `chatgptCltFormula`, `normalApproxFormula`, `chatgptCltFormula_ne_normalApproxFormula_at_zero`:
  exact Euclidean ball volume, over-counting of the cube intersection by $2^d V_{\mathrm{ball}}(r)$,
  and divergence of the heuristic CLT formula from the squared-norm CLT formula at $r = 0$.
* `Papers.arxiv_2312_05932.lqNorm_not_subadditive`, `lqBall_not_convex`: failure of the
  triangle inequality and ball convexity for $0 < q < 1$ in dimension $d \ge 2$.

## Source correspondence

* Notation (§1.1): `lqNorm`, `lqNormPow`, and basic norm/measurability/continuity lemmas.
* Theory & symmetry reduction (§2): `lqBall`, `unitCube`, `cubeBallFraction`,
  `cubeBallFraction_eq_cubeMeasure`, `identDistrib_abs_symmUniformMeasure`,
  `cubeBallFraction_eq_unitCubeMeasure`, `cubeBallFraction_eq_unitInfiniteMeasure`.
* ChatGPT comparison (§3): `volume_lqBall_two`, `volume_cubeBallIntersection_eq_lqBall_of_le_one`,
  `volume_cubeBallIntersection_lt_chatgpt`, `volume_cubeBallIntersection_le_two_pow`,
  `chatgptCltFormula`, `normalApproxFormula`, `chatgptCltFormula_ne_normalApproxFormula_at_zero`.
* Sub-unit exponent $0 < q < 1$ (§4.4): `lqNorm_not_subadditive`, `lqBall_not_convex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2312_05932

/-! ### §1.1 Notation: $L_q$-norm and its $q$-th power -/

/-- The $L_q$-norm $\|x\|_q = (\sum_{i=1}^d |x_i|^q)^{1/q}$ on $\mathbb{R}^d$. -/
def lqNorm (d : ℕ) (q : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, |x i| ^ q) ^ (1 / q)

/-- The $q$-th power $\|x\|_q^q = \sum_{i=1}^d |x_i|^q$ of the $L_q$-norm on $\mathbb{R}^d$. -/
def lqNormPow (d : ℕ) (q : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i| ^ q

theorem lqNorm_def (d : ℕ) (q : ℝ) (x : Fin d → ℝ) :
    lqNorm d q x = (∑ i : Fin d, |x i| ^ q) ^ (1 / q) :=
  rfl

theorem lqNormPow_def (d : ℕ) (q : ℝ) (x : Fin d → ℝ) :
    lqNormPow d q x = ∑ i : Fin d, |x i| ^ q :=
  rfl

theorem lqNorm_eq_lqNormPow_rpow (d : ℕ) (q : ℝ) (x : Fin d → ℝ) :
    lqNorm d q x = (lqNormPow d q x) ^ (1 / q) :=
  rfl

theorem lqNormPow_nonneg (d : ℕ) (q : ℝ) (x : Fin d → ℝ) :
    0 ≤ lqNormPow d q x :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

theorem lqNorm_nonneg (d : ℕ) (q : ℝ) (x : Fin d → ℝ) :
    0 ≤ lqNorm d q x :=
  Real.rpow_nonneg (lqNormPow_nonneg d q x) _

theorem lqNorm_rpow_eq {d : ℕ} {q : ℝ} (hq : 0 < q) (x : Fin d → ℝ) :
    (lqNorm d q x) ^ q = lqNormPow d q x := by
  rw [lqNorm_eq_lqNormPow_rpow, ← Real.rpow_mul (lqNormPow_nonneg d q x),
    one_div_mul_cancel hq.ne', Real.rpow_one]

theorem lqNorm_le_iff_lqNormPow_le {d : ℕ} {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    (x : Fin d → ℝ) :
    lqNorm d q x ≤ r ↔ lqNormPow d q x ≤ r ^ q := by
  rw [← lqNorm_rpow_eq hq x]
  exact (Real.rpow_le_rpow_iff (lqNorm_nonneg d q x) hr hq).symm

@[simp]
theorem lqNormPow_zero {d : ℕ} {q : ℝ} (hq : 0 < q) : lqNormPow d q 0 = 0 := by
  simp [lqNormPow, Real.zero_rpow hq.ne']

@[simp]
theorem lqNorm_zero {d : ℕ} {q : ℝ} (hq : 0 < q) : lqNorm d q 0 = 0 := by
  rw [lqNorm_eq_lqNormPow_rpow, lqNormPow_zero hq, one_div, Real.zero_rpow (inv_ne_zero hq.ne')]

@[simp]
theorem lqNormPow_neg (d : ℕ) (q : ℝ) (x : Fin d → ℝ) :
    lqNormPow d q (-x) = lqNormPow d q x := by
  simp [lqNormPow]

@[simp]
theorem lqNorm_neg (d : ℕ) (q : ℝ) (x : Fin d → ℝ) :
    lqNorm d q (-x) = lqNorm d q x := by
  simp [lqNorm_eq_lqNormPow_rpow]

theorem lqNormPow_smul (d : ℕ) (q : ℝ) (c : ℝ) (x : Fin d → ℝ) :
    lqNormPow d q (c • x) = |c| ^ q * lqNormPow d q x := by
  simp only [lqNormPow, Pi.smul_apply, smul_eq_mul, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg _), Finset.mul_sum]

theorem lqNorm_smul {d : ℕ} {q : ℝ} (hq : 0 < q) (c : ℝ) (x : Fin d → ℝ) :
    lqNorm d q (c • x) = |c| * lqNorm d q x := by
  rw [lqNorm_eq_lqNormPow_rpow, lqNormPow_smul,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _) (lqNormPow_nonneg d q x),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq.ne', Real.rpow_one]
  rfl

theorem lqNorm_two_eq_euclideanNorm (d : ℕ) (x : Fin d → ℝ) :
    lqNorm d 2 x = ‖WithLp.toLp 2 x‖ := by
  rw [lqNorm, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs]

theorem continuous_lqNormPow {d : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    Continuous (lqNormPow d q) := by
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr hq

theorem continuous_lqNorm {d : ℕ} {q : ℝ} (hq : 0 < q) :
    Continuous (lqNorm d q) :=
  (continuous_lqNormPow hq.le).rpow_const fun _ ↦ Or.inr (by positivity)

@[fun_prop]
theorem measurable_lqNormPow {d : ℕ} (q : ℝ) : Measurable (lqNormPow d q) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact ((measurable_pi_apply i).norm).pow_const q

@[fun_prop]
theorem measurable_lqNorm {d : ℕ} (q : ℝ) : Measurable (lqNorm d q) :=
  (measurable_lqNormPow q).pow_const (1 / q)

/-! ### §2 Theory and symmetry reduction -/

/-- The centred $L_q$-ball $\mathcal{B}_{d,q}(r) = \{x \in \mathbb{R}^d : \|x\|_q \le r\}$. -/
def lqBall (d : ℕ) (q r : ℝ) : Set (Fin d → ℝ) :=
  {x | lqNorm d q x ≤ r}

/-- The $d$-dimensional symmetric unit cube $[-1, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

/-- The fraction $C_{d,q,r} = \mathrm{vol}([-1, 1]^d \cap \mathcal{B}_{d,q}(r)) / 2^d$ of the
cube covered by the centred $L_q$-ball of radius $r$. -/
def cubeBallFraction (d : ℕ) (q r : ℝ) : ℝ :=
  (volume (unitCube d ∩ lqBall d q r)).toReal / (2 : ℝ) ^ d

theorem lqBall_def (d : ℕ) (q r : ℝ) : lqBall d q r = {x | lqNorm d q x ≤ r} := rfl

@[simp]
theorem mem_lqBall_iff (d : ℕ) (q r : ℝ) (x : Fin d → ℝ) :
    x ∈ lqBall d q r ↔ lqNorm d q x ≤ r :=
  Iff.rfl

theorem unitCube_def (d : ℕ) :
    unitCube d = Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := rfl

@[simp]
theorem mem_unitCube_iff (d : ℕ) (x : Fin d → ℝ) :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  simp [unitCube, Pi.le_def, forall_and]

theorem cubeBallFraction_def (d : ℕ) (q r : ℝ) :
    cubeBallFraction d q r = (volume (unitCube d ∩ lqBall d q r)).toReal / (2 : ℝ) ^ d :=
  rfl

theorem measurableSet_lqBall {d : ℕ} (q r : ℝ) : MeasurableSet (lqBall d q r) :=
  measurableSet_le (measurable_lqNorm q) measurable_const

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
  rw [unitCube, volume_pi_pi]
  have hlen : volume (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
    rw [Real.volume_Icc]
    norm_num
  simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow zero_le_two]

theorem cubeBallFraction_nonneg (d : ℕ) (q r : ℝ) : 0 ≤ cubeBallFraction d q r := by
  unfold cubeBallFraction
  positivity

theorem cubeBallFraction_le_one (d : ℕ) (q r : ℝ) : cubeBallFraction d q r ≤ 1 := by
  unfold cubeBallFraction
  rw [div_le_one (by positivity)]
  have hle : volume (unitCube d ∩ lqBall d q r) ≤ volume (unitCube d) :=
    measure_mono Set.inter_subset_left
  rw [volume_unitCube] at hle
  calc
    (volume (unitCube d ∩ lqBall d q r)).toReal
        ≤ (ENNReal.ofReal ((2 : ℝ) ^ d)).toReal :=
      ENNReal.toReal_mono (by simp) hle
    _ = (2 : ℝ) ^ d := ENNReal.toReal_ofReal (by positivity)

/-- The uniform probability measure on $[-1, 1]$ (carried on `Set.Ioc (-1) 1`). -/
def symmUniformMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-1) 1

/-- The standard uniform probability measure on $[0, 1]$ (carried on `Set.Ioc 0 1`). -/
def unitUniformMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 1

/-- The uniform probability measure on the $d$-dimensional cube $[-1, 1]^d$. -/
def cubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ symmUniformMeasure

/-- The uniform probability measure on the $d$-dimensional unit cube $[0, 1]^d$. -/
def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ unitUniformMeasure

/-- The infinite product of standard uniform probability measures on $[0, 1]$, giving an i.i.d.
sequence `(z i)` on `ℕ → ℝ`. -/
def unitInfiniteMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure

theorem symmUniformMeasure_def :
    symmUniformMeasure = TauCeti.Probability.uniformMeasure (-1) 1 := rfl

theorem unitUniformMeasure_def :
    unitUniformMeasure = TauCeti.Probability.uniformMeasure 0 1 := rfl

theorem cubeMeasure_def (d : ℕ) :
    cubeMeasure d = Measure.pi fun _ : Fin d ↦ symmUniformMeasure := rfl

theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = Measure.pi fun _ : Fin d ↦ unitUniformMeasure := rfl

theorem unitInfiniteMeasure_def :
    unitInfiniteMeasure = Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure := rfl

instance instIsProbabilityMeasureSymmUniformMeasure :
    IsProbabilityMeasure symmUniformMeasure :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

instance instIsProbabilityMeasureUnitUniformMeasure :
    IsProbabilityMeasure unitUniformMeasure :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one

instance instIsProbabilityMeasureCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (cubeMeasure d) := by
  unfold cubeMeasure
  infer_instance

instance instIsProbabilityMeasureUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  unfold unitCubeMeasure
  infer_instance

instance instIsProbabilityMeasureUnitInfiniteMeasure :
    IsProbabilityMeasure unitInfiniteMeasure := by
  unfold unitInfiniteMeasure
  infer_instance

theorem measurePreserving_eval_unitInfiniteMeasure (i : ℕ) :
    MeasurePreserving (Function.eval i) unitInfiniteMeasure unitUniformMeasure :=
  measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unitUniformMeasure) i

theorem iIndepFun_eval_unitInfiniteMeasure :
    iIndepFun (fun i (z : ℕ → ℝ) ↦ z i) unitInfiniteMeasure :=
  TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ unitUniformMeasure)

theorem cubeMeasure_eq_smul_volume_restrict (d : ℕ) :
    cubeMeasure d = (ENNReal.ofReal ((2 : ℝ) ^ d))⁻¹ • volume.restrict (unitCube d) := by
  have hIoc :
      cubeMeasure d =
        (ENNReal.ofReal ((2 : ℝ) ^ d))⁻¹ •
          volume.restrict (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (-1 : ℝ) 1) := by
    rw [cubeMeasure]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (MeasurableSet.univ_pi hs),
      ← Set.pi_inter_distrib,
      volume_pi_pi (fun i : Fin d ↦ s i ∩ Set.Ioc (-1 : ℝ) 1)]
    have hsymm (i : Fin d) :
        symmUniformMeasure (s i) = (ENNReal.ofReal 2)⁻¹ * volume (s i ∩ Set.Ioc (-1) 1) := by
      rw [symmUniformMeasure, TauCeti.Probability.uniformMeasure_apply]
      norm_num
    simp_rw [hsymm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.inv_pow, ← ENNReal.ofReal_pow zero_le_two]
  have hae : (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (-1 : ℝ) 1) =ᵐ[volume] unitCube d := by
    rw [unitCube, Set.pi_univ_Icc]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  rw [hIoc, Measure.restrict_congr_set hae]

theorem cubeBallFraction_eq_cubeMeasure (d : ℕ) (q r : ℝ) :
    cubeBallFraction d q r = (cubeMeasure d).real {x | lqNorm d q x ≤ r} := by
  change cubeBallFraction d q r = (cubeMeasure d).real (lqBall d q r)
  rw [cubeBallFraction, Measure.real, cubeMeasure_eq_smul_volume_restrict, smul_apply,
    smul_eq_mul, Measure.restrict_apply (measurableSet_lqBall q r), Set.inter_comm]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    inv_mul_eq_div]

theorem cubeBallFraction_eq_cubeMeasure_pow {d : ℕ} {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) :
    cubeBallFraction d q r = (cubeMeasure d).real {x | lqNormPow d q x ≤ r ^ q} := by
  rw [cubeBallFraction_eq_cubeMeasure]
  congr 1
  ext x
  exact lqNorm_le_iff_lqNormPow_le hq hr x

private theorem map_abs_symmUniformMeasure :
    symmUniformMeasure.map (fun t : ℝ ↦ |t|) = unitUniformMeasure := by
  ext s hs
  rw [Measure.map_apply continuous_abs.measurable hs, symmUniformMeasure, unitUniformMeasure,
    TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  have htwo : (1 : ℝ) - (-1) = 2 := by norm_num
  have hone : (1 : ℝ) - 0 = 1 := by norm_num
  rw [htwo, hone, ENNReal.ofReal_one, inv_one, one_mul]
  have hR_ae : (s ∩ Set.Ioc 0 1) =ᵐ[volume] (s ∩ Set.Ioo 0 1) :=
    ae_eq_set_inter .rfl Ioo_ae_eq_Ioc.symm
  have hL_ae :
      ((fun t : ℝ ↦ |t|) ⁻¹' s ∩ Set.Ioc (-1) 1) =ᵐ[volume]
        ((fun t : ℝ ↦ |t|) ⁻¹' s ∩ Set.Ioo (-1) 0 ∪
          (fun t : ℝ ↦ |t|) ⁻¹' s ∩ Set.Ioo 0 1) := by
    rw [← Set.inter_union_distrib_left]
    refine ae_eq_set_inter .rfl ?_
    have hdiff1 : volume (Set.Ioc (-1 : ℝ) 1 \ (Set.Ioo (-1) 0 ∪ Set.Ioo 0 1)) = 0 := by
      refine measure_mono_null (t := ({0, 1} : Set ℝ)) ?_ ((Set.toFinite _).measure_zero _)
      rintro t ⟨⟨ht1, ht2⟩, ht3⟩
      by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact ht3 (Or.inl ⟨ht1, hlt⟩)
      · exact hne.1 rfl
      · exact ht3 (Or.inr ⟨hgt, ht2.lt_of_ne hne.2⟩)
    have hdiff2 : volume ((Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1) \ Set.Ioc (-1) 1) = 0 := by
      have hsub : Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 ⊆ Set.Ioc (-1) 1 :=
        Set.union_subset (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩)
          (fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩)
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    exact MeasureTheory.ae_eq_set.mpr ⟨hdiff1, hdiff2⟩
  have hpos_eq : (fun t : ℝ ↦ |t|) ⁻¹' s ∩ Set.Ioo 0 1 = s ∩ Set.Ioo 0 1 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨ht, h0, h1⟩ ↦ ⟨by rwa [abs_of_pos h0] at ht, h0, h1⟩,
      fun ⟨ht, h0, h1⟩ ↦ ⟨by rwa [abs_of_pos h0], h0, h1⟩⟩
  have hneg_eq :
      (fun t : ℝ ↦ |t|) ⁻¹' s ∩ Set.Ioo (-1) 0 = (fun t : ℝ ↦ -t) ⁻¹' (s ∩ Set.Ioo 0 1) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨ht, h1, h0⟩
      rw [abs_of_neg h0] at ht
      exact ⟨ht, by linarith, by linarith⟩
    · rintro ⟨ht, h1, h0⟩
      have hlt : t < 0 := by linarith
      rw [← abs_of_neg hlt] at ht
      exact ⟨ht, by linarith, hlt⟩
  have hdisj :
      Disjoint ((fun t : ℝ ↦ |t|) ⁻¹' s ∩ Set.Ioo (-1) 0)
        ((fun t : ℝ ↦ |t|) ⁻¹' s ∩ Set.Ioo 0 1) :=
    disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2.2.1.le h1.2.2
  have hmeas_pos : MeasurableSet (s ∩ Set.Ioo (0 : ℝ) 1) := hs.inter measurableSet_Ioo
  have hneg_vol : volume ((fun t : ℝ ↦ -t) ⁻¹' (s ∩ Set.Ioo 0 1)) = volume (s ∩ Set.Ioo 0 1) := by
    rw [← Measure.map_apply measurable_neg hmeas_pos, Measure.map_neg_eq_self]
  rw [measure_congr hL_ae, measure_union hdisj (by rw [hpos_eq]; exact hmeas_pos),
    hpos_eq, hneg_eq, hneg_vol, ← two_mul, ← measure_congr hR_ae, ← ENNReal.ofReal_ofNat,
    ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem identDistrib_abs_symmUniformMeasure :
    IdentDistrib (fun t : ℝ ↦ |t|) id symmUniformMeasure unitUniformMeasure where
  aemeasurable_fst := continuous_abs.measurable.aemeasurable
  aemeasurable_snd := measurable_id.aemeasurable
  map_eq := by
    rw [Measure.map_id, map_abs_symmUniformMeasure]

private theorem map_abs_cubeMeasure (d : ℕ) :
    (cubeMeasure d).map (fun x (i : Fin d) ↦ |x i|) = unitCubeMeasure d := by
  have hmap : ∀ i : Fin d,
      SigmaFinite (symmUniformMeasure.map (fun t : ℝ ↦ |t|)) := by
    intro _
    rw [map_abs_symmUniformMeasure]
    infer_instance
  rw [cubeMeasure, Measure.pi_map_pi (fun _ ↦ continuous_abs.measurable.aemeasurable)]
  simp_rw [map_abs_symmUniformMeasure]
  rfl

private theorem ae_nonneg_unitCubeMeasure (d : ℕ) :
    ∀ᵐ z ∂unitCubeMeasure d, ∀ i : Fin d, 0 ≤ z i := by
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (unitCubeMeasure d) unitUniformMeasure :=
    measurePreserving_eval (fun _ : Fin d ↦ unitUniformMeasure) i
  exact hmp.quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ h.1.le)

theorem cubeBallFraction_eq_unitCubeMeasure {d : ℕ} {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) :
    cubeBallFraction d q r =
      (unitCubeMeasure d).real {z : Fin d → ℝ | ∑ i : Fin d, (z i) ^ q ≤ r ^ q} := by
  rw [cubeBallFraction_eq_cubeMeasure_pow hq hr]
  have hpre :
      {x : Fin d → ℝ | lqNormPow d q x ≤ r ^ q} =
        (fun x (i : Fin d) ↦ |x i|) ⁻¹'
          {z : Fin d → ℝ | ∑ i : Fin d, |z i| ^ q ≤ r ^ q} := by
    ext x
    simp [lqNormPow]
  have hmeas_map : Measurable (fun (x : Fin d → ℝ) (i : Fin d) ↦ |x i|) :=
    measurable_pi_iff.2 fun i ↦ continuous_abs.measurable.comp (measurable_pi_apply i)
  have hmeas_set : MeasurableSet {z : Fin d → ℝ | ∑ i : Fin d, |z i| ^ q ≤ r ^ q} :=
    measurableSet_le (measurable_lqNormPow q) measurable_const
  rw [hpre, ← map_measureReal_apply hmeas_map hmeas_set, map_abs_cubeMeasure]
  refine measureReal_congr ?_
  filter_upwards [ae_nonneg_unitCubeMeasure d] with z hz
  have hsum : (∑ i : Fin d, |z i| ^ q) = ∑ i : Fin d, (z i) ^ q :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hz i)]
  rw [hsum]

theorem cubeBallFraction_eq_unitInfiniteMeasure {d : ℕ} {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) :
    cubeBallFraction d q r =
      unitInfiniteMeasure.real {z : ℕ → ℝ | ∑ i ∈ Finset.range d, (z i) ^ q ≤ r ^ q} := by
  rw [cubeBallFraction_eq_unitCubeMeasure hq hr]
  let proj : (ℕ → ℝ) → (Fin d → ℝ) := fun z i ↦ z i.val
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.val
  have hmap : unitInfiniteMeasure.map proj = unitCubeMeasure d := by
    rw [unitInfiniteMeasure, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]
    rfl
  have hset_meas : MeasurableSet {z : Fin d → ℝ | ∑ i : Fin d, (z i) ^ q ≤ r ^ q} :=
    measurableSet_le
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const q)
      measurable_const
  rw [← hmap, map_measureReal_apply hproj_meas hset_meas]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, proj]
  rw [Finset.sum_range]

/-! ### §3 ChatGPT comparisons -/

theorem volume_lqBall_two {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    volume (lqBall d 2 r) =
      ENNReal.ofReal (r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin d)
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' Metric.closedBall 0 r = lqBall d 2 r := by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right, lqNorm_two_eq_euclideanNorm]
  rw [← hpre, hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]

theorem cubeBallIntersection_eq_lqBall_of_le_one {d : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitCube d ∩ lqBall d 2 r = lqBall d 2 r := by
  refine Set.inter_eq_right.2 fun x hx ↦ ?_
  rw [mem_lqBall_iff, lqNorm_le_iff_lqNormPow_le (by norm_num) hr0] at hx
  rw [mem_unitCube_iff]
  intro i
  have hcoord : |x i| ^ (2 : ℝ) ≤ 1 := by
    calc
      |x i| ^ (2 : ℝ) ≤ ∑ j : Fin d, |x j| ^ (2 : ℝ) :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) _)
          (Finset.mem_univ i)
      _ = lqNormPow d 2 x := rfl
      _ ≤ r ^ (2 : ℝ) := hx
      _ ≤ 1 ^ (2 : ℝ) := Real.rpow_le_rpow hr0 hr1 (by norm_num)
      _ = 1 := Real.one_rpow 2
  have habs : |x i| ≤ 1 := by
    rw [← sq_le_one_iff₀ (abs_nonneg (x i))]
    simpa [Real.rpow_two] using hcoord
  exact abs_le.mp habs

theorem volume_cubeBallIntersection_eq_lqBall_of_le_one {d : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    volume (unitCube d ∩ lqBall d 2 r) = volume (lqBall d 2 r) := by
  rw [cubeBallIntersection_eq_lqBall_of_le_one hr0 hr1]

theorem volume_cubeBallIntersection_lt_chatgpt {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    volume (unitCube d ∩ lqBall d 2 r) <
      ENNReal.ofReal (2 ^ d * (r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)))) := by
  have hle : volume (unitCube d ∩ lqBall d 2 r) ≤ volume (lqBall d 2 r) :=
    measure_mono Set.inter_subset_right
  rw [volume_lqBall_two hd hr.le] at hle
  refine hle.trans_lt ?_
  have hpos : 0 < r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    positivity
  have h2 : (1 : ℝ) < 2 ^ d := one_lt_pow₀ one_lt_two (by omega)
  have hlt :
      r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) <
        2 ^ d * (r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) :=
    lt_mul_of_one_lt_left hpos h2
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt

theorem volume_cubeBallIntersection_le_two_pow (d : ℕ) (r : ℝ) :
    volume (unitCube d ∩ lqBall d 2 r) ≤ ENNReal.ofReal (2 ^ d) := by
  exact (measure_mono Set.inter_subset_left).trans_eq (volume_unitCube d)

/-- ChatGPT's heuristic CLT formula $\Phi(r \sqrt{d} / \sqrt{2})$ for $C_{d,2,r}$. -/
def chatgptCltFormula (d : ℕ) (r : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (r * √(d : ℝ) / √2)

/-- The CLT-based normal approximation formula for $C_{d,q,r}$ derived from $\sum_{i=1}^d z_i^q$. -/
def normalApproxFormula (d : ℕ) (q r : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (√(2 * q + 1) * ((q + 1) * r ^ q - (d : ℝ)) / (q * √(d : ℝ)))

theorem chatgptCltFormula_def (d : ℕ) (r : ℝ) :
    chatgptCltFormula d r = cdf (gaussianReal 0 1) (r * √(d : ℝ) / √2) := rfl

theorem normalApproxFormula_def (d : ℕ) (q r : ℝ) :
    normalApproxFormula d q r =
      cdf (gaussianReal 0 1) (√(2 * q + 1) * ((q + 1) * r ^ q - (d : ℝ)) / (q * √(d : ℝ))) :=
  rfl

theorem normalApproxFormula_nonneg (d : ℕ) (q r : ℝ) : 0 ≤ normalApproxFormula d q r :=
  cdf_nonneg _ _

theorem normalApproxFormula_le_one (d : ℕ) (q r : ℝ) : normalApproxFormula d q r ≤ 1 :=
  cdf_le_one _ _

theorem chatgptCltFormula_at_zero (d : ℕ) :
    chatgptCltFormula d 0 = 1 / 2 := by
  simp [chatgptCltFormula, TauCeti.Probability.cdf_gaussianReal_self]

theorem normalApproxFormula_two_at_zero_lt_half {d : ℕ} (hd : 1 ≤ d) :
    normalApproxFormula d 2 0 < 1 / 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have harg :
      √(2 * 2 + 1) * ((2 + 1) * (0 : ℝ) ^ (2 : ℝ) - (d : ℝ)) / (2 * √(d : ℝ)) < 0 := by
    rw [Real.zero_rpow two_ne_zero]
    have hnum : √(2 * 2 + 1) * ((2 + 1) * 0 - (d : ℝ)) < 0 := by
      have : (2 + 1) * (0 : ℝ) - (d : ℝ) = -(d : ℝ) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (by norm_num)) (neg_neg_of_pos hd_pos)
    exact div_neg_of_neg_of_pos hnum (by positivity)
  rw [normalApproxFormula, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero harg

theorem chatgptCltFormula_ne_normalApproxFormula_at_zero {d : ℕ} (hd : 1 ≤ d) :
    chatgptCltFormula d 0 ≠ normalApproxFormula d 2 0 := by
  rw [chatgptCltFormula_at_zero]
  exact (normalApproxFormula_two_at_zero_lt_half hd).ne'

/-! ### §4.4 Sub-unit exponents $0 < q < 1$: failure of subadditivity and convexity -/

private theorem lqNormPow_single_add_single {d : ℕ} {i0 i1 : Fin d} (hne : i0 ≠ i1)
    {q : ℝ} (hq0 : 0 < q) :
    lqNormPow d q (Pi.single (M := fun _ ↦ ℝ) i0 1 + Pi.single (M := fun _ ↦ ℝ) i1 1) = 2 := by
  let v : Fin d → ℝ := Pi.single i0 1 + Pi.single i1 1
  change lqNormPow d q v = 2
  rw [lqNormPow]
  have hsum :
      (∑ j : Fin d, |v j| ^ q) =
        |v i0| ^ q + |v i1| ^ q +
          ∑ j ∈ (Finset.univ.erase i0).erase i1, |v j| ^ q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i1⟩)]
    ring
  have h0 : |v i0| ^ q = 1 := by simp [v, Pi.single_eq_of_ne hne]
  have h1 : |v i1| ^ q = 1 := by simp [v, Pi.single_eq_of_ne hne.symm]
  have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, |v j| ^ q = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ i1 := (Finset.mem_erase.1 hj).1
    have hj0 : j ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    simp [v, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1, Real.zero_rpow hq0.ne']
  rw [hsum, h0, h1, hrest, add_zero]
  norm_num

theorem lqNorm_not_subadditive {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ x y : Fin d → ℝ, lqNorm d q x + lqNorm d q y < lqNorm d q (x + y) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let x : Fin d → ℝ := Pi.single i0 1
  let y : Fin d → ℝ := Pi.single i1 1
  refine ⟨x, y, ?_⟩
  have hx : lqNorm d q x = 1 := by
    have hpow : lqNormPow d q x = 1 := by
      rw [lqNormPow, Finset.sum_eq_single i0]
      · simp [x]
      · intro j _ hj
        simp [x, Pi.single_eq_of_ne hj, Real.zero_rpow hq0.ne']
      · simp
    rw [lqNorm_eq_lqNormPow_rpow, hpow, Real.one_rpow]
  have hy : lqNorm d q y = 1 := by
    have hpow : lqNormPow d q y = 1 := by
      rw [lqNormPow, Finset.sum_eq_single i1]
      · simp [y]
      · intro j _ hj
        simp [y, Pi.single_eq_of_ne hj, Real.zero_rpow hq0.ne']
      · simp
    rw [lqNorm_eq_lqNormPow_rpow, hpow, Real.one_rpow]
  rw [hx, hy, lqNorm_eq_lqNormPow_rpow, lqNormPow_single_add_single hne hq0]
  have h1q : (1 : ℝ) < 1 / q := one_lt_one_div hq0 hq1
  have hpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1q
  rw [Real.rpow_one] at hpow
  linarith

theorem lqBall_not_convex {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {r : ℝ} (hr : 0 < r) :
    ¬ Convex ℝ (lqBall d q r) := by
  intro hconv
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let x : Fin d → ℝ := Pi.single i0 r
  let y : Fin d → ℝ := Pi.single i1 r
  have hx_mem : x ∈ lqBall d q r := by
    rw [mem_lqBall_iff, lqNorm_le_iff_lqNormPow_le hq0 hr.le]
    rw [lqNormPow, Finset.sum_eq_single i0]
    · simp [x, abs_of_pos hr]
    · intro j _ hj
      simp [x, Pi.single_eq_of_ne hj, Real.zero_rpow hq0.ne']
    · simp
  have hy_mem : y ∈ lqBall d q r := by
    rw [mem_lqBall_iff, lqNorm_le_iff_lqNormPow_le hq0 hr.le]
    rw [lqNormPow, Finset.sum_eq_single i1]
    · simp [y, abs_of_pos hr]
    · intro j _ hj
      simp [y, Pi.single_eq_of_ne hj, Real.zero_rpow hq0.ne']
    · simp
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ lqBall d q r :=
    hconv hx_mem hy_mem (by norm_num) (by norm_num) (by norm_num)
  rw [mem_lqBall_iff] at hmid
  let v : Fin d → ℝ := Pi.single i0 1 + Pi.single i1 1
  have hmid_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (r / 2) • v := by
    ext j
    simp only [x, y, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj0 : j = i0
    · subst hj0; simp [Pi.single_eq_of_ne hne]; ring
    · by_cases hj1 : j = i1
      · subst hj1; simp [Pi.single_eq_of_ne hne.symm]; ring
      · simp [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1]
  have hnorm_sum : lqNorm d q v = (2 : ℝ) ^ (1 / q) := by
    rw [lqNorm_eq_lqNormPow_rpow, lqNormPow_single_add_single hne hq0]
  rw [hmid_eq, lqNorm_smul hq0, abs_of_pos (by positivity), hnorm_sum] at hmid
  have h1q : (1 : ℝ) < 1 / q := one_lt_one_div hq0 hq1
  have h2pow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1q
  rw [Real.rpow_one] at h2pow
  have hgt : r < (r / 2) * (2 : ℝ) ^ (1 / q) := by
    calc
      r = (r / 2) * 2 := by ring
      _ < (r / 2) * (2 : ℝ) ^ (1 / q) := mul_lt_mul_of_pos_left h2pow (by positivity)
  linarith

end Papers.arxiv_2312_05932
