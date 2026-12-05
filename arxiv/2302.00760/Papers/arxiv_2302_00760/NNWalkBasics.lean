module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.WalkMeasures
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Nearest-Neighbor Random Walks on `ℤ` and Berry–Esseen Estimates

Defines single-step increment distributions `nnStepPMF`, trajectory measures `nnWalkMeasure` for
arbitrary (possibly biased and lazy) nearest-neighbor random walks on `ℤ`, establishes i.i.d.
partial-sum representation `infinitePi_nnStep_map_walk`, computes moments, and packages a uniform
Berry–Esseen Gaussian approximation `infinitePi_real_berry_esseen`.

## Main declarations

* `Papers.arxiv_2302_00760.nnStepPMF`, `Papers.arxiv_2302_00760.nnStepPMF_apply`,
  `Papers.arxiv_2302_00760.nnStepPMF_real_singleton`,
  `Papers.arxiv_2302_00760.nnStepPMF_toMeasure_eq`,
  `Papers.arxiv_2302_00760.integral_nnStepPMF`,
  `Papers.arxiv_2302_00760.nnStep_ae_mem`,
  `Papers.arxiv_2302_00760.nnStep_real_moments`.
* `Papers.arxiv_2302_00760.nnWalkMeasure`, `Papers.arxiv_2302_00760.nnWalkMeasure_def`,
  `Papers.arxiv_2302_00760.infinitePi_nnStep_map_walk`.
* `Papers.arxiv_2302_00760.infinitePi_real_berry_esseen`,
  `Papers.arxiv_2302_00760.gaussian_Ioc_pos`.

## Source correspondence

* `permuted-RW-20.tex` Section 5.2 (lines 765–812).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_00760

section NearestNeighborWalk

private lemma sum_nnStepPMF (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) :
    ∑ k ∈ ({-1, 0, 1} : Finset ℤ), (if k = -1 then ENNReal.ofReal p_neg else
      if k = 0 then ENNReal.ofReal p_zero else if k = 1 then ENNReal.ofReal p_pos else 0) = 1 := by
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
  simp only [ite_true, show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide,
    show (1 : ℤ) ≠ 0 by decide, ite_false]
  rw [← ENNReal.ofReal_add hzero hpos, ← ENNReal.ofReal_add hneg (add_nonneg hzero hpos),
    ← add_assoc, hsum, ENNReal.ofReal_one]

/-- Single-step increment distribution on `ℤ` for a nearest-neighbor random walk with step
probabilities `p_neg` (left, `-1`), `p_zero` (stay, `0`), and `p_pos` (right, `+1`). -/
noncomputable def nnStepPMF (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) : PMF ℤ :=
  PMF.ofFinset
    (fun k : ℤ ↦ if k = -1 then ENNReal.ofReal p_neg
      else if k = 0 then ENNReal.ofReal p_zero else if k = 1 then ENNReal.ofReal p_pos else 0)
    ({-1, 0, 1} : Finset ℤ) (sum_nnStepPMF p_neg p_zero p_pos hneg hzero hpos hsum)
    (fun _ hk ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk])

@[simp]
theorem nnStepPMF_apply (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (k : ℤ) :
    nnStepPMF p_neg p_zero p_pos hneg hzero hpos hsum k =
      if k = -1 then ENNReal.ofReal p_neg
      else if k = 0 then ENNReal.ofReal p_zero else if k = 1 then ENNReal.ofReal p_pos else 0 := by
  rw [nnStepPMF, PMF.ofFinset_apply]

theorem nnStepPMF_real_singleton (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (k : ℤ) :
    (nnStepPMF p_neg p_zero p_pos hneg hzero hpos hsum).toMeasure.real {k} =
      if k = -1 then p_neg else if k = 0 then p_zero else if k = 1 then p_pos else 0 := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), nnStepPMF_apply]
  split_ifs <;> simp [ENNReal.toReal_ofReal, hneg, hzero, hpos]

/-- Trajectory measure on `ℕ → ℤ` of a time-homogeneous nearest-neighbor random walk started at
`x₀` with step probabilities `(p_neg, p_zero, p_pos)`. -/
noncomputable def nnWalkMeasure (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) : Measure (ℕ → ℤ) :=
  inhomogWalkMeasure
    (fun _ z ↦ (nnStepPMF p_neg p_zero p_pos hneg hzero hpos hsum).map (z + ·)) x₀

theorem nnWalkMeasure_def (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) :
    nnWalkMeasure p_neg p_zero p_pos hneg hzero hpos hsum x₀ = inhomogWalkMeasure
      (fun _ z ↦ (nnStepPMF p_neg p_zero p_pos hneg hzero hpos hsum).map (z + ·)) x₀ := by
  rw [nnWalkMeasure]

scoped instance instIsProbabilityMeasureNnWalkMeasure (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) :
    IsProbabilityMeasure (nnWalkMeasure p_neg p_zero p_pos hneg hzero hpos hsum x₀) := by
  rw [nnWalkMeasure_def]; infer_instance

private def frestrictSuccEquiv (n : ℕ) : (Finset.Iic (n + 1) → ℤ) ≃ᵐ ((Finset.Iic n → ℤ) × ℤ) where
  toFun y := (fun i ↦ y ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩,
    y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
  invFun p i := if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
  left_inv y := by
    ext i; dsimp; split_ifs with h
    · rfl
    · have hi := Finset.mem_Iic.mp i.2
      rw [show i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ from Subtype.ext (by dsimp; omega)]
  right_inv p := by ext i <;> [simp [Finset.mem_Iic.mp i.2]; (dsimp; rw [dite_eq_right]; omega)]
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

theorem eq_inhomogWalkMeasure_of_iIndepFun_steps {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (stepPMF : PMF ℤ) (x₀ : ℤ)
    {step : ℕ → Ω → ℤ} (hm : ∀ t, Measurable (step t)) (hind : iIndepFun step P)
    (hlaw : ∀ t, P.map (step t) = stepPMF.toMeasure) :
    let X : Ω → ℕ → ℤ := fun ω t ↦ x₀ + ∑ j ∈ Finset.range t, step j ω
    Measurable X ∧ P.map X = inhomogWalkMeasure (fun _ z ↦ stepPMF.map (z + ·)) x₀ := by
  intro X; let μ₀ := inhomogWalkMeasure (fun _ z ↦ stepPMF.map (z + ·)) x₀
  have hX : Measurable X := Measurable.of_eval fun _ ↦
    measurable_const.add (Finset.measurable_sum _ fun j _ ↦ hm j)
  refine ⟨hX, eq_inhomogWalkMeasure_of_map_frestrictLe fun n ↦ ?_⟩
  rw [Measure.map_map (Preorder.measurable_frestrictLe n) hX]
  induction n with
  | zero =>
    let e0 := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℤ)
    have hdef : ((default : Finset.Iic 0) : ℕ) = 0 := congrArg Subtype.val
      (Subsingleton.elim (default : Finset.Iic 0) ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
    have hL : (P.map (Preorder.frestrictLe 0 ∘ X)).map e0 = Measure.dirac x₀ := by
      rw [Measure.map_map e0.measurable ((Preorder.measurable_frestrictLe 0).comp hX),
        show ⇑e0 ∘ (Preorder.frestrictLe 0 ∘ X) = fun _ ↦ x₀ from
          funext fun _ ↦ by simp [e0, Preorder.frestrictLe, hdef, X],
        Measure.map_const, measure_univ, one_smul]
    have hR : (μ₀.map (Preorder.frestrictLe 0)).map e0 = Measure.dirac x₀ := by
      rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
        show ⇑e0 ∘ Preorder.frestrictLe 0 = fun x : ℕ → ℤ ↦ x 0 from
          funext fun _ ↦ by simp [e0, Preorder.frestrictLe, hdef],
        map_eval_inhomogWalkMeasure, inhomogDist_zero, PMF.toMeasure_pure]
    simpa [Measure.map_map, e0.measurable, e0.symm.measurable] using
      congrArg (Measure.map e0.symm) (hL.trans hR.symm)
  | succ n ih =>
    let e := frestrictSuccEquiv n
    let Φ : (Finset.Iic n → ℤ) × ℤ → (Finset.Iic n → ℤ) × ℤ :=
      fun p ↦ (p.1, p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ + p.2)
    let κ := (ProbabilityTheory.Kernel.ofPMF (fun z ↦ stepPMF.map (z + ·))).comap
      (fun y : Finset.Iic n → ℤ ↦ y ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
    let gL : ((j : Finset.range n) → ℤ) → (Finset.Iic n → ℤ) := fun f i ↦
      x₀ + ∑ k ∈ Finset.range i.1, if hk : k ∈ Finset.range n then f ⟨k, hk⟩ else 0
    have hind_pair : IndepFun (Preorder.frestrictLe n ∘ X) (step n) P :=
      ((hind.indepFun_finset (Finset.range n) {n} (by simp) hm).comp
        (measurable_of_countable gL) (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)).congr
        (ae_of_all _ fun ω ↦ by
          ext i; simp only [Function.comp_apply, gL, Preorder.frestrictLe, X]; congr 1
          exact Finset.sum_congr rfl fun k hk ↦ by
            simp [Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le
              (Finset.mem_Iic.mp i.2))])
        (ae_of_all _ fun _ ↦ rfl)
    have hprod_map : P.map (fun ω ↦ (Preorder.frestrictLe n (X ω), step n ω)) =
        (μ₀.map (Preorder.frestrictLe n)).prod stepPMF.toMeasure := by
      change P.map (fun ω ↦ ((Preorder.frestrictLe n ∘ X) ω, step n ω)) = _
      rw [(indepFun_iff_map_prod_eq_prod_map_map ((Preorder.measurable_frestrictLe n).comp
        hX).aemeasurable (hm n).aemeasurable).mp hind_pair, ih, hlaw n]
    have hL : (P.map (Preorder.frestrictLe (n + 1) ∘ X)).map e =
        ((μ₀.map (Preorder.frestrictLe n)).prod stepPMF.toMeasure).map Φ := by
      rw [Measure.map_map e.measurable ((Preorder.measurable_frestrictLe (n + 1)).comp hX),
        show ⇑e ∘ (Preorder.frestrictLe (n + 1) ∘ X) =
            Φ ∘ (fun ω ↦ (Preorder.frestrictLe n (X ω), step n ω)) from by
          funext ω; ext i; · rfl
          · simp [e, frestrictSuccEquiv, Φ, Preorder.frestrictLe, X, Finset.sum_range_succ,
              add_assoc],
        ← hprod_map]
      exact (Measure.map_map (measurable_of_countable Φ)
        (((Preorder.measurable_frestrictLe n).comp hX).prodMk (hm n))).symm
    have hR : (μ₀.map (Preorder.frestrictLe (n + 1))).map e =
        (μ₀.map (Preorder.frestrictLe n)) ⊗ₘ κ := by
      rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe (n + 1)),
        show ⇑e ∘ Preorder.frestrictLe (n + 1) =
            fun x : ℕ → ℤ ↦ (Preorder.frestrictLe n x, x (n + 1)) from by ext x <;> rfl,
        map_frestrictLe_inhomogWalkMeasure_succ]
    have hLR : ((μ₀.map (Preorder.frestrictLe n)).prod stepPMF.toMeasure).map Φ =
        (μ₀.map (Preorder.frestrictLe n)) ⊗ₘ κ := by
      ext s hs; rw [Measure.map_apply (measurable_of_countable Φ) hs,
        Measure.prod_apply (hs.preimage (measurable_of_countable Φ)), Measure.compProd_apply hs]
      refine lintegral_congr fun y ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.ofPMF_apply,
        ← PMF.toMeasure_map _ _ (measurable_of_countable _),
        Measure.map_apply (measurable_of_countable _) (measurable_prodMk_left hs)]; rfl
    simpa [Measure.map_map, e.measurable, e.symm.measurable] using
      congrArg (Measure.map e.symm) ((hL.trans hLR).trans hR.symm)

theorem infinitePi_nnStep_map_walk (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) :
    (Measure.infinitePi fun _ : ℕ ↦
      (nnStepPMF p_neg p_zero p_pos hneg hzero hpos hsum).toMeasure).map
      (fun ξ t ↦ x₀ + ∑ j ∈ Finset.range t, ξ j) =
      nnWalkMeasure p_neg p_zero p_pos hneg hzero hpos hsum x₀ := by
  rw [nnWalkMeasure_def]
  exact (eq_inhomogWalkMeasure_of_iIndepFun_steps _ x₀ (fun t ↦ measurable_pi_apply t)
    (iIndepFun_infinitePi fun _ ↦ measurable_id)
    (fun t ↦ (measurePreserving_eval_infinitePi _ t).map_eq)).2

theorem nnStepPMF_toMeasure_eq (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) :
    (nnStepPMF p_neg p_zero p_pos hneg hzero hpos hsum).toMeasure =
      ENNReal.ofReal p_neg • Measure.dirac (-1 : ℤ) +
        ENNReal.ofReal p_zero • Measure.dirac 0 + ENNReal.ofReal p_pos • Measure.dirac 1 := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), nnStepPMF_apply]
  simp only [add_apply, smul_apply, Measure.dirac_apply, smul_eq_mul]
  rcases eq_or_ne z (-1) with rfl | _ <;> [simp;
    rcases eq_or_ne z 0 with rfl | _ <;> [simp; rcases eq_or_ne z 1 with rfl | _ <;> simp [*]]]

theorem integral_nnStepPMF (p_neg p_zero p_pos : ℝ)
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (f : ℤ → ℝ) :
    ∫ z : ℤ, f z ∂(nnStepPMF p_neg p_zero p_pos hneg hzero hpos hsum).toMeasure =
      p_neg * f (-1) + p_zero * f 0 + p_pos * f 1 := by
  have hd : ∀ a : ℤ, Integrable f (Measure.dirac a) := fun _ ↦ integrable_dirac (by simp)
  rw [nnStepPMF_toMeasure_eq, integral_add_measure
      (((hd _).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((hd _).smul_measure ENNReal.ofReal_ne_top))
      ((hd _).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure ((hd _).smul_measure ENNReal.ofReal_ne_top)
      ((hd _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hneg, ENNReal.toReal_ofReal hzero, ENNReal.toReal_ofReal hpos]; rfl

theorem nnStep_ae_mem {p_neg p_zero p_pos : ℝ}
    (hneg : 0 ≤ p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 ≤ p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) :
    ∀ᵐ z ∂(nnStepPMF p_neg p_zero p_pos hneg hzero hpos hsum).toMeasure,
      z ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [ae_iff, show {z : ℤ | z ∉ ({-1, 0, 1} : Set ℤ)} = ({-1, 0, 1} : Set ℤ)ᶜ from rfl,
    nnStepPMF_toMeasure_eq]; simp [add_apply, smul_apply]

theorem nnStep_real_moments (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) :
    let μ := (nnStepPMF p_neg p_zero p_pos hneg.le hzero hpos.le hsum).toMeasure.map
      (Int.cast : ℤ → ℝ)
    IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, |x| ≤ 1) ∧ ∫ x, x ∂μ = p_pos - p_neg ∧
      Var[id; μ] = 4 * p_neg * p_pos + p_zero * (p_neg + p_pos) ∧ 0 < Var[id; μ] := by
  intro μ; have hm : Measurable (Int.cast : ℤ → ℝ) := Measurable.of_discrete
  have hb : ∀ᵐ x ∂μ, |x| ≤ 1 := by
    rw [ae_map_iff hm.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const),
      ae_iff, show {z : ℤ | ¬ |(z : ℝ)| ≤ 1} = ({-1, 0, 1} : Set ℤ)ᶜ from by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, abs_le]; norm_cast; omega, nnStepPMF_toMeasure_eq]
    simp [add_apply, smul_apply]
  have hmean : ∫ x, x ∂μ = p_pos - p_neg := by
    change ∫ x : ℝ, id x ∂μ = p_pos - p_neg; dsimp only [μ]
    rw [integral_map hm.aemeasurable measurable_id.aestronglyMeasurable, integral_nnStepPMF]
    norm_num; ring
  have hvar : Var[id; μ] = 4 * p_neg * p_pos + p_zero * (p_neg + p_pos) := by
    rw [variance_eq_integral aemeasurable_id, show ∫ x, id x ∂μ = p_pos - p_neg from hmean]
    dsimp only [μ]
    rw [integral_map hm.aemeasurable
      ((measurable_id.sub_const _).pow_const 2).aestronglyMeasurable, integral_nnStepPMF]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
    change p_neg * (-1 - (p_pos - p_neg)) ^ 2 + p_zero * (0 - (p_pos - p_neg)) ^ 2 +
      p_pos * (1 - (p_pos - p_neg)) ^ 2 = 4 * p_neg * p_pos + p_zero * (p_neg + p_pos)
    linear_combination ((p_pos - p_neg) ^ 2 - (p_neg + p_pos)) * hsum
  exact ⟨by dsimp only [μ]; infer_instance, hb, hmean, hvar, hvar.symm ▸ by positivity⟩

theorem infinitePi_real_berry_esseen (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hb : ∀ᵐ x ∂μ, |x| ≤ 1) (hv : 0 < Var[id; μ]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ,
      |(Measure.infinitePi fun _ : ℕ ↦ μ).real {ω | (Real.sqrt Var[id; μ] * Real.sqrt n)⁻¹ *
          ∑ j ∈ Finset.range n, (ω j - ∫ t, t ∂μ) ≤ x} -
        cdf (gaussianReal 0 1) x| ≤ K / Real.sqrt n := by
  let P := Measure.infinitePi fun _ : ℕ ↦ μ; let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp : ∀ j, MeasurePreserving (X j) P μ := fun j ↦ measurePreserving_eval_infinitePi _ j
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    (integrable_const (1 : ℝ)).mono' ((continuous_abs.pow 3).measurable.comp
      (measurable_pi_apply 0)).aestronglyMeasurable (by
      filter_upwards [(hmp 0).quasiMeasurePreserving.ae hb] with ω hω
      simpa only [Real.norm_eq_abs, abs_pow, abs_abs] using pow_le_one₀ (abs_nonneg _) hω)
  have hmean : P[X 0] = ∫ t, t ∂μ := by
    change ∫ ω, id (X 0 ω) ∂P = ∫ t, id t ∂μ
    rw [← integral_map (hmp 0).aemeasurable measurable_id.aestronglyMeasurable, (hmp 0).map_eq]
  have hvar : Var[X 0; P] = Var[id; μ] := IdentDistrib.variance_eq
    ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
      (hmp 0).map_eq.trans Measure.map_id.symm⟩
  refine ⟨27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / (Real.sqrt Var[id; μ]) ^ 3, by positivity,
    fun n hn x ↦ ?_⟩
  have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le (iIndepFun_infinitePi fun _ ↦
    measurable_id) (fun j ↦ ⟨(measurable_pi_apply j).aemeasurable,
    (measurable_pi_apply 0).aemeasurable, (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩) hint3
    (hvar.symm ▸ hv) hn
  have hbdd : BddAbove (Set.range fun y : ℝ ↦ |P.real {ω | (Real.sqrt Var[X 0; P] * Real.sqrt n)⁻¹ *
      ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ y} - cdf (gaussianReal 0 1) y|) :=
    ⟨2, by rintro _ ⟨y, rfl⟩; exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ _)]
      linarith [measureReal_le_one (μ := P) (s := {ω | (Real.sqrt Var[X 0; P] * Real.sqrt n)⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ y}), cdf_le_one (gaussianReal 0 1) y])⟩
  convert (le_csSup hbdd ⟨x, rfl⟩).trans hbe using 1 <;> simp [P, X, hvar, hmean, div_div]

theorem gaussian_Ioc_pos {a b : ℝ} (hab : a < b) :
    0 < cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a :=
  sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab)

end NearestNeighborWalk

end Papers.arxiv_2302_00760
