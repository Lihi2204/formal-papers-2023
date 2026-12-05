module

public import PaperLib.Analysis.Convex.TakagiFunction
public import Papers.arxiv_2303_17134.MainTheorem
public import Papers.arxiv_2303_17134.CantorIFS

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Shrinking Target Problems on Base-$b$ Cantor Sets and Expanding Interval Maps

This module formalizes Section 4 and Theorem 2.6 of Dmitry Kleinbock
and Baowei Wang, *Measure theoretic laws for limsup sets defined by rectangles*
(`arXiv:2303.17134`).

## Main declarations

- Cantor preimage resonant system and Proposition 4.1:
  `Papers.arxiv_2303_17134.CantorPreimageIndex`,
  `Papers.arxiv_2303_17134.cantorPreimageResonant`,
  `Papers.arxiv_2303_17134.cantorPreimageWeight`,
  `Papers.arxiv_2303_17134.cantorPreimageScale`,
  `Papers.arxiv_2303_17134.cantorPreimageUbiquityFun`,
  `Papers.arxiv_2303_17134.isRectUbiquitous_cantorPreimage`,
  `Papers.arxiv_2303_17134.hasKappaScaling_cantorPreimage`.
- Section 4 Cantor shrinking target set $M_c(\psi)$ and sharp zero-one law:
  `Papers.arxiv_2303_17134.cantorShrinkingTargetSet`,
  `Papers.arxiv_2303_17134.measure_cantorShrinkingTargetSet_eq_zero_of_min`,
  `Papers.arxiv_2303_17134.measure_cantorShrinkingTargetSet_eq_zero`,
  `Papers.arxiv_2303_17134.measure_cantorShrinkingTargetSet_eq_one_of_min`,
  `Papers.arxiv_2303_17134.measure_cantorShrinkingTargetSet_eq_one`,
  `Papers.arxiv_2303_17134.measure_cantorShrinkingTargetSet_eq_zero_iff`,
  `Papers.arxiv_2303_17134.measure_cantorShrinkingTargetSet_eq_one_iff`,
  `Papers.arxiv_2303_17134.measure_cantorShrinkingTargetSet_zero_or_one`.
- Expanding maps $T_b(x) = b x \bmod 1$ and Theorem 2.6:
  `Papers.arxiv_2303_17134.expandingMap`,
  `Papers.arxiv_2303_17134.expandingMap_iterate_succ`,
  `Papers.arxiv_2303_17134.expandingMap_iterate`,
  `Papers.arxiv_2303_17134.shrinkingTargetSet`,
  `Papers.arxiv_2303_17134.volume_shrinkingTargetSet_eq_zero_of_min`,
  `Papers.arxiv_2303_17134.volume_shrinkingTargetSet_eq_zero`,
  `Papers.arxiv_2303_17134.volume_shrinkingTargetSet_eq_one_of_min`,
  `Papers.arxiv_2303_17134.volume_shrinkingTargetSet_eq_one`,
  `Papers.arxiv_2303_17134.volume_shrinkingTargetSet_eq_zero_iff`,
  `Papers.arxiv_2303_17134.volume_shrinkingTargetSet_eq_one_iff`,
  `Papers.arxiv_2303_17134.volume_shrinkingTargetSet_zero_or_one`.
- Sharpness counterexample for unbounded target functions in dimension $d = 2$:
  `Papers.arxiv_2303_17134.exists_counterexample_shrinkingTarget_unbounded`.

## Source correspondence

- `main.tex` (`arXiv:2303.17134`):
  - Section 2, Theorem 2.6 (, lines 407--422): `expandingMap`, `shrinkingTargetSet`,
    `volume_shrinkingTargetSet_eq_zero`, `volume_shrinkingTargetSet_eq_one_of_min`,
    `volume_shrinkingTargetSet_eq_one`, `volume_shrinkingTargetSet_zero_or_one`.
  - Section 4 (, lines 812--860), Proposition 4.1:
    `CantorPreimageIndex`, `cantorPreimageResonant`, `cantorPreimageWeight`,
    `cantorPreimageScale`, `cantorPreimageUbiquityFun`, `isRectUbiquitous_cantorPreimage`,
    `hasKappaScaling_cantorPreimage`, `cantorShrinkingTargetSet`, and the Cantor shrinking
    target zero-one law.

## Formalization Notes

In `arXiv:2303.17134`, Theorem 2.6 (, lines 410--421) and Section 4 (lines
855--857) state the divergence criterion using `∑ ∏ ψ_i(n)` and `∑ ∏ ψ_i(n)^{δ_i}` for arbitrary
positive functions `ψ_i` without a boundedness cap. When `d ≥ 2`, unbounded coordinates can make
the untruncated product series diverge while the shrinking target set has measure `0` (verified in
`exists_counterexample_shrinkingTarget_unbounded`). The sharp general criterion replaces each
factor `ψ_i(n)` by `min (ψ_i(n)) 1`, which recovers the stated criterion whenever `ψ` is bounded
above (in particular when `ψ_i ≤ 1`).
-/

@[expose] public section

namespace Papers.arxiv_2303_17134

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Proposition 4.1: Cantor Preimage Resonant System -/

section CantorPreimageSystem

/-- Index set $J = \bigsqcup_{n \ge 0} \prod_{i=1}^d \Lambda_i^{n+1}$ of tuples of nonempty finite
digit words used in Proposition 4.1. -/
abbrev CantorPreimageIndex {d : ℕ} (Λ : Fin d → Finset ℕ) : Type :=
  Σ n : ℕ, ∀ i : Fin d, Fin (n + 1) → ↥(Λ i)

/-- The singleton resonant set `R α i = {x_i(w_i)}` inside `digitCantorSet (b i) (Λ i)` associated
to a word tuple `α` and base point `x₀`. -/
noncomputable def cantorPreimageResonant {d : ℕ} (b : Fin d → ℕ) (Λ : Fin d → Finset ℕ)
    (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i) (x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i)))
    (α : CantorPreimageIndex Λ) (i : Fin d) : Set ↥(digitCantorSet (b i) (Λ i)) :=
  {⟨cantorPreimage (b i) (fun k ↦ (α.2 i k).1) (x₀ i).1,
    cantorPreimage_mem_digitCantorSet (hΛb i) (fun k ↦ (α.2 i k).2) (x₀ i).2⟩}

/-- Definitional unfolding of `cantorPreimageResonant`. -/
theorem cantorPreimageResonant_def {d : ℕ} (b : Fin d → ℕ) (Λ : Fin d → Finset ℕ)
    (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i) (x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i)))
    (α : CantorPreimageIndex Λ) (i : Fin d) :
    cantorPreimageResonant b Λ hΛb x₀ α i =
      {⟨cantorPreimage (b i) (fun k ↦ (α.2 i k).1) (x₀ i).1,
        cantorPreimage_mem_digitCantorSet (hΛb i) (fun k ↦ (α.2 i k).2) (x₀ i).2⟩} := rfl

/-- Weight function `β α = α.1 + 1` (word length $n + 1 \ge 1$) for Proposition 4.1. -/
def cantorPreimageWeight {d : ℕ} {Λ : Fin d → Finset ℕ} (α : CantorPreimageIndex Λ) : ℝ :=
  (α.1 : ℝ) + 1

/-- Definitional unfolding of `cantorPreimageWeight`. -/
theorem cantorPreimageWeight_def {d : ℕ} {Λ : Fin d → Finset ℕ} (α : CantorPreimageIndex Λ) :
    cantorPreimageWeight α = (α.1 : ℝ) + 1 := rfl

/-- Stage sequence `ℓ_n = u_n = n + 1` ($n \ge 0$) for Proposition 4.1. -/
def cantorPreimageScale (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Definitional unfolding of `cantorPreimageScale`. -/
theorem cantorPreimageScale_def (n : ℕ) : cantorPreimageScale n = (n : ℝ) + 1 := rfl

/-- Ubiquity function `ρ_i(t) = b_i^{-t}` for Proposition 4.1. -/
noncomputable def cantorPreimageUbiquityFun {d : ℕ} (b : Fin d → ℕ) (i : Fin d) (t : ℝ) : ℝ :=
  (b i : ℝ) ^ (-t)

/-- Definitional unfolding of `cantorPreimageUbiquityFun`. -/
theorem cantorPreimageUbiquityFun_def {d : ℕ} (b : Fin d → ℕ) (i : Fin d) (t : ℝ) :
    cantorPreimageUbiquityFun b i t = (b i : ℝ) ^ (-t) := rfl

private lemma cantorPreimageUbiquityFun_apply_scale {d : ℕ} {b : Fin d → ℕ} (i : Fin d) (n : ℕ) :
    cantorPreimageUbiquityFun b i (cantorPreimageScale n) = ((b i : ℝ) ^ (n + 1))⁻¹ := by
  rw [cantorPreimageUbiquityFun_def, cantorPreimageScale_def,
    Real.rpow_neg (Nat.cast_nonneg (b i))]
  norm_cast

private lemma cantorWordLeft_mul_pow_nat (b : ℕ) (hb : 0 < b) {n : ℕ} (w : Fin n → ℕ) :
    cantorWordLeft b w * (b : ℝ) ^ n = ((∑ j : Fin n, w j * b ^ (n - 1 - j.1) : ℕ) : ℝ) := by
  rw [cantorWordLeft_def, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 + 1 ≤ n := j.2
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hpow : (b : ℝ) ^ n = (b : ℝ) ^ (j.1 + 1) * (b : ℝ) ^ (n - 1 - j.1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, div_mul_eq_mul_div, mul_comm ((w j : ℝ)), mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hb'), Nat.cast_mul, Nat.cast_pow, mul_comm]

private lemma cantorPreimage_mul_pow_eq (b : ℕ) (hb : 0 < b) {n : ℕ} (w : Fin n → ℕ) (x₀ : ℝ) :
    (b : ℝ) ^ n * cantorPreimage b w x₀ =
      ((∑ j : Fin n, w j * b ^ (n - 1 - j.1) : ℕ) : ℝ) + x₀ := by
  have hbn : (b : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  rw [cantorPreimage_def, mul_add, mul_comm ((b : ℝ) ^ n), cantorWordLeft_mul_pow_nat b hb w,
    mul_div_cancel₀ _ hbn]

private lemma isRectUbiquitous_cantorPreimage_stage {d : ℕ} {b : Fin d → ℕ} {Λ : Fin d → Finset ℕ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (x₀ : ℕ → Fin d → ℝ) (hx₀ : ∀ n i, x₀ n i ∈ digitCantorSet (b i) (Λ i)) :
    IsRectUbiquitous (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
      (fun (α : CantorPreimageIndex Λ) i ↦
        {⟨cantorPreimage (b i) (fun k ↦ (α.2 i k).1) (x₀ α.1 i),
          cantorPreimage_mem_digitCantorSet (hΛb i) (fun k ↦ (α.2 i k).2) (hx₀ α.1 i)⟩})
      cantorPreimageWeight (cantorPreimageUbiquityFun b)
      cantorPreimageScale cantorPreimageScale := by
  have _ : ∀ i, IsProbabilityMeasure (digitCantorSubtypeMeasure (b i) (Λ i)) := fun i ↦
    isProbabilityMeasure_digitCantorSubtypeMeasure
      (Finset.card_pos.mp (by have := hΛ i; omega)) (hΛb i)
  refine ⟨1, zero_lt_one, fun x r hr ↦ ⟨0, fun n _ ↦ ?_⟩⟩
  rw [ENNReal.ofReal_one, one_mul]
  let U : ∀ i : Fin d, Set ↥(digitCantorSet (b i) (Λ i)) := fun i ↦
    ⋃ w : Fin (n + 1) → ↥(Λ i),
      Metric.ball
        ⟨cantorPreimage (b i) (fun k ↦ (w k).1) (x₀ n i),
          cantorPreimage_mem_digitCantorSet (hΛb i) (fun k ↦ (w k).2) (hx₀ n i)⟩
        (((b i : ℝ) ^ (n + 1))⁻¹)
  have hunion :
      (⋃ α ∈ rectStageIndex cantorPreimageWeight cantorPreimageScale cantorPreimageScale n,
        rectNeighborhood
          (fun i ↦ {⟨cantorPreimage (b i) (fun k ↦ (α.2 i k).1) (x₀ α.1 i),
            cantorPreimage_mem_digitCantorSet (hΛb i) (fun k ↦ (α.2 i k).2) (hx₀ α.1 i)⟩})
          (fun i ↦ cantorPreimageUbiquityFun b i (cantorPreimageScale n))) =
      Set.univ.pi U := by
    ext y
    simp only [mem_iUnion, mem_rectStageIndex_iff, mem_rectNeighborhood_iff,
      Metric.thickening_singleton, cantorPreimageUbiquityFun_apply_scale, mem_univ_pi, U]
    constructor
    · rintro ⟨⟨m, w⟩, ⟨hm1, hm2⟩, hball⟩ i
      rw [cantorPreimageWeight_def, cantorPreimageScale_def] at hm1 hm2
      have hmn : m = n := by exact_mod_cast (show (m : ℝ) = (n : ℝ) by linarith)
      subst hmn
      exact ⟨w i, hball i⟩
    · intro hall
      choose w hw using hall
      exact ⟨⟨n, w⟩, ⟨le_rfl, le_rfl⟩, hw⟩
  rw [hunion, ball_pi_eq_univ_pi hr]
  have hinter :
      (Set.univ.pi fun i ↦ Metric.ball (x i) r) ∩ Set.univ.pi U =
        Set.univ.pi fun i ↦ Metric.ball (x i) r ∩ U i := by
    ext y; simp [forall_and]
  rw [hinter, Measure.pi_pi, Measure.pi_pi]
  exact le_of_eq (Finset.prod_congr rfl fun i _ ↦
    (digitCantorSubtypeMeasure_inter_iUnion_ball_cantorPreimage
      (hb i) (hΛ i) (hΛb i) (n + 1) (hx₀ n i) (Metric.ball (x i) r)).symm)

private lemma hasKappaScaling_cantorPreimage_stage {d : ℕ} {b : Fin d → ℕ} {Λ : Fin d → Finset ℕ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (x₀ : ℕ → Fin d → ℝ) (hx₀ : ∀ n i, x₀ n i ∈ digitCantorSet (b i) (Λ i)) :
    ∀ i : Fin d, HasKappaScaling (digitCantorSubtypeMeasure (b i) (Λ i))
      (digitCantorDim (b i) (Λ i)) 0
      (fun α : CantorPreimageIndex Λ ↦
        {⟨cantorPreimage (b i) (fun k ↦ (α.2 i k).1) (x₀ α.1 i),
          cantorPreimage_mem_digitCantorSet (hΛb i) (fun k ↦ (α.2 i k).2) (hx₀ α.1 i)⟩}) :=
  fun i ↦ hasKappaScaling_singleton_of_ahlfors
    (isOpenBallAhlforsRegularWith_digitCantorSubtypeMeasure (hb i) (hΛ i) (hΛb i))
    (fun _ ↦ rfl)

private lemma measure_pi_rectLimsupSet_cantorPreimage_stage_eq_one {d : ℕ} {b : Fin d → ℕ}
    {Λ : Fin d → Finset ℕ} (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card)
    (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i) (x₀ : ℕ → Fin d → ℝ)
    (hx₀ : ∀ n i, x₀ n i ∈ digitCantorSet (b i) (Λ i)) (r : Fin d → ℕ → ℝ)
    (hr_pos : ∀ i n, 0 < r i n) (hr_le1 : ∀ i n, r i n ≤ 1)
    (hdiv : ¬ Summable (fun n : ℕ ↦ ∏ i : Fin d, (r i n) ^ digitCantorDim (b i) (Λ i))) :
    Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
      (rectLimsupSet
        (fun (α : CantorPreimageIndex Λ) i ↦
          {⟨cantorPreimage (b i) (fun k ↦ (α.2 i k).1) (x₀ α.1 i),
            cantorPreimage_mem_digitCantorSet (hΛb i) (fun k ↦ (α.2 i k).2) (hx₀ α.1 i)⟩})
        cantorPreimageWeight
        (fun i t ↦ r i (⌊t⌋₊ - 1) * cantorPreimageUbiquityFun b i t)) = 1 := by
  have _ : ∀ i, IsProbabilityMeasure (digitCantorSubtypeMeasure (b i) (Λ i)) := fun i ↦
    isProbabilityMeasure_digitCantorSubtypeMeasure
      (Finset.card_pos.mp (by have := hΛ i; omega)) (hΛb i)
  have hfloor : ∀ n : ℕ, ⌊cantorPreimageScale n⌋₊ - 1 = n := fun n ↦ by
    rw [cantorPreimageScale_def, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast, Nat.add_sub_cancel]
  have hρ_pos : ∀ i n, 0 < cantorPreimageUbiquityFun b i (cantorPreimageScale n) := fun i n ↦ by
    rw [cantorPreimageUbiquityFun_apply_scale]
    exact inv_pos.mpr (pow_pos (by exact_mod_cast (show 0 < b i by have := hb i; omega)) _)
  have hρ_zero : ∀ i, Tendsto
      (fun n : ℕ ↦ cantorPreimageUbiquityFun b i (cantorPreimageScale n)) atTop (𝓝 0) := fun i ↦ by
    have hb1 : (1 : ℝ) < (b i : ℝ) := by exact_mod_cast (show 1 < b i by have := hb i; omega)
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hb1)).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [cantorPreimageUbiquityFun_apply_scale, inv_pow]
  have hlam : IsTupleLambdaRegular (1 / 2) (cantorPreimageUbiquityFun b) cantorPreimageScale := by
    refine ⟨by norm_num, by norm_num, fun i ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    rw [cantorPreimageUbiquityFun_apply_scale, cantorPreimageUbiquityFun_apply_scale,
      pow_succ', mul_inv]
    have hb2 : (2 : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hb i
    exact mul_le_mul_of_nonneg_right
      (by rw [one_div]; exact inv_anti₀ zero_lt_two hb2) (by positivity)
  refine measure_pi_rectLimsupSet_eq_one_of_eq_stage
    (fun i ↦ isOpenBallAhlforsRegularWith_digitCantorSubtypeMeasure (hb i) (hΛ i) (hΛb i))
    (hasKappaScaling_cantorPreimage_stage hb hΛ hΛb x₀ hx₀)
    (isRectUbiquitous_cantorPreimage_stage hb hΛ hΛb x₀ hx₀)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    hρ_pos
    (fun i n ↦ by rw [hfloor n]; exact mul_pos (hr_pos i n) (hρ_pos i n))
    hρ_zero
    (Eventually.of_forall fun n i ↦ by
      rw [hfloor n]; exact mul_le_of_le_one_left (hρ_pos i n).le (hr_le1 i n))
    (Or.inl hlam) ?_
  intro hsum
  refine hdiv (hsum.congr fun n ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [hfloor n, mul_div_cancel_right₀ _ (hρ_pos i n).ne', sub_zero, mul_one]

/-- **Proposition 4.1, rectangular ubiquity**: the Cantor preimage resonant system
on `∀ i, digitCantorSet (b i) (Λ i)` is ubiquitous for rectangles with respect to
`ρ_i(t) = b_i^{-t}` and `ℓ_n = u_n = n + 1`. -/
theorem isRectUbiquitous_cantorPreimage {d : ℕ} {b : Fin d → ℕ} {Λ : Fin d → Finset ℕ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))) :
    IsRectUbiquitous (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
      (cantorPreimageResonant b Λ hΛb x₀) cantorPreimageWeight
      (cantorPreimageUbiquityFun b) cantorPreimageScale cantorPreimageScale :=
  isRectUbiquitous_cantorPreimage_stage hb hΛ hΛb (fun _ i ↦ (x₀ i).1) (fun _ i ↦ (x₀ i).2)

/-- **Proposition 4.1, `0`-scaling**: each coordinate family of Cantor preimage
singletons satisfies the `κ`-scaling property with `κ = 0` and dimension
`δ_i = digitCantorDim (b i) (Λ i)`. -/
theorem hasKappaScaling_cantorPreimage {d : ℕ} {b : Fin d → ℕ} {Λ : Fin d → Finset ℕ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))) :
    ∀ i : Fin d, HasKappaScaling (digitCantorSubtypeMeasure (b i) (Λ i))
      (digitCantorDim (b i) (Λ i)) 0 (fun α ↦ cantorPreimageResonant b Λ hΛb x₀ α i) :=
  hasKappaScaling_cantorPreimage_stage hb hΛ hΛb (fun _ i ↦ (x₀ i).1) (fun _ i ↦ (x₀ i).2)

end CantorPreimageSystem

/-! ### Section 4: Cantor Shrinking Target Set $M_c(\psi)$ -/

section CantorShrinkingTarget

/-- The Section 4 Cantor shrinking target set
$$M_c(\psi) = \Big\{x \in \prod_{i=1}^d \mathcal{C}_i :
  \|b_i^{n+1} x_i - x_{0,i}\| < \psi_i(n + 1)\ \forall i,\ \text{for infinitely many } n\Big\}.$$ -/
def cantorShrinkingTargetSet {d : ℕ} (b : Fin d → ℕ) (Λ : Fin d → Finset ℕ)
    (x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))) (ψ : Fin d → ℕ → ℝ) :
    Set (∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))) :=
  {x | {n : ℕ | ∀ i : Fin d,
    Real.distToInt ((b i : ℝ) ^ (n + 1) * (x i : ℝ) - (x₀ i : ℝ)) < ψ i (n + 1)}.Infinite}

/-- Definitional unfolding of `cantorShrinkingTargetSet`. -/
theorem cantorShrinkingTargetSet_def {d : ℕ} (b : Fin d → ℕ) (Λ : Fin d → Finset ℕ)
    (x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))) (ψ : Fin d → ℕ → ℝ) :
    cantorShrinkingTargetSet b Λ x₀ ψ =
      {x | {n : ℕ | ∀ i : Fin d,
        Real.distToInt ((b i : ℝ) ^ (n + 1) * (x i : ℝ) - (x₀ i : ℝ)) < ψ i (n + 1)}.Infinite} :=
  rfl

/-- Membership characterization of `cantorShrinkingTargetSet`. -/
@[simp, grind =]
theorem mem_cantorShrinkingTargetSet_iff {d : ℕ} {b : Fin d → ℕ} {Λ : Fin d → Finset ℕ}
    {x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))} {ψ : Fin d → ℕ → ℝ}
    {x : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))} :
    x ∈ cantorShrinkingTargetSet b Λ x₀ ψ ↔
      {n : ℕ | ∀ i : Fin d,
        Real.distToInt ((b i : ℝ) ^ (n + 1) * (x i : ℝ) - (x₀ i : ℝ)) < ψ i (n + 1)}.Infinite :=
  Iff.rfl

private lemma digitCantorMeasure_inter_ball_le {b : ℕ} {Λ : Finset ℕ}
    (hb : 2 ≤ b) (hΛ : 2 ≤ Λ.card) (hΛb : ∀ k ∈ Λ, k < b)
    (c : ℝ) {ρ : ℝ} (hρ_pos : 0 < ρ) (h2ρ_lt : 2 * ρ < 1) :
    digitCantorMeasure b Λ (digitCantorSet b Λ ∩ Metric.ball c ρ) ≤
      ENNReal.ofReal ((8 * (Λ.card : ℝ)) * ρ ^ digitCantorDim b Λ) := by
  by_cases hne : (digitCantorSet b Λ ∩ Metric.ball c ρ).Nonempty
  · obtain ⟨z, hzC, hzB⟩ := hne
    have hsub : digitCantorSet b Λ ∩ Metric.ball c ρ ⊆
        Subtype.val '' Metric.ball (⟨z, hzC⟩ : ↥(digitCantorSet b Λ)) (2 * ρ) := by
      rintro y ⟨hyC, hyB⟩
      refine ⟨⟨y, hyC⟩, ?_, rfl⟩
      change dist y z < 2 * ρ
      calc dist y z ≤ dist y c + dist c z := dist_triangle y c z
        _ = dist y c + dist z c := by rw [dist_comm c z]
        _ < ρ + ρ := add_lt_add (Metric.mem_ball.mp hyB) (Metric.mem_ball.mp hzB)
        _ = 2 * ρ := by ring
    have hreg := isOpenBallAhlforsRegularWith_digitCantorSubtypeMeasure hb hΛ hΛb
    have hstep := (measure_mono hsub).trans_eq (digitCantorSubtypeMeasure_apply hΛb _).symm
    have hahl := hreg.measure_ball_le ⟨z, hzC⟩ (by linarith) h2ρ_lt
    have h2pow : (2 : ℝ) ^ digitCantorDim b Λ ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (digitCantorDim_le_one hb (by omega) hΛb)).trans_eq (Real.rpow_one 2)
    have hmul : (4 * (Λ.card : ℝ)) * (2 * ρ) ^ digitCantorDim b Λ ≤
        (8 * (Λ.card : ℝ)) * ρ ^ digitCantorDim b Λ := by
      calc (4 * (Λ.card : ℝ)) * (2 * ρ) ^ digitCantorDim b Λ
          = (4 * (Λ.card : ℝ)) * ((2 : ℝ) ^ digitCantorDim b Λ * ρ ^ digitCantorDim b Λ) := by
            rw [Real.mul_rpow zero_le_two hρ_pos.le]
        _ ≤ (4 * (Λ.card : ℝ)) * (2 * ρ ^ digitCantorDim b Λ) := by gcongr
        _ = (8 * (Λ.card : ℝ)) * ρ ^ digitCantorDim b Λ := by ring
    exact hstep.trans (hahl.trans (ENNReal.ofReal_le_ofReal hmul))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le

private lemma digitCantorSubtypeMeasure_distToInt_lt_le {b : ℕ} {Λ : Finset ℕ}
    (hb : 2 ≤ b) (hΛ : 2 ≤ Λ.card) (hΛb : ∀ k ∈ Λ, k < b)
    (m : ℕ) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    digitCantorSubtypeMeasure b Λ
      {x : ↥(digitCantorSet b Λ) | Real.distToInt ((b : ℝ) ^ m * (x : ℝ) - x₀) < r} ≤
      ENNReal.ofReal ((24 * (Λ.card : ℝ)) * (min r 1) ^ digitCantorDim b Λ) := by
  classical
  have : IsProbabilityMeasure (digitCantorSubtypeMeasure b Λ) :=
    isProbabilityMeasure_digitCantorSubtypeMeasure (Finset.card_pos.mp (by omega)) hΛb
  have hδ_pos : 0 < digitCantorDim b Λ := digitCantorDim_pos hb hΛ
  have hδ_le1 : digitCantorDim b Λ ≤ 1 := digitCantorDim_le_one hb (by omega) hΛb
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hempty :
        {x : ↥(digitCantorSet b Λ) | Real.distToInt ((b : ℝ) ^ m * (x : ℝ) - x₀) < 0} = ∅ := by
      ext x; simp [not_lt.mpr (Real.distToInt_nonneg _)]
    rw [hempty, measure_empty]; exact zero_le
  · by_cases hhalf : 1 / 2 ≤ r
    · have hpow_ge : (1 / 2 : ℝ) ≤ (min r 1) ^ digitCantorDim b Λ :=
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ digitCantorDim b Λ :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hδ_le1
          _ ≤ (min r 1) ^ digitCantorDim b Λ :=
              Real.rpow_le_rpow (by norm_num) (le_min hhalf (by norm_num)) hδ_pos.le
      have hcard_ge : (2 : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast hΛ
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ |>.trans
        (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith)))
    · push Not at hhalf
      rw [min_eq_left (by linarith : r ≤ 1), digitCantorSubtypeMeasure_apply hΛb]
      have hb0 : 0 < b := by omega
      have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := by exact_mod_cast pow_pos hb0 m
      have hbm_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ m := by exact_mod_cast Nat.one_le_pow m b hb0
      let offsets : Finset ℤ := {-1, 0, 1}
      let wordNat : (Fin m → ↥Λ) → ℕ := fun w ↦ ∑ j : Fin m, (w j : ℕ) * b ^ (m - 1 - j.1)
      let center : (Fin m → ↥Λ) → ℤ → ℝ := fun w k ↦
        (((wordNat w : ℤ) + k : ℤ) + x₀) / (b : ℝ) ^ m
      have hcov :
          Subtype.val '' {x : ↥(digitCantorSet b Λ) |
            Real.distToInt ((b : ℝ) ^ m * (x : ℝ) - x₀) < r} ⊆
          ⋃ w ∈ (Finset.univ : Finset (Fin m → ↥Λ)), ⋃ k ∈ offsets,
            (digitCantorSet b Λ ∩ Metric.ball (center w k) (r / (b : ℝ) ^ m)) := by
        rintro y ⟨⟨y, hyC⟩, hyD, rfl⟩
        obtain ⟨s, rfl⟩ := hyC
        let w : Fin m → ↥Λ := fun j ↦ s j.1
        have hcyl := digitCoding_mem_cantorCylinderOf hΛb s m
        rw [cantorCylinderOf_def, Set.mem_Icc] at hcyl
        have hleft := cantorWordLeft_mul_pow_nat b hb0 (fun j : Fin m ↦ (w j : ℕ))
        have hlo : (wordNat w : ℝ) ≤ (b : ℝ) ^ m * digitCoding b Λ s := by
          have := mul_le_mul_of_nonneg_right hcyl.1 hbm_pos.le; rw [hleft] at this; linarith
        have hhi : (b : ℝ) ^ m * digitCoding b Λ s ≤ (wordNat w : ℝ) + 1 := by
          have := mul_le_mul_of_nonneg_right hcyl.2 hbm_pos.le
          rw [add_mul, hleft, inv_mul_cancel₀ hbm_pos.ne'] at this; linarith
        set p : ℤ := round ((b : ℝ) ^ m * digitCoding b Λ s - x₀)
        have hp_abs := abs_lt.mp (by simpa [Real.distToInt_def, p] using hyD)
        have hp_gt : ((wordNat w : ℤ) - 2 : ℤ) < p := by
          exact_mod_cast (by push_cast; linarith [hx₀.2] :
            (((wordNat w : ℤ) - 2 : ℤ) : ℝ) < (p : ℝ))
        have hp_lt : p < (wordNat w : ℤ) + 2 := by
          exact_mod_cast (by push_cast; linarith [hx₀.1] :
            (p : ℝ) < (((wordNat w : ℤ) + 2 : ℤ) : ℝ))
        let k : ℤ := p - (wordNat w : ℤ)
        have hk_mem : k ∈ offsets := by
          simp only [offsets, Finset.mem_insert, Finset.mem_singleton, k]; omega
        refine Set.mem_biUnion (Finset.mem_univ w) (Set.mem_biUnion hk_mem ⟨⟨s, rfl⟩, ?_⟩)
        rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hbm_pos]
        have hpk : ((wordNat w : ℤ) + k : ℤ) = p := by omega
        have heq : (digitCoding b Λ s - center w k) * (b : ℝ) ^ m =
            (b : ℝ) ^ m * digitCoding b Λ s - x₀ - (p : ℝ) := by
          simp only [center, hpk]; field_simp [hbm_pos.ne']; ring
        rw [← abs_of_pos hbm_pos, ← abs_mul, heq]
        exact abs_lt.mpr hp_abs
      have hρ_pos : 0 < r / (b : ℝ) ^ m := div_pos hr_pos hbm_pos
      have h2ρ_lt : 2 * (r / (b : ℝ) ^ m) < 1 := by
        rw [mul_div_assoc', div_lt_one hbm_pos]; linarith
      have hcard_off : offsets.card ≤ 3 := by decide
      have hmeas_le :
          digitCantorMeasure b Λ (Subtype.val '' {x : ↥(digitCantorSet b Λ) |
              Real.distToInt ((b : ℝ) ^ m * (x : ℝ) - x₀) < r}) ≤
          ((Λ.card : ℝ≥0∞) ^ m) * (3 : ℝ≥0∞) *
            ENNReal.ofReal ((8 * (Λ.card : ℝ)) * (r / (b : ℝ) ^ m) ^ digitCantorDim b Λ) :=
        calc digitCantorMeasure b Λ _
            ≤ digitCantorMeasure b Λ (⋃ w ∈ (Finset.univ : Finset (Fin m → ↥Λ)), ⋃ k ∈ offsets,
                (digitCantorSet b Λ ∩ Metric.ball (center w k) (r / (b : ℝ) ^ m))) :=
              measure_mono hcov
          _ ≤ ∑ w : Fin m → ↥Λ, ∑ k ∈ offsets, digitCantorMeasure b Λ
                (digitCantorSet b Λ ∩ Metric.ball (center w k) (r / (b : ℝ) ^ m)) :=
              (measure_biUnion_finset_le _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _)
          _ ≤ ∑ _w : Fin m → ↥Λ, ∑ _k ∈ offsets,
                ENNReal.ofReal ((8 * (Λ.card : ℝ)) * (r / (b : ℝ) ^ m) ^ digitCantorDim b Λ) :=
              Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun k _ ↦
                digitCantorMeasure_inter_ball_le hb hΛ hΛb (center w k) hρ_pos h2ρ_lt
          _ = (((Λ.card : ℝ≥0∞) ^ m) * (offsets.card : ℝ≥0∞)) *
                ENNReal.ofReal ((8 * (Λ.card : ℝ)) * (r / (b : ℝ) ^ m) ^ digitCantorDim b Λ) := by
              simp [Finset.sum_const, Fintype.card_pi, Finset.card_univ, Fintype.card_coe,
                mul_assoc]
          _ ≤ ((Λ.card : ℝ≥0∞) ^ m) * (3 : ℝ≥0∞) *
                ENNReal.ofReal ((8 * (Λ.card : ℝ)) * (r / (b : ℝ) ^ m) ^ digitCantorDim b Λ) := by
              gcongr; exact_mod_cast hcard_off
      refine hmeas_le.trans_eq ?_
      have hΛ_pos : (0 : ℝ) < (Λ.card : ℝ) := by exact_mod_cast (show 0 < Λ.card by omega)
      have hcast_lhs : ((Λ.card : ℝ≥0∞) ^ m) * (3 : ℝ≥0∞) =
          ENNReal.ofReal (((Λ.card : ℝ) ^ m) * 3) := by
        rw [ENNReal.ofReal_mul (pow_nonneg hΛ_pos.le m), ENNReal.ofReal_pow hΛ_pos.le,
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      rw [hcast_lhs, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by positivity),
        inv_pow_rpow_digitCantorDim hb (by omega) m]
      have hne : (Λ.card : ℝ) ^ m ≠ 0 := (pow_pos hΛ_pos m).ne'
      field_simp [hne]; ring

/-- Sharp convergence half for Section 4 (`M_c(ψ)`): if
`∑ ∏ (min (ψ_i(n + 1)) 1)^{δ_i} < ∞`, then `M_c(ψ)` has product Cantor measure `0`. -/
theorem measure_cantorShrinkingTargetSet_eq_zero_of_min {d : ℕ} {b : Fin d → ℕ}
    {Λ : Fin d → Finset ℕ} {x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))}
    {ψ : Fin d → ℕ → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (hψ : ∀ i n, 0 ≤ ψ i (n + 1))
    (hsum : Summable (fun n : ℕ ↦
      ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Λ i))) :
    Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
      (cantorShrinkingTargetSet b Λ x₀ ψ) = 0 := by
  have _ : ∀ i, IsProbabilityMeasure (digitCantorSubtypeMeasure (b i) (Λ i)) := fun i ↦
    isProbabilityMeasure_digitCantorSubtypeMeasure
      (Finset.card_pos.mp (by have := hΛ i; omega)) (hΛb i)
  let A : ℕ → Set (∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))) := fun n ↦
    Set.univ.pi fun i ↦
      {y : ↥(digitCantorSet (b i) (Λ i)) |
        Real.distToInt ((b i : ℝ) ^ (n + 1) * (y : ℝ) - (x₀ i : ℝ)) < ψ i (n + 1)}
  have hlim : cantorShrinkingTargetSet b Λ x₀ ψ = Filter.limsup A atTop := by
    ext x
    rw [mem_cantorShrinkingTargetSet_iff, Filter.mem_limsup_iff_frequently_mem,
      Nat.frequently_atTop_iff_infinite]
    simp [A]
  rw [hlim]
  let K : ℝ := ∏ i : Fin d, (24 * ((Λ i).card : ℝ))
  have hK_nn : 0 ≤ K := Finset.prod_nonneg fun i _ ↦ by positivity
  have hbound : ∀ n : ℕ, Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i)) (A n) ≤
      ENNReal.ofReal (K * ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Λ i)) := by
    intro n
    rw [Measure.pi_pi]
    refine (Finset.prod_le_prod fun i _ ↦
      digitCantorSubtypeMeasure_distToInt_lt_le (hb i) (hΛ i) (hΛb i) (n + 1)
        (digitCantorSet_subset_Icc (hΛb i) (x₀ i).2) (hψ i n)).trans_eq ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg (le_min (hψ i n) zero_le_one) _),
      Finset.prod_mul_distrib]
  have htsum_lt :
      ∑' n : ℕ, Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i)) (A n) < ⊤ :=
    calc ∑' n : ℕ, Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i)) (A n)
        ≤ ∑' n : ℕ, ENNReal.ofReal
            (K * ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Λ i)) :=
          tsum_le_tsum hbound
      _ = ENNReal.ofReal
            (∑' n : ℕ, K * ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Λ i)) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ mul_nonneg hK_nn (Finset.prod_nonneg fun i _ ↦
              Real.rpow_nonneg (le_min (hψ i n) zero_le_one) _))
            (hsum.mul_left K)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact measure_limsup_atTop_eq_zero htsum_lt.ne

/-- Unconditional convergence half for Section 4 (`M_c(ψ)`): if `∑ ∏ ψ_i(n + 1)^{δ_i} < ∞`,
then `M_c(ψ)` has product Cantor measure `0`. -/
theorem measure_cantorShrinkingTargetSet_eq_zero {d : ℕ} {b : Fin d → ℕ}
    {Λ : Fin d → Finset ℕ} {x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))}
    {ψ : Fin d → ℕ → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (hψ : ∀ i n, 0 ≤ ψ i (n + 1))
    (hsum : Summable (fun n : ℕ ↦ ∏ i : Fin d, (ψ i (n + 1)) ^ digitCantorDim (b i) (Λ i))) :
    Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
      (cantorShrinkingTargetSet b Λ x₀ ψ) = 0 :=
  measure_cantorShrinkingTargetSet_eq_zero_of_min hb hΛ hΛb hψ <|
    Summable.of_nonneg_of_le
      (fun n ↦ Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (le_min (hψ i n) zero_le_one) _)
      (fun n ↦ Finset.prod_le_prod₀
        (fun i _ ↦ Real.rpow_nonneg (le_min (hψ i n) zero_le_one) _)
        fun i _ ↦ Real.rpow_le_rpow (le_min (hψ i n) zero_le_one) (min_le_left _ _)
          (digitCantorDim_nonneg (hb i) (hΛ i)))
      hsum

private lemma infinite_fst_image_of_infinite_sigma {d : ℕ} {Λ : Fin d → Finset ℕ}
    {S : Set (CantorPreimageIndex Λ)} (hS : S.Infinite) : (Sigma.fst '' S).Infinite := by
  intro hfin
  apply hS
  have hsub : S ⊆ ⋃ n ∈ Sigma.fst '' S, {α : CantorPreimageIndex Λ | α.1 = n} :=
    fun α hα ↦ Set.mem_biUnion ⟨α, hα, rfl⟩ rfl
  refine (hfin.biUnion fun n _ ↦ ?_).subset hsub
  have hrange : {α : CantorPreimageIndex Λ | α.1 = n} =
      Set.range (fun w : ∀ i : Fin d, Fin (n + 1) → ↥(Λ i) ↦ (⟨n, w⟩ : CantorPreimageIndex Λ)) := by
    ext ⟨m, w⟩; constructor
    · intro hm; change m = n at hm; subst hm; exact ⟨w, rfl⟩
    · rintro ⟨w', hw'⟩; exact congrArg Sigma.fst hw'.symm
  rw [hrange]
  exact Set.finite_range _

private lemma not_summable_min_rpow_of_bddAbove {d : ℕ} {ψ : Fin d → ℕ → ℝ} {δ : Fin d → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hψ : ∀ i n, 0 < ψ i (n + 1)) (hbd : ∃ C, ∀ i n, ψ i (n + 1) ≤ C)
    (hdiv : ¬ Summable (fun n : ℕ ↦ ∏ i : Fin d, (ψ i (n + 1)) ^ δ i)) :
    ¬ Summable (fun n : ℕ ↦ ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ δ i) := by
  obtain ⟨C, hC⟩ := hbd
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  intro hsum
  apply hdiv
  refine Summable.of_nonneg_of_le
    (fun n ↦ Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hψ i n).le _)
    (fun n ↦ ?_) (hsum.mul_left (∏ i : Fin d, M ^ δ i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (hψ i n).le _) fun i _ ↦ ?_
  rw [← Real.mul_rpow hM0 (le_min (hψ i n).le zero_le_one)]
  refine Real.rpow_le_rpow (hψ i n).le ?_ (hδ i)
  by_cases h1 : ψ i (n + 1) ≤ 1
  · rw [min_eq_left h1]; nlinarith [hψ i n]
  · rw [min_eq_right (le_of_not_ge h1), mul_one]; exact (hC i n).trans (le_max_left C 1)

/-- Sharp divergence half for Section 4 (`M_c(ψ)`): without any monotonicity or boundedness
assumption on `ψ`, if `∑ ∏ (min (ψ_i(n + 1)) 1)^{δ_i} = ∞`, then `M_c(ψ)` has full product
Cantor measure `1`. -/
theorem measure_cantorShrinkingTargetSet_eq_one_of_min {d : ℕ} {b : Fin d → ℕ}
    {Λ : Fin d → Finset ℕ} {x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))}
    {ψ : Fin d → ℕ → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (hψ : ∀ i n, 0 < ψ i (n + 1))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Λ i))) :
    Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
      (cantorShrinkingTargetSet b Λ x₀ ψ) = 1 := by
  have _ : ∀ i, IsProbabilityMeasure (digitCantorSubtypeMeasure (b i) (Λ i)) := fun i ↦
    isProbabilityMeasure_digitCantorSubtypeMeasure
      (Finset.card_pos.mp (by have := hΛ i; omega)) (hΛb i)
  let r : Fin d → ℕ → ℝ := fun i n ↦ min (ψ i (n + 1)) 1
  let Ψ : Fin d → ℝ → ℝ := fun i t ↦ r i (⌊t⌋₊ - 1) * cantorPreimageUbiquityFun b i t
  have hfull := measure_pi_rectLimsupSet_cantorPreimage_stage_eq_one hb hΛ hΛb
    (fun _ i ↦ (x₀ i).1) (fun _ i ↦ (x₀ i).2) r
    (fun i n ↦ lt_min (hψ i n) zero_lt_one) (fun _ _ ↦ min_le_right _ _) hdiv
  have hsub : rectLimsupSet (cantorPreimageResonant b Λ hΛb x₀) cantorPreimageWeight Ψ ⊆
      cantorShrinkingTargetSet b Λ x₀ ψ := by
    intro x hx
    rw [mem_rectLimsupSet_iff] at hx
    rw [mem_cantorShrinkingTargetSet_iff]
    refine (infinite_fst_image_of_infinite_sigma hx).mono ?_
    rintro n ⟨⟨m, w⟩, hmem, rfl⟩ i
    simp only [Set.mem_ofPred_eq, mem_rectNeighborhood_iff, cantorPreimageResonant_def,
      Metric.thickening_singleton, Metric.mem_ball] at hmem
    have hi := hmem i
    change dist (x i : ℝ) (cantorPreimage (b i) (fun k ↦ (w i k).1) (x₀ i).1) <
      Ψ i (cantorPreimageScale m) at hi
    rw [Real.dist_eq] at hi
    dsimp only [Ψ, r] at hi
    have hfl : ⌊cantorPreimageScale m⌋₊ - 1 = m := by
      rw [cantorPreimageScale_def, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
        Nat.floor_natCast, Nat.add_sub_cancel]
    rw [hfl, cantorPreimageUbiquityFun_apply_scale] at hi
    have hbm_pos : (0 : ℝ) < (b i : ℝ) ^ (m + 1) :=
      pow_pos (by exact_mod_cast (show 0 < b i by have := hb i; omega)) _
    let M : ℕ := ∑ k : Fin (m + 1), (w i k).1 * (b i) ^ (m + 1 - 1 - k.1)
    have hpre := cantorPreimage_mul_pow_eq (b i) (by have := hb i; omega)
      (fun k ↦ (w i k).1) (x₀ i).1
    have hdiff : ((b i : ℝ) ^ (m + 1) * (x i : ℝ) - (x₀ i : ℝ)) - ((M : ℤ) : ℝ) =
        (b i : ℝ) ^ (m + 1) * ((x i : ℝ) - cantorPreimage (b i) (fun k ↦ (w i k).1) (x₀ i).1) := by
      simp only [Int.cast_natCast, M]; linarith
    calc Real.distToInt ((b i : ℝ) ^ (m + 1) * (x i : ℝ) - (x₀ i : ℝ))
        ≤ |((b i : ℝ) ^ (m + 1) * (x i : ℝ) - (x₀ i : ℝ)) - ((M : ℤ) : ℝ)| := by
          rw [Real.distToInt_def]; exact round_le _ (M : ℤ)
      _ = (b i : ℝ) ^ (m + 1) *
            |(x i : ℝ) - cantorPreimage (b i) (fun k ↦ (w i k).1) (x₀ i).1| := by
          rw [hdiff, abs_mul, abs_of_pos hbm_pos]
      _ < (b i : ℝ) ^ (m + 1) * (min (ψ i (m + 1)) 1 * ((b i : ℝ) ^ (m + 1))⁻¹) :=
          mul_lt_mul_of_pos_left hi hbm_pos
      _ = min (ψ i (m + 1)) 1 := by field_simp [hbm_pos.ne']
      _ ≤ ψ i (m + 1) := min_le_left _ _
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    (hfull ▸ measure_mono hsub)

/-- Divergence half for Section 4 (`M_c(ψ)`) under a uniform upper bound on `ψ` (in particular
when `ψ_i ≤ 1`). -/
theorem measure_cantorShrinkingTargetSet_eq_one {d : ℕ} {b : Fin d → ℕ}
    {Λ : Fin d → Finset ℕ} {x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))}
    {ψ : Fin d → ℕ → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (hψ : ∀ i n, 0 < ψ i (n + 1)) (hbd : ∃ C, ∀ i n, ψ i (n + 1) ≤ C)
    (hdiv : ¬ Summable (fun n : ℕ ↦ ∏ i : Fin d, (ψ i (n + 1)) ^ digitCantorDim (b i) (Λ i))) :
    Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
      (cantorShrinkingTargetSet b Λ x₀ ψ) = 1 :=
  measure_cantorShrinkingTargetSet_eq_one_of_min hb hΛ hΛb hψ
    (not_summable_min_rpow_of_bddAbove (fun i ↦ digitCantorDim_nonneg (hb i) (hΛ i)) hψ hbd hdiv)

/-- Exact zero-measure characterization for Section 4 (`M_c(ψ)`). -/
theorem measure_cantorShrinkingTargetSet_eq_zero_iff {d : ℕ} {b : Fin d → ℕ}
    {Λ : Fin d → Finset ℕ} {x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))}
    {ψ : Fin d → ℕ → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (hψ : ∀ i n, 0 < ψ i (n + 1)) :
    Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
        (cantorShrinkingTargetSet b Λ x₀ ψ) = 0 ↔
      Summable (fun n : ℕ ↦ ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Λ i)) := by
  refine ⟨fun h0 ↦ ?_,
    measure_cantorShrinkingTargetSet_eq_zero_of_min hb hΛ hΛb (fun i n ↦ (hψ i n).le)⟩
  by_contra hdiv
  exact zero_ne_one (h0.symm.trans
    (measure_cantorShrinkingTargetSet_eq_one_of_min (x₀ := x₀) hb hΛ hΛb hψ hdiv))

/-- Exact full-measure characterization for Section 4 (`M_c(ψ)`). -/
theorem measure_cantorShrinkingTargetSet_eq_one_iff {d : ℕ} {b : Fin d → ℕ}
    {Λ : Fin d → Finset ℕ} {x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))}
    {ψ : Fin d → ℕ → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (hψ : ∀ i n, 0 < ψ i (n + 1)) :
    Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
        (cantorShrinkingTargetSet b Λ x₀ ψ) = 1 ↔
      ¬ Summable (fun n : ℕ ↦
        ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Λ i)) := by
  refine ⟨fun h1 hsum ↦ ?_, measure_cantorShrinkingTargetSet_eq_one_of_min hb hΛ hΛb hψ⟩
  exact zero_ne_one ((measure_cantorShrinkingTargetSet_eq_zero_of_min (x₀ := x₀) hb hΛ hΛb
    (fun i n ↦ (hψ i n).le) hsum).symm.trans h1)

/-- Zero-one law for Section 4 (`M_c(ψ)`): the product Cantor measure of `M_c(ψ)` is `0` or `1`. -/
theorem measure_cantorShrinkingTargetSet_zero_or_one {d : ℕ} {b : Fin d → ℕ}
    {Λ : Fin d → Finset ℕ} {x₀ : ∀ i : Fin d, ↥(digitCantorSet (b i) (Λ i))}
    {ψ : Fin d → ℕ → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hΛ : ∀ i, 2 ≤ (Λ i).card) (hΛb : ∀ i, ∀ k ∈ Λ i, k < b i)
    (hψ : ∀ i n, 0 < ψ i (n + 1)) :
    Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
        (cantorShrinkingTargetSet b Λ x₀ ψ) = 0 ∨
      Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
        (cantorShrinkingTargetSet b Λ x₀ ψ) = 1 := by
  by_cases hsum : Summable (fun n : ℕ ↦
      ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Λ i))
  · exact Or.inl (measure_cantorShrinkingTargetSet_eq_zero_of_min hb hΛ hΛb
      (fun i n ↦ (hψ i n).le) hsum)
  · exact Or.inr (measure_cantorShrinkingTargetSet_eq_one_of_min hb hΛ hΛb hψ hsum)

end CantorShrinkingTarget

/-! ### Theorem 2.6: Expanding Maps on $[0, 1]^d$ -/

section ExpandingMaps

/-- The base-$b$ expanding interval map $T_b(x) = b x \bmod 1$. -/
noncomputable def expandingMap (b : ℕ) (x : ℝ) : ℝ := Int.fract ((b : ℝ) * x)

/-- Definitional unfolding of `expandingMap`. -/
theorem expandingMap_def (b : ℕ) (x : ℝ) : expandingMap b x = Int.fract ((b : ℝ) * x) := rfl

/-- Positive iterates of the base-$b$ expanding map satisfy $T_b^{n+1}(x) = b^{n+1} x \bmod 1$
for all $b, n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem expandingMap_iterate_succ (b n : ℕ) (x : ℝ) :
    (expandingMap b)^[n + 1] x = Int.fract ((b : ℝ) ^ (n + 1) * x) := by
  induction n with
  | zero => simp [expandingMap]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, expandingMap_def]
    have heq : (b : ℝ) * Int.fract ((b : ℝ) ^ (n + 1) * x) =
        (b : ℝ) ^ (n + 2) * x + ((-(b : ℤ) * ⌊(b : ℝ) ^ (n + 1) * x⌋ : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [heq, Int.fract_add_intCast]

/-- On $[0, 1)$, every iterate $T_b^n(x)$ ($n \in \mathbb{N}$) equals $b^n x \bmod 1$. -/
theorem expandingMap_iterate (b n : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (expandingMap b)^[n] x = Int.fract ((b : ℝ) ^ n * x) := by
  cases n with
  | zero => simpa using (Int.fract_eq_self.mpr hx).symm
  | succ n => exact expandingMap_iterate_succ b n x

/-- The shrinking target set $\mathfrak{S}(\Psi)$ of Theorem 2.6: points
$x \in [0, 1]^d$ such that $|T_{b_i}^{n+1}(x_i) - x_{0,i}| < \psi_i(n + 1)$ for all $i$ and
infinitely many $n \in \mathbb{N}$. -/
def shrinkingTargetSet {d : ℕ} (b : Fin d → ℕ) (x₀ : Fin d → ℝ) (ψ : Fin d → ℕ → ℝ) :
    Set (Fin d → ℝ) :=
  {x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) |
    {n : ℕ | ∀ i : Fin d, |(expandingMap (b i))^[n + 1] (x i) - x₀ i| < ψ i (n + 1)}.Infinite}

/-- Definitional unfolding of `shrinkingTargetSet`. -/
theorem shrinkingTargetSet_def {d : ℕ} (b : Fin d → ℕ) (x₀ : Fin d → ℝ) (ψ : Fin d → ℕ → ℝ) :
    shrinkingTargetSet b x₀ ψ =
      {x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) |
        {n : ℕ | ∀ i : Fin d,
          |(expandingMap (b i))^[n + 1] (x i) - x₀ i| < ψ i (n + 1)}.Infinite} := rfl

/-- Membership characterization of `shrinkingTargetSet`. -/
@[simp, grind =]
theorem mem_shrinkingTargetSet_iff {d : ℕ} {b : Fin d → ℕ} {x₀ : Fin d → ℝ}
    {ψ : Fin d → ℕ → ℝ} {x : Fin d → ℝ} :
    x ∈ shrinkingTargetSet b x₀ ψ ↔
      (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      {n : ℕ | ∀ i : Fin d,
        |(expandingMap (b i))^[n + 1] (x i) - x₀ i| < ψ i (n + 1)}.Infinite := by
  simp only [shrinkingTargetSet, Set.mem_ofPred_eq, Set.mem_univ_pi]

private lemma digitCantorDim_range_eq_one {b : ℕ} (hb : 2 ≤ b) :
    digitCantorDim b (Finset.range b) = 1 := by
  rw [digitCantorDim_def, Finset.card_range]
  exact div_self (Real.log_pos (by exact_mod_cast (show 1 < b by omega))).ne'

private def cantorFullEmbed {d : ℕ} (b : Fin d → ℕ) :
    (∀ i : Fin d, ↥(digitCantorSet (b i) (Finset.range (b i)))) → (Fin d → ℝ) :=
  fun x i ↦ (x i : ℝ)

private lemma measurableEmbedding_cantorFullEmbed {d : ℕ} (b : Fin d → ℕ) :
    MeasurableEmbedding (cantorFullEmbed b) := by
  let S : Fin d → Set ℝ := fun i ↦ digitCantorSet (b i) (Finset.range (b i))
  have hΛb : ∀ i, ∀ k ∈ Finset.range (b i), k < b i := fun _ _ hk ↦ Finset.mem_range.mp hk
  let e : (∀ i : Fin d, ↥(S i)) ≃ᵐ ↥(Set.univ.pi S) :=
    { toFun := fun x ↦ ⟨fun i ↦ (x i).1, fun i _ ↦ (x i).2⟩
      invFun := fun y i ↦ ⟨y.1 i, y.2 i (Set.mem_univ i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun :=
        (Measurable.of_eval fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)).subtype_mk
      measurable_invFun :=
        Measurable.of_eval fun i ↦
          ((measurable_pi_apply i).comp measurable_subtype_coe).subtype_mk }
  have hS_meas : MeasurableSet (Set.univ.pi S) :=
    MeasurableSet.univ_pi fun i ↦ measurableSet_digitCantorSet (hΛb i)
  exact (MeasurableEmbedding.subtype_coe hS_meas).comp e.measurableEmbedding

private lemma volume_image_cantorFullEmbed {d : ℕ} {b : Fin d → ℕ} (hb : ∀ i, 2 ≤ b i)
    (T : Set (∀ i : Fin d, ↥(digitCantorSet (b i) (Finset.range (b i))))) :
    volume (cantorFullEmbed b '' T) =
      Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Finset.range (b i))) T := by
  have hΛb : ∀ i, ∀ k ∈ Finset.range (b i), k < b i := fun _ _ hk ↦ Finset.mem_range.mp hk
  have _ : ∀ i, IsProbabilityMeasure (digitCantorSubtypeMeasure (b i) (Finset.range (b i))) :=
    fun i ↦ isProbabilityMeasure_digitCantorSubtypeMeasure
      (Finset.nonempty_range_iff.mpr (by have := hb i; omega)) (hΛb i)
  have hEmb := measurableEmbedding_cantorFullEmbed b
  have hcomap : Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Finset.range (b i))) =
      Measure.comap (cantorFullEmbed b) (volume : Measure (Fin d → ℝ)) := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [hEmb.comap_apply]
    have himg : cantorFullEmbed b '' Set.univ.pi s = Set.univ.pi (fun i ↦ Subtype.val '' s i) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩ i _; exact ⟨x i, hx i (Set.mem_univ i), rfl⟩
      · intro hy
        choose x hx using fun i ↦ hy i (Set.mem_univ i)
        exact ⟨x, fun i _ ↦ (hx i).1, funext fun i ↦ (hx i).2⟩
    rw [himg, volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsub : Subtype.val '' s i ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨⟨y, hy⟩, -, rfl⟩
      rwa [digitCantorSet_range_eq_Icc (hb i)] at hy
    rw [digitCantorSubtypeMeasure_apply (hΛb i),
      digitCantorMeasure_range_eq_volume_restrict_Icc (hb i),
      Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr hsub]
  rw [hcomap, hEmb.comap_apply]

/-- Sharp convergence half for Theorem 2.6: if `∑ ∏ min (ψ_i(n + 1)) 1 < ∞`, then
`shrinkingTargetSet b x₀ ψ` has Lebesgue measure `0`. -/
theorem volume_shrinkingTargetSet_eq_zero_of_min {d : ℕ} {b : Fin d → ℕ} {x₀ : Fin d → ℝ}
    {ψ : Fin d → ℕ → ℝ} (hb : ∀ i, 2 ≤ b i) (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ i n, 0 ≤ ψ i (n + 1))
    (hsum : Summable (fun n : ℕ ↦ ∏ i : Fin d, min (ψ i (n + 1)) 1)) :
    volume (shrinkingTargetSet b x₀ ψ) = 0 := by
  have hΛ : ∀ i, 2 ≤ (Finset.range (b i)).card := fun i ↦ by rw [Finset.card_range]; exact hb i
  have hΛb : ∀ i, ∀ k ∈ Finset.range (b i), k < b i := fun _ _ hk ↦ Finset.mem_range.mp hk
  let x₀_sub : ∀ i : Fin d, ↥(digitCantorSet (b i) (Finset.range (b i))) :=
    fun i ↦ ⟨x₀ i, (digitCantorSet_range_eq_Icc (hb i)).symm ▸ hx₀ i⟩
  have hsub : shrinkingTargetSet b x₀ ψ ⊆
      cantorFullEmbed b '' cantorShrinkingTargetSet b (fun i ↦ Finset.range (b i)) x₀_sub ψ := by
    intro x hx
    rw [mem_shrinkingTargetSet_iff] at hx
    let x_sub : ∀ i : Fin d, ↥(digitCantorSet (b i) (Finset.range (b i))) :=
      fun i ↦ ⟨x i, (digitCantorSet_range_eq_Icc (hb i)).symm ▸ hx.1 i⟩
    refine ⟨x_sub, ?_, rfl⟩
    rw [mem_cantorShrinkingTargetSet_iff]
    refine hx.2.mono fun n hn i ↦ ?_
    have hi := hn i
    rw [expandingMap_iterate_succ, Int.fract] at hi
    set m : ℤ := ⌊(b i : ℝ) ^ (n + 1) * x i⌋
    have hdiff : ((b i : ℝ) ^ (n + 1) * (x_sub i : ℝ) - (x₀_sub i : ℝ)) - (m : ℝ) =
        ((b i : ℝ) ^ (n + 1) * x i - (m : ℝ)) - x₀ i := by
      dsimp only [x_sub, x₀_sub]; ring
    calc Real.distToInt ((b i : ℝ) ^ (n + 1) * (x_sub i : ℝ) - (x₀_sub i : ℝ))
        ≤ |((b i : ℝ) ^ (n + 1) * (x_sub i : ℝ) - (x₀_sub i : ℝ)) - (m : ℝ)| := by
          rw [Real.distToInt_def]; exact round_le _ m
      _ = |((b i : ℝ) ^ (n + 1) * x i - (m : ℝ)) - x₀ i| := by rw [hdiff]
      _ < ψ i (n + 1) := hi
  have hsum' : Summable (fun n : ℕ ↦
      ∏ i : Fin d, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Finset.range (b i))) :=
    hsum.congr fun n ↦ Finset.prod_congr rfl fun i _ ↦ by
      rw [digitCantorDim_range_eq_one (hb i), Real.rpow_one]
  refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
  rw [volume_image_cantorFullEmbed hb]
  exact (measure_cantorShrinkingTargetSet_eq_zero_of_min hb hΛ hΛb hψ hsum').le

/-- Unconditional convergence half for Theorem 2.6: if `∑ ∏ ψ_i(n + 1) < ∞`,
then `shrinkingTargetSet b x₀ ψ` has Lebesgue measure `0`. -/
theorem volume_shrinkingTargetSet_eq_zero {d : ℕ} {b : Fin d → ℕ} {x₀ : Fin d → ℝ}
    {ψ : Fin d → ℕ → ℝ} (hb : ∀ i, 2 ≤ b i) (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ i n, 0 ≤ ψ i (n + 1))
    (hsum : Summable (fun n : ℕ ↦ ∏ i : Fin d, ψ i (n + 1))) :
    volume (shrinkingTargetSet b x₀ ψ) = 0 :=
  volume_shrinkingTargetSet_eq_zero_of_min hb hx₀ hψ <|
    Summable.of_nonneg_of_le
      (fun n ↦ Finset.prod_nonneg fun i _ ↦ le_min (hψ i n) zero_le_one)
      (fun n ↦ Finset.prod_le_prod₀ (fun i _ ↦ le_min (hψ i n) zero_le_one)
        fun _ _ ↦ min_le_left _ _)
      hsum

private lemma clampTarget_props {x₀ r : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hr_pos : 0 < r) (hr_half : r ≤ 1 / 2) :
    let c := min (max x₀ r) (1 - r)
    c ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ t : ℝ, |t - c| < r → t ∈ Set.Ico (0 : ℝ) 1 ∧ |t - x₀| < 2 * r := by
  intro c
  have hc_lo : r ≤ c := le_min (le_max_right x₀ r) (by linarith)
  have hc_hi : c ≤ 1 - r := min_le_right _ _
  have hc_dist : |c - x₀| ≤ r := by
    rw [abs_le]
    by_cases h1 : x₀ ≤ r
    · have hc_eq : c = r := by
        dsimp only [c]; rw [max_eq_right h1, min_eq_left (by linarith)]
      rw [hc_eq]; exact ⟨by linarith, by linarith [hx₀.1]⟩
    · by_cases h2 : x₀ ≤ 1 - r
      · have hc_eq : c = x₀ := by
          dsimp only [c]; rw [max_eq_left (le_of_not_ge h1), min_eq_left h2]
        rw [hc_eq]; exact ⟨by linarith, by linarith⟩
      · have hc_eq : c = 1 - r := by
          dsimp only [c]; rw [max_eq_left (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
        rw [hc_eq]; exact ⟨by linarith [hx₀.2], by linarith⟩
  refine ⟨⟨by linarith, by linarith⟩, fun t ht ↦ ?_⟩
  have ht_abs := abs_lt.mp ht
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  calc |t - x₀| = |(t - c) + (c - x₀)| := by ring_nf
    _ ≤ |t - c| + |c - x₀| := abs_add_le _ _
    _ < r + r := add_lt_add_of_lt_of_le ht hc_dist
    _ = 2 * r := by ring

/-- Sharp divergence half for Theorem 2.6: for every `x₀ ∈ [0, 1]^d` (including
boundary points with coordinates `0` or `1`) and arbitrary positive functions `ψ_i`, if
`∑ ∏ min (ψ_i(n + 1)) 1 = ∞`, then `shrinkingTargetSet b x₀ ψ` has Lebesgue measure `1`. -/
theorem volume_shrinkingTargetSet_eq_one_of_min {d : ℕ} {b : Fin d → ℕ} {x₀ : Fin d → ℝ}
    {ψ : Fin d → ℕ → ℝ} (hb : ∀ i, 2 ≤ b i) (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ i n, 0 < ψ i (n + 1))
    (hdiv : ¬ Summable (fun n : ℕ ↦ ∏ i : Fin d, min (ψ i (n + 1)) 1)) :
    volume (shrinkingTargetSet b x₀ ψ) = 1 := by
  let Λ : Fin d → Finset ℕ := fun i ↦ Finset.range (b i)
  have hΛ : ∀ i, 2 ≤ (Λ i).card := fun i ↦ by rw [Finset.card_range]; exact hb i
  have hΛb : ∀ i, ∀ k ∈ Λ i, k < b i := fun _ _ hk ↦ Finset.mem_range.mp hk
  let rad : Fin d → ℕ → ℝ := fun i n ↦ min (ψ i (n + 1)) 1 / 2
  have hrad_pos : ∀ i n, 0 < rad i n := fun i n ↦ half_pos (lt_min (hψ i n) zero_lt_one)
  have hrad_half : ∀ i n, rad i n ≤ 1 / 2 := fun i n ↦
    div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  let c : ℕ → Fin d → ℝ := fun n i ↦ min (max (x₀ i) (rad i n)) (1 - rad i n)
  have hc_mem : ∀ n i, c n i ∈ digitCantorSet (b i) (Λ i) := fun n i ↦ by
    rw [digitCantorSet_range_eq_Icc (hb i)]
    exact (clampTarget_props (hx₀ i) (hrad_pos i n) (hrad_half i n)).1
  have hdiv_rad : ¬ Summable (fun n : ℕ ↦
      ∏ i : Fin d, (rad i n) ^ digitCantorDim (b i) (Λ i)) := by
    have heq : (fun n : ℕ ↦ ∏ i : Fin d, (rad i n) ^ digitCantorDim (b i) (Λ i)) =
        fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ d) * ∏ i : Fin d, min (ψ i (n + 1)) 1 := by
      ext n
      simp only [rad, Λ, digitCantorDim_range_eq_one (hb _), Real.rpow_one, div_eq_inv_mul,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [heq]
    intro hsum
    have hne : ((2 : ℝ)⁻¹ ^ d) ≠ 0 := by positivity
    exact hdiv (by simpa [hne] using hsum.mul_left (((2 : ℝ)⁻¹ ^ d)⁻¹))
  let R : CantorPreimageIndex Λ → ∀ i : Fin d, Set ↥(digitCantorSet (b i) (Λ i)) :=
    fun α i ↦ {⟨cantorPreimage (b i) (fun k ↦ (α.2 i k).1) (c α.1 i),
      cantorPreimage_mem_digitCantorSet (hΛb i) (fun k ↦ (α.2 i k).2) (hc_mem α.1 i)⟩}
  let Ψ : Fin d → ℝ → ℝ := fun i t ↦ rad i (⌊t⌋₊ - 1) * cantorPreimageUbiquityFun b i t
  have hfull := measure_pi_rectLimsupSet_cantorPreimage_stage_eq_one hb hΛ hΛb c hc_mem rad
    hrad_pos (fun i n ↦ (hrad_half i n).trans (by norm_num)) hdiv_rad
  have hsub : cantorFullEmbed b '' rectLimsupSet R cantorPreimageWeight Ψ ⊆
      shrinkingTargetSet b x₀ ψ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_rectLimsupSet_iff] at hx
    rw [mem_shrinkingTargetSet_iff]
    refine ⟨fun i ↦ (digitCantorSet_range_eq_Icc (hb i)) ▸ (x i).2, ?_⟩
    refine (infinite_fst_image_of_infinite_sigma hx).mono ?_
    rintro n ⟨⟨m, w⟩, hmem, rfl⟩ i
    simp only [Set.mem_ofPred_eq, mem_rectNeighborhood_iff, R, Metric.thickening_singleton,
      Metric.mem_ball] at hmem
    have hi := hmem i
    change dist (x i : ℝ) (cantorPreimage (b i) (fun k ↦ (w i k).1) (c m i)) <
      Ψ i (cantorPreimageScale m) at hi
    rw [Real.dist_eq] at hi
    dsimp only [Ψ] at hi
    have hfl : ⌊cantorPreimageScale m⌋₊ - 1 = m := by
      rw [cantorPreimageScale_def, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
        Nat.floor_natCast, Nat.add_sub_cancel]
    rw [hfl, cantorPreimageUbiquityFun_apply_scale] at hi
    have hbm_pos : (0 : ℝ) < (b i : ℝ) ^ (m + 1) :=
      pow_pos (by exact_mod_cast (show 0 < b i by have := hb i; omega)) _
    let M : ℕ := ∑ k : Fin (m + 1), (w i k).1 * (b i) ^ (m + 1 - 1 - k.1)
    let t : ℝ := (b i : ℝ) ^ (m + 1) * (x i : ℝ) - (M : ℝ)
    have hpre := cantorPreimage_mul_pow_eq (b i) (by have := hb i; omega)
      (fun k ↦ (w i k).1) (c m i)
    have htc : |t - c m i| < rad i m := by
      have heq : t - c m i = (b i : ℝ) ^ (m + 1) *
          ((x i : ℝ) - cantorPreimage (b i) (fun k ↦ (w i k).1) (c m i)) := by
        dsimp only [t, M]; linarith
      rw [heq, abs_mul, abs_of_pos hbm_pos]
      calc (b i : ℝ) ^ (m + 1) * |(x i : ℝ) - cantorPreimage (b i) (fun k ↦ (w i k).1) (c m i)|
          < (b i : ℝ) ^ (m + 1) * (rad i m * ((b i : ℝ) ^ (m + 1))⁻¹) :=
            mul_lt_mul_of_pos_left hi hbm_pos
        _ = rad i m := by field_simp [hbm_pos.ne']
    have ⟨ht_Ico, ht_close⟩ :=
      (clampTarget_props (hx₀ i) (hrad_pos i m) (hrad_half i m)).2 t htc
    have hfract : (expandingMap (b i))^[m + 1] (cantorFullEmbed b x i) = t := by
      rw [expandingMap_iterate_succ]
      have hsum_eq : (b i : ℝ) ^ (m + 1) * (cantorFullEmbed b x i) = t + ((M : ℤ) : ℝ) := by
        simp only [cantorFullEmbed, t, Int.cast_natCast]; ring
      rw [hsum_eq, Int.fract_add_intCast, Int.fract_eq_self.mpr ht_Ico]
    rw [hfract]
    have h2rad : 2 * rad i m = min (ψ i (m + 1)) 1 := by dsimp only [rad]; ring
    exact ht_close.trans_le (h2rad.le.trans (min_le_left _ _))
  have hcube_vol : volume (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [volume_pi_pi]; simp [Real.volume_Icc]
  have hle1 : volume (shrinkingTargetSet b x₀ ψ) ≤ 1 :=
    (measure_mono (show shrinkingTargetSet b x₀ ψ ⊆
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) from fun _ hx ↦ hx.1)).trans_eq hcube_vol
  have hge1 : 1 ≤ volume (shrinkingTargetSet b x₀ ψ) :=
    calc (1 : ℝ≥0∞) = Measure.pi (fun i ↦ digitCantorSubtypeMeasure (b i) (Λ i))
            (rectLimsupSet R cantorPreimageWeight Ψ) := hfull.symm
      _ = volume (cantorFullEmbed b '' rectLimsupSet R cantorPreimageWeight Ψ) :=
            (volume_image_cantorFullEmbed hb _).symm
      _ ≤ volume (shrinkingTargetSet b x₀ ψ) := measure_mono hsub
  exact le_antisymm hle1 hge1

/-- Divergence half for Theorem 2.6 under a uniform upper bound on `ψ` (in
particular when `ψ_i ≤ 1`). -/
theorem volume_shrinkingTargetSet_eq_one {d : ℕ} {b : Fin d → ℕ} {x₀ : Fin d → ℝ}
    {ψ : Fin d → ℕ → ℝ} (hb : ∀ i, 2 ≤ b i) (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ i n, 0 < ψ i (n + 1)) (hbd : ∃ C, ∀ i n, ψ i (n + 1) ≤ C)
    (hdiv : ¬ Summable (fun n : ℕ ↦ ∏ i : Fin d, ψ i (n + 1))) :
    volume (shrinkingTargetSet b x₀ ψ) = 1 := by
  refine volume_shrinkingTargetSet_eq_one_of_min hb hx₀ hψ ?_
  have hdiv' : ¬ Summable (fun n : ℕ ↦ ∏ i : Fin d, (ψ i (n + 1)) ^ (1 : ℝ)) := by
    simpa only [Real.rpow_one] using hdiv
  simpa only [Real.rpow_one] using
    not_summable_min_rpow_of_bddAbove (fun _ ↦ zero_le_one) hψ hbd hdiv'

/-- Exact zero-measure characterization for Theorem 2.6. -/
theorem volume_shrinkingTargetSet_eq_zero_iff {d : ℕ} {b : Fin d → ℕ} {x₀ : Fin d → ℝ}
    {ψ : Fin d → ℕ → ℝ} (hb : ∀ i, 2 ≤ b i) (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ i n, 0 < ψ i (n + 1)) :
    volume (shrinkingTargetSet b x₀ ψ) = 0 ↔
      Summable (fun n : ℕ ↦ ∏ i : Fin d, min (ψ i (n + 1)) 1) := by
  refine ⟨fun h0 ↦ ?_,
    volume_shrinkingTargetSet_eq_zero_of_min hb hx₀ (fun i n ↦ (hψ i n).le)⟩
  by_contra hdiv
  exact zero_ne_one (h0.symm.trans (volume_shrinkingTargetSet_eq_one_of_min hb hx₀ hψ hdiv))

/-- Exact full-measure characterization for Theorem 2.6. -/
theorem volume_shrinkingTargetSet_eq_one_iff {d : ℕ} {b : Fin d → ℕ} {x₀ : Fin d → ℝ}
    {ψ : Fin d → ℕ → ℝ} (hb : ∀ i, 2 ≤ b i) (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ i n, 0 < ψ i (n + 1)) :
    volume (shrinkingTargetSet b x₀ ψ) = 1 ↔
      ¬ Summable (fun n : ℕ ↦ ∏ i : Fin d, min (ψ i (n + 1)) 1) := by
  refine ⟨fun h1 hsum ↦ ?_, volume_shrinkingTargetSet_eq_one_of_min hb hx₀ hψ⟩
  exact zero_ne_one ((volume_shrinkingTargetSet_eq_zero_of_min hb hx₀
    (fun i n ↦ (hψ i n).le) hsum).symm.trans h1)

/-- Zero-one law for Theorem 2.6: for any `b_i ≥ 2`, `x₀ ∈ [0, 1]^d`, and positive
functions `ψ_i`, the Lebesgue measure of `shrinkingTargetSet b x₀ ψ` is `0` or `1`. -/
theorem volume_shrinkingTargetSet_zero_or_one {d : ℕ} {b : Fin d → ℕ} {x₀ : Fin d → ℝ}
    {ψ : Fin d → ℕ → ℝ} (hb : ∀ i, 2 ≤ b i) (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ i n, 0 < ψ i (n + 1)) :
    volume (shrinkingTargetSet b x₀ ψ) = 0 ∨ volume (shrinkingTargetSet b x₀ ψ) = 1 := by
  by_cases hsum : Summable (fun n : ℕ ↦ ∏ i : Fin d, min (ψ i (n + 1)) 1)
  · exact Or.inl (volume_shrinkingTargetSet_eq_zero_of_min hb hx₀ (fun i n ↦ (hψ i n).le) hsum)
  · exact Or.inr (volume_shrinkingTargetSet_eq_one_of_min hb hx₀ hψ hsum)

end ExpandingMaps

/-! ### Sharpness Counterexample: Unbounded Target Functions in Dimension $d = 2$ -/

section UnboundedCounterexample

/-- Counterexample showing that the divergence halves of Theorem 2.6 and Section 4
require boundedness (or truncation to `min (ψ_i(n + 1)) 1`) in dimension `d ≥ 2`: for
`b = ![2, 2]`, `x₀ = ![1 / 2, 1 / 2]`, `ψ 0 n = ((n : ℝ) + 1) ^ 2`, and
`ψ 1 n = (((n : ℝ) + 1) ^ 3)⁻¹`, all `ψ_i(n + 1)` are positive and
`∑ ∏ ψ_i(n + 1) = ∑ (n + 2)⁻¹ = ∞`, yet both `shrinkingTargetSet b x₀ ψ` and the full-digit
`cantorShrinkingTargetSet` have measure `0`. -/
theorem exists_counterexample_shrinkingTarget_unbounded :
    ∃ (b : Fin 2 → ℕ) (x₀ : Fin 2 → ℝ) (ψ : Fin 2 → ℕ → ℝ)
      (x₀_sub : ∀ i : Fin 2, ↥(digitCantorSet (b i) (Finset.range (b i)))),
      b = ![2, 2] ∧
      x₀ = ![(1 : ℝ) / 2, (1 : ℝ) / 2] ∧
      (∀ i, (x₀_sub i : ℝ) = x₀ i) ∧
      (∀ i n, 0 < ψ i (n + 1)) ∧
      (¬ Summable (fun n : ℕ ↦ ∏ i : Fin 2, ψ i (n + 1))) ∧
      (¬ Summable (fun n : ℕ ↦
        ∏ i : Fin 2, (ψ i (n + 1)) ^ digitCantorDim (b i) (Finset.range (b i)))) ∧
      volume (shrinkingTargetSet b x₀ ψ) = 0 ∧
      Measure.pi (fun i : Fin 2 ↦ digitCantorSubtypeMeasure (b i) (Finset.range (b i)))
        (cantorShrinkingTargetSet b (fun i ↦ Finset.range (b i)) x₀_sub ψ) = 0 := by
  let b : Fin 2 → ℕ := fun _ ↦ 2
  let x₀ : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let ψ : Fin 2 → ℕ → ℝ := fun i n ↦
    if i = 0 then ((n : ℝ) + 1) ^ 2 else (((n : ℝ) + 1) ^ 3)⁻¹
  have hb : ∀ i : Fin 2, 2 ≤ b i := fun _ ↦ le_rfl
  have hx₀ : ∀ i : Fin 2, x₀ i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by norm_num [x₀]
  let x₀_sub : ∀ i : Fin 2, ↥(digitCantorSet (b i) (Finset.range (b i))) :=
    fun i ↦ ⟨x₀ i, (digitCantorSet_range_eq_Icc (hb i)).symm ▸ hx₀ i⟩
  have hψ_pos : ∀ i n, 0 < ψ i (n + 1) := fun i n ↦ by
    fin_cases i <;> dsimp only [ψ] <;> positivity
  have hprod_eq : (fun n : ℕ ↦ ∏ i : Fin 2, ψ i (n + 1)) =
      fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ))⁻¹ := by
    ext n
    rw [Fin.prod_univ_two]
    dsimp only [ψ]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    field_simp [hne]
  have hdiv : ¬ Summable (fun n : ℕ ↦ ∏ i : Fin 2, ψ i (n + 1)) := by
    rw [hprod_eq]
    exact (summable_nat_add_iff 2 (f := fun n : ℕ ↦ ((n : ℝ))⁻¹)).not.mpr
      Real.not_summable_natCast_inv
  have hdiv_cantor : ¬ Summable (fun n : ℕ ↦
      ∏ i : Fin 2, (ψ i (n + 1)) ^ digitCantorDim (b i) (Finset.range (b i))) := by
    simpa only [digitCantorDim_range_eq_one (hb _), Real.rpow_one] using hdiv
  have hmin_eq : (fun n : ℕ ↦ ∏ i : Fin 2, min (ψ i (n + 1)) 1) =
      fun n : ℕ ↦ ((((n + 2 : ℕ) : ℝ)) ^ 3)⁻¹ := by
    ext n
    rw [Fin.prod_univ_two]
    dsimp only [ψ]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    have h12 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ h12
    have hle1 : (((n : ℝ) + 2) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h12)
    rw [min_eq_right hge1, min_eq_left hle1, one_mul]
  have hsum_min : Summable (fun n : ℕ ↦ ∏ i : Fin 2, min (ψ i (n + 1)) 1) := by
    rw [hmin_eq]
    exact (summable_nat_add_iff 2 (f := fun n : ℕ ↦ (((n : ℝ)) ^ 3)⁻¹)).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
  have hsum_min_cantor : Summable (fun n : ℕ ↦
      ∏ i : Fin 2, (min (ψ i (n + 1)) 1) ^ digitCantorDim (b i) (Finset.range (b i))) := by
    simpa only [digitCantorDim_range_eq_one (hb _), Real.rpow_one] using hsum_min
  have hvol0 : volume (shrinkingTargetSet b x₀ ψ) = 0 :=
    volume_shrinkingTargetSet_eq_zero_of_min hb hx₀ (fun i n ↦ (hψ_pos i n).le) hsum_min
  have hcantor0 :
      Measure.pi (fun i : Fin 2 ↦ digitCantorSubtypeMeasure (b i) (Finset.range (b i)))
        (cantorShrinkingTargetSet b (fun i ↦ Finset.range (b i)) x₀_sub ψ) = 0 :=
    measure_cantorShrinkingTargetSet_eq_zero_of_min hb
      (fun _ ↦ by rw [Finset.card_range])
      (fun _ _ hk ↦ Finset.mem_range.mp hk)
      (fun i n ↦ (hψ_pos i n).le) hsum_min_cantor
  refine ⟨b, x₀, ψ, x₀_sub, ?_, ?_, fun _ ↦ rfl, hψ_pos, hdiv, hdiv_cantor, hvol0, hcantor0⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl

end UnboundedCounterexample

end Papers.arxiv_2303_17134
