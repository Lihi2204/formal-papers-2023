module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.TruncatedRegularity
public import Papers.arxiv_2303_13171.TimePartition
public import Papers.arxiv_2303_13171.GridEulerBridge

import PaperLib.Probability.VariationalSPDE.CylindricalAlgebra
import PaperLib.Probability.VariationalSPDE.CylindricalDensity
import PaperLib.Probability.VariationalSPDE.CylindricalGrid
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Drift and Diffusion Discretization $L^2(\Omega)$ Bounds on Partitions

This module proves the martingale-Taylor $L^2(\Omega)$ drift discretization estimate and the
piecewise-constant diffusion discretization and Doob maximal bounds on arbitrary partitions of
`[0, T]` used in Lemma 3 and Proposition 2
of Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven by
countably dimensional Wiener process* (`arXiv:2303.13171`, submitted 2023-03-23) under standard
Lean axioms:

1. **Grid Euler diffusion cylindrical representation, Doob $L^2$ maximal bound, and Itô
   discretization error**: identifies `gridEulerDiff` with `cylindricalElemIntegral`, proves
   `integral_sq_sSup_gridEulerDiff_le`, and bounds $\mathbb{E}|B^M(t) - \widetilde{B}_n^M(t)|^2$
   by `2 * C₂^2 * T * π.meshSize^2` (`integral_sq_wienerInt_sub_gridEulerDiff_le`).
2. **Drift discretization $L^2(\Omega)$ bound (`\tilde{A}_{n,1} + \tilde{A}_{n,2}`)**: combines
   `(A1)` time-Lipschitz regularity, `(A4)` $C^{1,1}$ Taylor expansion, and martingale increment
   orthogonality (`integral_sq_drift_step_error_le`).

## Main declarations

* `Papers.arxiv_2303_13171.cylindricalElemIntegral_eq_gridEulerDiff`,
  `Papers.arxiv_2303_13171.integral_sq_sSup_gridEulerDiff_le`,
  `Papers.arxiv_2303_13171.integral_sq_wienerInt_sub_gridEulerDiff_le`: cylindrical elementary
  representation, Doob maximal bound, and $O(\pi.\text{meshSize}^2)$ Itô discretization bound for
  `gridEulerDiff`.
* `Papers.arxiv_2303_13171.integral_sq_drift_step_error_le`: uniform $O(\pi.\text{meshSize}^2)$
  $L^2(\Omega)$ bound on the subinterval drift discretization error.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * Appendix proof of Proposition 2 (`\label{prop:findim}`, eqs. `(31)`–`(35)`):
    `integral_sq_wienerInt_sub_gridEulerDiff_le`, `integral_sq_drift_step_error_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Cylindrical elementary representation and bounds for `gridEulerDiff` -/

section DiffusionDiscretization

private lemma continuous_finset_sum_dd {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rwa [heq]

/-- On `[0, T]`, `gridEulerDiff W M π.steps π.grid σ t ω` coincides with the elementary cylindrical
stochastic integral of the left-endpoint frozen diffusion operator `diffOp M σ (π.grid j)`. -/
theorem cylindricalElemIntegral_eq_gridEulerDiff {Ω : Type*}
    (W : ℕ → ℝ≥0 → Ω → ℝ) {T : ℝ} (π : TimePartition T) (σ : ℝ → SeqL2) (M : ℕ)
    (t : ℝ) (ω : Ω) :
    cylindricalElemIntegral seqBasis W (fun j ↦ min (π.grid j).toNNReal t.toNNReal)
      (fun j ω' ↦ diffOp M σ (π.grid j).toNNReal ω') (range M) π.steps ω =
      gridEulerDiff W M π.steps π.grid σ t ω := by
  rw [cylindricalElemIntegral_apply, gridEulerDiff_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < π.steps := Finset.mem_range.mp hj
  have hstep : π.grid j ≤ π.grid (j + 1) :=
    π.monotoneOn hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)
  have hgj_nn : 0 ≤ π.grid j := (π.grid_mem_Icc hj_lt.le).1
  have hψ (m : ℕ) (hm : m ∈ range M) :
      diffOp M σ (π.grid j).toNNReal ω (seqBasis m) = σ (π.grid j) m := by
    have hm_lt : m < M := Finset.mem_range.mp hm
    rw [diffOp_apply_seqBasis, ite_eq_left hm_lt, Real.coe_toNNReal (π.grid j) hgj_nn]
  by_cases h1 : π.grid (j + 1) ≤ t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    have hmin1 : min (π.grid (j + 1)).toNNReal t.toNNReal = (π.grid (j + 1)).toNNReal :=
      min_eq_left (Real.toNNReal_le_toNNReal h1)
    have hmin0 : min (π.grid j).toNNReal t.toNNReal = (π.grid j).toNNReal :=
      min_eq_left (Real.toNNReal_le_toNNReal (hstep.trans h1))
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hmin1, hmin0, hψ m hm, smul_eq_mul, mul_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have hmin1 : min (π.grid (j + 1)).toNNReal t.toNNReal = t.toNNReal :=
      min_eq_right (Real.toNNReal_le_toNNReal (le_of_not_ge h1))
    by_cases h2 : π.grid j < t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      have hmin0 : min (π.grid j).toNNReal t.toNNReal = (π.grid j).toNNReal :=
        min_eq_left (Real.toNNReal_le_toNNReal h2.le)
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hmin1, hmin0, hψ m hm, smul_eq_mul, mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have hmin0 : min (π.grid j).toNNReal t.toNNReal = t.toNNReal :=
        min_eq_right (Real.toNNReal_le_toNNReal (le_of_not_gt h2))
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hmin1, hmin0, sub_self, zero_smul]

/-- Every sample path `t ↦ gridEulerDiff W M π.steps π.grid σ t ω` is continuous on `ℝ`. -/
theorem continuous_gridEulerDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T : ℝ} (π : TimePartition T)
    (σ : ℝ → SeqL2) (M : ℕ) (ω : Ω) :
    Continuous (fun t : ℝ ↦ gridEulerDiff W M π.steps π.grid σ t ω) := by
  have heq : (fun t : ℝ ↦ gridEulerDiff W M π.steps π.grid σ t ω) =
      fun t : ℝ ↦ cylindricalElemIntegral seqBasis W
        (fun j ↦ min (π.grid j).toNNReal t.toNNReal)
        (fun j ω' ↦ diffOp M σ (π.grid j).toNNReal ω') (range M) π.steps ω := by
    ext t; exact (cylindricalElemIntegral_eq_gridEulerDiff W π σ M t ω).symm
  rw [heq]
  simp only [cylindricalElemIntegral_apply, smul_eq_mul]
  refine continuous_finset_sum_dd (range π.steps) fun j _ ↦
    continuous_finset_sum_dd (range M) fun m _ ↦ ?_
  refine Continuous.mul ?_ continuous_const
  exact ((hW.continuous_path m ω).comp
      (continuous_const.min continuous_real_toNNReal)).sub
    ((hW.continuous_path m ω).comp (continuous_const.min continuous_real_toNNReal))

/-- `ℱ t.toNNReal`-strong measurability and `L^2(P)` membership of `gridEulerDiff`. -/
theorem stronglyMeasurable_and_memLp_gridEulerDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T : ℝ} (π : TimePartition T)
    (σ : ℝ → SeqL2) (M : ℕ) (t : ℝ) :
    StronglyMeasurable[ℱ t.toNNReal] (gridEulerDiff W M π.steps π.grid σ t) ∧
      MemLp (gridEulerDiff W M π.steps π.grid σ t) 2 P := by
  have := hW.isProbabilityMeasure
  let τ_π (j : ℕ) : ℝ≥0 := (π.grid j).toNNReal
  let Ψ_π (j : ℕ) (ω : Ω) : SeqL2 →L[ℝ] ℝ := diffOp M σ (τ_π j) ω
  have hτ_mono : MonotoneOn τ_π (Set.Iic π.steps) :=
    fun i hi j hj hij ↦ Real.toNNReal_le_toNNReal (π.monotoneOn hi hj hij)
  have hΨ_const (j : ℕ) (m : ℕ) :
      (fun ω : Ω ↦ Ψ_π j ω (seqBasis m)) = fun _ ↦ projL2 M (σ (τ_π j : ℝ)) m := by
    ext ω; dsimp only [Ψ_π]; rw [diffOp_apply_seqBasis, projL2_apply]
  have hΨ_sm (j : ℕ) (_ : j < π.steps) (m : ℕ) (_ : m ∈ range M) :
      StronglyMeasurable[ℱ (τ_π j)] (fun ω ↦ Ψ_π j ω (seqBasis m)) := by
    rw [hΨ_const]; exact stronglyMeasurable_const
  have hΨ_mem (j : ℕ) (_ : j < π.steps) (m : ℕ) (_ : m ∈ range M) :
      MemLp (fun ω ↦ Ψ_π j ω (seqBasis m)) 2 P := by
    rw [hΨ_const]; exact memLp_const _
  have hmart := martingale_cylindricalElemIntegral_min hW seqBasis hτ_mono hΨ_sm hΨ_mem
  have hmem := memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis hτ_mono
    hΨ_sm hΨ_mem t.toNNReal
  have heq : gridEulerDiff W M π.steps π.grid σ t =
      cylindricalElemIntegral seqBasis W (fun j ↦ min (τ_π j) t.toNNReal)
        Ψ_π (range M) π.steps := by
    ext ω; exact (cylindricalElemIntegral_eq_gridEulerDiff W π σ M t ω).symm
  rw [heq]
  exact ⟨hmart.stronglyAdapted t.toNNReal, hmem⟩

/-- Doob $L^2$ maximal bound on `[0, T]` for `gridEulerDiff`:
`E[sup_{0 ≤ t ≤ T} |gridEulerDiff ... t|^2] ≤ 4 * (C₂ * (1 + T))^2 * T`. -/
theorem integral_sq_sSup_gridEulerDiff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (π : TimePartition T) (M : ℕ) :
    MemLp (fun ω ↦ sSup ((fun q : ℝ≥0 ↦ |gridEulerDiff W M π.steps π.grid σ (q : ℝ) ω|) ''
      Set.Iic ⟨T, hσ.pos_T.le⟩)) 2 P ∧
      ∫ ω, (sSup ((fun q : ℝ≥0 ↦ |gridEulerDiff W M π.steps π.grid σ (q : ℝ) ω|) ''
        Set.Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 ∂P ≤ 4 * (C₂ * (1 + T)) ^ 2 * T := by
  have := hW.isProbabilityMeasure
  let T₀ : ℝ≥0 := ⟨T, hσ.pos_T.le⟩
  let τ_π (j : ℕ) : ℝ≥0 := (π.grid j).toNNReal
  let Ψ_π (j : ℕ) (ω : Ω) : SeqL2 →L[ℝ] ℝ := diffOp M σ (τ_π j) ω
  have hτ_mono : MonotoneOn τ_π (Set.Iic π.steps) :=
    fun i hi j hj hij ↦ Real.toNNReal_le_toNNReal (π.monotoneOn hi hj hij)
  have hΨ_const (j : ℕ) (m : ℕ) :
      (fun ω : Ω ↦ Ψ_π j ω (seqBasis m)) = fun _ ↦ projL2 M (σ (τ_π j : ℝ)) m := by
    ext ω; dsimp only [Ψ_π]; rw [diffOp_apply_seqBasis, projL2_apply]
  have hΨ_sm (j : ℕ) (_ : j < π.steps) (m : ℕ) (_ : m ∈ range M) :
      StronglyMeasurable[ℱ (τ_π j)] (fun ω ↦ Ψ_π j ω (seqBasis m)) := by
    rw [hΨ_const]; exact stronglyMeasurable_const
  have hΨ_mem (j : ℕ) (_ : j < π.steps) (m : ℕ) (_ : m ∈ range M) :
      MemLp (fun ω ↦ Ψ_π j ω (seqBasis m)) 2 P := by
    rw [hΨ_const]; exact memLp_const _
  let M_stop : ℝ≥0 → Ω → ℝ := fun q ω ↦
    cylindricalElemIntegral seqBasis W (fun j ↦ min (τ_π j) (min q T₀)) Ψ_π (range M) π.steps ω
  have hmart : Martingale M_stop ℱ P :=
    martingale_comp_min_const
      (martingale_cylindricalElemIntegral_min hW seqBasis hτ_mono hΨ_sm hΨ_mem) T₀
  have hcont : ∀ᵐ ω ∂P, Continuous (fun q : ℝ≥0 ↦ M_stop q ω) :=
    Eventually.of_forall fun ω ↦ by
      have heq : (fun q : ℝ≥0 ↦ M_stop q ω) =
          fun q : ℝ≥0 ↦ gridEulerDiff W M π.steps π.grid σ ((min q T₀ : ℝ≥0) : ℝ) ω := by
        ext q
        have h1 := cylindricalElemIntegral_eq_gridEulerDiff W π σ M ((min q T₀ : ℝ≥0) : ℝ) ω
        rwa [Real.toNNReal_coe] at h1
      rw [heq]
      exact (continuous_gridEulerDiff hW π σ M ω).comp
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  have hMT : MemLp (M_stop T₀) 2 P := by
    simpa [M_stop] using memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis
      hτ_mono hΨ_sm hΨ_mem T₀
  obtain ⟨hmem_sup, hdoob⟩ := memLp_and_integral_sq_sSup_norm_Iic_le hmart hcont T₀ hMT
  have hsup_eq (ω : Ω) :
      sSup ((fun q : ℝ≥0 ↦ ‖M_stop q ω‖) '' Set.Iic T₀) =
        sSup ((fun q : ℝ≥0 ↦ |gridEulerDiff W M π.steps π.grid σ (q : ℝ) ω|) '' Set.Iic T₀) := by
    congr 1; ext y; simp only [Set.mem_image, Set.mem_Iic, Real.norm_eq_abs]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q, hq, ?_⟩
      dsimp only [M_stop, τ_π, Ψ_π]
      rw [min_eq_left hq]
      have h1 := cylindricalElemIntegral_eq_gridEulerDiff W π σ M (q : ℝ) ω
      rw [Real.toNNReal_coe] at h1
      exact congrArg abs h1.symm
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q, hq, ?_⟩
      dsimp only [M_stop, τ_π, Ψ_π]
      rw [min_eq_left hq]
      have h1 := cylindricalElemIntegral_eq_gridEulerDiff W π σ M (q : ℝ) ω
      rw [Real.toNNReal_coe] at h1
      exact congrArg abs h1
  simp_rw [hsup_eq] at hmem_sup hdoob
  refine ⟨hmem_sup, hdoob.trans ?_⟩
  have hiso := integral_norm_sq_cylindricalElemIntegral_sub_eq hW.isCylindricalPreBrownian
    seqBasis hτ_mono (n₂ := 0) (F₂ := ∅) (τ₂ := fun _ ↦ 0) (Ψ₂ := fun _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ le_rfl) hΨ_sm hΨ_mem
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) T₀
  have hMT_eq : ∫ ω, ‖M_stop T₀ ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Icc (0 : ℝ) T₀,
        (hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω).hilbertSchmidtNorm ^ 2) ∂P := by
    simpa [M_stop, cylindricalElemIntegral_def, hsStepApprox_def] using hiso
  rw [hMT_eq]
  have hstep_int := (integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) seqBasis (T := T₀) le_rfl
    hτ_mono hΨ_sm hΨ_mem).2
  have hinner_bd (ω : Ω) :
      ∫ s in Icc (0 : ℝ) T₀,
        (hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω).hilbertSchmidtNorm ^ 2 ≤
        (C₂ * (1 + T)) ^ 2 * T := by
    rw [integral_hilbertSchmidtNorm_sq_hsStepApprox seqBasis (range M) hτ_mono Ψ_π T₀ ω]
    have hterm (j : ℕ) (hj : j ∈ range π.steps) :
        ((min (τ_π (j + 1)) T₀ : ℝ) - (min (τ_π j) T₀ : ℝ)) *
          ∑ m ∈ range M, ‖Ψ_π j ω (seqBasis m)‖ ^ 2 ≤
          (π.grid (j + 1) - π.grid j) * (C₂ * (1 + T)) ^ 2 := by
      have hj_lt : j < π.steps := Finset.mem_range.mp hj
      have hg0 := π.grid_mem_Icc hj_lt.le
      have hg1 := π.grid_mem_Icc (Nat.succ_le_of_lt hj_lt)
      have hm0 : min (τ_π j : ℝ) (T₀ : ℝ) = π.grid j := by
        rw [Real.coe_toNNReal _ hg0.1]; exact min_eq_left hg0.2
      have hm1 : min (τ_π (j + 1) : ℝ) (T₀ : ℝ) = π.grid (j + 1) := by
        rw [Real.coe_toNNReal _ hg1.1]; exact min_eq_left hg1.2
      rw [hm1, hm0]
      have hsum_norm :
          ∑ m ∈ range M, ‖Ψ_π j ω (seqBasis m)‖ ^ 2 = ‖projL2 M (σ (π.grid j))‖ ^ 2 := by
        rw [norm_projL2_sq]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < M := Finset.mem_range.mp hm
        dsimp only [Ψ_π, τ_π]
        rw [diffOp_apply_seqBasis, ite_eq_left hm_lt, Real.coe_toNNReal _ hg0.1,
          Real.norm_eq_abs, sq_abs]
      rw [hsum_norm]
      have hnorm_le : ‖projL2 M (σ (π.grid j))‖ ^ 2 ≤ (C₂ * (1 + T)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          ((norm_projL2_le M _).trans (hσ.norm_le hg0)) 2
      exact mul_le_mul_of_nonneg_left hnorm_le (π.step_pos hj_lt).le
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_mul]
    have htel (k : ℕ) : ∑ j ∈ range k, (π.grid (j + 1) - π.grid j) = π.grid k - π.grid 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htel π.steps, π.grid_last, π.grid_zero, sub_zero, mul_comm]
  calc 4 * ∫ ω, (∫ s in Icc (0 : ℝ) T₀,
          (hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω).hilbertSchmidtNorm ^ 2) ∂P
      ≤ 4 * ∫ _ : Ω, (C₂ * (1 + T)) ^ 2 * T ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono hstep_int (integrable_const _) hinner_bd)
          (by norm_num)
    _ = 4 * (C₂ * (1 + T)) ^ 2 * T := by simp [mul_assoc]

/-- Itô discretization $L^2(\Omega)$ bound between `wienerInt` and `gridEulerDiff`:
`E[|B^M(t) - B̃_n^M(t)|^2] ≤ 2 * C₂^2 * T * π.meshSize^2` for all `t ∈ [0, T]`. -/
theorem integral_sq_wienerInt_sub_gridEulerDiff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (π : TimePartition T) (M : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ ω, |wienerInt ℱ W P T σ M t.toNNReal ω -
      gridEulerDiff W M π.steps π.grid σ t ω| ^ 2 ∂P ≤
      2 * C₂ ^ 2 * T * π.meshSize ^ 2 := by
  have := hW.isProbabilityMeasure
  have hI := isCylindricalHSWienerIntegral_wienerInt hW hσ M
  let T₀ : ℝ≥0 := ⟨T, hσ.pos_T.le⟩
  let t₀ : ℝ≥0 := t.toNNReal
  have ht₀ : t₀ ≤ T₀ := Real.toNNReal_le_iff_le_coe.mpr ht.2
  let τ_π (j : ℕ) : ℝ≥0 := (π.grid j).toNNReal
  let Ψ_π (j : ℕ) (ω : Ω) : SeqL2 →L[ℝ] ℝ := diffOp M σ (τ_π j) ω
  have hτ_π : MonotoneOn τ_π (Set.Iic π.steps) :=
    fun i hi j hj hij ↦ Real.toNNReal_le_toNNReal (π.monotoneOn hi hj hij)
  have hΨ_const (j : ℕ) (m : ℕ) :
      (fun ω : Ω ↦ Ψ_π j ω (seqBasis m)) = fun _ ↦ projL2 M (σ (τ_π j : ℝ)) m := by
    ext ω; dsimp only [Ψ_π]; rw [diffOp_apply_seqBasis, projL2_apply]
  have hΨ_π_sm (j : ℕ) (_ : j < π.steps) (m : ℕ) (_ : m ∈ range M) :
      StronglyMeasurable[ℱ (τ_π j)] (fun ω ↦ Ψ_π j ω (seqBasis m)) := by
    rw [hΨ_const]; exact stronglyMeasurable_const
  have hΨ_π_mem (j : ℕ) (_ : j < π.steps) (m : ℕ) (_ : m ∈ range M) :
      MemLp (fun ω ↦ Ψ_π j ω (seqBasis m)) 2 P := by
    rw [hΨ_const]; exact memLp_const _
  obtain ⟨n, F, τ, Ψ, -, hτ, hΨm, -, hΨ₂, hstep_lim⟩ :=
    exists_hsStepApprox_tendsto seqBasis T₀ hI.isStronglyProgressiveOn
      (fun q hq ω ↦ hI.isHilbertSchmidt hq ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  let E (m : ℕ) (ω : Ω) : ℝ :=
    cylindricalElemIntegral seqBasis W (fun i ↦ min (τ m i) t₀) (Ψ m) (F m) (n m) ω
  let E_π (ω : Ω) : ℝ :=
    cylindricalElemIntegral seqBasis W (fun j ↦ min (τ_π j) t₀) Ψ_π (range M) π.steps ω
  have hE_π_eq : E_π = gridEulerDiff W M π.steps π.grid σ t := by
    ext ω; exact cylindricalElemIntegral_eq_gridEulerDiff W π σ M t ω
  have hE_lim : Tendsto (fun m ↦ ∫ ω, ‖E m ω - wienerInt ℱ W P T σ M t₀ ω‖ ^ 2 ∂P)
      atTop (𝓝 0) :=
    hI.tendsto_elemIntegral ht₀ (fun m ↦ (hτ m).monotoneOn) hΨm hΨ₂
      (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
        (fun m ↦ integral_hs_diff_Icc_le seqBasis T₀ hI.isStronglyProgressiveOn
          (fun q hq ω ↦ hI.isHilbertSchmidt hq ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
          hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m).monotoneOn (hΨm m) (hΨ₂ m) ht₀)
        hstep_lim)
  have hE_mem (m : ℕ) : MemLp (E m) 2 P :=
    memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis (hτ m).monotoneOn
      (hΨm m) (hΨ₂ m) t₀
  have hE_π_mem : MemLp E_π 2 P :=
    memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis hτ_π hΨ_π_sm hΨ_π_mem t₀
  have hI_mem : MemLp (wienerInt ℱ W P T σ M t₀) 2 P :=
    hI.hasContinuousSupMoment.memLp_eval ht₀
  have hdiff_lim : Tendsto (fun m ↦ ∫ ω, ‖(E m ω - E_π ω) -
        (wienerInt ℱ W P T σ M t₀ ω - E_π ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    refine hE_lim.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [sub_sub_sub_cancel_right]
  have hnorm_lim : Tendsto (fun m ↦ ∫ ω, ‖E m ω - E_π ω‖ ^ 2 ∂P) atTop
      (𝓝 (∫ ω, ‖wienerInt ℱ W P T σ M t₀ ω - E_π ω‖ ^ 2 ∂P)) := by
    have h := tendsto_setIntegral_norm_sq_of_tendsto_L2
      (fun m ↦ (hE_mem m).sub hE_π_mem) (hI_mem.sub hE_π_mem) hdiff_lim (A := univ)
    simpa [Measure.restrict_univ] using h
  -- Bound the HS discretization error of S_π on [0, t]:
  have hπ_hs_bd : ∫ ω, (∫ s in Icc (0 : ℝ) t₀,
      (diffOp M σ s.toNNReal ω -
        hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω).hilbertSchmidtNorm ^ 2) ∂P ≤
      C₂ ^ 2 * T * π.meshSize ^ 2 := by
    have hd_π := integrable_hs_sub_step_norm_sq seqBasis T₀ hI.isStronglyProgressiveOn
      (fun q hq ω ↦ hI.isHilbertSchmidt hq ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
      hτ_π hΨ_π_sm hΨ_π_mem
    have hle_T := integral_hs_diff_Icc_le seqBasis T₀ hI.isStronglyProgressiveOn
      (fun q hq ω ↦ hI.isHilbertSchmidt hq ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
      hτ_π hΨ_π_sm hΨ_π_mem ht₀
    refine hle_T.trans ?_
    refine (integral_mono_ae hd_π.2 (integrable_const (C₂ ^ 2 * T * π.meshSize ^ 2)) ?_).trans_eq
      (by simp)
    filter_upwards [hd_π.1] with ω hω
    have hIoc_eq : ∫ s in Icc (0 : ℝ) T₀,
        (diffOp M σ s.toNNReal ω -
          hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω).hilbertSchmidtNorm ^ 2 =
        ∫ s in Ioc (0 : ℝ) T,
          (diffOp M σ s.toNNReal ω -
            hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω).hilbertSchmidtNorm ^ 2 := by
      change ∫ s in Icc (0 : ℝ) T, _ = _
      exact integral_Icc_eq_integral_Ioc
    rw [hIoc_eq]
    have hω_Ioc : IntegrableOn
        (fun s : ℝ ↦ (diffOp M σ s.toNNReal ω -
          hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω).hilbertSchmidtNorm ^ 2)
        (Ioc (0 : ℝ) T) := by
      change IntegrableOn _ (Icc (0 : ℝ) T) at hω
      exact hω.mono_set Ioc_subset_Icc_self
    refine (setIntegral_mono_on hω_Ioc
      (integrableOn_const (C := C₂ ^ 2 * π.meshSize ^ 2) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_
    · have hs_grid : s ∈ Ioc (π.grid 0) (π.grid π.steps) := by
        rwa [π.grid_zero, π.grid_last]
      obtain ⟨j, hj_mem, hj_in, hj_uniq⟩ := existsUnique_grid_Ioc π.strictMono hs_grid
      have hj_lt : j < π.steps := Finset.mem_range.mp hj_mem
      have hg0 := π.grid_mem_Icc hj_lt.le
      have hg1 := π.grid_mem_Icc (Nat.succ_le_of_lt hj_lt)
      have hs_τ : s ∈ Ioc (τ_π j : ℝ) (τ_π (j + 1) : ℝ) := by
        simpa [τ_π, Real.coe_toNNReal _ hg0.1, Real.coe_toNNReal _ hg1.1] using hj_in
      have hS_eq : hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω =
          diffOp M σ (τ_π j) ω := by
        rw [hsStepApprox_def, Finset.sum_eq_single j]
        · rw [Set.indicator_of_mem hs_τ]
          refine clm_eq_of_hilbertBasis seqBasis fun k ↦ ?_
          rw [finiteRank_apply_hilbertBasis]
          by_cases hk : k ∈ range M
          · simp [hk, Ψ_π]
          · have hk' : ¬ k < M := mt Finset.mem_range.mpr hk
            rw [ite_eq_right hk, diffOp_apply_seqBasis, ite_eq_right hk']
        · intro i hi hne
          have hi_lt : i < π.steps := Finset.mem_range.mp hi
          have hnot : s ∉ Ioc (τ_π i : ℝ) (τ_π (i + 1) : ℝ) := by
            intro hsi
            have hsi' : s ∈ Ioc (π.grid i) (π.grid (i + 1)) := by
              simpa [τ_π, Real.coe_toNNReal _ (π.grid_mem_Icc hi_lt.le).1,
                Real.coe_toNNReal _ (π.grid_mem_Icc (Nat.succ_le_of_lt hi_lt)).1] using hsi
            exact hj_uniq i hi hne hsi'
          exact Set.indicator_of_notMem hnot _
        · intro hnot; exact absurd hj_mem hnot
      rw [hS_eq]
      have hhs_eq : (diffOp M σ s.toNNReal ω - diffOp M σ (τ_π j) ω).hilbertSchmidtNorm ^ 2 =
          ‖projL2 M (σ s) - projL2 M (σ (π.grid j))‖ ^ 2 := by
        have heq_op : diffOp M σ s.toNNReal ω - diffOp M σ (τ_π j) ω =
            innerSL ℝ (projL2 M (σ s) - projL2 M (σ (π.grid j))) := by
          ext v
          simp [τ_π, Real.coe_toNNReal s hs.1.le, Real.coe_toNNReal _ hg0.1]
        rw [heq_op, hilbertSchmidtNorm_innerSL]
      rw [hhs_eq]
      have hnorm_le : ‖projL2 M (σ s) - projL2 M (σ (π.grid j))‖ ≤ C₂ * π.meshSize := by
        have hs_sub : |s - π.grid j| ≤ π.meshSize := by
          rw [abs_of_nonneg (sub_nonneg.mpr hj_in.1.le)]
          exact (sub_le_sub_right hj_in.2 _).trans (π.step_le_meshSize hj_lt)
        calc ‖projL2 M (σ s) - projL2 M (σ (π.grid j))‖
            ≤ ‖σ s - σ (π.grid j)‖ := norm_projL2_sub_projL2_le M _ _
          _ ≤ C₂ * |s - π.grid j| := hσ.s2 s (Ioc_subset_Icc_self hs) _ hg0
          _ ≤ C₂ * π.meshSize := mul_le_mul_of_nonneg_left hs_sub hσ.pos_C₂.le
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (by ring)
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hσ.pos_T.le, sub_zero]
      ring
  -- Bound each m by 2 * err_m + 2 * err_π and pass m → ∞:
  have hle_m (m : ℕ) : ∫ ω, ‖E m ω - E_π ω‖ ^ 2 ∂P ≤
      2 * ∫ ω, (∫ s in Icc (0 : ℝ) T₀,
        (diffOp M σ s.toNNReal ω -
          hsStepApprox seqBasis (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P +
      2 * (C₂ ^ 2 * T * π.meshSize ^ 2) := by
    have hiso_m := integral_norm_sq_cylindricalElemIntegral_sub_eq hW.isCylindricalPreBrownian
      seqBasis (hτ m).monotoneOn hτ_π (hΨm m) (hΨ₂ m) hΨ_π_sm hΨ_π_mem t₀
    dsimp only [E, E_π]
    rw [hiso_m]
    let S₁ (s : ℝ) (ω : Ω) := hsStepApprox seqBasis (F m) (τ m) (Ψ m) (n m) s ω
    let S₂ (s : ℝ) (ω : Ω) := hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω
    let S₁n (r : ℝ≥0) (ω : Ω) := S₁ (r : ℝ) ω
    let S₂n (r : ℝ≥0) (ω : Ω) := S₂ (r : ℝ) ω
    have h1 := integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) seqBasis ht₀
      (hτ m).monotoneOn (hΨm m) (hΨ₂ m)
    have h2 := integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) seqBasis ht₀
      hτ_π hΨ_π_sm hΨ_π_mem
    have h1n_ae : ∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ (S₁n s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 t₀) :=
      Eventually.of_forall fun ω ↦
        (h1.1 ω).congr_fun (fun s hs ↦ by simp [S₁n, S₁, Real.coe_toNNReal s hs.1])
          measurableSet_Icc
    have h2n_ae : ∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ (S₂n s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 t₀) :=
      Eventually.of_forall fun ω ↦
        (h2.1 ω).congr_fun (fun s hs ↦ by simp [S₂n, S₂, Real.coe_toNNReal s hs.1])
          measurableSet_Icc
    have h1n_int : Integrable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) t₀, (S₁n s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      h1.2.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp [S₁n, S₁, Real.coe_toNNReal s hs.1])
    have h2n_int : Integrable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) t₀, (S₂n s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      h2.2.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp [S₂n, S₂, Real.coe_toNNReal s hs.1])
    have hΦ_t_ae : ∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ (diffOp M σ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 t₀) :=
      hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦
        hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht₀))
    have hΦ_t_int : Integrable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) t₀, (diffOp M σ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      integrable_setIntegral_Icc_le ht₀
        (hs_norm_sq_isStronglyProgressiveOn seqBasis hI.isStronglyProgressiveOn
          (fun q hq ω ↦ hI.isHilbertSchmidt hq ω))
        (fun _ _ _ ↦ sq_nonneg _) hI.ae_integrableOn_hilbertSchmidtNorm_sq
        hI.integrable_integral_hilbertSchmidtNorm_sq
    obtain ⟨h12_ae, h12_int⟩ := integrable_hs_diff_norm_sq (ℱ := ℱ) (P := P) seqBasis ht₀
      (hsStepApprox_isStronglyProgressiveOn seqBasis T₀ (hΨm m))
      (hsStepApprox_isStronglyProgressiveOn seqBasis T₀ hΨ_π_sm)
      (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox seqBasis (F m) (τ m) (Ψ m) (n m) r ω)
      (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps r ω)
      h1n_ae h2n_ae h1n_int h2n_int
    obtain ⟨hd1_ae, hd1_int⟩ := integrable_hs_diff_norm_sq (ℱ := ℱ) (P := P) seqBasis ht₀
      hI.isStronglyProgressiveOn (hsStepApprox_isStronglyProgressiveOn seqBasis T₀ (hΨm m))
      (fun q hq ω ↦ hI.isHilbertSchmidt hq ω)
      (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox seqBasis (F m) (τ m) (Ψ m) (n m) r ω)
      hΦ_t_ae h1n_ae hΦ_t_int h1n_int
    obtain ⟨hd2_ae, hd2_int⟩ := integrable_hs_diff_norm_sq (ℱ := ℱ) (P := P) seqBasis ht₀
      hI.isStronglyProgressiveOn (hsStepApprox_isStronglyProgressiveOn seqBasis T₀ hΨ_π_sm)
      (fun q hq ω ↦ hI.isHilbertSchmidt hq ω)
      (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps r ω)
      hΦ_t_ae h2n_ae hΦ_t_int h2n_int
    have h12_int' : Integrable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) t₀, (S₁ s ω - S₂ s ω).hilbertSchmidtNorm ^ 2) P :=
      h12_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ by dsimp only [S₁n, S₂n, S₁, S₂]; rw [Real.coe_toNNReal s hs.1])
    have hd1_int' : Integrable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) t₀,
          (diffOp M σ s.toNNReal ω - S₁ s ω).hilbertSchmidtNorm ^ 2) P :=
      hd1_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ by dsimp only [S₁n, S₁]; rw [Real.coe_toNNReal s hs.1])
    have hd2_int' : Integrable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) t₀,
          (diffOp M σ s.toNNReal ω - S₂ s ω).hilbertSchmidtNorm ^ 2) P :=
      hd2_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ by dsimp only [S₂n, S₂]; rw [Real.coe_toNNReal s hs.1])
    have htri_int : ∫ ω, (∫ s in Icc (0 : ℝ) t₀, (S₁ s ω - S₂ s ω).hilbertSchmidtNorm ^ 2) ∂P ≤
        2 * ∫ ω, (∫ s in Icc (0 : ℝ) t₀,
          (diffOp M σ s.toNNReal ω - S₁ s ω).hilbertSchmidtNorm ^ 2) ∂P +
        2 * ∫ ω, (∫ s in Icc (0 : ℝ) t₀,
          (diffOp M σ s.toNNReal ω - S₂ s ω).hilbertSchmidtNorm ^ 2) ∂P := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hd1_int'.const_mul 2) (hd2_int'.const_mul 2)]
      refine integral_mono_ae h12_int' ((hd1_int'.const_mul 2).add (hd2_int'.const_mul 2)) ?_
      filter_upwards [h12_ae, hd1_ae, hd2_ae] with ω hω12 hω1 hω2
      have hω12' : IntegrableOn (fun s : ℝ ↦ (S₁ s ω - S₂ s ω).hilbertSchmidtNorm ^ 2)
          (Icc 0 t₀) :=
        hω12.congr_fun (fun s hs ↦ by
          change (S₁ (s.toNNReal : ℝ) ω - S₂ (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2 = _
          rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc
      have hω1' : IntegrableOn
          (fun s : ℝ ↦ (diffOp M σ s.toNNReal ω - S₁ s ω).hilbertSchmidtNorm ^ 2) (Icc 0 t₀) :=
        hω1.congr_fun (fun s hs ↦ by
          change (diffOp M σ s.toNNReal ω - S₁ (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2 = _
          rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc
      have hω2' : IntegrableOn
          (fun s : ℝ ↦ (diffOp M σ s.toNNReal ω - S₂ s ω).hilbertSchmidtNorm ^ 2) (Icc 0 t₀) :=
        hω2.congr_fun (fun s hs ↦ by
          change (diffOp M σ s.toNNReal ω - S₂ (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2 = _
          rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hω1'.const_mul 2) (hω2'.const_mul 2)]
      refine setIntegral_mono_on hω12' ((hω1'.const_mul 2).add (hω2'.const_mul 2))
        measurableSet_Icc fun s hs ↦ ?_
      have hsT : s.toNNReal ≤ T₀ := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht₀
      have heq : S₁ s ω - S₂ s ω =
          (diffOp M σ s.toNNReal ω - S₂ s ω) - (diffOp M σ s.toNNReal ω - S₁ s ω) := by abel
      rw [heq]
      linarith [hilbertSchmidtNorm_sq_sub_le_two_mul
        ((hI.isHilbertSchmidt hsT ω).sub
          (isHilbertSchmidt_hsStepApprox seqBasis (range M) τ_π Ψ_π π.steps s ω))
        ((hI.isHilbertSchmidt hsT ω).sub
          (isHilbertSchmidt_hsStepApprox seqBasis (F m) (τ m) (Ψ m) (n m) s ω))]
    have hm1 := integral_hs_diff_Icc_le seqBasis T₀ hI.isStronglyProgressiveOn
      (fun q hq ω ↦ hI.isHilbertSchmidt hq ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
      (hτ m).monotoneOn (hΨm m) (hΨ₂ m) ht₀
    dsimp only [S₁, S₂] at htri_int
    linarith [hπ_hs_bd]
  have hrhs_lim : Tendsto (fun m ↦
      2 * ∫ ω, (∫ s in Icc (0 : ℝ) T₀,
        (diffOp M σ s.toNNReal ω -
          hsStepApprox seqBasis (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P +
      2 * (C₂ ^ 2 * T * π.meshSize ^ 2)) atTop (𝓝 (2 * (C₂ ^ 2 * T * π.meshSize ^ 2))) := by
    simpa using (hstep_lim.const_mul 2).add_const (2 * (C₂ ^ 2 * T * π.meshSize ^ 2))
  have hlim_bd := le_of_tendsto_of_tendsto hnorm_lim hrhs_lim (Eventually.of_forall hle_m)
  rw [hE_π_eq] at hlim_bd
  simpa only [Real.norm_eq_abs, mul_assoc] using hlim_bd

end DiffusionDiscretization

/-! ### Section 2: Martingale orthogonality and drift discretization $L^2(\Omega)$ bound -/

section DriftDiscretization

private lemma integral_mul_martingale_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M_proc : ℝ≥0 → Ω → ℝ} (hM : Martingale M_proc ℱ P) {u v : ℝ≥0} (huv : u ≤ v)
    {Y : Ω → ℝ} (hY_sm : StronglyMeasurable[ℱ u] Y) (hY_mem : MemLp Y 2 P)
    (hMu_mem : MemLp (M_proc u) 2 P) (hMv_mem : MemLp (M_proc v) 2 P) :
    ∫ ω, Y ω * (M_proc v ω - M_proc u ω) ∂P = 0 := by
  have : SigmaFinite (P.trim (ℱ.le u)) := by infer_instance
  let ΔM : Ω → ℝ := M_proc v - M_proc u
  have hΔM_mem : MemLp ΔM 2 P := hMv_mem.sub hMu_mem
  have hfg : Integrable (Y * ΔM) P := hY_mem.integrable_mul hΔM_mem
  have hg : Integrable ΔM P := hΔM_mem.integrable one_le_two
  have hcond_zero : P[ΔM | ℱ u] =ᵐ[P] 0 := by
    have hsub := condExp_sub (hM.integrable v) (hM.integrable u) (ℱ u)
    have hv_eq := hM.condExp_ae_eq huv
    have hu_eq := condExp_of_stronglyMeasurable (ℱ.le u) (hM.stronglyAdapted u) (hM.integrable u)
    filter_upwards [hsub, hv_eq] with ω h1 h2
    simp [ΔM, h1, h2, hu_eq]
  have hpull := condExp_mul_of_stronglyMeasurable_left hY_sm hfg hg
  have hae : P[Y * ΔM | ℱ u] =ᵐ[P] 0 := by
    filter_upwards [hpull, hcond_zero] with ω h1 h2
    simp [h1, h2]
  change ∫ ω, (Y * ΔM) ω ∂P = 0
  rw [← integral_condExp (ℱ.le u), integral_congr_ae hae]
  simp

private lemma sq_add_le_two_sq_add_two_sq' (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma memLp_finset_sum_dd {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.ae_eq (Eventually.of_forall fun x ↦ by
      change f a x + ∑ i ∈ s, f i x = ∑ i ∈ insert a s, f i x
      exact (Finset.sum_insert (f := fun i ↦ f i x) ha).symm)

private lemma integrable_finset_sum_dd {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (Eventually.of_forall fun x ↦ by
      change f a x + ∑ i ∈ s, f i x = ∑ i ∈ insert a s, f i x
      exact (Finset.sum_insert (f := fun i ↦ f i x) ha).symm)

private lemma integral_finset_sum_dd {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have his : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_dd s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := integral_add (hf a (Finset.mem_insert_self a s)) his
    have hcongr : ∫ x, (∑ i ∈ insert a s, f i x) ∂μ =
        ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ Finset.sum_insert ha)
    rw [hcongr, hadd, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma sum_sub_min_grid_eq {T : ℝ} (π : TimePartition T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j ∈ range π.steps, (min (π.grid (j + 1)) t - min (π.grid j) t) = t := by
  have htel (k : ℕ) :
      ∑ j ∈ range k, (min (π.grid (j + 1)) t - min (π.grid j) t) =
        min (π.grid k) t - min (π.grid 0) t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel π.steps, π.grid_last, π.grid_zero, min_eq_right ht.2, min_eq_left ht.1, sub_zero]

/-- Uniform $O(\pi.\text{meshSize}^2)$ $L^2(\Omega)$ bound on the subinterval drift discretization
error $\sum_{j < k_n} \int_{\min(t_j, t)}^{\min(t_{j+1}, t)} (a(s, X^M(s)) - a(t_j, X^M(t_j)))\,ds$
(`\tilde{A}_{n,1} + \tilde{A}_{n,2}` in Appendix eqs. `(31)`–`(34)`). -/
theorem integral_sq_drift_step_error_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K_drift : ℝ, 0 < K_drift ∧ ∀ (M : ℕ) (π : TimePartition T), ∀ t ∈ Icc 0 T,
      Integrable (fun ω ↦ (∑ j ∈ range π.steps,
        ∫ s in (min (π.grid j) t)..(min (π.grid (j + 1)) t),
          (a s (truncSol ℱ W P T a σ x₀ M s ω) -
            a (π.grid j) (truncSol ℱ W P T a σ x₀ M (π.grid j) ω))) ^ 2) P ∧
      ∫ ω, (∑ j ∈ range π.steps,
        ∫ s in (min (π.grid j) t)..(min (π.grid (j + 1)) t),
          (a s (truncSol ℱ W P T a σ x₀ M s ω) -
            a (π.grid j) (truncSol ℱ W P T a σ x₀ M (π.grid j) ω))) ^ 2 ∂P ≤
        K_drift * π.meshSize ^ 2 := by
  have := hW.isProbabilityMeasure
  obtain ⟨K_sup, _, hK_sup⟩ := lemma_sol_bound_trunc hW ha hσ x₀
  obtain ⟨K₄, hK₄_pos, hK₄⟩ := integral_pow_four_truncSol_sub_le hW ha hσ x₀
  let K_drift : ℝ := max 1
    (16 * C₁ ^ 2 * T ^ 2 * (1 + K_sup) +
      16 * C₁ ^ 4 * T ^ 2 * (1 + K_sup) +
      4 * C₁ ^ 2 * T ^ 2 * K₄ +
      2 * C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * T)
  refine ⟨K_drift, by positivity, fun M π t ht ↦ ?_⟩
  have hX_cs := hasContinuousSupMoment_truncSol hW ha hσ x₀ M
  have hX_prog := hX_cs.isStronglyProgressiveOn
  let X (s : ℝ) (ω : Ω) : ℝ := truncSol ℱ W P T a σ x₀ M s ω
  let I (s : ℝ) (ω : Ω) : ℝ := wienerInt ℱ W P T σ M s.toNNReal ω
  let S_X (ω : Ω) : ℝ := sSup ((fun q : ℝ≥0 ↦ |X (q : ℝ) ω|) '' Set.Iic ⟨T, hσ.pos_T.le⟩)
  have hSX_nn (ω : Ω) : 0 ≤ S_X ω :=
    zero_le_sSup_abs_Iic hσ.pos_T.le (continuousOn_truncSol hW ha hσ x₀ M ω)
  have hSX_le_pt (s : ℝ) (hs : s ∈ Icc 0 T) (ω : Ω) : |X s ω| ≤ S_X ω := by
    have hc' : ContinuousOn (fun q : ℝ ↦ X (q.toNNReal : ℝ) ω) (Icc 0 T) :=
      (continuousOn_truncSol hW ha hσ x₀ M ω).congr fun q hq ↦ by rw [Real.coe_toNNReal q hq.1]
    have h1 := sSup_abs_Iic_le (f := fun q : ℝ≥0 ↦ X (q : ℝ) ω) hσ.pos_T.le hc' hs
    rwa [Real.coe_toNNReal s hs.1] at h1
  have hSX_sq_int : Integrable (fun ω ↦ S_X ω ^ 2) P := by
    refine hX_cs.2.2.integrable_sq.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [S_X, X]
    simp only [Real.norm_eq_abs]
  let u_g (j : ℕ) : ℝ := min (π.grid j) t
  let v_g (j : ℕ) : ℝ := min (π.grid (j + 1)) t
  have huv_le (j : ℕ) (hj : j < π.steps) : u_g j ≤ v_g j :=
    min_le_min_right t (π.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))
  have hu_mem (j : ℕ) (hj : j ≤ π.steps) : u_g j ∈ Icc 0 t :=
    ⟨le_min (π.grid_mem_Icc hj).1 ht.1, min_le_right _ _⟩
  have hv_mem (j : ℕ) (hj : j < π.steps) : v_g j ∈ Icc 0 t :=
    hu_mem (j + 1) (Nat.succ_le_of_lt hj)
  have hv_sub_u_le (j : ℕ) (hj : j < π.steps) : v_g j - u_g j ≤ π.meshSize := by
    have hstep := π.step_le_meshSize hj
    dsimp only [u_g, v_g]
    by_cases h1 : π.grid (j + 1) ≤ t
    · have h2 : π.grid j ≤ t :=
        (π.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j)).trans h1
      rw [min_eq_left h1, min_eq_left h2]; exact hstep
    · by_cases h2 : π.grid j ≤ t
      · rw [min_eq_right (le_of_not_ge h1), min_eq_left h2]; linarith
      · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2), sub_self]
        exact π.meshSize_pos.le
  let Z (j : ℕ) (ω : Ω) : ℝ :=
    deriv (a (π.grid j)) (X (u_g j) ω) * ∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω)
  let ErrTot (ω : Ω) : ℝ := ∑ j ∈ range π.steps,
    ∫ s in (u_g j)..(v_g j), (a s (X s ω) - a (π.grid j) (X (π.grid j) ω))
  let Rem (ω : Ω) : ℝ := ErrTot ω - ∑ j ∈ range π.steps, Z j ω
  have hRem_bd (ω : Ω) :
      |Rem ω| ≤ (C₁ + C₁ ^ 2) * (1 + S_X ω) * T * π.meshSize +
        C₁ * ∑ j ∈ range π.steps, ∫ s in (u_g j)..(v_g j), (X s ω - X (u_g j) ω) ^ 2 := by
    have hsol := solvesTimeDepAdditiveEqOn_truncSol hW ha hσ x₀ M ω
    have hI_cont := continuousOn_wienerInt hW hσ M ω
    have hc_a : ContinuousOn (fun r ↦ a r (X r ω)) (Icc 0 T) :=
      ha.cont_uncurry.comp (continuousOn_id.prodMk hsol.1) fun _ hr ↦ ⟨hr, mem_univ _⟩
    have hRem_eq : Rem ω = ∑ j ∈ range π.steps,
        ∫ s in (u_g j)..(v_g j),
          ((a s (X s ω) - a (π.grid j) (X s ω)) +
            (a (π.grid j) (X s ω) - a (π.grid j) (X (u_g j) ω) -
              deriv (a (π.grid j)) (X (u_g j) ω) * (X s ω - X (u_g j) ω)) +
            deriv (a (π.grid j)) (X (u_g j) ω) *
              ((X s ω - X (u_g j) ω) - (I s ω - I (u_g j) ω))) := by
      dsimp only [Rem, ErrTot, Z]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < π.steps := Finset.mem_range.mp hj
      by_cases hgt : t ≤ π.grid j
      · have hu_eq : u_g j = t := min_eq_right hgt
        have hv_eq : v_g j = t := min_eq_right (hgt.trans
          (π.monotoneOn hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)))
        rw [hu_eq, hv_eq]; simp
      · have hu_eq : u_g j = π.grid j := min_eq_left (le_of_not_ge hgt)
        have hsub_j : Icc (u_g j) (v_g j) ⊆ Icc 0 T :=
          Icc_subset_Icc (hu_mem j hj_lt.le).1 ((hv_mem j hj_lt).2.trans ht.2)
        have hi1 : IntervalIntegrable
            (fun s ↦ a s (X s ω) - a (π.grid j) (X (π.grid j) ω)) volume (u_g j) (v_g j) :=
          ((hc_a.sub continuousOn_const).mono hsub_j).intervalIntegrable_of_Icc (huv_le j hj_lt)
        have hi2 : IntervalIntegrable
            (fun s ↦ deriv (a (π.grid j)) (X (u_g j) ω) * (I s ω - I (u_g j) ω))
            volume (u_g j) (v_g j) :=
          (((hI_cont.sub continuousOn_const).const_mul _).mono
            hsub_j).intervalIntegrable_of_Icc (huv_le j hj_lt)
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [hu_eq]; ring
    rw [hRem_eq]
    have hj_bd (j : ℕ) (hj : j ∈ range π.steps) :
        |∫ s in (u_g j)..(v_g j),
          ((a s (X s ω) - a (π.grid j) (X s ω)) +
            (a (π.grid j) (X s ω) - a (π.grid j) (X (u_g j) ω) -
              deriv (a (π.grid j)) (X (u_g j) ω) * (X s ω - X (u_g j) ω)) +
            deriv (a (π.grid j)) (X (u_g j) ω) *
              ((X s ω - X (u_g j) ω) - (I s ω - I (u_g j) ω)))| ≤
          ((C₁ + C₁ ^ 2) * (1 + S_X ω) * π.meshSize) * (v_g j - u_g j) +
          C₁ * ∫ s in (u_g j)..(v_g j), (X s ω - X (u_g j) ω) ^ 2 := by
      have hj_lt : j < π.steps := Finset.mem_range.mp hj
      by_cases hgt : t ≤ π.grid j
      · have hu_eq : u_g j = t := min_eq_right hgt
        have hv_eq : v_g j = t := min_eq_right (hgt.trans
          (π.monotoneOn hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)))
        rw [hu_eq, hv_eq]; simp
      · have hu_eq : u_g j = π.grid j := min_eq_left (le_of_not_ge hgt)
        have hsub_j : Icc (u_g j) (v_g j) ⊆ Icc 0 T :=
          Icc_subset_Icc (hu_mem j hj_lt.le).1 ((hv_mem j hj_lt).2.trans ht.2)
        have hgj_mem : π.grid j ∈ Icc 0 T := π.grid_mem_Icc hj_lt.le
        let g_dom (s : ℝ) : ℝ :=
          (C₁ + C₁ ^ 2) * (1 + S_X ω) * π.meshSize + C₁ * (X s ω - X (u_g j) ω) ^ 2
        have hg_int : IntervalIntegrable g_dom volume (u_g j) (v_g j) :=
          ((continuousOn_const.add (((hsol.1.sub continuousOn_const).pow 2).const_mul C₁)).mono
            hsub_j).intervalIntegrable_of_Icc (huv_le j hj_lt)
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le (huv_le j hj_lt)
          (.of_forall fun s hs ↦ ?_) hg_int).trans_eq ?_
        · rw [Real.norm_eq_abs]
          have hs_icc : s ∈ Icc (u_g j) (v_g j) := Ioc_subset_Icc_self hs
          have hsT : s ∈ Icc 0 T := hsub_j hs_icc
          have hs_sub_gj : |s - π.grid j| ≤ π.meshSize := by
            rw [← hu_eq, abs_of_nonneg (sub_nonneg.mpr hs_icc.1)]
            exact (sub_le_sub_right hs_icc.2 _).trans (hv_sub_u_le j hj_lt)
          have hb1 : |a s (X s ω) - a (π.grid j) (X s ω)| ≤ C₁ * (1 + S_X ω) * π.meshSize := by
            calc |a s (X s ω) - a (π.grid j) (X s ω)|
                ≤ C₁ * (1 + |X s ω|) * |s - π.grid j| := ha.a1 s hsT (π.grid j) hgj_mem _
              _ ≤ C₁ * (1 + S_X ω) * π.meshSize :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_left (add_le_add_right (hSX_le_pt s hsT ω) 1)
                      ha.pos_C₁.le)
                    hs_sub_gj (abs_nonneg _) (by positivity [ha.pos_C₁.le, hSX_nn ω])
          have hb2 := ha.abs_sub_deriv_mul_le_sq hgj_mem (X (u_g j) ω) (X s ω)
          have hb3 : |deriv (a (π.grid j)) (X (u_g j) ω) *
              ((X s ω - X (u_g j) ω) - (I s ω - I (u_g j) ω))| ≤
              C₁ ^ 2 * (1 + S_X ω) * π.meshSize := by
            have huT : u_g j ∈ Icc 0 T := hsub_j ⟨le_rfl, huv_le j hj_lt⟩
            have hi0u : IntervalIntegrable (fun r ↦ a r (X r ω)) volume 0 (u_g j) :=
              (hc_a.mono (Icc_subset_Icc_right huT.2)).intervalIntegrable_of_Icc huT.1
            have hius : IntervalIntegrable (fun r ↦ a r (X r ω)) volume (u_g j) s :=
              (hc_a.mono (Icc_subset_Icc huT.1 hsT.2)).intervalIntegrable_of_Icc hs_icc.1
            have hsplit : (∫ r in (0 : ℝ)..s, a r (X r ω)) -
                (∫ r in (0 : ℝ)..(u_g j), a r (X r ω)) = ∫ r in (u_g j)..s, a r (X r ω) :=
              sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hi0u hius).symm
            have hXI : (X s ω - X (u_g j) ω) - (I s ω - I (u_g j) ω) =
                ∫ r in (u_g j)..s, a r (X r ω) := by
              have hs_eq := hsol.2 s hsT; have hu_eq' := hsol.2 (u_g j) huT
              dsimp only at hs_eq hu_eq'; dsimp only [X, I]; linarith [hsplit]
            have hint_a : |∫ r in (u_g j)..s, a r (X r ω)| ≤ C₁ * (1 + S_X ω) * π.meshSize := by
              rw [← Real.norm_eq_abs]
              refine (intervalIntegral.norm_integral_le_of_norm_le
                (g := fun _ ↦ C₁ * (1 + S_X ω)) hs_icc.1 (.of_forall fun r hr ↦ ?_)
                intervalIntegrable_const).trans ?_
              · have hrT : r ∈ Icc 0 T := ⟨huT.1.trans hr.1.le, hr.2.trans hsT.2⟩
                rw [Real.norm_eq_abs]
                exact (ha.abs_le hrT _).trans
                  (mul_le_mul_of_nonneg_left (add_le_add_right (hSX_le_pt r hrT ω) 1) ha.pos_C₁.le)
              · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
                have hsu_le : s - u_g j ≤ π.meshSize := by
                  rw [hu_eq]; exact (le_abs_self _).trans hs_sub_gj
                exact mul_le_mul_of_nonneg_left hsu_le (by positivity [ha.pos_C₁.le, hSX_nn ω])
            rw [hXI, abs_mul]
            calc |deriv (a (π.grid j)) (X (u_g j) ω)| * |∫ r in (u_g j)..s, a r (X r ω)|
                ≤ C₁ * (C₁ * (1 + S_X ω) * π.meshSize) :=
                  mul_le_mul (ha.abs_deriv_le hgj_mem _) hint_a (abs_nonneg _) ha.pos_C₁.le
              _ = C₁ ^ 2 * (1 + S_X ω) * π.meshSize := by ring
          have htri1 := abs_add_le
            ((a s (X s ω) - a (π.grid j) (X s ω)) +
              (a (π.grid j) (X s ω) - a (π.grid j) (X (u_g j) ω) -
                deriv (a (π.grid j)) (X (u_g j) ω) * (X s ω - X (u_g j) ω)))
            (deriv (a (π.grid j)) (X (u_g j) ω) *
              ((X s ω - X (u_g j) ω) - (I s ω - I (u_g j) ω)))
          have htri2 := abs_add_le
            (a s (X s ω) - a (π.grid j) (X s ω))
            (a (π.grid j) (X s ω) - a (π.grid j) (X (u_g j) ω) -
              deriv (a (π.grid j)) (X (u_g j) ω) * (X s ω - X (u_g j) ω))
          dsimp only [g_dom]; linarith
        · have hi_sq : IntervalIntegrable (fun s ↦ (X s ω - X (u_g j) ω) ^ 2)
              volume (u_g j) (v_g j) :=
            (((hsol.1.sub continuousOn_const).pow 2).mono hsub_j).intervalIntegrable_of_Icc
              (huv_le j hj_lt)
          dsimp only [g_dom]
          rw [intervalIntegral.integral_add intervalIntegrable_const (hi_sq.const_mul C₁),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
          ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hj_bd).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sub_min_grid_eq π ht]
    have hcoeff_nn : 0 ≤ (C₁ + C₁ ^ 2) * (1 + S_X ω) * π.meshSize := by
      positivity [ha.pos_C₁.le, hSX_nn ω, π.meshSize_pos.le]
    linarith [mul_le_mul_of_nonneg_left ht.2 hcoeff_nn]
  have hquad_sq_bd (ω : Ω) :
      (∑ j ∈ range π.steps, ∫ s in (u_g j)..(v_g j), (X s ω - X (u_g j) ω) ^ 2) ^ 2 ≤
        T * ∑ j ∈ range π.steps, ∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4 := by
    have hsol := solvesTimeDepAdditiveEqOn_truncSol hW ha hσ x₀ M ω
    let a_j (j : ℕ) : ℝ := ∫ s in (u_g j)..(v_g j), (X s ω - X (u_g j) ω) ^ 2
    let d_j (j : ℕ) : ℝ := v_g j - u_g j
    let b_j (j : ℕ) : ℝ := ∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4
    have ha_sq_le (j : ℕ) (hj : j ∈ range π.steps) : a_j j ^ 2 ≤ d_j j * b_j j := by
      have hj_lt : j < π.steps := Finset.mem_range.mp hj
      have hsub_j : Icc (u_g j) (v_g j) ⊆ Icc 0 T :=
        Icc_subset_Icc (hu_mem j hj_lt.le).1 ((hv_mem j hj_lt).2.trans ht.2)
      have hc2 : ContinuousOn (fun s ↦ (X s ω - X (u_g j) ω) ^ 2) (Icc (u_g j) (v_g j)) :=
        ((hsol.1.sub continuousOn_const).pow 2).mono hsub_j
      have hcs := sq_intervalIntegral_le (huv_le j hj_lt) hc2
      have hpow : (fun s ↦ ((X s ω - X (u_g j) ω) ^ 2) ^ 2) =
          fun s ↦ |X s ω - X (u_g j) ω| ^ 4 := by
        ext s
        calc ((X s ω - X (u_g j) ω) ^ 2) ^ 2 = (|X s ω - X (u_g j) ω| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |X s ω - X (u_g j) ω| ^ 4 := by ring
      rwa [hpow] at hcs
    have hd_nn (j : ℕ) (hj : j ∈ range π.steps) : 0 ≤ d_j j :=
      sub_nonneg.mpr (huv_le j (Finset.mem_range.mp hj))
    have hb_nn (j : ℕ) (hj : j ∈ range π.steps) : 0 ≤ b_j j :=
      intervalIntegral.integral_nonneg (huv_le j (Finset.mem_range.mp hj)) fun _ _ ↦ by positivity
    have ha_nn (j : ℕ) (hj : j ∈ range π.steps) : 0 ≤ a_j j :=
      intervalIntegral.integral_nonneg (huv_le j (Finset.mem_range.mp hj)) fun _ _ ↦ sq_nonneg _
    have hsum_le : ∑ j ∈ range π.steps, a_j j ≤
        ∑ j ∈ range π.steps, Real.sqrt (d_j j) * Real.sqrt (b_j j) :=
      Finset.sum_le_sum fun j hj ↦ by
        rw [← Real.sqrt_mul (hd_nn j hj), ← Real.sqrt_sq (ha_nn j hj)]
        exact Real.sqrt_le_sqrt (ha_sq_le j hj)
    have hsum_sq := (pow_le_pow_left₀ (Finset.sum_nonneg ha_nn) hsum_le 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq (range π.steps)
        (fun j ↦ Real.sqrt (d_j j)) (fun j ↦ Real.sqrt (b_j j)))
    have hsq_d : ∑ j ∈ range π.steps, (Real.sqrt (d_j j)) ^ 2 = t := by
      rw [← sum_sub_min_grid_eq π ht]
      exact Finset.sum_congr rfl fun j hj ↦ Real.sq_sqrt (hd_nn j hj)
    have hsq_b : ∑ j ∈ range π.steps, (Real.sqrt (b_j j)) ^ 2 = ∑ j ∈ range π.steps, b_j j :=
      Finset.sum_congr rfl fun j hj ↦ Real.sq_sqrt (hb_nn j hj)
    rw [hsq_d, hsq_b] at hsum_sq
    exact hsum_sq.trans (mul_le_mul_of_nonneg_right ht.2 (Finset.sum_nonneg hb_nn))
  have hZ_sm_mem (j : ℕ) (hj : j < π.steps) :
      StronglyMeasurable[ℱ (v_g j).toNNReal] (Z j) ∧ MemLp (Z j) 2 P ∧
        ∫ ω, (Z j ω) ^ 2 ∂P ≤
          C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * π.meshSize ^ 2 * (v_g j - u_g j) := by
    have huT : u_g j ∈ Icc 0 T := ⟨(hu_mem j hj.le).1, (hu_mem j hj.le).2.trans ht.2⟩
    have hvT : v_g j ∈ Icc 0 T := ⟨(hv_mem j hj).1, (hv_mem j hj).2.trans ht.2⟩
    have hgj_mem : π.grid j ∈ Icc 0 T := π.grid_mem_Icc hj.le
    have hderiv_cont : Continuous (deriv (a (π.grid j))) :=
      LipschitzWith.continuous (K := ⟨C₁, ha.pos_C₁.le⟩)
        (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
          rw [Real.dist_eq, Real.dist_eq]
          exact ha.a4 (π.grid j) hgj_mem x y)
    have hD_sm : StronglyMeasurable[ℱ (u_g j).toNNReal]
        (fun ω ↦ deriv (a (π.grid j)) (X (u_g j) ω)) :=
      hderiv_cont.comp_stronglyMeasurable
        (stronglyMeasurable_truncSol hW ha hσ x₀ M huT.1 huT.2)
    let vj_nn : ℝ≥0 := (v_g j).toNNReal
    have hvj_le_T : vj_nn ≤ ⟨T, hσ.pos_T.le⟩ := Real.toNNReal_le_iff_le_coe.mpr hvT.2
    have huj_le_vj : (u_g j).toNNReal ≤ vj_nn := Real.toNNReal_le_toNNReal (huv_le j hj)
    have hI_prog := (isCylindricalHSWienerIntegral_wienerInt hW hσ M
      ).hasContinuousSupMoment.isStronglyProgressiveOn
    let mP : MeasurableSpace (ℝ × Ω) := MeasurableSpace.prod inferInstance (ℱ vj_nn)
    have hφ : @Measurable (ℝ × Ω) (Set.Iic vj_nn × Ω) mP
        (Subtype.instMeasurableSpace.prod (ℱ vj_nn))
        (fun p ↦ (⟨min p.1.toNNReal vj_nn, min_le_right _ _⟩, p.2)) :=
      (@Measurable.subtype_mk (ℝ × Ω) ℝ≥0 mP _ (fun x ↦ x ≤ vj_nn) _
        (((continuous_real_toNNReal.measurable.comp
          (@measurable_fst ℝ Ω _ (ℱ vj_nn))).min measurable_const))
        (fun _ ↦ min_le_right _ _)).prodMk (@measurable_snd ℝ Ω _ (ℱ vj_nn))
    have hI_joint : StronglyMeasurable[mP]
        (fun p : ℝ × Ω ↦ wienerInt ℱ W P T σ M (min p.1.toNNReal vj_nn) p.2 - I (u_g j) p.2) :=
      ((hI_prog vj_nn hvj_le_T).comp_measurable hφ).sub
        (((isCylindricalHSWienerIntegral_wienerInt hW hσ M
          ).hasContinuousSupMoment.stronglyAdapted (huj_le_vj.trans hvj_le_T)).mono
          (ℱ.mono huj_le_vj) |>.comp_measurable (@measurable_snd ℝ Ω _ (ℱ vj_nn)))
    have hint_sm : StronglyMeasurable[ℱ vj_nn]
        (fun ω ↦ ∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω)) := by
      have heq_int : (fun ω ↦ ∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω)) =
          fun ω ↦ ∫ s in Ioc (u_g j) (v_g j),
            (wienerInt ℱ W P T σ M (min s.toNNReal vj_nn) ω - I (u_g j) ω) := by
        ext ω
        rw [intervalIntegral.integral_of_le (huv_le j hj)]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp [I, vj_nn, min_eq_left (Real.toNNReal_le_toNNReal hs.2)]
      rw [heq_int]
      exact @StronglyMeasurable.integral_prod_left' ℝ Ω ℝ _ (ℱ vj_nn)
        (volume.restrict (Ioc (u_g j) (v_g j))) _ _ _ _ hI_joint
    have hZ_sm : StronglyMeasurable[ℱ vj_nn] (Z j) :=
      (hD_sm.mono (ℱ.mono huj_le_vj)).mul hint_sm
    let S_W (ω : Ω) : ℝ :=
      sSup ((fun q : ℝ≥0 ↦ |wienerInt ℱ W P T σ M q ω|) '' Set.Iic ⟨T, hσ.pos_T.le⟩)
    obtain ⟨hSW_mem, _⟩ := integral_sq_sSup_wienerInt_le hW hσ M
    have hZ_mem : MemLp (Z j) 2 P := by
      refine (hSW_mem.const_mul (2 * C₁ * (v_g j - u_g j))).mono'
        (hZ_sm.mono (ℱ.le vj_nn)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hI_le (r : ℝ) (hr : r ∈ Icc 0 T) : |I r ω| ≤ S_W ω :=
        sSup_abs_Iic_le (f := fun q : ℝ≥0 ↦ wienerInt ℱ W P T σ M q ω)
          hσ.pos_T.le (continuousOn_wienerInt hW hσ M ω) hr
      have hint_abs : |∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω)| ≤
          2 * S_W ω * (v_g j - u_g j) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ 2 * S_W ω)
          (huv_le j hj) (.of_forall fun s hs ↦ ?_) intervalIntegrable_const).trans_eq ?_
        · have hsT : s ∈ Icc 0 T := ⟨huT.1.trans hs.1.le, hs.2.trans hvT.2⟩
          rw [Real.norm_eq_abs]
          linarith [abs_sub (I s ω) (I (u_g j) ω), hI_le s hsT, hI_le (u_g j) huT]
        · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      calc |deriv (a (π.grid j)) (X (u_g j) ω)| *
              |∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω)|
          ≤ C₁ * (2 * S_W ω * (v_g j - u_g j)) :=
            mul_le_mul (ha.abs_deriv_le hgj_mem _) hint_abs (abs_nonneg _) ha.pos_C₁.le
        _ = 2 * C₁ * (v_g j - u_g j) * S_W ω := by ring
    have hZ_sq_pt (ω : Ω) : (Z j ω) ^ 2 ≤
        C₁ ^ 2 * (v_g j - u_g j) * ∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω) ^ 2 := by
      dsimp only [Z]; rw [mul_pow]
      have hd_sq : (deriv (a (π.grid j)) (X (u_g j) ω)) ^ 2 ≤ C₁ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha.abs_deriv_le hgj_mem _) 2
      have hcs := sq_intervalIntegral_le (f := fun s ↦ I s ω - I (u_g j) ω) (huv_le j hj)
        (((continuousOn_wienerInt hW hσ M ω).sub (continuousOn_const (c := I (u_g j) ω))).mono
          (Icc_subset_Icc huT.1 hvT.2))
      calc (deriv (a (π.grid j)) (X (u_g j) ω)) ^ 2 *
              (∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω)) ^ 2
          ≤ C₁ ^ 2 * ((v_g j - u_g j) * ∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω) ^ 2) :=
            mul_le_mul hd_sq hcs (sq_nonneg _) (sq_nonneg _)
        _ = C₁ ^ 2 * (v_g j - u_g j) * ∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω) ^ 2 := by
            ring
    let μj := volume.restrict (Ioc (u_g j) (v_g j))
    have : IsFiniteMeasure μj := ⟨by simp [μj, Real.volume_Ioc]⟩
    have hprod_j : Integrable (fun p : Ω × ℝ ↦ (I p.2 p.1 - I (u_g j) p.1) ^ 2) (P.prod μj) := by
      have hbase := ((hI_joint.mono (MeasurableSpace.prod_mono le_rfl
        (ℱ.le vj_nn))).comp_measurable measurable_swap).pow 2
      have hmeas_j : AEStronglyMeasurable
          (fun p : Ω × ℝ ↦ (I p.2 p.1 - I (u_g j) p.1) ^ 2) (P.prod μj) := by
        refine hbase.aestronglyMeasurable.congr ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
          with p hp
        simp [I, vj_nn, min_eq_left (Real.toNNReal_le_toNNReal hp.2)]
      rw [integrable_prod_iff' hmeas_j]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (((isCylindricalHSWienerIntegral_wienerInt hW hσ M
          ).hasContinuousSupMoment.memLp_eval
          (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hvT.2))).sub
          ((isCylindricalHSWienerIntegral_wienerInt hW hσ M
          ).hasContinuousSupMoment.memLp_eval
          (Real.toNNReal_le_iff_le_coe.mpr huT.2))).integrable_sq
      · refine (integrable_const ((C₂ * (1 + T)) ^ 2 * π.meshSize)).mono' ?_ ?_
        · refine (hbase.norm.integral_prod_left' (μ := P)).aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          change ‖(wienerInt ℱ W P T σ M (min s.toNNReal vj_nn) ω - I (u_g j) ω) ^ 2‖ =
            ‖(I s ω - I (u_g j) ω) ^ 2‖
          simp [I, vj_nn, min_eq_left (Real.toNNReal_le_toNNReal hs.2)]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact (integral_sq_wienerInt_sub_le hW hσ M huT.1 hs.1.le (hs.2.trans hvT.2)).trans
            (mul_le_mul_of_nonneg_left ((sub_le_sub_right hs.2 _).trans (hv_sub_u_le j hj))
              (sq_nonneg _))
    have hint_j : Integrable (fun ω ↦ ∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω) ^ 2) P :=
      hprod_j.integral_prod_left.congr (Eventually.of_forall fun ω ↦ by
        dsimp only [μj]; rw [← intervalIntegral.integral_of_le (huv_le j hj)])
    have hZ_sq_int : ∫ ω, (Z j ω) ^ 2 ∂P ≤
        C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * π.meshSize ^ 2 * (v_g j - u_g j) := by
      have hswap_j := (integral_prod _ hprod_j).symm.trans (integral_prod_symm _ hprod_j)
      have hlhs : (∫ ω, (∫ s, (I s ω - I (u_g j) ω) ^ 2 ∂μj) ∂P) =
          ∫ ω, (∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω) ^ 2) ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only [μj]; rw [← intervalIntegral.integral_of_le (huv_le j hj)])
      calc ∫ ω, (Z j ω) ^ 2 ∂P
          ≤ ∫ ω, C₁ ^ 2 * (v_g j - u_g j) *
              (∫ s in (u_g j)..(v_g j), (I s ω - I (u_g j) ω) ^ 2) ∂P :=
            integral_mono hZ_mem.integrable_sq (hint_j.const_mul _) hZ_sq_pt
        _ = C₁ ^ 2 * (v_g j - u_g j) * ∫ s, (∫ ω, (I s ω - I (u_g j) ω) ^ 2 ∂P) ∂μj := by
            rw [integral_const_mul, ← hlhs, hswap_j]
        _ ≤ C₁ ^ 2 * (v_g j - u_g j) *
              ∫ _ : ℝ, (C₂ * (1 + T)) ^ 2 * π.meshSize ∂μj := by
            refine mul_le_mul_of_nonneg_left
              (integral_mono_ae hprod_j.integral_prod_right (integrable_const _) ?_)
              (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (huv_le j hj)))
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact (integral_sq_wienerInt_sub_le hW hσ M huT.1 hs.1.le (hs.2.trans hvT.2)).trans
              (mul_le_mul_of_nonneg_left ((sub_le_sub_right hs.2 _).trans (hv_sub_u_le j hj))
                (sq_nonneg _))
        _ = C₁ ^ 2 * (v_g j - u_g j) * ((v_g j - u_g j) * ((C₂ * (1 + T)) ^ 2 * π.meshSize)) := by
            simp [μj, Real.volume_real_Ioc_of_le (huv_le j hj)]
        _ ≤ C₁ ^ 2 * (v_g j - u_g j) * (π.meshSize * ((C₂ * (1 + T)) ^ 2 * π.meshSize)) := by
            gcongr
            · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (huv_le j hj))
            · exact mul_nonneg (sq_nonneg _) π.meshSize_pos.le
            · exact hv_sub_u_le j hj
        _ = C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * π.meshSize ^ 2 * (v_g j - u_g j) := by ring
    exact ⟨hZ_sm, hZ_mem, hZ_sq_int⟩
  have hZ_orth {j l : ℕ} (hjl : j < l) (hl : l < π.steps) : ∫ ω, Z j ω * Z l ω ∂P = 0 := by
    have hj : j < π.steps := hjl.trans hl
    have hvj_le_ul : v_g j ≤ u_g l :=
      min_le_min_right t (π.monotoneOn (Nat.succ_le_of_lt hj) hl.le (Nat.succ_le_of_lt hjl))
    have hul_T : u_g l ∈ Icc 0 T := ⟨(hu_mem l hl.le).1, (hu_mem l hl.le).2.trans ht.2⟩
    have hvl_T : v_g l ∈ Icc 0 T := ⟨(hv_mem l hl).1, (hv_mem l hl).2.trans ht.2⟩
    have hgl_mem : π.grid l ∈ Icc 0 T := π.grid_mem_Icc hl.le
    have hderiv_cont : Continuous (deriv (a (π.grid l))) :=
      LipschitzWith.continuous (K := ⟨C₁, ha.pos_C₁.le⟩)
        (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
          rw [Real.dist_eq, Real.dist_eq]
          exact ha.a4 (π.grid l) hgl_mem x y)
    let ul_nn : ℝ≥0 := (u_g l).toNNReal
    let Y (ω : Ω) : ℝ := Z j ω * deriv (a (π.grid l)) (X (u_g l) ω)
    have hY_sm : StronglyMeasurable[ℱ ul_nn] Y :=
      ((hZ_sm_mem j hj).1.mono (ℱ.mono (Real.toNNReal_le_toNNReal hvj_le_ul))).mul
        (hderiv_cont.comp_stronglyMeasurable
          (stronglyMeasurable_truncSol hW ha hσ x₀ M hul_T.1 hul_T.2))
    have hY_mem : MemLp Y 2 P := by
      refine (((hZ_sm_mem j hj).2.1.norm).const_mul C₁).mono'
        (hY_sm.mono (ℱ.le ul_nn)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Y]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C₁]
      exact mul_le_mul_of_nonneg_left (ha.abs_deriv_le hgl_mem _) (abs_nonneg _)
    let μl := volume.restrict (Ioc (u_g l) (v_g l))
    have : IsFiniteMeasure μl := ⟨by simp [μl, Real.volume_Ioc]⟩
    have hprod_l : Integrable (fun p : Ω × ℝ ↦ Y p.1 * (I p.2 p.1 - I (u_g l) p.1))
        (P.prod μl) := by
      have hsm_ind := (isCylindricalHSWienerIntegral_wienerInt hW hσ M
        ).hasContinuousSupMoment.isStronglyProgressiveOn.stronglyMeasurable_indicator_Icc
      have h1_sm : StronglyMeasurable (fun p : Ω × ℝ ↦ Y p.1) :=
        (hY_sm.mono (ℱ.le ul_nn)).comp_measurable measurable_fst
      have h2_sm := hsm_ind.comp_measurable measurable_swap
      have h3_sm : StronglyMeasurable (fun p : Ω × ℝ ↦ I (u_g l) p.1) :=
        ((isCylindricalHSWienerIntegral_wienerInt hW hσ M
          ).hasContinuousSupMoment.stronglyAdapted
          (Real.toNNReal_le_iff_le_coe.mpr hul_T.2)).mono (ℱ.le _)
          |>.comp_measurable measurable_fst
      have hbase_l := h1_sm.mul (h2_sm.sub h3_sm)
      have hmeas_l : AEStronglyMeasurable
          (fun p : Ω × ℝ ↦ Y p.1 * (I p.2 p.1 - I (u_g l) p.1)) (P.prod μl) := by
        refine hbase_l.aestronglyMeasurable.congr ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
          with p hp
        have hpT : p.2 ∈ Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0) :=
          ⟨hul_T.1.trans hp.1.le, hp.2.trans hvl_T.2⟩
        change Y p.1 * ((Set.Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
            (fun q : ℝ ↦ wienerInt ℱ W P T σ M q.toNNReal p.1) p.2 - I (u_g l) p.1) =
          Y p.1 * (I p.2 p.1 - I (u_g l) p.1)
        simp [I, Set.indicator_of_mem hpT]
      rw [integrable_prod_iff' hmeas_l]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hY_mem.integrable_mul
          (((isCylindricalHSWienerIntegral_wienerInt hW hσ M
            ).hasContinuousSupMoment.memLp_eval
            (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hvl_T.2))).sub
            ((isCylindricalHSWienerIntegral_wienerInt hW hσ M
            ).hasContinuousSupMoment.memLp_eval
            (Real.toNNReal_le_iff_le_coe.mpr hul_T.2)))
      · let S_W (ω : Ω) : ℝ :=
          sSup ((fun q : ℝ≥0 ↦ |wienerInt ℱ W P T σ M q ω|) '' Set.Iic ⟨T, hσ.pos_T.le⟩)
        obtain ⟨hSW_mem, _⟩ := integral_sq_sSup_wienerInt_le hW hσ M
        let c_dom : ℝ := ∫ ω, |Y ω| * (2 * S_W ω) ∂P
        refine (integrable_const c_dom).mono' ?_ ?_
        · refine (hbase_l.norm.integral_prod_left' (μ := P)).aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hsT : s ∈ Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0) :=
            ⟨hul_T.1.trans hs.1.le, hs.2.trans hvl_T.2⟩
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          change ‖Y ω * ((Set.Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
              (fun q : ℝ ↦ wienerInt ℱ W P T σ M q.toNNReal ω) s - I (u_g l) ω)‖ =
            ‖Y ω * (I s ω - I (u_g l) ω)‖
          simp [I, Set.indicator_of_mem hsT]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          refine integral_mono
            ((hY_mem.integrable_mul
              (((isCylindricalHSWienerIntegral_wienerInt hW hσ M
                ).hasContinuousSupMoment.memLp_eval
                (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hvl_T.2))).sub
                ((isCylindricalHSWienerIntegral_wienerInt hW hσ M
                ).hasContinuousSupMoment.memLp_eval
                (Real.toNNReal_le_iff_le_coe.mpr hul_T.2)))).norm)
            (hY_mem.norm.integrable_mul (hSW_mem.const_mul 2)) fun ω ↦ ?_
          dsimp only [Pi.mul_apply, Pi.sub_apply]
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hsT : s ∈ Icc 0 T := ⟨hul_T.1.trans hs.1.le, hs.2.trans hvl_T.2⟩
          have hIs := sSup_abs_Iic_le (f := fun q : ℝ≥0 ↦ wienerInt ℱ W P T σ M q ω)
            hσ.pos_T.le (continuousOn_wienerInt hW hσ M ω) hsT
          have hIu := sSup_abs_Iic_le (f := fun q : ℝ≥0 ↦ wienerInt ℱ W P T σ M q ω)
            hσ.pos_T.le (continuousOn_wienerInt hW hσ M ω) hul_T
          exact mul_le_mul_of_nonneg_left (by linarith [abs_sub (I s ω) (I (u_g l) ω)])
            (abs_nonneg _)
    have hZ_prod_eq (ω : Ω) : Z j ω * Z l ω = ∫ s, Y ω * (I s ω - I (u_g l) ω) ∂μl := by
      dsimp only [Z, Y, μl]
      rw [← intervalIntegral.integral_of_le (huv_le l hl), intervalIntegral.integral_const_mul]
      ring
    simp_rw [hZ_prod_eq]
    have hswap_l := (integral_prod _ hprod_l).symm.trans (integral_prod_symm _ hprod_l)
    rw [hswap_l]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [Pi.zero_apply]
    let M_stop : ℝ≥0 → Ω → ℝ := fun q ω ↦ wienerInt ℱ W P T σ M (min q ⟨T, hσ.pos_T.le⟩) ω
    have hs_le_T : s.toNNReal ≤ ⟨T, hσ.pos_T.le⟩ :=
      Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hvl_T.2)
    have hu_le_T : ul_nn ≤ ⟨T, hσ.pos_T.le⟩ := Real.toNNReal_le_iff_le_coe.mpr hul_T.2
    have hM_ul : M_stop ul_nn = wienerInt ℱ W P T σ M ul_nn := by
      ext ω; dsimp only [M_stop]; rw [min_eq_left hu_le_T]
    have hM_s : M_stop s.toNNReal = wienerInt ℱ W P T σ M s.toNNReal := by
      ext ω; dsimp only [M_stop]; rw [min_eq_left hs_le_T]
    have hMu_mem : MemLp (M_stop ul_nn) 2 P := by
      rw [hM_ul]
      exact (isCylindricalHSWienerIntegral_wienerInt hW hσ M
        ).hasContinuousSupMoment.memLp_eval hu_le_T
    have hMs_mem : MemLp (M_stop s.toNNReal) 2 P := by
      rw [hM_s]
      exact (isCylindricalHSWienerIntegral_wienerInt hW hσ M
        ).hasContinuousSupMoment.memLp_eval hs_le_T
    have horth := integral_mul_martingale_sub_eq_zero (martingale_wienerInt_min hW hσ M)
      (Real.toNNReal_le_toNNReal hs.1.le) hY_sm hY_mem hMu_mem hMs_mem
    simpa only [I, ul_nn, min_eq_left hs_le_T, min_eq_left hu_le_T] using horth
  have hZ_sum_mem : MemLp (fun ω ↦ ∑ j ∈ range π.steps, Z j ω) 2 P :=
    memLp_finset_sum_dd (range π.steps) fun j hj ↦ (hZ_sm_mem j (Finset.mem_range.mp hj)).2.1
  have hZ_sum_sq : ∫ ω, (∑ j ∈ range π.steps, Z j ω) ^ 2 ∂P ≤
      C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * T * π.meshSize ^ 2 := by
    have horth_sum (k : ℕ) (hk : k ≤ π.steps) :
        ∫ ω, (∑ j ∈ range k, Z j ω) ^ 2 ∂P = ∑ j ∈ range k, ∫ ω, (Z j ω) ^ 2 ∂P := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < π.steps := Nat.lt_of_succ_le hk
        have hSk_mem : MemLp (fun ω ↦ ∑ j ∈ range k, Z j ω) 2 P :=
          memLp_finset_sum_dd (range k) fun j hj ↦
            (hZ_sm_mem j ((Finset.mem_range.mp hj).trans hk_lt)).2.1
        have hZk_mem : MemLp (Z k) 2 P := (hZ_sm_mem k hk_lt).2.1
        have hexp : (fun ω ↦ (∑ j ∈ range (k + 1), Z j ω) ^ 2) =
            fun ω ↦ (∑ j ∈ range k, Z j ω) ^ 2 +
              (2 * ((∑ j ∈ range k, Z j ω) * Z k ω) + (Z k ω) ^ 2) := by
          ext ω; rw [Finset.sum_range_succ]; ring
        have hcross_zero : ∫ ω, (∑ j ∈ range k, Z j ω) * Z k ω ∂P = 0 := by
          have hmul_sum : (fun ω ↦ (∑ j ∈ range k, Z j ω) * Z k ω) =
              fun ω ↦ ∑ j ∈ range k, Z j ω * Z k ω := by ext ω; exact Finset.sum_mul _ _ _
          rw [hmul_sum, integral_finset_sum_dd (f := fun j ω ↦ Z j ω * Z k ω) (range k) fun j hj ↦
            ((hZ_sm_mem j ((Finset.mem_range.mp hj).trans hk_lt)).2.1.integrable_mul hZk_mem).congr
              (Eventually.of_forall fun _ ↦ rfl)]
          exact Finset.sum_eq_zero fun j hj ↦ hZ_orth (Finset.mem_range.mp hj) hk_lt
        have hi_cross : Integrable (fun ω ↦ (∑ j ∈ range k, Z j ω) * Z k ω) P :=
          (hSk_mem.integrable_mul hZk_mem).congr (Eventually.of_forall fun _ ↦ rfl)
        have h_add1 := integral_add hSk_mem.integrable_sq
          ((hi_cross.const_mul 2).add hZk_mem.integrable_sq)
        have h_add2 := integral_add (hi_cross.const_mul 2) hZk_mem.integrable_sq
        dsimp only [Pi.add_apply] at h_add1 h_add2
        rw [hexp, h_add1, h_add2, integral_const_mul, hcross_zero, mul_zero, zero_add,
          ih hk_lt.le, Finset.sum_range_succ]
    rw [horth_sum π.steps le_rfl]
    refine (Finset.sum_le_sum fun j hj ↦ (hZ_sm_mem j (Finset.mem_range.mp hj)).2.2).trans ?_
    rw [← Finset.mul_sum, sum_sub_min_grid_eq π ht]
    calc C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * π.meshSize ^ 2 * t
        ≤ C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * π.meshSize ^ 2 * T :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * T * π.meshSize ^ 2 := by ring
  have hQ_int_bd (j : ℕ) (hj : j < π.steps) :
      Integrable (fun ω ↦ ∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4) P ∧
        ∫ ω, (∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4) ∂P ≤
          K₄ * π.meshSize ^ 2 * (v_g j - u_g j) := by
    let μj := volume.restrict (Ioc (u_g j) (v_g j))
    have : IsFiniteMeasure μj := ⟨by simp [μj, Real.volume_Ioc]⟩
    have huT : u_g j ∈ Icc 0 T := ⟨(hu_mem j hj.le).1, (hu_mem j hj.le).2.trans ht.2⟩
    have hvT : v_g j ∈ Icc 0 T := ⟨(hv_mem j hj).1, (hv_mem j hj).2.trans ht.2⟩
    have h1_sm := hX_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
    have h2_sm : StronglyMeasurable (fun p : Ω × ℝ ↦ X (u_g j) p.1) :=
      ((stronglyMeasurable_truncSol hW ha hσ x₀ M huT.1 huT.2).mono (ℱ.le _)).comp_measurable
        measurable_fst
    have hbase_q := (h1_sm.sub h2_sm).norm.pow 4
    have hmeas_q : AEStronglyMeasurable
        (fun p : Ω × ℝ ↦ |X p.2 p.1 - X (u_g j) p.1| ^ 4) (P.prod μj) := by
      refine hbase_q.aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
        with p hp
      have hpT : p.2 ∈ Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0) :=
        ⟨huT.1.trans hp.1.le, hp.2.trans hvT.2⟩
      change ‖(Set.Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
          (fun q : ℝ ↦ X (q.toNNReal : ℝ) p.1) p.2 - X (u_g j) p.1‖ ^ 4 =
        |X p.2 p.1 - X (u_g j) p.1| ^ 4
      rw [Set.indicator_of_mem hpT, Real.coe_toNNReal p.2 hpT.1, Real.norm_eq_abs]
    have hprod_q : Integrable (fun p : Ω × ℝ ↦ |X p.2 p.1 - X (u_g j) p.1| ^ 4) (P.prod μj) := by
      rw [integrable_prod_iff' hmeas_q]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hK₄ M (u_g j) huT s ⟨huT.1.trans hs.1.le, hs.2.trans hvT.2⟩ hs.1.le).1
      · refine (integrable_const (K₄ * π.meshSize ^ 2)).mono' ?_ ?_
        · refine (hbase_q.norm.integral_prod_left' (μ := P)).aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hsT : s ∈ Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0) :=
            ⟨huT.1.trans hs.1.le, hs.2.trans hvT.2⟩
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          change ‖‖(Set.Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
              (fun q : ℝ ↦ X (q.toNNReal : ℝ) ω) s - X (u_g j) ω‖ ^ 4‖ =
            ‖|X s ω - X (u_g j) ω| ^ 4‖
          rw [Set.indicator_of_mem hsT, Real.coe_toNNReal s hsT.1]
          simp only [Real.norm_eq_abs]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          simp_rw [Real.norm_of_nonneg
            (by positivity : (0 : ℝ) ≤ |X s _ - X (u_g j) _| ^ 4)]
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
          have hsu_le : s - u_g j ≤ π.meshSize :=
            (sub_le_sub_right hs.2 _).trans (hv_sub_u_le j hj)
          exact (hK₄ M (u_g j) huT s ⟨huT.1.trans hs.1.le, hs.2.trans hvT.2⟩ hs.1.le).2.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hs.1.le) hsu_le 2)
              hK₄_pos.le)
    have hi_q : Integrable (fun ω ↦ ∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4) P :=
      hprod_q.integral_prod_left.congr (Eventually.of_forall fun ω ↦ by
        dsimp only [μj]; rw [← intervalIntegral.integral_of_le (huv_le j hj)])
    refine ⟨hi_q, ?_⟩
    have hswap_q := (integral_prod _ hprod_q).symm.trans (integral_prod_symm _ hprod_q)
    have hlhs : (∫ ω, (∫ s, |X s ω - X (u_g j) ω| ^ 4 ∂μj) ∂P) =
        ∫ ω, (∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [μj]; rw [← intervalIntegral.integral_of_le (huv_le j hj)])
    rw [← hlhs, hswap_q]
    calc ∫ s, (∫ ω, |X s ω - X (u_g j) ω| ^ 4 ∂P) ∂μj
        ≤ ∫ _ : ℝ, K₄ * π.meshSize ^ 2 ∂μj := by
          refine integral_mono_ae hprod_q.integral_prod_right (integrable_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hsu_le : s - u_g j ≤ π.meshSize :=
            (sub_le_sub_right hs.2 _).trans (hv_sub_u_le j hj)
          exact (hK₄ M (u_g j) huT s ⟨huT.1.trans hs.1.le, hs.2.trans hvT.2⟩ hs.1.le).2.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hs.1.le) hsu_le 2)
              hK₄_pos.le)
      _ = K₄ * π.meshSize ^ 2 * (v_g j - u_g j) := by
          simp [μj, Real.volume_real_Ioc_of_le (huv_le j hj)]
          ring
  have hErrTot_aesm : AEStronglyMeasurable ErrTot P := by
    refine (Finset.aestronglyMeasurable_sum (range π.steps) fun j hj ↦ ?_).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω _ _)
    have hj_lt : j < π.steps := Finset.mem_range.mp hj
    let μj := volume.restrict (Ioc (u_g j) (v_g j))
    have : IsFiniteMeasure μj := ⟨by simp [μj, Real.volume_Ioc]⟩
    have huT : u_g j ∈ Icc 0 T := ⟨(hu_mem j hj_lt.le).1, (hu_mem j hj_lt.le).2.trans ht.2⟩
    have hvT : v_g j ∈ Icc 0 T := ⟨(hv_mem j hj_lt).1, (hv_mem j hj_lt).2.trans ht.2⟩
    have hgj_mem : π.grid j ∈ Icc 0 T := π.grid_mem_Icc hj_lt.le
    have ha_ext_cont : Continuous (fun p : ℝ × ℝ ↦ a (max 0 (min p.1 T)) p.2) :=
      ha.cont_uncurry.comp_continuous
        ((continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd)
        fun p ↦ ⟨⟨le_max_left _ _, max_le ha.pos_T.le (min_le_right _ _)⟩, mem_univ _⟩
    have hX1_sm := hX_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
    have h1_sm : StronglyMeasurable
        (fun p : Ω × ℝ ↦ a (max 0 (min p.2 T))
          ((Set.Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
            (fun q ↦ X (q.toNNReal : ℝ) p.1) p.2)) :=
      ha_ext_cont.comp_stronglyMeasurable (measurable_snd.stronglyMeasurable.prodMk hX1_sm)
    have h2_sm : StronglyMeasurable (fun p : Ω × ℝ ↦ a (π.grid j) (X (π.grid j) p.1)) :=
      (ha.contDiff_x (π.grid j) hgj_mem).continuous.comp_stronglyMeasurable
        (((stronglyMeasurable_truncSol hW ha hσ x₀ M hgj_mem.1 hgj_mem.2).mono
          (ℱ.le _)).comp_measurable measurable_fst)
    refine ((h1_sm.sub h2_sm).integral_prod_right' (ν := μj)).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [μj]
    rw [intervalIntegral.integral_of_le (huv_le j hj_lt)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s ∈ Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0) :=
      ⟨huT.1.trans hs.1.le, hs.2.trans hvT.2⟩
    have hsT' : s ∈ Icc 0 T := hsT
    change a (max 0 (min s T))
        ((Set.Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
          (fun q : ℝ ↦ X (q.toNNReal : ℝ) ω) s) - a (π.grid j) (X (π.grid j) ω) =
      a s (X s ω) - a (π.grid j) (X (π.grid j) ω)
    rw [Set.indicator_of_mem hsT, Real.coe_toNNReal s hsT.1,
      min_eq_left hsT'.2, max_eq_right hsT'.1]
  let dom_Rem_sq (ω : Ω) : ℝ :=
    (8 * C₁ ^ 2 * T ^ 2 + 8 * C₁ ^ 4 * T ^ 2) * (1 + S_X ω ^ 2) * π.meshSize ^ 2 +
      2 * C₁ ^ 2 * T * ∑ j ∈ range π.steps, ∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4
  have hdom_Rem_int : Integrable dom_Rem_sq P :=
    ((((integrable_const 1).add hSX_sq_int).const_mul _).mul_const _).add
      ((integrable_finset_sum_dd (range π.steps) fun j hj ↦
        (hQ_int_bd j (Finset.mem_range.mp hj)).1).const_mul _)
  have hRem_sq_pt (ω : Ω) : (Rem ω) ^ 2 ≤ dom_Rem_sq ω := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hRem_bd ω) 2
    rw [sq_abs] at h1
    set p1 := (C₁ + C₁ ^ 2) * (1 + S_X ω) * T * π.meshSize
    set p2 := C₁ * ∑ j ∈ range π.steps, ∫ s in (u_g j)..(v_g j), (X s ω - X (u_g j) ω) ^ 2
    have h2 : (p1 + p2) ^ 2 ≤ 2 * p1 ^ 2 + 2 * p2 ^ 2 := sq_add_le_two_sq_add_two_sq' _ _
    have hp1_sq : 2 * p1 ^ 2 ≤
        (8 * C₁ ^ 2 * T ^ 2 + 8 * C₁ ^ 4 * T ^ 2) * (1 + S_X ω ^ 2) * π.meshSize ^ 2 := by
      have hc1 : (C₁ + C₁ ^ 2) ^ 2 ≤ 2 * C₁ ^ 2 + 2 * C₁ ^ 4 := by
        nlinarith [sq_nonneg (C₁ - C₁ ^ 2)]
      have hsx : (1 + S_X ω) ^ 2 ≤ 2 * (1 + S_X ω ^ 2) := by nlinarith [sq_nonneg (1 - S_X ω)]
      have hmul : (C₁ + C₁ ^ 2) ^ 2 * (1 + S_X ω) ^ 2 ≤
          (2 * C₁ ^ 2 + 2 * C₁ ^ 4) * (2 * (1 + S_X ω ^ 2)) :=
        mul_le_mul hc1 hsx (sq_nonneg _) (by positivity)
      calc 2 * p1 ^ 2
          = 2 * ((C₁ + C₁ ^ 2) ^ 2 * (1 + S_X ω) ^ 2) * (T ^ 2 * π.meshSize ^ 2) := by
              dsimp only [p1]; ring
        _ ≤ 2 * ((2 * C₁ ^ 2 + 2 * C₁ ^ 4) * (2 * (1 + S_X ω ^ 2))) *
              (T ^ 2 * π.meshSize ^ 2) := by gcongr
        _ = (8 * C₁ ^ 2 * T ^ 2 + 8 * C₁ ^ 4 * T ^ 2) * (1 + S_X ω ^ 2) * π.meshSize ^ 2 := by
              ring
    have hp2_sq : 2 * p2 ^ 2 ≤
        2 * C₁ ^ 2 * T *
          ∑ j ∈ range π.steps, ∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left (hquad_sq_bd ω) (by positivity : 0 ≤ 2 * C₁ ^ 2)
      dsimp only [p2]
      linarith [show 2 * (C₁ * ∑ j ∈ range π.steps,
          ∫ s in (u_g j)..(v_g j), (X s ω - X (u_g j) ω) ^ 2) ^ 2 =
        2 * C₁ ^ 2 * (∑ j ∈ range π.steps,
          ∫ s in (u_g j)..(v_g j), (X s ω - X (u_g j) ω) ^ 2) ^ 2 by ring]
    dsimp only [dom_Rem_sq]
    linarith
  have hRem_aesm : AEStronglyMeasurable Rem P :=
    hErrTot_aesm.sub hZ_sum_mem.aestronglyMeasurable
  have hRem_sq_int : Integrable (fun ω ↦ (Rem ω) ^ 2) P :=
    hdom_Rem_int.mono' (hRem_aesm.pow 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hRem_sq_pt ω)
  have hErrTot_sq_pt (ω : Ω) : (ErrTot ω) ^ 2 ≤
      2 * (Rem ω) ^ 2 + 2 * (∑ j ∈ range π.steps, Z j ω) ^ 2 := by
    have hsplit : ErrTot ω = Rem ω + ∑ j ∈ range π.steps, Z j ω := by dsimp only [Rem]; ring
    rw [hsplit]; exact sq_add_le_two_sq_add_two_sq' _ _
  have hErrTot_sq_int : Integrable (fun ω ↦ (ErrTot ω) ^ 2) P :=
    ((hRem_sq_int.const_mul 2).add (hZ_sum_mem.integrable_sq.const_mul 2)).mono'
      (hErrTot_aesm.pow 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hErrTot_sq_pt ω)
  refine ⟨hErrTot_sq_int, ?_⟩
  have hRem_int_bd : ∫ ω, (Rem ω) ^ 2 ∂P ≤
      (8 * C₁ ^ 2 * T ^ 2 * (1 + K_sup) + 8 * C₁ ^ 4 * T ^ 2 * (1 + K_sup) +
        2 * C₁ ^ 2 * T ^ 2 * K₄) * π.meshSize ^ 2 := by
    have h1 := integral_mono hRem_sq_int hdom_Rem_int hRem_sq_pt
    dsimp only [dom_Rem_sq] at h1
    have hi1 : Integrable
        (fun ω ↦ (8 * C₁ ^ 2 * T ^ 2 + 8 * C₁ ^ 4 * T ^ 2) * (1 + S_X ω ^ 2) *
          π.meshSize ^ 2) P :=
      (((integrable_const 1).add hSX_sq_int).const_mul _).mul_const _
    have hi2 : Integrable
        (fun ω ↦ 2 * C₁ ^ 2 * T *
          ∑ j ∈ range π.steps, ∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4) P :=
      (integrable_finset_sum_dd (range π.steps) fun j hj ↦
        (hQ_int_bd j (Finset.mem_range.mp hj)).1).const_mul _
    rw [integral_add hi1 hi2, integral_mul_const, integral_const_mul,
      integral_add (integrable_const 1) hSX_sq_int, integral_const, integral_const_mul,
      integral_finset_sum_dd (range π.steps) fun j hj ↦
        (hQ_int_bd j (Finset.mem_range.mp hj)).1] at h1
    simp only [probReal_univ, one_smul] at h1
    have hsum_Q : ∑ j ∈ range π.steps, ∫ ω,
        (∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4) ∂P ≤
        K₄ * T * π.meshSize ^ 2 := by
      refine (Finset.sum_le_sum fun j hj ↦ (hQ_int_bd j (Finset.mem_range.mp hj)).2).trans ?_
      rw [← Finset.mul_sum, sum_sub_min_grid_eq π ht]
      calc K₄ * π.meshSize ^ 2 * t ≤ K₄ * π.meshSize ^ 2 * T :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = K₄ * T * π.meshSize ^ 2 := by ring
    have hSX_bd : ∫ ω, S_X ω ^ 2 ∂P ≤ K_sup := hK_sup M
    have hterm1 : (8 * C₁ ^ 2 * T ^ 2 + 8 * C₁ ^ 4 * T ^ 2) * (1 + ∫ ω, S_X ω ^ 2 ∂P) *
        π.meshSize ^ 2 ≤
        (8 * C₁ ^ 2 * T ^ 2 + 8 * C₁ ^ 4 * T ^ 2) * (1 + K_sup) * π.meshSize ^ 2 := by
      gcongr
    have hterm2 : 2 * C₁ ^ 2 * T * ∑ j ∈ range π.steps, ∫ ω,
        (∫ s in (u_g j)..(v_g j), |X s ω - X (u_g j) ω| ^ 4) ∂P ≤
        2 * C₁ ^ 2 * T * (K₄ * T * π.meshSize ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_Q (mul_nonneg (by positivity) hσ.pos_T.le)
    linarith
  have htot := integral_mono hErrTot_sq_int
    (((hRem_sq_int.const_mul 2).add (hZ_sum_mem.integrable_sq.const_mul 2)).congr
      (Eventually.of_forall fun _ ↦ rfl)) hErrTot_sq_pt
  dsimp only [Pi.add_apply] at htot
  have htot_eq : ∫ ω, (2 * (Rem ω) ^ 2 + 2 * (∑ j ∈ range π.steps, Z j ω) ^ 2) ∂P =
      2 * ∫ ω, (Rem ω) ^ 2 ∂P + 2 * ∫ ω, (∑ j ∈ range π.steps, Z j ω) ^ 2 ∂P := by
    rw [integral_add (hRem_sq_int.const_mul 2) (hZ_sum_mem.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul]
  rw [htot_eq] at htot
  have hK : 16 * C₁ ^ 2 * T ^ 2 * (1 + K_sup) +
      16 * C₁ ^ 4 * T ^ 2 * (1 + K_sup) +
      4 * C₁ ^ 2 * T ^ 2 * K₄ +
      2 * C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * T ≤ K_drift := le_max_right _ _
  calc ∫ ω, (ErrTot ω) ^ 2 ∂P
      ≤ (16 * C₁ ^ 2 * T ^ 2 * (1 + K_sup) +
          16 * C₁ ^ 4 * T ^ 2 * (1 + K_sup) +
          4 * C₁ ^ 2 * T ^ 2 * K₄ +
          2 * C₁ ^ 2 * (C₂ * (1 + T)) ^ 2 * T) * π.meshSize ^ 2 := by linarith
    _ ≤ K_drift * π.meshSize ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)

end DriftDiscretization

end Papers.arxiv_2303_13171
