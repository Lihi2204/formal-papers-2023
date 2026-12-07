module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kent-Andre Mardal, Jarle Sogn, Marius
   Zeinhofer, "Variational Formulations of the Strong Formulation -- Forward and Inverse
   Modeling using Isogeometric Analysis and Physics-Informed Networks", arXiv:2312.03496,
   https://arxiv.org/abs/2312.03496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03496.Discretization
public import Papers.arxiv_2312_03496.InverseRobust

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Wkp.Laplacian

/-!
# Unconditional Non-Vacuity Witnesses (`arXiv:2312.03496`)

This module establishes unconditional non-vacuity of `EllipticH2Regularity` and the headline
inverse-problem and conforming discretization theorems in `Papers.arxiv_2312_03496` on the
concrete 1D domain `unitIntervalOpens = (0, 1)` with observation subdomain
`obsIntervalOpens = (1 / 4, 3 / 4) ⊂ (0, 1)`, proved under standard Lean axioms.

## Main declarations

- `unitIntervalOpens`, `obsIntervalOpens`, `obsIntervalOpens_subset_unitIntervalOpens`.
- `ellipticH2Regularity_unitIntervalOpens`: 1D elliptic `H²`-regularity
  `‖u‖_{H²((0, 1))} ≤ 3 ‖Δ_w u‖_{L²((0, 1))}` for all `u ∈ H²((0, 1)) ∩ H₀¹((0, 1))`.
- `exists_nondegenerate_inverse_witness`: unconditional joint-hypothesis witness inhabiting
  `WeightedH20Space` (`Nontrivial`), closed proper nontrivial conforming subspaces `Vh`, `Gh`,
  `Mh` (`Z_h ⊂ Z`, `M_h ⊂ G_h`), and `existsUnique_inverseSaddle`,
  `existsUnique_robustInverseSaddle`, and `existsUnique_discreteInverseSaddle`.
- `exists_nondegenerate_inverse_instability_witness`: unconditional witness on `(0, 1)` with
  observation subdomain `(1 / 4, 3 / 4)` instantiating both continuous and discrete uniform
  instability under `1 / γ < β` (`not_uniformStability_of_inv_gamma_lt_beta`,
  `not_discreteUniformStability_of_inv_gamma_lt_beta`).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2312_03496

/-! ### 1. Concrete 1D Domain `(0, 1)` and Observation Subdomain `(1/4, 3/4)` -/

/-- Open unit interval `(0, 1)` inside `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalOpens : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | 0 < x 0 ∧ x 0 < 1},
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)⟩

/-- Open observation subinterval `(1/4, 3/4)` inside `EuclideanSpace ℝ (Fin 1)`. -/
def obsIntervalOpens : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | 1 / 4 < x 0 ∧ x 0 < 3 / 4},
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)⟩

/-- Membership characterization for `unitIntervalOpens`. -/
@[simp]
theorem mem_unitIntervalOpens_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitIntervalOpens ↔ 0 < x 0 ∧ x 0 < 1 :=
  Iff.rfl

/-- Membership characterization for `obsIntervalOpens`. -/
@[simp]
theorem mem_obsIntervalOpens_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ obsIntervalOpens ↔ 1 / 4 < x 0 ∧ x 0 < 3 / 4 :=
  Iff.rfl

/-- The observation subdomain `(1/4, 3/4)` is contained in `(0, 1)`. -/
theorem obsIntervalOpens_subset_unitIntervalOpens :
    (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) ⊆ unitIntervalOpens := fun _ ⟨h1, h2⟩ ↦
  ⟨by linarith, by linarith⟩

/-! ### 2. Unconditional 1D Elliptic `H²`-Regularity on `(0, 1)` -/

private lemma norm_eq_abs_zero_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma opNorm_eq_abs_trace_fin1
    (T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    ‖T‖ = |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1)) (T : _ →ₗ[ℝ] _)| := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1)) (T : _ →ₗ[ℝ] _) = T (b 0) 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp [Matrix.trace, LinearMap.toMatrix_apply, b]
  rw [htr]
  have hv_eq (v : EuclideanSpace ℝ (Fin 1)) : v = (v 0) • b 0 := by
    ext i; fin_cases i; simp [b]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T (abs_nonneg _) fun v ↦ le_of_eq ?_
    calc ‖T v‖ = ‖T ((v 0) • b 0)‖ := by rw [← hv_eq v]
      _ = |v 0| * |T (b 0) 0| := by
          rw [map_smul, norm_smul, Real.norm_eq_abs, norm_eq_abs_zero_fin1]
      _ = |T (b 0) 0| * ‖v‖ := by rw [norm_eq_abs_zero_fin1, mul_comm]
  · calc |T (b 0) 0| = ‖T (b 0)‖ := (norm_eq_abs_zero_fin1 _).symm
      _ ≤ ‖T‖ * ‖b 0‖ := T.le_opNorm (b 0)
      _ = ‖T‖ := by rw [b.orthonormal.1 0, mul_one]

private lemma norm_iteratedGradient_eq_norm_weakLaplacian_fin1
    (u : TauCeti.Wkp volume unitIntervalOpens 2 2) :
    ‖TauCeti.Wkp.iteratedGradient 1 u‖ =
      ‖TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u‖ := by
  rw [TauCeti.PDE.wkpWeakLaplacianL_apply, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [TauCeti.PDE.wkpWeakLaplacian_apply_ae u] with x hx
  rw [hx, Real.norm_eq_abs]
  exact opNorm_eq_abs_trace_fin1 (TauCeti.Wkp.iteratedGradient 1 u x)

private lemma isWeakSolutionDirichlet_neg_weakLaplacian (u : H2ZeroTraceSpace unitIntervalOpens) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0
      (-TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1)
      (⟨TauCeti.Wkp.firstOrder 1 u.1, mem_h2ZeroTraceSubmodule_iff.mp u.2⟩ :
        TauCeti.W1p0 volume unitIntervalOpens 2) := by
  rw [TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff_forall_neg_setIntegral_laplacian_mul_eq]
  intro φ
  have hsupp_lap : ∀ x ∉ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
      Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * TauCeti.Wkp.value 2 u.1 x = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h' ↦
      hx (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h')), zero_mul]
  have hsupp_phi : ∀ x ∉ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
      (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x •
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1))
          (TauCeti.Wkp.iteratedGradient 1 u.1 x : _ →ₗ[ℝ] _) = 0 := fun x hx ↦ by
    simp [φ.zero_on_compl hx]
  have hlhs : ∫ x in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
      Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x *
        TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u.1) x ∂volume =
      ∫ x in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
        (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * TauCeti.PDE.wkpWeakLaplacian u.1 x ∂volume := by
    rw [TauCeti.Wkp.value_firstOrder 1 u.1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_lap]
    simp_rw [← smul_eq_mul]
    rw [TauCeti.Wkp.integral_laplacian_smul_value_eq u.1 φ,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_phi]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.PDE.wkpWeakLaplacian_apply_ae u.1] with x hx
    rw [hx, smul_eq_mul]
  rw [hlhs, ← integral_neg, TauCeti.PDE.wkpWeakLaplacianL_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (TauCeti.PDE.wkpWeakLaplacian u.1)] with x hx
  simp only [Pi.neg_apply] at hx
  rw [hx]; ring

private lemma norm_le_three_mul_norm_weakLaplacian_unitIntervalOpens
    (u : H2ZeroTraceSpace unitIntervalOpens) :
    ‖(u : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ ≤
      3 * ‖TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2
        (u : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ := by
  let u₁ : TauCeti.W1p0 volume unitIntervalOpens 2 :=
    ⟨TauCeti.Wkp.firstOrder 1 u.1, mem_h2ZeroTraceSubmodule_iff.mp u.2⟩
  have hinner := (TauCeti.PDE.isWeakSolutionDirichlet_iff_inner _ _).mp
    (isWeakSolutionDirichlet_neg_weakLaplacian u) u₁
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] at hinner
  have hpoinc : ‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ ≤
      ‖TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ := by
    have hslab : ∀ x ∈ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
        x 0 ∈ Set.Icc (0 : ℝ) 1 := fun x ⟨h0, h1⟩ ↦ ⟨h0.le, h1.le⟩
    simpa [u₁] using TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab (i := 0) hslab
      (mem_h2ZeroTraceSubmodule_iff.mp u.2)
  have hgrad_le : ‖TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ ≤
      ‖TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1‖ := by
    have hsq : ‖TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ ^ 2 ≤
        ‖TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1‖ *
          ‖TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ := by
      calc ‖TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ ^ 2
          = ⟪-TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1,
              TauCeti.W1p.value (u₁ : TauCeti.W1p volume unitIntervalOpens 2)⟫_ℝ := hinner
        _ ≤ ‖-TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1‖ *
              ‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ :=
            real_inner_le_norm _ _
        _ = ‖TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1‖ *
              ‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ := by rw [norm_neg]
        _ ≤ ‖TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1‖ *
              ‖TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ :=
            mul_le_mul_of_nonneg_left hpoinc (norm_nonneg _)
    nlinarith [norm_nonneg (TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume unitIntervalOpens 2)),
      norm_nonneg (TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1)]
  have hu1_le : ‖(u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ ≤
      2 * ‖TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1‖ := by
    have htri := TauCeti.W1p.norm_le_norm_value_add_norm_gradient
      (u₁ : TauCeti.W1p volume unitIntervalOpens 2)
    linarith [hpoinc.trans hgrad_le]
  have h2 := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u.1
  rw [(TauCeti.Wkp.firstOrder_one u.1).symm,
    norm_iteratedGradient_eq_norm_weakLaplacian_fin1 u.1] at h2
  have h2' : ‖u.1‖ ≤ ‖(u₁ : TauCeti.W1p volume unitIntervalOpens 2)‖ +
      ‖TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 u.1‖ := h2
  linarith

/-- **Unconditional 1D elliptic `H²`-regularity on `(0, 1)`**: every `u ∈ H²((0, 1)) ∩ H₀¹((0, 1))`
satisfies `‖u‖_{H²((0, 1))} ≤ 3 ‖Δ_w u‖_{L²((0, 1))}`. -/
theorem ellipticH2Regularity_unitIntervalOpens :
    EllipticH2Regularity unitIntervalOpens 3 :=
  ⟨by norm_num, norm_le_three_mul_norm_weakLaplacian_unitIntervalOpens⟩

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

private lemma exists_sine_mode_h2ZeroTrace (k : ℕ) :
    ∃ u : H2ZeroTraceSpace unitIntervalOpens,
      (TauCeti.Wkp.value 2 (u : TauCeti.Wkp volume unitIntervalOpens 2 2) :
        EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict
          (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.sin (k * Real.pi * x 0) := by
  have hbd : Bornology.IsBounded (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset ?_
    intro x hx; rw [SetLike.mem_coe, mem_unitIntervalOpens_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_eq_abs_zero_fin1, abs_of_pos hx.1]
    exact hx.2.le
  refine exists_mem_h2ZeroTraceSubmodule_of_contDiffOn_closure hbd isOpen_univ (subset_univ _) ?_ ?_
  · have hproj : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      ContinuousLinearMap.contDiff (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    exact (Real.contDiff_sin.comp (contDiff_const.mul hproj)).contDiffOn
  · intro x hx
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0 ∧ y 0 ≤ 1} :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
    have hsub : (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0 ∧ y 0 ≤ 1} := fun y hy ↦ by
      rw [SetLike.mem_coe, mem_unitIntervalOpens_iff] at hy
      exact ⟨hy.1.le, hy.2.le⟩
    have hbox : 0 ≤ x 0 ∧ x 0 ≤ 1 := closure_minimal hsub hclosed hx.1
    have hnot : ¬ (0 < x 0 ∧ x 0 < 1) := fun h ↦
      hx.2 (by rw [unitIntervalOpens.isOpen.interior_eq]; exact h)
    rcases eq_or_lt_of_le hbox.1 with h0 | h0
    · simp [← h0]
    · rcases eq_or_lt_of_le hbox.2 with h1 | h1
      · simp [h1, Real.sin_nat_mul_pi]
      · exact absurd ⟨h0, h1⟩ hnot

private lemma ae_eq_continuous_on_unitIntervalOpens {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᵐ[volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))] g)
    {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))) : f x = g x := by
  by_contra hne
  have hpos : 0 < volume ({y | f y ≠ g y} ∩
      (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ((isOpen_ne_fun hf hg).inter unitIntervalOpens.isOpen).measure_pos volume ⟨x, hne, hx⟩
  have hfg' : ∀ᵐ y ∂volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
      f y = g y := hfg
  rw [ae_restrict_iff' unitIntervalOpens.isOpen.measurableSet, ae_iff] at hfg'
  have hset : {y | f y ≠ g y} ∩ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) =
      {y | ¬ (y ∈ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) → f y = g y)} := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq, not_imp]; exact and_comm
  exact hpos.ne' (hset ▸ hfg')

/-- **Unconditional non-degenerate joint-hypothesis witness** on `(0, 1)` with observation
subdomain `(1/4, 3/4)` and weights `β = 1`, `γ = 2`: establishes
`Nontrivial (WeightedH20Space ...)`, exhibits closed proper nontrivial conforming subspaces
`Vh`, `Gh`, `Mh` satisfying `Z_h ⊂ Z` and `M_h ⊂ G_h`, and instantiates
`existsUnique_inverseSaddle`, `existsUnique_robustInverseSaddle`, and
`existsUnique_discreteInverseSaddle` for all `(ud, fp)`. -/
theorem exists_nondegenerate_inverse_witness :
    let hreg : ∃ C, EllipticH2Regularity unitIntervalOpens C :=
      ⟨3, ellipticH2Regularity_unitIntervalOpens⟩
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have : Fact (0 < (1 : ℝ)⁻¹) := ⟨by norm_num⟩
    have : Fact (0 < robustWeight 1 2) := ⟨robustWeight_pos zero_lt_one two_pos⟩
    Nontrivial (WeightedH20Space unitIntervalOpens obsIntervalOpens
      obsIntervalOpens_subset_unitIntervalOpens hreg 1) ∧
    ∃ (Vh : Submodule ℝ (WeightedH20Space unitIntervalOpens obsIntervalOpens
        obsIntervalOpens_subset_unitIntervalOpens hreg 1))
      (Gh : Submodule ℝ (ControlSpace unitIntervalOpens 1))
      (Mh : Submodule ℝ (MultiplierSpace unitIntervalOpens 1)),
      Vh ≠ ⊥ ∧ Vh ≠ ⊤ ∧ Gh ≠ ⊥ ∧ Gh ≠ ⊤ ∧ Mh ≠ ⊥ ∧ Mh ≠ ⊤ ∧
      IsClosed (Vh : Set (WeightedH20Space unitIntervalOpens obsIntervalOpens
        obsIntervalOpens_subset_unitIntervalOpens hreg 1)) ∧
      IsClosed (Gh : Set (ControlSpace unitIntervalOpens 1)) ∧
      IsClosed (Mh : Set (MultiplierSpace unitIntervalOpens 1)) ∧
      (∀ uf ∈ discreteKernel unitIntervalOpens obsIntervalOpens
          (hΓΩ := obsIntervalOpens_subset_unitIntervalOpens) (hreg := hreg) 1 Vh Gh Mh,
        (uf.1.1, uf.2.1) ∈ continuousKernel unitIntervalOpens obsIntervalOpens
          obsIntervalOpens_subset_unitIntervalOpens hreg 1) ∧
      (∀ muh : Mh, ∃ gh : Gh, gh.1.toLp = muh.1.toLp) ∧
      ∀ (ud : Lp ℝ 2 (volume.restrict (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))))
        (fp : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))))),
        (∃! uflam : WeightedH20Space unitIntervalOpens obsIntervalOpens
            obsIntervalOpens_subset_unitIntervalOpens hreg 1 ×
            ControlSpace unitIntervalOpens 1 × MultiplierSpace unitIntervalOpens 1,
          IsInverseSaddleSolution unitIntervalOpens obsIntervalOpens 1 2 ud fp
            uflam.1 uflam.2.1 uflam.2.2) ∧
        (∃! uflam : WeightedH20Space unitIntervalOpens obsIntervalOpens
            obsIntervalOpens_subset_unitIntervalOpens hreg (robustWeight 1 2) ×
            ControlSpace unitIntervalOpens 1 × RobustMultiplierSpace unitIntervalOpens 1 2,
          IsRobustInverseSaddleSolution unitIntervalOpens obsIntervalOpens 1 2 ud fp
            uflam.1 uflam.2.1 uflam.2.2) ∧
        (∃! uflam : Vh × Gh × Mh,
          IsDiscreteInverseSaddleSolution unitIntervalOpens obsIntervalOpens 1 2 Vh Gh Mh ud fp
            uflam.1 uflam.2.1 uflam.2.2) := by
  intro hreg
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : Fact (0 < (1 : ℝ)⁻¹) := ⟨by norm_num⟩
  have : Fact (0 < robustWeight 1 2) := ⟨robustWeight_pos zero_lt_one two_pos⟩
  obtain ⟨u1_h2, hu1_ae⟩ := exists_sine_mode_h2ZeroTrace 1
  obtain ⟨u2_h2, hu2_ae⟩ := exists_sine_mode_h2ZeroTrace 2
  let u₀ : WeightedH20Space unitIntervalOpens obsIntervalOpens
      obsIntervalOpens_subset_unitIntervalOpens hreg 1 := ⟨u1_h2⟩
  let u₁ : WeightedH20Space unitIntervalOpens obsIntervalOpens
      obsIntervalOpens_subset_unitIntervalOpens hreg 1 := ⟨u2_h2⟩
  let x_half : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let x_qtr : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 4 : ℝ)
  have hx_half_0 : x_half 0 = 1 / 2 := by simp [x_half]
  have hx_qtr_0 : x_qtr 0 = 1 / 4 := by simp [x_qtr]
  have hx_half : x_half ∈ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_unitIntervalOpens_iff, hx_half_0]; norm_num
  have hx_qtr : x_qtr ∈ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_unitIntervalOpens_iff, hx_qtr_0]; norm_num
  have hu0_ne : u₀ ≠ 0 := by
    intro h0
    have hval0 : TauCeti.Wkp.value 2 u1_h2.1 = 0 := by
      have : u1_h2.1 = 0 := congrArg (fun v ↦ v.toH2ZeroTrace.1) h0
      rw [this, ← TauCeti.Wkp.valueL_apply, map_zero]
    have hae0 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (Real.pi * x 0)) =ᵐ[
        volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hu1_ae, Lp.coeFn_zero ℝ 2
        (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))))] with x hx1 hx0
      simp only [Nat.cast_one, one_mul] at hx1
      rw [← hx1, hval0, hx0]; rfl
    have heq := ae_eq_continuous_on_unitIntervalOpens
      (Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous))
      continuous_const hae0 hx_half
    change Real.sin (Real.pi * x_half 0) = 0 at heq
    rw [hx_half_0, mul_one_div, Real.sin_pi_div_two] at heq
    norm_num at heq
  have hu1_not_mem : u₁ ∉ Submodule.span ℝ ({u₀} : Set _) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hval : TauCeti.Wkp.value 2 u2_h2.1 = c • TauCeti.Wkp.value 2 u1_h2.1 := by
      have h1 : u2_h2.1 = c • u1_h2.1 := (congrArg (fun v ↦ v.toH2ZeroTrace.1) hc).symm
      rw [h1, TauCeti.Wkp.value_smul]
    have hae : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (2 * Real.pi * x 0)) =ᵐ[
        volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ c * Real.sin (Real.pi * x 0) := by
      filter_upwards [hu2_ae, hu1_ae,
        Lp.coeFn_smul c (TauCeti.Wkp.value 2 u1_h2.1)] with x hx2 hx1 hsmul
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hx1 hx2
      rw [← hx2, hval, hsmul, Pi.smul_apply, smul_eq_mul, hx1]
    have hcont1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (2 * Real.pi * x 0)) :=
      Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous)
    have hcont2 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * Real.sin (Real.pi * x 0)) :=
      continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous))
    have h_half := ae_eq_continuous_on_unitIntervalOpens hcont1 hcont2 hae hx_half
    have h_qtr := ae_eq_continuous_on_unitIntervalOpens hcont1 hcont2 hae hx_qtr
    have hc0 : c = 0 := by
      rw [hx_half_0] at h_half
      have hs1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [hs1, Real.sin_pi, mul_one_div, Real.sin_pi_div_two, mul_one] at h_half
      exact h_half.symm
    rw [hc0, zero_mul, hx_qtr_0] at h_qtr
    have hs3 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [hs3, Real.sin_pi_div_two] at h_qtr
    norm_num at h_qtr
  have hlap_inj : ∀ v : WeightedH20Space unitIntervalOpens obsIntervalOpens
      obsIntervalOpens_subset_unitIntervalOpens hreg 1,
      WeightedH20Space.weakLaplacianL v = 0 → v = 0 := fun v hv ↦ by
    have hv' : TauCeti.PDE.wkpWeakLaplacianL unitIntervalOpens 2 v.toH2ZeroTrace.1 = 0 := hv
    have hnorm : ‖(v.toH2ZeroTrace : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ ≤ 0 :=
      (norm_le_three_mul_norm_weakLaplacian_unitIntervalOpens v.toH2ZeroTrace).trans
        (by rw [hv', norm_zero, mul_zero])
    ext1; exact Subtype.ext (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  let f₀ : ControlSpace unitIntervalOpens 1 := ⟨-WeightedH20Space.weakLaplacianL u₀⟩
  let f₁ : ControlSpace unitIntervalOpens 1 := ⟨-WeightedH20Space.weakLaplacianL u₁⟩
  let μ₀ : MultiplierSpace unitIntervalOpens 1 := ⟨-WeightedH20Space.weakLaplacianL u₀⟩
  let μ₁ : MultiplierSpace unitIntervalOpens 1 := ⟨-WeightedH20Space.weakLaplacianL u₁⟩
  let Vh : Submodule ℝ (WeightedH20Space unitIntervalOpens obsIntervalOpens
      obsIntervalOpens_subset_unitIntervalOpens hreg 1) := Submodule.span ℝ {u₀}
  let Gh : Submodule ℝ (ControlSpace unitIntervalOpens 1) := Submodule.span ℝ {f₀}
  let Mh : Submodule ℝ (MultiplierSpace unitIntervalOpens 1) := Submodule.span ℝ {μ₀}
  have hf0_ne : f₀ ≠ 0 :=
    fun h0 ↦ hu0_ne (hlap_inj u₀ (neg_eq_zero.mp (congrArg WeightedLpSpace.toLp h0)))
  have hμ0_ne : μ₀ ≠ 0 :=
    fun h0 ↦ hu0_ne (hlap_inj u₀ (neg_eq_zero.mp (congrArg WeightedLpSpace.toLp h0)))
  have hnot_mem_lap : ∀ {w : ℝ} {x₀ x₁ : WeightedLpSpace w
      (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))))},
      x₀.toLp = -WeightedH20Space.weakLaplacianL u₀ →
      x₁.toLp = -WeightedH20Space.weakLaplacianL u₁ →
      x₁ ∉ Submodule.span ℝ ({x₀} : Set _) := fun {w x₀ x₁} hx0 hx1 ↦ by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hlap : WeightedH20Space.weakLaplacianL (u₁ - c • u₀) = 0 := by
      have hlp := congrArg WeightedLpSpace.toLp hc
      rw [WeightedLpSpace.smul_toLp, hx0, hx1, smul_neg] at hlp
      rw [map_sub, map_smul]; exact sub_eq_zero.mpr (neg_injective hlp.symm)
    exact hu1_not_mem (Submodule.mem_span_singleton.mpr ⟨c,
      (sub_eq_zero.mp (hlap_inj _ hlap)).symm⟩)
  have : FiniteDimensional ℝ Vh := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton u₀)
  have : FiniteDimensional ℝ Gh := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton f₀)
  have : FiniteDimensional ℝ Mh := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton μ₀)
  have hVh_cl : IsClosed (Vh : Set (WeightedH20Space unitIntervalOpens obsIntervalOpens
      obsIntervalOpens_subset_unitIntervalOpens hreg 1)) :=
    Submodule.isClosed_of_finiteDimensional Vh
  have hGh_cl : IsClosed (Gh : Set (ControlSpace unitIntervalOpens 1)) :=
    Submodule.isClosed_of_finiteDimensional Gh
  have hMh_cl : IsClosed (Mh : Set (MultiplierSpace unitIntervalOpens 1)) :=
    Submodule.isClosed_of_finiteDimensional Mh
  have hctrl : ∀ g : Gh, ∃ mu : Mh, mu.1.toLp = g.1.toLp := fun g ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp g.2
    exact ⟨⟨c • μ₀, Submodule.smul_mem Mh c (Submodule.subset_span (Set.mem_singleton μ₀))⟩,
      by rw [← hc]; rfl⟩
  have hMG : ∀ mu : Mh, ∃ g : Gh, g.1.toLp = mu.1.toLp := fun mu ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mu.2
    exact ⟨⟨c • f₀, Submodule.smul_mem Gh c (Submodule.subset_span (Set.mem_singleton f₀))⟩,
      by rw [← hc]; rfl⟩
  have hnegLap : ∀ u : Vh, ∃ g : Gh, g.1.toLp = -WeightedH20Space.weakLaplacianL u.1 := fun u ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp u.2
    exact ⟨⟨c • f₀, Submodule.smul_mem Gh c (Submodule.subset_span (Set.mem_singleton f₀))⟩,
      by rw [← hc, map_smul, ← smul_neg]; rfl⟩
  have hZh : ∀ uf ∈ discreteKernel unitIntervalOpens obsIntervalOpens 1 Vh Gh Mh,
      (uf.1.1, uf.2.1) ∈ continuousKernel unitIntervalOpens obsIntervalOpens
        obsIntervalOpens_subset_unitIntervalOpens hreg 1 :=
    fun _ huf ↦
      discreteKernel_subset_continuousKernel_of_neg_laplacian_mem_control hnegLap hctrl huf
  refine ⟨⟨⟨u₀, 0, hu0_ne⟩⟩, Vh, Gh, Mh,
    fun h ↦ hu0_ne ((Submodule.mem_bot ℝ).mp (h ▸ Submodule.subset_span (Set.mem_singleton u₀))),
    fun h ↦ hu1_not_mem (show u₁ ∈ Vh by rw [h]; exact Submodule.mem_top),
    fun h ↦ hf0_ne ((Submodule.mem_bot ℝ).mp (h ▸ Submodule.subset_span (Set.mem_singleton f₀))),
    fun h ↦ hnot_mem_lap (x₀ := f₀) (x₁ := f₁) rfl rfl
      (show f₁ ∈ Gh by rw [h]; exact Submodule.mem_top),
    fun h ↦ hμ0_ne ((Submodule.mem_bot ℝ).mp (h ▸ Submodule.subset_span (Set.mem_singleton μ₀))),
    fun h ↦ hnot_mem_lap (x₀ := μ₀) (x₁ := μ₁) rfl rfl
      (show μ₁ ∈ Mh by rw [h]; exact Submodule.mem_top),
    hVh_cl, hGh_cl, hMh_cl, hZh, hMG, fun ud fp ↦
    ⟨existsUnique_inverseSaddle unitIntervalOpens obsIntervalOpens
        obsIntervalOpens_subset_unitIntervalOpens hreg 1 2 two_pos ud fp,
      existsUnique_robustInverseSaddle unitIntervalOpens obsIntervalOpens
        obsIntervalOpens_subset_unitIntervalOpens hreg 1 2 two_pos ud fp,
      existsUnique_discreteInverseSaddle 1 2 hVh_cl hGh_cl hMh_cl hZh hMG two_pos ud fp⟩⟩

/-- **Unconditional non-degenerate instability witness for `1 / γ < β`** on `(0, 1)` with
observation subdomain `(1/4, 3/4)`: exhibits nonzero data `u_d = (sin (π x))|_Γ` (`f_p = 0`,
`γ = 1`) for which both the continuous (`not_uniformStability_of_inv_gamma_lt_beta`) and discrete
(`not_discreteUniformStability_of_inv_gamma_lt_beta`) uniform stability bounds fail as `β → ∞`
with `1 / γ < β`. -/
theorem exists_nondegenerate_inverse_instability_witness (M : ℝ) :
    let hreg : ∃ C, EllipticH2Regularity unitIntervalOpens C :=
      ⟨3, ellipticH2Regularity_unitIntervalOpens⟩
    ∃ u₀ : H2ZeroTraceSpace unitIntervalOpens,
      let ud : Lp ℝ 2 (volume.restrict (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))) :=
        wkp2RestrGammaL obsIntervalOpens_subset_unitIntervalOpens u₀.1
      let fp : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))) := 0
      ud ≠ 0 ∧
      (∃ (β : ℝ) (_hβ : Fact (0 < β)) (_hβinv : Fact (0 < β⁻¹)), (1 : ℝ) / 1 < β ∧
        ∃ (u : WeightedH20Space unitIntervalOpens obsIntervalOpens
            obsIntervalOpens_subset_unitIntervalOpens hreg β)
          (f : ControlSpace unitIntervalOpens β)
          (lam : MultiplierSpace unitIntervalOpens β),
          IsInverseSaddleSolution unitIntervalOpens obsIntervalOpens β 1 ud fp u f lam ∧
          M * (‖ud‖ + β * ‖fp‖) <
            ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) :
              InversePrimalSpace unitIntervalOpens obsIntervalOpens
                obsIntervalOpens_subset_unitIntervalOpens hreg β), lam)‖) ∧
      (∃ (β : ℝ) (_hβ : Fact (0 < β)) (_hβinv : Fact (0 < β⁻¹)), (1 : ℝ) / 1 < β ∧
        ∃ (Vh : Submodule ℝ (WeightedH20Space unitIntervalOpens obsIntervalOpens
            obsIntervalOpens_subset_unitIntervalOpens hreg β))
          (Gh : Submodule ℝ (ControlSpace unitIntervalOpens β))
          (Mh : Submodule ℝ (MultiplierSpace unitIntervalOpens β)),
          IsClosed (Vh : Set (WeightedH20Space unitIntervalOpens obsIntervalOpens
            obsIntervalOpens_subset_unitIntervalOpens hreg β)) ∧
          IsClosed (Gh : Set (ControlSpace unitIntervalOpens β)) ∧
          IsClosed (Mh : Set (MultiplierSpace unitIntervalOpens β)) ∧
          (∀ uf ∈ discreteKernel unitIntervalOpens obsIntervalOpens
              (hΓΩ := obsIntervalOpens_subset_unitIntervalOpens) (hreg := hreg) β Vh Gh Mh,
            (uf.1.1, uf.2.1) ∈ continuousKernel unitIntervalOpens obsIntervalOpens
              obsIntervalOpens_subset_unitIntervalOpens hreg β) ∧
          (∀ muh : Mh, ∃ gh : Gh, gh.1.toLp = muh.1.toLp) ∧
          ∃ (uh : Vh) (fh : Gh) (lamh : Mh),
            IsDiscreteInverseSaddleSolution unitIntervalOpens obsIntervalOpens
              β 1 Vh Gh Mh ud fp uh fh lamh ∧
            M * (‖ud‖ + β * ‖fp‖) <
              ‖WithLp.toLp 2 ((WithLp.toLp 2 (uh, fh) :
                DiscreteInversePrimalSpace Vh Gh), lamh)‖) := by
  intro hreg
  obtain ⟨u₀, hu0_ae⟩ := exists_sine_mode_h2ZeroTrace 1
  refine ⟨u₀, ?_⟩
  intro ud fp
  have hud_ne : ud ≠ 0 := by
    intro h0
    have heq : ud = ((Lp.memLp (TauCeti.Wkp.valueL 2 u₀.1)).mono_measure
        (Measure.restrict_mono obsIntervalOpens_subset_unitIntervalOpens le_rfl)).toLp
          (TauCeti.Wkp.valueL 2 u₀.1) :=
      wkp2RestrGammaL_apply obsIntervalOpens_subset_unitIntervalOpens u₀.1
    have hcoe_ud : (ud : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict
        (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))]
        (TauCeti.Wkp.value 2 (u₀ : TauCeti.Wkp volume unitIntervalOpens 2 2) :
          EuclideanSpace ℝ (Fin 1) → ℝ) := by
      rw [heq, ← TauCeti.Wkp.valueL_apply]
      exact ((Lp.memLp (TauCeti.Wkp.valueL 2 u₀.1)).mono_measure
        (Measure.restrict_mono obsIntervalOpens_subset_unitIntervalOpens le_rfl)).coeFn_toLp
    have hcoe_zero : (ud : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict
        (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ (0 : ℝ) := by
      rw [h0]
      exact Lp.coeFn_zero ℝ 2 _
    have hac : volume.restrict (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) ≪
        volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) :=
      Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono obsIntervalOpens_subset_unitIntervalOpens le_rfl)
    have hu0_obs : (TauCeti.Wkp.value 2 (u₀ : TauCeti.Wkp volume unitIntervalOpens 2 2) :
        EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict
          (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.sin (((1 : ℕ) : ℝ) * Real.pi * x 0) :=
      hac.ae_le hu0_ae
    have hae_sin : ∀ᵐ x ∂volume.restrict (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
        Real.sin (Real.pi * x 0) = (0 : ℝ) := by
      filter_upwards [hcoe_ud, hcoe_zero, hu0_obs] with x hx1 hx2 hx3
      simp only [Nat.cast_one, one_mul] at hx3
      rw [← hx3, ← hx1, hx2]
    let x_half : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have hx_half_0 : x_half 0 = 1 / 2 := by simp [x_half]
    have hx_half : x_half ∈ (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [SetLike.mem_coe, mem_obsIntervalOpens_iff, hx_half_0]; norm_num
    have hcont1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (Real.pi * x 0)) :=
      Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous)
    have hne_pt : Real.sin (Real.pi * x_half 0) ≠ 0 := by
      rw [hx_half_0, mul_one_div, Real.sin_pi_div_two]; norm_num
    have hpos : 0 < volume ({y : EuclideanSpace ℝ (Fin 1) | Real.sin (Real.pi * y 0) ≠ 0} ∩
        (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ((isOpen_ne_fun hcont1 continuous_const).inter obsIntervalOpens.isOpen).measure_pos volume
        ⟨x_half, hne_pt, hx_half⟩
    rw [ae_restrict_iff' obsIntervalOpens.isOpen.measurableSet, ae_iff] at hae_sin
    have hset : {y : EuclideanSpace ℝ (Fin 1) | Real.sin (Real.pi * y 0) ≠ 0} ∩
        (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) =
        {y | ¬ (y ∈ (obsIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) →
          Real.sin (Real.pi * y 0) = 0)} := by
      ext y; simp only [mem_inter_iff, mem_ofPred_eq, not_imp]; exact and_comm
    exact hpos.ne' (hset ▸ hae_sin)
  exact ⟨hud_ne,
    not_uniformStability_of_inv_gamma_lt_beta hreg u₀ hud_ne M,
    not_discreteUniformStability_of_inv_gamma_lt_beta hreg u₀ hud_ne M⟩

end Papers.arxiv_2312_03496

end
