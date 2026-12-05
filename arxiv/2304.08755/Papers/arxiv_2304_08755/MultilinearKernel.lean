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

public import Papers.arxiv_2304_08755.WeightedSpace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multilinear Integral Operators and Sharp Weighted Bounds on $\mathbb{H}^n$

Formalization of Section 1 Definition 2 (`main.tex`, lines 129–146) and Section 2 Theorem 2
(`main.tex`, lines 155–221), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Multilinear integral operator & dilation-reduced kernel**: `multilinearIntegralOp`,
   `HasDilationReduction`, `IsHomogeneousSphericalKernel`,
   `IsHomogeneousSphericalKernel.hasDilationReduction`, `koranyiRadialKernel` (explicit
   non-vacuity instantiation), `not_hasDilationReduction_of_euclidean_homogeneity` (demonstrating
   why Carnot dilation homogeneity degree $-mQ = -m(2n + 2)$ is required rather than $-mn$ as
   printed in `main.tex:132`), and `multilinearSharpConst`.
2. **Sharp $H^\infty_{\alpha_1}(\mathbb{H}^n) \times \cdots \times
   H^\infty_{\alpha_m}(\mathbb{H}^n) \to H^\infty_\alpha(\mathbb{H}^n)$ operator bound**:
   `aestronglyMeasurable_multilinearIntegralOp_of_measurable`, `multilinearIntegralOp_norm_le`,
   `multilinearIntegralOp_extremal_pointwise`, `multilinearIntegralOp_extremal_norm`, and
   `multilinearIntegralOp_sharp_bound`.

The horizontal $O(n) \times O(n)$ and diagonal $SO(n)$ invariance counterexamples for Definition 2
and Theorem 2 appear in `Papers/arxiv_2304_08755/KernelCounterexamples.lean`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Set Filter
open scoped ENNReal NNReal

public section

/-! ### 1. Multilinear Integral Operator and Dilation-Reduced Kernel (Definition 2) -/

/-- The $m$-linear integral operator on `HeisenbergGroupN n` with kernel `K`:
`T_m(f_1, ..., f_m)(x) = ∫ y, K x y * ∏ i, f i (y i)`
(`arXiv:2304.08755v1`, Section 1 Definition 2, equation `\label{main_3}`, line 139). -/
@[expose] noncomputable def multilinearIntegralOp {n : ℕ} (m : ℕ)
    (K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ)
    (f : Fin m → HeisenbergGroupN n → ℝ)
    (x : HeisenbergGroupN n) : ℝ :=
  ∫ y : Fin m → HeisenbergGroupN n, K x y * ∏ i : Fin m, f i (y i)

/-- Definitional unfolding of `multilinearIntegralOp`. -/
theorem multilinearIntegralOp_def {n : ℕ} (m : ℕ)
    (K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ)
    (f : Fin m → HeisenbergGroupN n → ℝ) :
    multilinearIntegralOp m K f =
      fun x : HeisenbergGroupN n ↦
        ∫ y : Fin m → HeisenbergGroupN n, K x y * ∏ i : Fin m, f i (y i) :=
  rfl

/-- Pointwise evaluation of `multilinearIntegralOp`. -/
@[simp]
theorem multilinearIntegralOp_apply {n : ℕ} (m : ℕ)
    (K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ)
    (f : Fin m → HeisenbergGroupN n → ℝ)
    (x : HeisenbergGroupN n) :
    multilinearIntegralOp m K f x =
      ∫ y : Fin m → HeisenbergGroupN n, K x y * ∏ i : Fin m, f i (y i) :=
  rfl

/-- The dilation-reduced kernel identity (`\label{main_4}`, line 143):
for every `x ≠ 1`, `T_m(f_1, ..., f_m)(x)` reduces to integrating against `K e₁` with each
input `f_i` evaluated at the Carnot dilation `δ_{|x|_h}(y_i)`. -/
@[expose] def HasDilationReduction {n : ℕ} (m : ℕ)
    (K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ)
    (e₁ : HeisenbergGroupN n)
    (f : Fin m → HeisenbergGroupN n → ℝ) : Prop :=
  ∀ x : HeisenbergGroupN n, x ≠ 1 →
    multilinearIntegralOp m K f x =
      ∫ y : Fin m → HeisenbergGroupN n,
        K e₁ y *
          ∏ i : Fin m, f i (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) (y i))

/-- Definitional unfolding of `HasDilationReduction`. -/
theorem hasDilationReduction_iff {n : ℕ} (m : ℕ)
    (K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ)
    (e₁ : HeisenbergGroupN n)
    (f : Fin m → HeisenbergGroupN n → ℝ) :
    HasDilationReduction m K e₁ f ↔
      ∀ x : HeisenbergGroupN n, x ≠ 1 →
        multilinearIntegralOp m K f x =
          ∫ y : Fin m → HeisenbergGroupN n,
            K e₁ y * ∏ i : Fin m,
              f i (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) (y i)) :=
  Iff.rfl

/-- A nonnegative kernel on `HeisenbergGroupN n × (Fin m → HeisenbergGroupN n)` that is Carnot
dilation-homogeneous of degree `-m * homDim n` (`-mQ`) and spherically symmetric around the
Korányi unit vector `e₁` (`K x y = K (δ_{|x|_h} e₁) y` for `x ≠ 1`). -/
structure IsHomogeneousSphericalKernel {n : ℕ} (m : ℕ)
    (K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ)
    (e₁ : HeisenbergGroupN n) : Prop where
  /-- Pointwise nonnegativity of the kernel. -/
  nonneg : ∀ x y, 0 ≤ K x y
  /-- Carnot dilation homogeneity of degree `-m * Q = -m * (2 * n + 2)`. -/
  homog_dilation : ∀ {r : ℝ}, 0 < r → ∀ x y,
    K (HeisenbergGroupN.dilation r x) (fun i ↦ HeisenbergGroupN.dilation r (y i)) =
      r ^ (-(m : ℝ) * homDim n) * K x y
  /-- Korányi spherical symmetry reducing `x ≠ 1` to `δ_{|x|_h} e₁`. -/
  spherical : ∀ {x : HeisenbergGroupN n}, x ≠ 1 → ∀ y,
    K x y = K (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) e₁) y

section ProductDilation

private instance instSigmaFiniteVolumeHeisenberg (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) where
  out' := ⟨⟨fun k : ℕ ↦ Metric.closedBall (1 : HeisenbergGroupN n) (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) (Nat.cast_nonneg k)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne ENNReal.ofReal_ne_top),
    Metric.iUnion_closedBall_nat (1 : HeisenbergGroupN n)⟩⟩

private theorem sigmaFinite_smul_of_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    SigmaFinite (c • μ) where
  out' := ⟨⟨spanningSets μ, fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [smul_apply, smul_eq_mul]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hc (measure_spanningSets_lt_top μ k).ne),
    iUnion_spanningSets μ⟩⟩

private theorem continuous_dilation {n : ℕ} (r : ℝ) :
    Continuous (HeisenbergGroupN.dilation r : HeisenbergGroupN n → HeisenbergGroupN n) := by
  rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
  have hcomp : (HeisenbergGroupN.homeomorphProd :
      HeisenbergGroupN n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∘
      HeisenbergGroupN.dilation r =
      fun η : HeisenbergGroupN n ↦ (r • η.x, r • η.y, r ^ 2 * η.τ) := rfl
  rw [hcomp]
  have hx : Continuous (fun η : HeisenbergGroupN n ↦ η.x) :=
    continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN n ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hτ : Continuous (fun η : HeisenbergGroupN n ↦ η.τ) :=
    continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hcr : Continuous (fun _ : HeisenbergGroupN n ↦ r) := continuous_const
  have hcr2 : Continuous (fun _ : HeisenbergGroupN n ↦ r ^ 2) := continuous_const
  exact (hcr.smul hx).prodMk ((hcr.smul hy).prodMk (hcr2.mul hτ))

private noncomputable def homeomorphPiDilation {n m : ℕ} {r : ℝ} (hr : 0 < r) :
    (Fin m → HeisenbergGroupN n) ≃ₜ (Fin m → HeisenbergGroupN n) where
  toFun y i := HeisenbergGroupN.dilation r (y i)
  invFun y i := HeisenbergGroupN.dilation r⁻¹ (y i)
  left_inv y := by
    funext i
    dsimp only
    rw [HeisenbergGroupN.dilation_dilation, inv_mul_cancel₀ hr.ne',
      HeisenbergGroupN.dilation_one]
  right_inv y := by
    funext i
    dsimp only
    rw [HeisenbergGroupN.dilation_dilation, mul_inv_cancel₀ hr.ne',
      HeisenbergGroupN.dilation_one]
  continuous_toFun := continuous_pi fun i ↦ (continuous_dilation r).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ (continuous_dilation r⁻¹).comp (continuous_apply i)

private theorem map_pi_dilation_volume {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r) :
    Measure.map (fun y : Fin m → HeisenbergGroupN n ↦ fun i ↦ HeisenbergGroupN.dilation r (y i))
      (volume : Measure (Fin m → HeisenbergGroupN n)) =
      ENNReal.ofReal (r ^ (-(m : ℝ) * homDim n)) •
        (volume : Measure (Fin m → HeisenbergGroupN n)) := by
  induction m with
  | zero =>
    have hid : (fun y : Fin 0 → HeisenbergGroupN n ↦ fun i ↦ HeisenbergGroupN.dilation r (y i)) =
        id := by
      funext y i
      exact Fin.elim0 i
    rw [hid, Measure.map_id]
    simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) 0
    let Φ₁ : (Fin (m + 1) → HeisenbergGroupN n) → (Fin (m + 1) → HeisenbergGroupN n) :=
      fun y i ↦ HeisenbergGroupN.dilation r (y i)
    let Φ₀ : (Fin m → HeisenbergGroupN n) → (Fin m → HeisenbergGroupN n) :=
      fun y i ↦ HeisenbergGroupN.dilation r (y i)
    have hΦ₀_meas : Measurable Φ₀ := (homeomorphPiDilation hr).measurable
    have hdil_meas :
        Measurable (HeisenbergGroupN.dilation r : HeisenbergGroupN n → HeisenbergGroupN n) :=
      (continuous_dilation r).measurable
    have hconj : Φ₁ = (e.symm ∘ Prod.map (HeisenbergGroupN.dilation r) Φ₀) ∘ e := by
      funext y i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [Φ₁, e, MeasurableEquiv.piFinSuccAbove_apply,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp only [Φ₁, Φ₀, e, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        rfl
    have hmap_dil : Measure.map (HeisenbergGroupN.dilation r)
        (volume : Measure (HeisenbergGroupN n)) =
        ENNReal.ofReal (r ^ (-homDim n)) • volume := by
      rw [HeisenbergGroupN.map_dilation_volume hr, homDim_def]
    have hsigma1 : SigmaFinite (Measure.map (HeisenbergGroupN.dilation r)
        (volume : Measure (HeisenbergGroupN n))) :=
      hmap_dil ▸ sigmaFinite_smul_of_ne_top ENNReal.ofReal_ne_top
    have hsigma2 : SigmaFinite (Measure.map Φ₀ (volume : Measure (Fin m → HeisenbergGroupN n))) :=
      ih ▸ sigmaFinite_smul_of_ne_top ENNReal.ofReal_ne_top
    have hsmul_prod :
        (ENNReal.ofReal (r ^ (-homDim n)) • (volume : Measure (HeisenbergGroupN n))).prod
          (ENNReal.ofReal (r ^ (-(m : ℝ) * homDim n)) •
            (volume : Measure (Fin m → HeisenbergGroupN n))) =
        (ENNReal.ofReal (r ^ (-homDim n)) *
          ENNReal.ofReal (r ^ (-(m : ℝ) * homDim n))) •
          ((volume : Measure (HeisenbergGroupN n)).prod
            (volume : Measure (Fin m → HeisenbergGroupN n))) := by
      refine Measure.ext fun E hE ↦ ?_
      rw [Measure.prod_apply hE, lintegral_smul_measure, smul_apply, Measure.prod_apply hE,
        smul_eq_mul, smul_eq_mul]
      simp_rw [smul_apply, smul_eq_mul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
    change Measure.map Φ₁ volume = _
    rw [hconj,
      ← Measure.map_map (e.symm.measurable.comp (hdil_meas.prodMap hΦ₀_meas)) e.measurable,
      he.map_eq, ← Measure.map_map e.symm.measurable (hdil_meas.prodMap hΦ₀_meas),
      Measure.volume_eq_prod,
      ← Measure.map_prod_map (volume : Measure (HeisenbergGroupN n))
        (volume : Measure (Fin m → HeisenbergGroupN n)) hdil_meas hΦ₀_meas,
      hmap_dil, ih, hsmul_prod, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
      Measure.map_smul, ← Measure.volume_eq_prod, he.symm.map_eq]
    · congr 2
      push_cast
      ring_nf
    · exact e.symm.measurable.aemeasurable

private theorem integral_comp_pi_dilation_real {n m : ℕ} {r : ℝ} (hr : 0 < r)
    (g : (Fin m → HeisenbergGroupN n) → ℝ) :
    (∫ y : Fin m → HeisenbergGroupN n, g (fun i ↦ HeisenbergGroupN.dilation r (y i))) =
      r ^ (-(m : ℝ) * homDim n) * ∫ y : Fin m → HeisenbergGroupN n, g y := by
  have hemb : MeasurableEmbedding
      (fun y : Fin m → HeisenbergGroupN n ↦ fun i ↦ HeisenbergGroupN.dilation r (y i)) :=
    (homeomorphPiDilation hr).measurableEmbedding
  rw [← hemb.integral_map, map_pi_dilation_volume m hr, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end ProductDilation

/-- Every nonnegative Carnot-homogeneous spherically symmetric kernel of degree `-m * homDim n`
satisfies the dilation-reduced kernel identity `HasDilationReduction`. -/
theorem IsHomogeneousSphericalKernel.hasDilationReduction {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n}
    (hK : IsHomogeneousSphericalKernel m K e₁)
    (f : Fin m → HeisenbergGroupN n → ℝ) :
    HasDilationReduction m K e₁ f := by
  intro x hx
  let r : ℝ := HeisenbergGroupN.koranyiNorm x
  have hr : 0 < r :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
  let g : (Fin m → HeisenbergGroupN n) → ℝ :=
    fun z ↦ K e₁ (fun i ↦ HeisenbergGroupN.dilation r⁻¹ (z i)) * ∏ i : Fin m, f i (z i)
  have hcomp : (fun y : Fin m → HeisenbergGroupN n ↦
      K e₁ y * ∏ i : Fin m, f i (HeisenbergGroupN.dilation r (y i))) =
      fun y ↦ g (fun i ↦ HeisenbergGroupN.dilation r (y i)) := by
    funext y
    dsimp [g]
    congr 2
    funext i
    rw [HeisenbergGroupN.dilation_dilation, inv_mul_cancel₀ hr.ne',
      HeisenbergGroupN.dilation_one]
  have hintegrand : ∀ z : Fin m → HeisenbergGroupN n,
      K x z * ∏ i : Fin m, f i (z i) = r ^ (-(m : ℝ) * homDim n) * g z := by
    intro z
    have hhom := hK.homog_dilation hr e₁ (fun i ↦ HeisenbergGroupN.dilation r⁻¹ (z i))
    have hcancel : (fun i : Fin m ↦
        HeisenbergGroupN.dilation r (HeisenbergGroupN.dilation r⁻¹ (z i))) = z := by
      funext i
      rw [HeisenbergGroupN.dilation_dilation, mul_inv_cancel₀ hr.ne',
        HeisenbergGroupN.dilation_one]
    rw [hcancel] at hhom
    dsimp [g]
    rw [hK.spherical hx z, hhom]
    ring
  rw [multilinearIntegralOp_apply, hcomp, integral_comp_pi_dilation_real hr g,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  exact hintegrand z

/-- The unit vector `e₁ = (e₁_x, 0, 0) ∈ HeisenbergGroupN n` (`1 ≤ n`) with Korányi norm `1`. -/
@[expose] noncomputable def koranyiUnitE1 {n : ℕ} (hn : 1 ≤ n) : HeisenbergGroupN n :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, 0⟩

/-- Definitional unfolding of `koranyiUnitE1`. -/
theorem koranyiUnitE1_def {n : ℕ} (hn : 1 ≤ n) :
    koranyiUnitE1 hn = ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, 0⟩ :=
  rfl

/-- Horizontal `x` coordinate of `koranyiUnitE1 hn`. -/
theorem koranyiUnitE1_x {n : ℕ} (hn : 1 ≤ n) :
    (koranyiUnitE1 hn).x = EuclideanSpace.single ⟨0, by omega⟩ 1 :=
  rfl

/-- Horizontal `y` coordinate of `koranyiUnitE1 hn`. -/
theorem koranyiUnitE1_y {n : ℕ} (hn : 1 ≤ n) :
    (koranyiUnitE1 hn).y = 0 :=
  rfl

/-- Vertical `τ` coordinate of `koranyiUnitE1 hn`. -/
theorem koranyiUnitE1_τ {n : ℕ} (hn : 1 ≤ n) :
    (koranyiUnitE1 hn).τ = 0 :=
  rfl

/-- `koranyiUnitE1 hn` has Korányi norm `1`. -/
@[simp]
theorem koranyiNorm_koranyiUnitE1 {n : ℕ} (hn : 1 ≤ n) :
    HeisenbergGroupN.koranyiNorm (koranyiUnitE1 hn) = 1 := by
  simp [koranyiUnitE1, HeisenbergGroupN.koranyiNorm_def]

/-- Canonical radial Carnot-homogeneous kernel
`K(x, y) = (|x|_h^4 + ∑ i, |y_i|_h^4)^{-m Q / 4}` away from the origin. -/
@[expose] noncomputable def koranyiRadialKernel {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) : ℝ := by
  classical
  exact if x = 1 ∧ ∀ i : Fin m, y i = 1 then 0
    else (HeisenbergGroupN.koranyiNorm x ^ 4 +
      ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ (-(m : ℝ) * homDim n / 4)

/-- Definitional unfolding of `koranyiRadialKernel`. -/
theorem koranyiRadialKernel_def {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    koranyiRadialKernel m x y = by
      classical
      exact if x = 1 ∧ ∀ i : Fin m, y i = 1 then 0
        else (HeisenbergGroupN.koranyiNorm x ^ 4 +
          ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ (-(m : ℝ) * homDim n / 4) :=
  rfl

/-- Evaluation of `koranyiRadialKernel` away from `(1, fun _ ↦ 1)`. -/
theorem koranyiRadialKernel_of_ne {n : ℕ} (m : ℕ)
    {x : HeisenbergGroupN n} {y : Fin m → HeisenbergGroupN n}
    (h : ¬(x = 1 ∧ ∀ i : Fin m, y i = 1)) :
    koranyiRadialKernel m x y =
      (HeisenbergGroupN.koranyiNorm x ^ 4 +
        ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ (-(m : ℝ) * homDim n / 4) := by
  classical
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h

/-- `koranyiRadialKernel m` satisfies `IsHomogeneousSphericalKernel m _ (koranyiUnitE1 hn)` for
every `1 ≤ n`. -/
theorem isHomogeneousSphericalKernel_koranyiRadialKernel {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    IsHomogeneousSphericalKernel m (koranyiRadialKernel m) (koranyiUnitE1 hn) where
  nonneg x y := by
    classical
    dsimp only [koranyiRadialKernel]
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (by positivity) _
  homog_dilation {r} hr x y := by
    classical
    have hdil_eq_one : ∀ η : HeisenbergGroupN n, HeisenbergGroupN.dilation r η = 1 ↔ η = 1 := by
      intro η
      rw [← HeisenbergGroupN.koranyiNorm_eq_zero_iff, ← HeisenbergGroupN.koranyiNorm_eq_zero_iff,
        HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_left hr.ne', fun h ↦ Or.inr h⟩
    have hcond : ((HeisenbergGroupN.dilation r x = 1 ∧
        ∀ i : Fin m, HeisenbergGroupN.dilation r (y i) = 1)) ↔
        (x = 1 ∧ ∀ i : Fin m, y i = 1) := by
      simp only [hdil_eq_one]
    dsimp only [koranyiRadialKernel]
    by_cases h0 : x = 1 ∧ ∀ i : Fin m, y i = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr h0) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      have hsum : HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r x) ^ 4 +
          ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r (y i)) ^ 4 =
          r ^ 4 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
            ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) := by
        simp only [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr, mul_pow,
          ← Finset.mul_sum]
        ring
      rw [hsum, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r 4,
        ← Real.rpow_mul hr.le]
      congr 2
      norm_num
      ring
  spherical {x} hx y := by
    classical
    have hrx : 0 < HeisenbergGroupN.koranyiNorm x :=
      lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
        (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
    have hnorm_eq :
        HeisenbergGroupN.koranyiNorm
          (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) (koranyiUnitE1 hn)) =
        HeisenbergGroupN.koranyiNorm x := by
      rw [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hrx, koranyiNorm_koranyiUnitE1 hn,
        mul_one]
    have hdil_ne :
        HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) (koranyiUnitE1 hn) ≠ 1 := by
      intro h1
      have h0 : HeisenbergGroupN.koranyiNorm
          (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) (koranyiUnitE1 hn)) = 0 :=
        h1 ▸ HeisenbergGroupN.koranyiNorm_one
      rw [hnorm_eq] at h0
      exact hrx.ne' h0
    dsimp only [koranyiRadialKernel]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hx),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hdil_ne), hnorm_eq]

/-- Failure of `HasDilationReduction` under the Euclidean homogeneity degree `-m * n` printed in
`main.tex:132` (`1 ≤ n`, `1 ≤ m`): any spherically symmetric kernel with `∫ y, K e₁ y ≠ 0` and
Carnot dilation homogeneity degree `-m * n` fails `HasDilationReduction` on the constant function
`1`, because the product Jacobian on `(HeisenbergGroupN n)^m` scales by `r^{m * homDim n}` with
`homDim n = 2 * n + 2 ≠ n`. -/
theorem not_hasDilationReduction_of_euclidean_homogeneity {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1)
    (hpos : ∫ y : Fin m → HeisenbergGroupN n, K e₁ y ≠ 0)
    (hhom_eucl : ∀ {r : ℝ}, 0 < r → ∀ x y,
      K (HeisenbergGroupN.dilation r x) (fun i ↦ HeisenbergGroupN.dilation r (y i)) =
        r ^ (-(m : ℝ) * (n : ℝ)) * K x y)
    (hsph : ∀ {x : HeisenbergGroupN n}, x ≠ 1 → ∀ y,
      K x y = K (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) e₁) y) :
    ¬ HasDilationReduction m K e₁ (fun _ _ ↦ 1) := by
  intro hred
  let x : HeisenbergGroupN n := HeisenbergGroupN.dilation 2 e₁
  have hx_norm : HeisenbergGroupN.koranyiNorm x = 2 := by
    simp [x, HeisenbergGroupN.koranyiNorm_dilation, he₁]
  have hx_ne : x ≠ 1 := by
    intro h1
    have h0 : HeisenbergGroupN.koranyiNorm x = 0 := by
      rw [h1, HeisenbergGroupN.koranyiNorm_one]
    linarith
  have h1 := hred x hx_ne
  simp only [multilinearIntegralOp_apply, Finset.prod_const_one, mul_one] at h1
  have h2 : (∫ z : Fin m → HeisenbergGroupN n, K x z) =
      (2 : ℝ) ^ ((m : ℝ) * homDim n - (m : ℝ) * (n : ℝ)) *
        ∫ y : Fin m → HeisenbergGroupN n, K e₁ y := by
    have hker : ∀ z : Fin m → HeisenbergGroupN n,
        K x z = (2 : ℝ) ^ (-(m : ℝ) * (n : ℝ)) *
          K e₁ (fun i ↦ HeisenbergGroupN.dilation (2 : ℝ)⁻¹ (z i)) := by
      intro z
      have hhom := hhom_eucl zero_lt_two e₁
        (fun i ↦ HeisenbergGroupN.dilation (2 : ℝ)⁻¹ (z i))
      have hcancel : (fun i : Fin m ↦
          HeisenbergGroupN.dilation 2 (HeisenbergGroupN.dilation (2 : ℝ)⁻¹ (z i))) = z := by
        funext i
        rw [HeisenbergGroupN.dilation_dilation, mul_inv_cancel₀ two_ne_zero,
          HeisenbergGroupN.dilation_one]
      rw [hcancel] at hhom
      rw [hsph hx_ne z, hx_norm, hhom]
    have hscale := integral_comp_pi_dilation_real (n := n) (m := m)
      (r := (2 : ℝ)⁻¹) (by norm_num) (fun y ↦ K e₁ y)
    simp_rw [hker]
    rw [integral_const_mul, hscale, ← mul_assoc]
    congr 1
    rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
    congr 1
    ring
  rw [h2] at h1
  have hpow_one : (2 : ℝ) ^ ((m : ℝ) * homDim n - (m : ℝ) * (n : ℝ)) = (2 : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_zero]
    exact mul_right_cancel₀ hpos (h1.trans (one_mul _).symm)
  have hexp_zero : (m : ℝ) * homDim n - (m : ℝ) * (n : ℝ) = 0 :=
    (Real.rpow_right_inj zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)).mp hpow_one
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [homDim_def] at hexp_zero
  nlinarith

/-- The sharp constant `H_m` of the $m$-linear integral operator on `HeisenbergGroupN n`
(`arXiv:2304.08755v1`, Section 2 Theorem 2, equation `\label{main_5}`, line 158):
`H_m = ∫ y, K e₁ y * ∏ i, |y_i|_h^{-α_i}`. -/
@[expose] noncomputable def multilinearSharpConst {n : ℕ} (m : ℕ)
    (K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ)
    (e₁ : HeisenbergGroupN n) (α : Fin m → ℝ) : ℝ :=
  ∫ y : Fin m → HeisenbergGroupN n,
    K e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)

/-- Definitional unfolding of `multilinearSharpConst`. -/
theorem multilinearSharpConst_def {n : ℕ} (m : ℕ)
    (K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ)
    (e₁ : HeisenbergGroupN n) (α : Fin m → ℝ) :
    multilinearSharpConst m K e₁ α =
      ∫ y : Fin m → HeisenbergGroupN n,
        K e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) :=
  rfl

/-- Nonnegativity of `multilinearSharpConst` when `K e₁` is nonnegative. -/
theorem multilinearSharpConst_nonneg {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} (hK : ∀ y, 0 ≤ K e₁ y) (α : Fin m → ℝ) :
    0 ≤ multilinearSharpConst m K e₁ α := by
  refine integral_nonneg fun y ↦ ?_
  refine mul_nonneg (hK y) (Finset.prod_nonneg fun i _ ↦ ?_)
  exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y i)) (-α i)

/-! ### 2. Sharp Weighted-Space Operator Bound (Section 2, Theorem 2) -/

section AlmostEverywherePullback

private theorem ae_pi_coord {n m : ℕ} (i : Fin m) {P : HeisenbergGroupN n → Prop}
    (hP : ∀ᵐ z : HeisenbergGroupN n ∂volume, P z) :
    ∀ᵐ y : Fin m → HeisenbergGroupN n ∂volume, P (y i) := by
  rcases m with _ | m
  · exact Fin.elim0 i
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) i
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) i
    let A : Set (HeisenbergGroupN n) := {z | ¬P z}
    have hA : volume A = 0 := hP
    have hpre : {y : Fin (m + 1) → HeisenbergGroupN n | ¬P (y i)} =
        e ⁻¹' (A ×ˢ (Set.univ : Set (Fin m → HeisenbergGroupN n))) := by
      ext y
      simp [A, e, MeasurableEquiv.piFinSuccAbove_apply]
    rw [ae_iff, hpre, ← e.map_apply, he.map_eq, Measure.volume_eq_prod, Measure.prod_prod,
      hA, zero_mul]

private theorem ae_koranyiNorm_ne_one {n : ℕ} :
    ∀ᵐ η : HeisenbergGroupN n ∂volume, η ≠ 1 := by
  rw [ae_iff]
  have hset : {a : HeisenbergGroupN n | ¬a ≠ 1} = {1} := by
    ext η
    simp
  rw [hset, measure_singleton]

private theorem ae_pi_coord_ne_one {n m : ℕ} :
    ∀ᵐ y : Fin m → HeisenbergGroupN n ∂volume, ∀ i : Fin m, y i ≠ 1 := by
  rw [ae_all_iff]
  intro i
  exact ae_pi_coord i ae_koranyiNorm_ne_one

private theorem ae_pi_abs_dilation_le {n m : ℕ} {α : Fin m → ℝ}
    {f : Fin m → HeisenbergGroupN n → ℝ}
    (hf : ∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i))
    {x : HeisenbergGroupN n} (hx : x ≠ 1) :
    ∀ᵐ y : Fin m → HeisenbergGroupN n ∂volume, ∀ i : Fin m,
      |f i (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) (y i))| ≤
        heisenbergWeightedNorm n (α i) (f i) *
          (HeisenbergGroupN.koranyiNorm x * HeisenbergGroupN.koranyiNorm (y i)) ^ (-α i) := by
  rw [ae_all_iff]
  intro i
  let r : ℝ := HeisenbergGroupN.koranyiNorm x
  have hr : 0 < r :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
  have hae_base := ae_abs_le_heisenbergWeightedNorm_mul_rpow (hf i)
  have hae_map : ∀ᵐ η : HeisenbergGroupN n
      ∂(Measure.map (HeisenbergGroupN.dilation r) volume),
      |f i η| ≤
        heisenbergWeightedNorm n (α i) (f i) * HeisenbergGroupN.koranyiNorm η ^ (-α i) := by
    rw [HeisenbergGroupN.map_dilation_volume hr, ae_iff, smul_apply, smul_eq_mul,
      show volume {η : HeisenbergGroupN n |
        ¬|f i η| ≤ heisenbergWeightedNorm n (α i) (f i) *
          HeisenbergGroupN.koranyiNorm η ^ (-α i)} = 0 from hae_base,
      mul_zero]
  have hae_dil : ∀ᵐ z : HeisenbergGroupN n ∂volume,
      |f i (HeisenbergGroupN.dilation r z)| ≤
        heisenbergWeightedNorm n (α i) (f i) * (r * HeisenbergGroupN.koranyiNorm z) ^ (-α i) := by
    filter_upwards [ae_of_ae_map (continuous_dilation r).aemeasurable hae_map] with z hz
    rwa [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr] at hz
  exact ae_pi_coord i hae_dil

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

end AlmostEverywherePullback

/-- A.e.-strong measurability of `multilinearIntegralOp m K f` when `K e₁` is measurable,
`f_i ∈ H^\infty_{\alpha_i}(\mathbb{H}^n)`, and `HasDilationReduction m K e₁ f` holds. -/
theorem aestronglyMeasurable_multilinearIntegralOp_of_measurable {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} {α : Fin m → ℝ}
    (hK_meas : Measurable (K e₁))
    {f : Fin m → HeisenbergGroupN n → ℝ}
    (hf : ∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i))
    (hred : HasDilationReduction m K e₁ f) :
    AEStronglyMeasurable (multilinearIntegralOp m K f) volume := by
  have hf_meas : ∀ i : Fin m, AEStronglyMeasurable (f i) volume :=
    fun i ↦ ((memHeisenbergWeightedInfty_iff n (α i) (f i)).mp (hf i)).1
  let g : Fin m → HeisenbergGroupN n → ℝ := fun i ↦ (hf_meas i).mk (f i)
  have hcont_norm : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
    have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
      ext η
      rw [HeisenbergGroupN.dist_one_right]
    rw [heq]
    exact continuous_id.dist continuous_const
  have hdil_cont : Continuous (fun p : ℝ × HeisenbergGroupN n ↦
      HeisenbergGroupN.dilation p.1 p.2) := by
    rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
    exact (continuous_fst.smul (continuous_fst.comp
        (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_snd))).prodMk
      ((continuous_fst.smul (continuous_fst.comp (continuous_snd.comp
        (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_snd)))).prodMk
        ((continuous_fst.pow 2).mul (continuous_snd.comp (continuous_snd.comp
          (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_snd)))))
  let F : HeisenbergGroupN n × (Fin m → HeisenbergGroupN n) → ℝ := fun p ↦ K e₁ p.2 *
    ∏ i : Fin m, g i (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm p.1) (p.2 i))
  have hF_meas : Measurable F :=
    (hK_meas.comp measurable_snd).mul (Finset.measurable_prod Finset.univ fun i _ ↦
      (hf_meas i).stronglyMeasurable_mk.measurable.comp
        (hdil_cont.comp ((hcont_norm.comp continuous_fst).prodMk
          ((continuous_apply (i : Fin m)).comp continuous_snd))).measurable)
  refine (hF_meas.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Fin m → HeisenbergGroupN n)))).aestronglyMeasurable.congr ?_
  filter_upwards [ae_koranyiNorm_ne_one] with x hx
  rw [hred x hx]
  have hr : 0 < HeisenbergGroupN.koranyiNorm x := lt_of_le_of_ne
    (HeisenbergGroupN.koranyiNorm_nonneg x)
    (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
  have hae_pi : ∀ᵐ y : Fin m → HeisenbergGroupN n ∂volume,
      ∀ i : Fin m, g i (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) (y i)) =
        f i (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) (y i)) := by
    rw [ae_all_iff]
    intro i
    have hae_map : ∀ᵐ η : HeisenbergGroupN n
        ∂(Measure.map (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x)) volume),
        g i η = f i η := by
      rw [HeisenbergGroupN.map_dilation_volume hr, ae_iff, smul_apply, smul_eq_mul,
        show volume {η : HeisenbergGroupN n | ¬g i η = f i η} = 0 from (hf_meas i).ae_eq_mk.symm,
        mul_zero]
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin m ↦ (volume : Measure (HeisenbergGroupN n))) i).ae
      (ae_of_ae_map (hdil_cont.comp (continuous_const.prodMk continuous_id)).aemeasurable hae_map)
  refine integral_congr_ae ?_
  filter_upwards [hae_pi] with y hy
  exact congr_arg _ (Finset.prod_congr rfl fun i _ ↦ hy i)

/-- Upper bound (`\label{main_11}`, line 183) for the $m$-linear integral operator in
weighted-type spaces: when `K e₁ ≥ 0` is measurable, `H_m < ∞`, `T_m(f)` satisfies the
dilation-reduced kernel representation `HasDilationReduction m K e₁ f`, and each
`f_i ∈ H^\infty_{\alpha_i}(\mathbb{H}^n)`, we have
`T_m(f_1, ..., f_m) ∈ H^\infty_{\sum \alpha_i}(\mathbb{H}^n)` and
`‖T_m(f_1, ..., f_m)‖_{H^\infty_\alpha} ≤ H_m * ∏ i, ‖f_i‖_{H^\infty_{\alpha_i}}`. -/
theorem multilinearIntegralOp_norm_le {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} {α : Fin m → ℝ}
    (hK_nonneg : ∀ y, 0 ≤ K e₁ y)
    (hK_meas : Measurable (K e₁))
    (hK_int : Integrable (fun y ↦
      K e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume)
    {f : Fin m → HeisenbergGroupN n → ℝ}
    (hf : ∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i))
    (hred : HasDilationReduction m K e₁ f) :
    MemHeisenbergWeightedInfty n (∑ i : Fin m, α i) (multilinearIntegralOp m K f) ∧
      heisenbergWeightedNorm n (∑ i : Fin m, α i) (multilinearIntegralOp m K f) ≤
        multilinearSharpConst m K e₁ α *
          ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i) := by
  have hmeas : AEStronglyMeasurable (multilinearIntegralOp m K f) volume :=
    aestronglyMeasurable_multilinearIntegralOp_of_measurable hK_meas hf hred
  let Nprod : ℝ := ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i)
  have hNprod_nonneg : 0 ≤ Nprod :=
    Finset.prod_nonneg fun i _ ↦ heisenbergWeightedNorm_nonneg n (α i) (f i)
  let C : ℝ := multilinearSharpConst m K e₁ α * Nprod
  have hC_nonneg : 0 ≤ C := mul_nonneg (multilinearSharpConst_nonneg hK_nonneg α) hNprod_nonneg
  have hpt : ∀ x : HeisenbergGroupN n, x ≠ 1 →
      HeisenbergGroupN.koranyiNorm x ^ (∑ i : Fin m, α i) *
        |multilinearIntegralOp m K f x| ≤ C := by
    intro x hx
    let r : ℝ := HeisenbergGroupN.koranyiNorm x
    have hr : 0 < r :=
      lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
        (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
    have hae_bound : ∀ᵐ y : Fin m → HeisenbergGroupN n ∂volume,
        ‖K e₁ y * ∏ i : Fin m, f i (HeisenbergGroupN.dilation r (y i))‖ ≤
          (Nprod * r ^ (-(∑ i : Fin m, α i))) *
            (K e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) := by
      filter_upwards [ae_pi_coord_ne_one, ae_pi_abs_dilation_le hf hx] with y _ hy_abs
      have hprod_le : |∏ i : Fin m, f i (HeisenbergGroupN.dilation r (y i))| ≤
          Nprod * ∏ i : Fin m, (r * HeisenbergGroupN.koranyiNorm (y i)) ^ (-α i) := by
        rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
        exact finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hy_abs i)
      have hprod_rpow : (∏ i : Fin m, (r * HeisenbergGroupN.koranyiNorm (y i)) ^ (-α i)) =
          r ^ (-(∑ i : Fin m, α i)) *
            ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) := by
        have hsplit : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            (r * HeisenbergGroupN.koranyiNorm (y i)) ^ (-α i) =
              r ^ (-α i) * HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) := fun i _ ↦
          Real.mul_rpow hr.le (HeisenbergGroupN.koranyiNorm_nonneg (y i))
        rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hr]
        congr 1
        rw [Finset.sum_neg_distrib]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg y)]
      calc K e₁ y * |∏ i : Fin m, f i (HeisenbergGroupN.dilation r (y i))|
          ≤ K e₁ y * (Nprod * ∏ i : Fin m, (r * HeisenbergGroupN.koranyiNorm (y i)) ^ (-α i)) :=
            mul_le_mul_of_nonneg_left hprod_le (hK_nonneg y)
        _ = (Nprod * r ^ (-(∑ i : Fin m, α i))) *
              (K e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) := by
            rw [hprod_rpow]
            ring
    have hint_le : |multilinearIntegralOp m K f x| ≤
        (Nprod * r ^ (-(∑ i : Fin m, α i))) * multilinearSharpConst m K e₁ α := by
      rw [hred x hx]
      have hnorm_le := norm_integral_le_of_norm_le
        (hK_int.const_mul (Nprod * r ^ (-(∑ i : Fin m, α i)))) hae_bound
      rwa [Real.norm_eq_abs, integral_const_mul] at hnorm_le
    calc r ^ (∑ i : Fin m, α i) * |multilinearIntegralOp m K f x|
        ≤ r ^ (∑ i : Fin m, α i) *
            ((Nprod * r ^ (-(∑ i : Fin m, α i))) * multilinearSharpConst m K e₁ α) :=
          mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hr.le _)
      _ = (r ^ (∑ i : Fin m, α i) * r ^ (-(∑ i : Fin m, α i))) * C := by
          dsimp [C]
          ring
      _ = C := by
          rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
  have hae_pt : ∀ᵐ x : HeisenbergGroupN n ∂volume,
      HeisenbergGroupN.koranyiNorm x ^ (∑ i : Fin m, α i) *
        |multilinearIntegralOp m K f x| ≤ C := by
    filter_upwards [ae_koranyiNorm_ne_one] with x hx
    exact hpt x hx
  have hnorm_le : heisenbergWeightedNorm n (∑ i : Fin m, α i) (multilinearIntegralOp m K f) ≤ C :=
    heisenbergWeightedNorm_le_of_ae hC_nonneg hae_pt
  refine ⟨?_, hnorm_le⟩
  rw [memHeisenbergWeightedInfty_iff]
  refine ⟨hmeas, ?_⟩
  have hess : essSup (fun x : HeisenbergGroupN n ↦
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm x ^ (∑ i : Fin m, α i) *
        |multilinearIntegralOp m K f x|)) volume ≤ ENNReal.ofReal C := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae_pt] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  exact hess.trans_lt ENNReal.ofReal_lt_top

/-- Bundled `HeisenbergWeightedInfty` version of `multilinearIntegralOp_norm_le`. -/
theorem multilinearIntegralOp_norm_le_bundled {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} {α : Fin m → ℝ}
    (hK_nonneg : ∀ y, 0 ≤ K e₁ y)
    (hK_meas : Measurable (K e₁))
    (hK_int : Integrable (fun y ↦
      K e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume)
    (F : ∀ i : Fin m, HeisenbergWeightedInfty n (α i))
    (hred : HasDilationReduction m K e₁ (fun i ↦ (F i : HeisenbergGroupN n → ℝ))) :
    heisenbergWeightedNorm n (∑ i : Fin m, α i)
        (multilinearIntegralOp m K (fun i ↦ (F i : HeisenbergGroupN n → ℝ))) ≤
      multilinearSharpConst m K e₁ α * ∏ i : Fin m, ‖F i‖ := by
  have h := (multilinearIntegralOp_norm_le hK_nonneg hK_meas hK_int
    (fun i ↦ HeisenbergWeightedInfty.memHeisenbergWeightedInfty_coe (F i)) hred).2
  simpa only [HeisenbergWeightedInfty.heisenbergWeightedNorm_coe] using h

/-- Pointwise evaluation (`\label{main_7}`, line 201) of `T_m` on the extremal power functions
`f_{\alpha_i}(y) = |y|_h^{-\alpha_i}` away from `1`:
`|x|_h^\alpha |T_m(f_{\alpha_1}, ..., f_{\alpha_m})(x)| = H_m` for every `x ≠ 1`. -/
theorem multilinearIntegralOp_extremal_pointwise {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} {α : Fin m → ℝ}
    (hK_nonneg : ∀ y, 0 ≤ K e₁ y)
    (hred : HasDilationReduction m K e₁ (fun i ↦ extremalPowerFun n (α i)))
    {x : HeisenbergGroupN n} (hx : x ≠ 1) :
    HeisenbergGroupN.koranyiNorm x ^ (∑ i : Fin m, α i) *
      |multilinearIntegralOp m K (fun i ↦ extremalPowerFun n (α i)) x| =
      multilinearSharpConst m K e₁ α := by
  let r : ℝ := HeisenbergGroupN.koranyiNorm x
  have hr : 0 < r :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
  have hae_eq : (fun y : Fin m → HeisenbergGroupN n ↦
      K e₁ y *
        ∏ i : Fin m, extremalPowerFun n (α i) (HeisenbergGroupN.dilation r (y i))) =ᵐ[volume]
      fun y ↦ r ^ (-(∑ i : Fin m, α i)) *
        (K e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) := by
    filter_upwards [ae_pi_coord_ne_one] with y hy
    have hprod : (∏ i : Fin m, extremalPowerFun n (α i) (HeisenbergGroupN.dilation r (y i))) =
        r ^ (-(∑ i : Fin m, α i)) *
          ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          extremalPowerFun n (α i) (HeisenbergGroupN.dilation r (y i)) =
            r ^ (-α i) * HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) := by
        intro i _
        have hyi_pos : 0 < HeisenbergGroupN.koranyiNorm (y i) :=
          lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg (y i))
            (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp (hy i)))
        have hdil_ne : HeisenbergGroupN.dilation r (y i) ≠ 1 := by
          intro h1
          have h0 : HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r (y i)) = 0 := by
            rw [h1, HeisenbergGroupN.koranyiNorm_one]
          rw [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr] at h0
          exact (mul_pos hr hyi_pos).ne' h0
        rw [extremalPowerFun_of_ne_one hdil_ne, HeisenbergGroupN.koranyiNorm_dilation,
          abs_of_pos hr, Real.mul_rpow hr.le hyi_pos.le]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hr]
      congr 1
      rw [Finset.sum_neg_distrib]
    rw [hprod]
    ring
  have hop_eq : multilinearIntegralOp m K (fun i ↦ extremalPowerFun n (α i)) x =
      r ^ (-(∑ i : Fin m, α i)) * multilinearSharpConst m K e₁ α := by
    rw [hred x hx, integral_congr_ae hae_eq, integral_const_mul, multilinearSharpConst_def]
  have hop_nonneg : 0 ≤ multilinearIntegralOp m K (fun i ↦ extremalPowerFun n (α i)) x := by
    rw [hop_eq]
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (multilinearSharpConst_nonneg hK_nonneg α)
  rw [abs_of_nonneg hop_nonneg, hop_eq]
  calc r ^ (∑ i : Fin m, α i) * (r ^ (-(∑ i : Fin m, α i)) * multilinearSharpConst m K e₁ α)
      = (r ^ (∑ i : Fin m, α i) * r ^ (-(∑ i : Fin m, α i))) *
          multilinearSharpConst m K e₁ α := by
        ring
    _ = multilinearSharpConst m K e₁ α := by
        rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Exact norm (`\label{main_9}`, line 210) of `T_m(f_{\alpha_1}, ..., f_{\alpha_m})` in
`H^\infty_\alpha(\mathbb{H}^n)`:
`T_m(f_{\alpha_1}, ..., f_{\alpha_m}) ∈ H^\infty_\alpha(\mathbb{H}^n)` and
`‖T_m(f_{\alpha_1}, ..., f_{\alpha_m})‖_{H^\infty_\alpha} = H_m`. -/
theorem multilinearIntegralOp_extremal_norm {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} {α : Fin m → ℝ}
    (hK_nonneg : ∀ y, 0 ≤ K e₁ y)
    (hred : HasDilationReduction m K e₁ (fun i ↦ extremalPowerFun n (α i))) :
    MemHeisenbergWeightedInfty n (∑ i : Fin m, α i)
        (multilinearIntegralOp m K (fun i ↦ extremalPowerFun n (α i))) ∧
      heisenbergWeightedNorm n (∑ i : Fin m, α i)
        (multilinearIntegralOp m K (fun i ↦ extremalPowerFun n (α i))) =
        multilinearSharpConst m K e₁ α := by
  let T_ext := multilinearIntegralOp m K (fun i ↦ extremalPowerFun n (α i))
  let H : ℝ := multilinearSharpConst m K e₁ α
  have hH_nonneg : 0 ≤ H := multilinearSharpConst_nonneg hK_nonneg α
  have hae_pt : ∀ᵐ x : HeisenbergGroupN n ∂volume,
      HeisenbergGroupN.koranyiNorm x ^ (∑ i : Fin m, α i) * |T_ext x| = H := by
    filter_upwards [ae_koranyiNorm_ne_one] with x hx
    exact multilinearIntegralOp_extremal_pointwise hK_nonneg hred hx
  have hae_enorm : ∀ᵐ x : HeisenbergGroupN n ∂volume,
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm x ^ (∑ i : Fin m, α i) * |T_ext x|) =
        ENNReal.ofReal H := by
    filter_upwards [hae_pt] with x hx
    rw [hx]
  have hvol_ne : (volume : Measure (HeisenbergGroupN n)) ≠ 0 := by
    intro h0
    have hpos := HeisenbergGroupN.unitKoranyiBallVol_pos n
    rw [HeisenbergGroupN.unitKoranyiBallVol_def, h0] at hpos
    simp at hpos
  have hess_eq : essSup (fun x : HeisenbergGroupN n ↦
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm x ^ (∑ i : Fin m, α i) * |T_ext x|)) volume =
      ENNReal.ofReal H := by
    rw [essSup_congr_ae hae_enorm, essSup_const _ hvol_ne]
  have hnorm_eq : heisenbergWeightedNorm n (∑ i : Fin m, α i) T_ext = H := by
    rw [heisenbergWeightedNorm_eq_essSup, hess_eq, ENNReal.toReal_ofReal hH_nonneg]
  refine ⟨?_, hnorm_eq⟩
  rw [memHeisenbergWeightedInfty_iff]
  refine ⟨?_, ?_⟩
  · have hae_formula : T_ext =ᵐ[volume]
        fun x : HeisenbergGroupN n ↦
          HeisenbergGroupN.koranyiNorm x ^ (-(∑ i : Fin m, α i)) * H := by
      filter_upwards [ae_koranyiNorm_ne_one] with x hx
      have hr : 0 < HeisenbergGroupN.koranyiNorm x :=
        lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
          (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
      have hpt := multilinearIntegralOp_extremal_pointwise hK_nonneg hred hx
      have hop_nonneg : 0 ≤ T_ext x := by
        dsimp only [T_ext]
        rw [hred x hx]
        refine integral_nonneg fun y ↦ mul_nonneg (hK_nonneg y) (Finset.prod_nonneg fun i _ ↦ ?_)
        dsimp only
        by_cases hdi : HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) (y i) = 1
        · rw [hdi, extremalPowerFun_one]
        · rw [extremalPowerFun_of_ne_one hdi]
          exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
      rw [abs_of_nonneg hop_nonneg] at hpt
      calc T_ext x
          = HeisenbergGroupN.koranyiNorm x ^ (-(∑ i : Fin m, α i)) *
              (HeisenbergGroupN.koranyiNorm x ^ (∑ i : Fin m, α i) * T_ext x) := by
            rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
        _ = HeisenbergGroupN.koranyiNorm x ^ (-(∑ i : Fin m, α i)) * H := by
            rw [hpt]
    have hcont_norm : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
      have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
        ext η
        rw [HeisenbergGroupN.dist_one_right]
      rw [heq]
      exact continuous_id.dist continuous_const
    have hmeas_rhs : Measurable (fun x : HeisenbergGroupN n ↦
        HeisenbergGroupN.koranyiNorm x ^ (-(∑ i : Fin m, α i)) * H) :=
      (hcont_norm.measurable.pow_const _).mul_const H
    exact hmeas_rhs.aemeasurable.aestronglyMeasurable.congr hae_formula.symm
  · rw [hess_eq]
    exact ENNReal.ofReal_lt_top

/-- Lower bound (`\label{main_10}`, line 217): any valid operator-norm bound `C` for `T_m` on
`∏ i, H^\infty_{\alpha_i}(\mathbb{H}^n) → H^\infty_\alpha(\mathbb{H}^n)` satisfies `H_m ≤ C`. -/
theorem multilinearSharpConst_le_of_opBound {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} {α : Fin m → ℝ}
    (hK_nonneg : ∀ y, 0 ≤ K e₁ y)
    (hred_ext : HasDilationReduction m K e₁ (fun i ↦ extremalPowerFun n (α i)))
    {C : ℝ}
    (hC : ∀ f : Fin m → HeisenbergGroupN n → ℝ,
      (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) →
        heisenbergWeightedNorm n (∑ i : Fin m, α i) (multilinearIntegralOp m K f) ≤
          C * ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i)) :
    multilinearSharpConst m K e₁ α ≤ C := by
  let f_ext : Fin m → HeisenbergGroupN n → ℝ := fun i ↦ extremalPowerFun n (α i)
  have h1 := hC f_ext (fun i ↦ memHeisenbergWeightedInfty_extremalPowerFun n (α i))
  have h2 := (multilinearIntegralOp_extremal_norm hK_nonneg hred_ext).2
  have hprod : (∏ i : Fin m, heisenbergWeightedNorm n (α i) (f_ext i)) = 1 := by
    simp [f_ext, heisenbergWeightedNorm_extremalPowerFun]
  rw [h2, hprod, mul_one] at h1
  exact h1

/-- **Theorem 2 (`arXiv:2304.08755v1`, Section 2)**:
When `K e₁ ≥ 0` is measurable, `H_m < ∞`, and the dilation-reduced kernel formula
 holds, the sharp operator norm of `T_m` from
`∏_{i=1}^m H^\infty_{\alpha_i}(\mathbb{H}^n)` to `H^\infty_\alpha(\mathbb{H}^n)`
(`\alpha = \sum_{i=1}^m \alpha_i`) equals `H_m`. -/
theorem multilinearIntegralOp_sharp_bound {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} {α : Fin m → ℝ}
    (hK_nonneg : ∀ y, 0 ≤ K e₁ y)
    (hK_meas : Measurable (K e₁))
    (hK_int : Integrable (fun y ↦
      K e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume)
    (hred : ∀ f : Fin m → HeisenbergGroupN n → ℝ,
      (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) →
        HasDilationReduction m K e₁ f) :
    sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
      (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
        heisenbergWeightedNorm n (α i) (f i) = 1) ∧
      r = heisenbergWeightedNorm n (∑ i : Fin m, α i) (multilinearIntegralOp m K f) } =
      multilinearSharpConst m K e₁ α := by
  let S : Set ℝ := { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
    (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
      heisenbergWeightedNorm n (α i) (f i) = 1) ∧
    r = heisenbergWeightedNorm n (∑ i : Fin m, α i) (multilinearIntegralOp m K f) }
  have hmem_sharp : multilinearSharpConst m K e₁ α ∈ S := by
    refine ⟨fun i ↦ extremalPowerFun n (α i), fun i ↦
      ⟨memHeisenbergWeightedInfty_extremalPowerFun n (α i),
       heisenbergWeightedNorm_extremalPowerFun n (α i)⟩, ?_⟩
    exact (multilinearIntegralOp_extremal_norm hK_nonneg
      (hred _ fun i ↦ memHeisenbergWeightedInfty_extremalPowerFun n (α i))).2.symm
  have hub : ∀ r ∈ S, r ≤ multilinearSharpConst m K e₁ α := by
    rintro r ⟨f, hf_unit, rfl⟩
    have hle := (multilinearIntegralOp_norm_le hK_nonneg hK_meas hK_int (fun i ↦ (hf_unit i).1)
      (hred f fun i ↦ (hf_unit i).1)).2
    have hprod : (∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ (hf_unit i).2
    rwa [hprod, mul_one] at hle
  exact le_antisymm (csSup_le ⟨_, hmem_sharp⟩ hub) (le_csSup ⟨_, hub⟩ hmem_sharp)

/-- Specialization of `multilinearIntegralOp_sharp_bound` to any nonnegative Carnot-homogeneous
spherically symmetric kernel (`IsHomogeneousSphericalKernel`) with measurable `K e₁`. -/
theorem multilinearIntegralOp_sharp_bound_of_isHomogeneousSphericalKernel {n m : ℕ}
    {K : HeisenbergGroupN n → (Fin m → HeisenbergGroupN n) → ℝ}
    {e₁ : HeisenbergGroupN n} {α : Fin m → ℝ}
    (hK : IsHomogeneousSphericalKernel m K e₁)
    (hK_meas : Measurable (K e₁))
    (hK_int : Integrable (fun y ↦
      K e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume) :
    sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
      (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
        heisenbergWeightedNorm n (α i) (f i) = 1) ∧
      r = heisenbergWeightedNorm n (∑ i : Fin m, α i) (multilinearIntegralOp m K f) } =
      multilinearSharpConst m K e₁ α :=
  multilinearIntegralOp_sharp_bound (fun y ↦ hK.nonneg e₁ y) hK_meas hK_int
    (fun f _ ↦ hK.hasDilationReduction f)

end

end Papers.arxiv_2304_08755
