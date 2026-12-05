module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Papers.arxiv_2303_11789.Defs

/-!
# Decentralized Inverse Problem and Stability Definitions (`arXiv:2303.11789v12`)

This module formalizes the distributed online measurement equations, Laplacian-regularized loss
functional and its Hilbert gradient, consensus-plus-innovations online SGD algorithm, estimation
error recursion, randomly time-varying linear difference equations, time-ordered operator products,
`L_p^q`-stability, and Section 3 assumptions and gain conditions from Xiwei Zhang, Tao Li, Yan Chen,
and Qianyuan Long, *Decentralized Online Learning for Random Inverse Problems Over Graphs*
(`arXiv:2303.11789v12`).

## Main declarations

- `Papers.arxiv_2303_11789.measurementNodeSeq`, `measurementSeq`, `laplacianRegLoss`,
  `hasGradientAt_laplacianRegLoss`, `gradient_laplacianRegLoss`, `decentralizedIter`, `estError`,
  `algDriftOp`: distributed inverse problem model, Laplacian-regularized loss and its Riesz
  gradient, compact/nodewise SGD algorithm, and estimation error recursion.
- `Papers.arxiv_2303_11789.randomDiffIter`, `opProdIco`, `opProd`, `IsLpBounded`,
  `IsLpAsymptoticallyStable`, `IsLpqStable`, `diffEqFiltration`, `algFiltration`: random difference
  equations, time-ordered operator products, `L_p^q`-stability, and natural filtrations.
- `Papers.arxiv_2303_11789.Assumption1`, `Assumption2`, `Condition1`, `Condition2`,
  `Condition3`, `Condition3Unabs`, `IsMeanSquareConsistent`, `IsAlmostSurelyConsistent`: standing
  assumptions, gain conditions, and consistency predicates (–
  ).

## Source correspondence

- Section 2 (`ZLCL-arXiv-2026-3-30.tex` L721–835): ,
  , , L770–810 gradient identity,
  , .
- Section 3 (`ZLCL-arXiv-2026-3-30.tex` L840–970): , ,
  `L_p`-boundedness, `L_p`-asymptotic stability, , –
  .

## Formalization notes

In `ZLCL-arXiv-2026-3-30.tex` L966–968, the coupling rate between the two
algorithm gains is printed without absolute value as `max{a(k) - a(k+1), b(k) - a(k)} =
O(a^2(k) + b^2(k))`, whereas its uses at L3020 and L3558 require `|b(k) - a(k)| =
O(a^2(k) + b^2(k))`. Both the repaired predicate `Condition3` (with `|b k - a k|`) and the literal
printed predicate `Condition3Unabs` (used in `Errata.lean` counterexamples) are defined here; see
`Papers/arxiv_2303_11789/README.md` (`## Formalization Notes`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2303_11789

/-! ### 1. Distributed measurement model, loss gradient, SGD algorithm, and error recursion -/

/-- Nodewise measurement sequence `y_i(k) = H_i(k) f₀ + v_i(k)`. -/
def measurementNodeSeq {Ω V X : Type*} {Y : V → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i) (f₀ : X) (v : ℕ → ∀ i : V, Ω → Y i)
    (k : ℕ) (i : V) (ω : Ω) : Y i :=
  H k i ω f₀ + v k i ω

@[simp, grind =]
theorem measurementNodeSeq_apply {Ω V X : Type*} {Y : V → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i) (f₀ : X) (v : ℕ → ∀ i : V, Ω → Y i)
    (k : ℕ) (i : V) (ω : Ω) :
    measurementNodeSeq H f₀ v k i ω = H k i ω f₀ + v k i ω := by
  rfl

/-- Compact stacked measurement sequence `y(k) = H(k) f₀ + v(k) ∈ ⨁_{i ∈ V} Y_i`. -/
noncomputable def measurementSeq {Ω V X : Type*} {Y : V → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i) (f₀ : X) (v : ℕ → Ω → PiLp 2 Y)
    (k : ℕ) (ω : Ω) : PiLp 2 Y :=
  stackedOp (fun i ↦ H k i ω) f₀ + v k ω

@[simp, grind =]
theorem measurementSeq_apply {Ω V X : Type*} {Y : V → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i) (f₀ : X) (v : ℕ → Ω → PiLp 2 Y)
    (k : ℕ) (ω : Ω) :
    measurementSeq H f₀ v k ω = stackedOp (fun i ↦ H k i ω) f₀ + v k ω := by
  rfl

/-- Laplacian-regularized mean-square loss functional `J : X^V → ℝ`
(, `ZLCL-arXiv-2026-3-30.tex` L766). -/
noncomputable def laplacianRegLoss {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    (P : Measure Ω) (A : Matrix V V ℝ) (Hk : Ω → NodeSpace V X →L[ℝ] PiLp 2 Y)
    (yk : Ω → PiLp 2 Y) (f : NodeSpace V X) : ℝ :=
  (1 / 2 : ℝ) * ((∫ ω, ‖yk ω - Hk ω f‖ ^ 2 ∂P) + ⟪kroneckerId (lapMatrix A) f, f⟫_ℝ)

theorem laplacianRegLoss_def {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    (P : Measure Ω) (A : Matrix V V ℝ) (Hk : Ω → NodeSpace V X →L[ℝ] PiLp 2 Y)
    (yk : Ω → PiLp 2 Y) (f : NodeSpace V X) :
    laplacianRegLoss P A Hk yk f =
      (1 / 2 : ℝ) * ((∫ ω, ‖yk ω - Hk ω f‖ ^ 2 ∂P) + ⟪kroneckerId (lapMatrix A) f, f⟫_ℝ) := by
  rfl

/-- Hilbert-space gradient formula for the Laplacian-regularized loss functional `J`
(`ZLCL-arXiv-2026-3-30.tex` L770–810):
`grad J(f) = -E[mathcal H^*(k)(y(k) - mathcal H(k) f)] + (L_G ⊗ I_X) f`. -/
theorem hasGradientAt_laplacianRegLoss {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    {Hk : Ω → NodeSpace V X →L[ℝ] PiLp 2 Y} {yk : Ω → PiLp 2 Y}
    (hH : MemLp Hk 2 P) (hy : MemLp yk 2 P) (f : NodeSpace V X) :
    HasGradientAt (laplacianRegLoss P A Hk yk)
      (-(∫ ω, (Hk ω).adjoint (yk ω - Hk ω f) ∂P) + kroneckerId (lapMatrix A) f) f := by
  set L : NodeSpace V X →L[ℝ] NodeSpace V X := kroneckerId (lapMatrix A)
  have hL_sa : IsSelfAdjoint L :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isPositive_kroneckerId_lapMatrix hA).1
  have hH_sq : Integrable (fun ω ↦ ‖Hk ω‖ ^ 2) P := hH.integrable_norm_pow (by norm_num)
  have hHf_lp : ∀ u : NodeSpace V X, MemLp (fun ω ↦ Hk ω u) 2 P := by
    intro u
    have hu_meas : AEStronglyMeasurable (fun ω ↦ Hk ω u) P :=
      (ContinuousLinearMap.apply ℝ (PiLp 2 Y) u).continuous.comp_aestronglyMeasurable
        hH.aestronglyMeasurable
    refine MemLp.of_le_mul (c := ‖u‖) hH.norm hu_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), mul_comm]
    exact (Hk ω).le_opNorm u
  have hres_lp : ∀ u : NodeSpace V X, MemLp (fun ω ↦ yk ω - Hk ω u) 2 P :=
    fun u ↦ hy.sub (hHf_lp u)
  have hres_int : ∀ u : NodeSpace V X, Integrable (fun ω ↦ ‖yk ω - Hk ω u‖ ^ 2) P :=
    fun u ↦ (hres_lp u).integrable_norm_pow (by norm_num)
  have hadj_int : Integrable (fun ω ↦ (Hk ω).adjoint (yk ω - Hk ω f)) P := by
    have hadj_op_meas : AEStronglyMeasurable (fun ω ↦ (Hk ω).adjoint) P :=
      ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hH.aestronglyMeasurable
    have hadj_meas : AEStronglyMeasurable (fun ω ↦ (Hk ω).adjoint (yk ω - Hk ω f)) P :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := PiLp 2 Y)
        (F := NodeSpace V X)).continuous.comp_aestronglyMeasurable₂
        hadj_op_meas (hres_lp f).aestronglyMeasurable
    refine Integrable.mono' (hH_sq.add (hres_int f)) hadj_meas (Eventually.of_forall fun ω ↦ ?_)
    calc
      ‖(Hk ω).adjoint (yk ω - Hk ω f)‖
          ≤ ‖(Hk ω).adjoint‖ * ‖yk ω - Hk ω f‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖Hk ω‖ * ‖yk ω - Hk ω f‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖Hk ω‖ ^ 2 + ‖yk ω - Hk ω f‖ ^ 2 := by nlinarith [sq_nonneg (‖Hk ω‖ - ‖yk ω - Hk ω f‖)]
  set g : NodeSpace V X := -(∫ ω, (Hk ω).adjoint (yk ω - Hk ω f) ∂P) + L f
  rw [hasGradientAt_iff_tendsto]
  have hrem : ∀ f' : NodeSpace V X,
      laplacianRegLoss P A Hk yk f' - laplacianRegLoss P A Hk yk f - ⟪g, f' - f⟫_ℝ =
        (1 / 2 : ℝ) * ((∫ ω, ‖Hk ω (f' - f)‖ ^ 2 ∂P) + ⟪L (f' - f), f' - f⟫_ℝ) := by
    intro f'
    set h : NodeSpace V X := f' - f
    have hf' : f' = f + h := (add_sub_cancel f f').symm
    have hpt : (fun ω ↦ ‖yk ω - Hk ω f'‖ ^ 2) =
        fun ω ↦ (‖yk ω - Hk ω f‖ ^ 2 - 2 * ⟪(Hk ω).adjoint (yk ω - Hk ω f), h⟫_ℝ) +
          ‖Hk ω h‖ ^ 2 := by
      ext ω
      have hsub : yk ω - Hk ω f' = (yk ω - Hk ω f) - Hk ω h := by
        rw [hf', map_add]; abel
      rw [hsub, norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_left]
    have hint_in : Integrable (fun ω ↦ ⟪(Hk ω).adjoint (yk ω - Hk ω f), h⟫_ℝ) P := by
      simpa [real_inner_comm] using (innerSL ℝ h).integrable_comp hadj_int
    have hint_h : Integrable (fun ω ↦ ‖Hk ω h‖ ^ 2) P :=
      (hHf_lp h).integrable_norm_pow (by norm_num)
    have hint_diff : (∫ ω, ‖yk ω - Hk ω f'‖ ^ 2 ∂P) - (∫ ω, ‖yk ω - Hk ω f‖ ^ 2 ∂P) =
        -2 * ⟪∫ ω, (Hk ω).adjoint (yk ω - Hk ω f) ∂P, h⟫_ℝ + ∫ ω, ‖Hk ω h‖ ^ 2 ∂P := by
      have h1 : (∫ ω, ‖yk ω - Hk ω f'‖ ^ 2 ∂P) =
          (∫ ω, (‖yk ω - Hk ω f‖ ^ 2 - 2 * ⟪(Hk ω).adjoint (yk ω - Hk ω f), h⟫_ℝ) ∂P) +
            ∫ ω, ‖Hk ω h‖ ^ 2 ∂P := by
        rw [hpt]
        exact integral_add ((hres_int f).sub (hint_in.const_mul 2)) hint_h
      have h2 : (∫ ω, (‖yk ω - Hk ω f‖ ^ 2 - 2 * ⟪(Hk ω).adjoint (yk ω - Hk ω f), h⟫_ℝ) ∂P) =
          (∫ ω, ‖yk ω - Hk ω f‖ ^ 2 ∂P) -
            2 * ∫ ω, ⟪(Hk ω).adjoint (yk ω - Hk ω f), h⟫_ℝ ∂P := by
        rw [← integral_const_mul]
        exact integral_sub (hres_int f) (hint_in.const_mul 2)
      have hin_comm : (∫ ω, ⟪(Hk ω).adjoint (yk ω - Hk ω f), h⟫_ℝ ∂P) =
          ⟪∫ ω, (Hk ω).adjoint (yk ω - Hk ω f) ∂P, h⟫_ℝ := by
        simpa [real_inner_comm] using (innerSL ℝ h).integral_comp_comm hadj_int
      linarith
    have hL_symm : ⟪L f, h⟫_ℝ = ⟪L h, f⟫_ℝ := by
      have hsa := ContinuousLinearMap.isSelfAdjoint_iff'.mp hL_sa
      calc
        ⟪L f, h⟫_ℝ = ⟪f, L.adjoint h⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right L f h).symm
        _ = ⟪f, L h⟫_ℝ := by rw [hsa]
        _ = ⟪L h, f⟫_ℝ := real_inner_comm _ _
    have hL_diff : ⟪L f', f'⟫_ℝ - ⟪L f, f⟫_ℝ = 2 * ⟪L f, h⟫_ℝ + ⟪L h, h⟫_ℝ := by
      rw [hf', map_add, inner_add_left, inner_add_right, inner_add_right, hL_symm]
      ring
    have hg_in : ⟪g, h⟫_ℝ = -⟪∫ ω, (Hk ω).adjoint (yk ω - Hk ω f) ∂P, h⟫_ℝ + ⟪L f, h⟫_ℝ := by
      simp only [g, inner_add_left, inner_neg_left]
    simp only [laplacianRegLoss_def]
    change (1 / 2 : ℝ) * ((∫ ω, ‖yk ω - Hk ω f'‖ ^ 2 ∂P) + ⟪L f', f'⟫_ℝ) -
        (1 / 2 : ℝ) * ((∫ ω, ‖yk ω - Hk ω f‖ ^ 2 ∂P) + ⟪L f, f⟫_ℝ) - ⟪g, h⟫_ℝ =
      (1 / 2 : ℝ) * ((∫ ω, ‖Hk ω h‖ ^ 2 ∂P) + ⟪L h, h⟫_ℝ)
    linarith
  set C : ℝ := (1 / 2 : ℝ) * ((∫ ω, ‖Hk ω‖ ^ 2 ∂P) + ‖L‖)
  refine squeeze_zero (g := fun f' ↦ C * ‖f' - f‖)
    (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) (fun f' ↦ ?_) ?_
  · rw [hrem f', Real.norm_eq_abs]
    have hint_le : |∫ ω, ‖Hk ω (f' - f)‖ ^ 2 ∂P| ≤ (∫ ω, ‖Hk ω‖ ^ 2 ∂P) * ‖f' - f‖ ^ 2 := by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← integral_mul_const]
      refine integral_mono_ae ((hHf_lp (f' - f)).integrable_norm_pow (by norm_num))
        (hH_sq.mul_const _) (Eventually.of_forall fun ω ↦ ?_)
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ((Hk ω).le_opNorm (f' - f)) 2
    have hL_le : |⟪L (f' - f), f' - f⟫_ℝ| ≤ ‖L‖ * ‖f' - f‖ ^ 2 := by
      calc
        |⟪L (f' - f), f' - f⟫_ℝ| ≤ ‖L (f' - f)‖ * ‖f' - f‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖L‖ * ‖f' - f‖ * ‖f' - f‖ :=
            mul_le_mul_of_nonneg_right (L.le_opNorm (f' - f)) (norm_nonneg _)
        _ = ‖L‖ * ‖f' - f‖ ^ 2 := by ring
    have htot : |(1 / 2 : ℝ) * ((∫ ω, ‖Hk ω (f' - f)‖ ^ 2 ∂P) + ⟪L (f' - f), f' - f⟫_ℝ)| ≤
        C * ‖f' - f‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htri := abs_add_le (∫ ω, ‖Hk ω (f' - f)‖ ^ 2 ∂P) ⟪L (f' - f), f' - f⟫_ℝ
      dsimp only [C]
      linarith
    by_cases h0 : ‖f' - f‖ = 0
    · simp [h0]
    · calc
        ‖f' - f‖⁻¹ * |(1 / 2 : ℝ) * ((∫ ω, ‖Hk ω (f' - f)‖ ^ 2 ∂P) + ⟪L (f' - f), f' - f⟫_ℝ)|
            ≤ ‖f' - f‖⁻¹ * (C * ‖f' - f‖ ^ 2) :=
              mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (norm_nonneg _))
        _ = C * ‖f' - f‖ := by field_simp [h0]
  · have hcont : Continuous (fun x' : NodeSpace V X ↦ C * ‖x' - f‖) := by fun_prop
    simpa [sub_self, norm_zero, mul_zero] using hcont.tendsto f

theorem gradient_laplacianRegLoss {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    {Hk : Ω → NodeSpace V X →L[ℝ] PiLp 2 Y} {yk : Ω → PiLp 2 Y}
    (hH : MemLp Hk 2 P) (hy : MemLp yk 2 P) (f : NodeSpace V X) :
    gradient (laplacianRegLoss P A Hk yk) f =
      -(∫ ω, (Hk ω).adjoint (yk ω - Hk ω f) ∂P) + kroneckerId (lapMatrix A) f :=
  (hasGradientAt_laplacianRegLoss hA hH hy f).gradient

/-- Compact decentralized online SGD algorithm in `X^V` (, L794):
`f(k+1) = f(k) + a(k) mathcal H^*(k)(y(k) - mathcal H(k) f(k)) - b(k)(L_G ⊗ I_X) f(k)`. -/
noncomputable def decentralizedIter {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (y : ℕ → Ω → PiLp 2 Y) (fInit : NodeSpace V X) : ℕ → Ω → NodeSpace V X
  | 0, _ => fInit
  | k + 1, ω =>
      let fk := decentralizedIter A a b H y fInit k ω
      let Hk := diagOp (fun i ↦ H k i ω)
      fk + a k • Hk.adjoint (y k ω - Hk fk) - b k • kroneckerId (lapMatrix A) fk

@[simp, grind =]
theorem decentralizedIter_zero {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (y : ℕ → Ω → PiLp 2 Y) (fInit : NodeSpace V X) (ω : Ω) :
    decentralizedIter A a b H y fInit 0 ω = fInit := by
  rfl

theorem decentralizedIter_succ {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (y : ℕ → Ω → PiLp 2 Y) (fInit : NodeSpace V X) (k : ℕ) (ω : Ω) :
    decentralizedIter A a b H y fInit (k + 1) ω =
      decentralizedIter A a b H y fInit k ω +
        a k • (diagOp (fun i ↦ H k i ω)).adjoint
          (y k ω - diagOp (fun i ↦ H k i ω) (decentralizedIter A a b H y fInit k ω)) -
        b k • kroneckerId (lapMatrix A) (decentralizedIter A a b H y fInit k ω) := by
  rfl

/-- Nodewise consensus-plus-innovations update (, L798–799) matches the
`i`-th component of `decentralizedIter`. -/
theorem decentralizedIter_ofLp_succ {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (y : ℕ → Ω → PiLp 2 Y) (fInit : NodeSpace V X) (k : ℕ) (ω : Ω) (i : V) :
    (decentralizedIter A a b H y fInit (k + 1) ω).ofLp i =
      (decentralizedIter A a b H y fInit k ω).ofLp i +
        a k • (H k i ω).adjoint
          ((y k ω).ofLp i - H k i ω ((decentralizedIter A a b H y fInit k ω).ofLp i)) +
        b k • ∑ j : V, A i j •
          ((decentralizedIter A a b H y fInit k ω).ofLp j -
            (decentralizedIter A a b H y fInit k ω).ofLp i) := by
  classical
  rw [decentralizedIter_succ]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, diagOp_adjoint_ofLp_apply,
    diagOp_ofLp_apply, kroneckerId_ofLp_apply, lapMatrix_def, degMatrix_def, Matrix.sub_apply,
    Matrix.diagonal_apply]
  have hlap : ∑ j : V, ((if i = j then ∑ l : V, A i l else 0) - A i j) •
        (decentralizedIter A a b H y fInit k ω).ofLp j =
      -∑ j : V, A i j • ((decentralizedIter A a b H y fInit k ω).ofLp j -
        (decentralizedIter A a b H y fInit k ω).ofLp i) := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_smul, smul_sub, neg_sub]
  rw [hlap, smul_neg, sub_neg_eq_add]

/-- Global estimation error `e(k) = f(k) - 1_V ⊗ f₀` (`ZLCL-arXiv-2026-3-30.tex` L845). -/
noncomputable def estError {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (f₀ : X) (v : ℕ → Ω → PiLp 2 Y) (fInit : NodeSpace V X) (k : ℕ) (ω : Ω) : NodeSpace V X :=
  decentralizedIter A a b H (measurementSeq H f₀ v) fInit k ω - onesTensor V f₀

@[simp, grind =]
theorem estError_apply {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (f₀ : X) (v : ℕ → Ω → PiLp 2 Y) (fInit : NodeSpace V X) (k : ℕ) (ω : Ω) :
    estError A a b H f₀ v fInit k ω =
      decentralizedIter A a b H (measurementSeq H f₀ v) fInit k ω - onesTensor V f₀ := by
  rfl

/-- System operator `D(k) = a(k) mathcal H^*(k) mathcal H(k) + b(k)(L_G ⊗ I_X)` in the error
equation (, `ZLCL-arXiv-2026-3-30.tex` L854 & L1456). -/
noncomputable def algDriftOp {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (k : ℕ) (ω : Ω) : NodeSpace V X →L[ℝ] NodeSpace V X :=
  let Hk := diagOp (fun i ↦ H k i ω)
  a k • (Hk.adjoint ∘L Hk) + b k • kroneckerId (lapMatrix A)

@[simp, grind =]
theorem algDriftOp_apply {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (k : ℕ) (ω : Ω) :
    algDriftOp A a b H k ω =
      a k • ((diagOp (fun i ↦ H k i ω)).adjoint ∘L diagOp (fun i ↦ H k i ω)) +
        b k • kroneckerId (lapMatrix A) := by
  rfl

/-- Estimation error equation (, L821–831):
`e(k+1) = (I_{X^V} - algDriftOp k) e(k) + a(k) mathcal H^*(k) v(k)`. -/
theorem estError_succ {Ω V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i)
    (f₀ : X) (v : ℕ → Ω → PiLp 2 Y) (fInit : NodeSpace V X) (k : ℕ) (ω : Ω) :
    estError A a b H f₀ v fInit (k + 1) ω =
      (ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω)
        (estError A a b H f₀ v fInit k ω) +
        (a k • (diagOp (fun i ↦ H k i ω)).adjoint) (v k ω) := by
  simp only [estError_apply, decentralizedIter_succ, measurementSeq_apply, algDriftOp_apply]
  have hH : stackedOp (fun i ↦ H k i ω) f₀ = diagOp (fun i ↦ H k i ω) (onesTensor V f₀) :=
    (diagOp_onesTensor _ _).symm
  have hL : kroneckerId (lapMatrix A) (onesTensor V f₀) = 0 :=
    kroneckerId_lapMatrix_onesTensor A f₀
  rw [hH]
  set fk := decentralizedIter A a b H (measurementSeq H f₀ v) fInit k ω
  set e₀ := onesTensor V f₀
  set Hk := diagOp (fun i ↦ H k i ω)
  have hy : Hk e₀ + v k ω - Hk fk = v k ω - Hk (fk - e₀) := by
    rw [map_sub]; abel
  rw [hy, map_sub]
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, map_sub, hL, smul_sub,
    smul_zero, add_zero]
  abel

/-! ### 2. Random difference equations, operator products, and `L_p^q`-stability (Section 3.1) -/

/-- Randomly time-varying linear difference equation (, L833–835):
`x(k+1) = (I_{X₁} - F(k)) x(k) + G(k) u(k)`. -/
def randomDiffIter {Ω X₁ X₂ : Type*} [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (F : ℕ → Ω → X₁ →L[ℝ] X₁) (G : ℕ → Ω → X₂ →L[ℝ] X₁) (u : ℕ → Ω → X₂)
    (x₀ : X₁) : ℕ → Ω → X₁
  | 0, _ => x₀
  | k + 1, ω => (ContinuousLinearMap.id ℝ X₁ - F k ω) (randomDiffIter F G u x₀ k ω) + G k ω (u k ω)

@[simp, grind =]
theorem randomDiffIter_zero {Ω X₁ X₂ : Type*} [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (F : ℕ → Ω → X₁ →L[ℝ] X₁) (G : ℕ → Ω → X₂ →L[ℝ] X₁) (u : ℕ → Ω → X₂)
    (x₀ : X₁) (ω : Ω) :
    randomDiffIter F G u x₀ 0 ω = x₀ := by
  rfl

@[simp, grind =]
theorem randomDiffIter_succ {Ω X₁ X₂ : Type*} [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (F : ℕ → Ω → X₁ →L[ℝ] X₁) (G : ℕ → Ω → X₂ →L[ℝ] X₁) (u : ℕ → Ω → X₂)
    (x₀ : X₁) (k : ℕ) (ω : Ω) :
    randomDiffIter F G u x₀ (k + 1) ω =
      (ContinuousLinearMap.id ℝ X₁ - F k ω) (randomDiffIter F G u x₀ k ω) + G k ω (u k ω) := by
  rfl

/-- Auxiliary right-to-left composition `A(start + len - 1) ∘L ⋯ ∘L A(start)`. -/
def opProdRange {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (start : ℕ) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | len + 1 => A (start + len) ∘L opProdRange A start len

@[simp, grind =]
theorem opProdRange_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (start : ℕ) :
    opProdRange A start 0 = ContinuousLinearMap.id ℝ E := by
  rfl

@[simp, grind =]
theorem opProdRange_succ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (start len : ℕ) :
    opProdRange A start (len + 1) = A (start + len) ∘L opProdRange A start len := by
  rfl

theorem opProdRange_add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (start len₁ len₂ : ℕ) :
    opProdRange A start (len₁ + len₂) =
      opProdRange A (start + len₁) len₂ ∘L opProdRange A start len₁ := by
  induction len₂ with
  | zero => simp [ContinuousLinearMap.id_comp]
  | succ k ih =>
    rw [Nat.add_succ, opProdRange_succ, ih, opProdRange_succ, Nat.add_assoc]
    rfl

/-- Time-ordered operator product `∏_{j ∈ [a, b)} A(j) := A(b - 1) ∘L ⋯ ∘L A(a)` (equal to `id`
when `b ≤ a`). -/
def opProdIco {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (a b : ℕ) : E →L[ℝ] E :=
  opProdRange A a (b - a)

theorem opProdIco_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (a b : ℕ) :
    opProdIco A a b = opProdRange A a (b - a) := by
  rfl

@[simp, grind =]
theorem opProdIco_of_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) {a b : ℕ} (hab : b ≤ a) :
    opProdIco A a b = ContinuousLinearMap.id ℝ E := by
  simp [opProdIco, Nat.sub_eq_zero_of_le hab]

theorem opProdIco_succ_right {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) {a b : ℕ} (hab : a ≤ b) :
    opProdIco A a (b + 1) = A b ∘L opProdIco A a b := by
  rw [opProdIco, opProdIco, Nat.succ_sub hab, opProdRange_succ, Nat.add_sub_of_le hab]

theorem opProdIco_comp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    opProdIco A b c ∘L opProdIco A a b = opProdIco A a c := by
  rw [opProdIco, opProdIco, opProdIco]
  have h1 : a + (b - a) = b := Nat.add_sub_of_le hab
  have h2 : (b - a) + (c - b) = c - a := by omega
  conv_rhs => rw [← h2, opProdRange_add, h1]

/-- Inclusive time-ordered operator product `Φ_A(m, n) = A(m) ∘L ⋯ ∘L A(n)` for `n ≤ m` and `id`
for `m < n` (matching `\prod_{j=n}^m A(j)` and `\Phi_P(m, n)` in `ZLCL-arXiv-2026-3-30.tex`). -/
def opProd {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (m n : ℕ) : E →L[ℝ] E :=
  opProdIco A n (m + 1)

theorem opProd_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (m n : ℕ) :
    opProd A m n = opProdIco A n (m + 1) := by
  rfl

@[simp]
theorem opProd_of_lt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) {m n : ℕ} (h : m < n) :
    opProd A m n = ContinuousLinearMap.id ℝ E :=
  opProdIco_of_le A h

@[simp]
theorem opProd_self {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (n : ℕ) :
    opProd A n n = A n := by
  rw [opProd, opProdIco_succ_right A (le_refl n), opProdIco_of_le A (le_refl n),
    ContinuousLinearMap.comp_id]

/-- `L_p`-boundedness of a random sequence `{x(k), k ≥ 0}` in `X` (`ZLCL-arXiv-2026-3-30.tex`
L867–869): `sup_{k ≥ 0} E[‖x(k)‖^p] < ∞`, guarded with `p > 0` and integrability of `‖x(k)‖^p`. -/
def IsLpBounded {Ω X : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup X]
    (P : Measure Ω) (p : ℝ) (x : ℕ → Ω → X) : Prop :=
  0 < p ∧ (∀ k, Integrable (fun ω ↦ ‖x k ω‖ ^ p) P) ∧
    ∃ C : ℝ, ∀ k, (∫ ω, ‖x k ω‖ ^ p ∂P) ≤ C

@[simp, grind =]
theorem isLpBounded_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup X]
    {P : Measure Ω} {p : ℝ} {x : ℕ → Ω → X} :
    IsLpBounded P p x ↔
      0 < p ∧ (∀ k, Integrable (fun ω ↦ ‖x k ω‖ ^ p) P) ∧
        ∃ C : ℝ, ∀ k, (∫ ω, ‖x k ω‖ ^ p ∂P) ≤ C := by
  rfl

/-- `L_p`-asymptotic stability of a random sequence `{x(k), k ≥ 0}` in `X`
(`ZLCL-arXiv-2026-3-30.tex` L871–873): `lim_{k → ∞} E[‖x(k)‖^p] = 0`. -/
def IsLpAsymptoticallyStable {Ω X : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup X]
    (P : Measure Ω) (p : ℝ) (x : ℕ → Ω → X) : Prop :=
  0 < p ∧ (∀ k, Integrable (fun ω ↦ ‖x k ω‖ ^ p) P) ∧
    Tendsto (fun k ↦ ∫ ω, ‖x k ω‖ ^ p ∂P) atTop (𝓝 0)

@[simp, grind =]
theorem isLpAsymptoticallyStable_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup X] {P : Measure Ω} {p : ℝ} {x : ℕ → Ω → X} :
    IsLpAsymptoticallyStable P p x ↔
      0 < p ∧ (∀ k, Integrable (fun ω ↦ ‖x k ω‖ ^ p) P) ∧
        Tendsto (fun k ↦ ∫ ω, ‖x k ω‖ ^ p ∂P) atTop (𝓝 0) := by
  rfl

/-- `L_p^q`-stability of an operator-valued random sequence `{A(k), k ≥ 0}` with respect to a
filter `{F(k), k ≥ 0}` (, `ZLCL-arXiv-2026-3-30.tex` L876–882): for every `L_q`-
bounded adaptive sequence `{x(k), F(k), k ≥ 0}` and every `n ≥ 0`,
`lim_{m → ∞} E[‖(∏_{k=n+1}^m A(k)) x(n)‖^p] = 0`. -/
def IsLpqStable {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Measure Ω) (p q : ℝ) (F : ℕ → MeasurableSpace Ω) (A : ℕ → Ω → X →L[ℝ] X) : Prop :=
  0 < p ∧ 0 < q ∧ IsFilterSeq mΩ F ∧
    ∀ x : ℕ → Ω → X, IsAdaptiveSeq P F x → IsLpBounded P q x →
      ∀ n : ℕ,
        (∀ m : ℕ, n < m →
          Integrable (fun ω ↦ ‖opProd (fun k ↦ A k ω) m (n + 1) (x n ω)‖ ^ p) P) ∧
        Tendsto (fun m ↦ ∫ ω, ‖opProd (fun k ↦ A k ω) m (n + 1) (x n ω)‖ ^ p ∂P)
          atTop (𝓝 0)

@[simp, grind =]
theorem isLpqStable_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Measure Ω} {p q : ℝ} {F : ℕ → MeasurableSpace Ω} {A : ℕ → Ω → X →L[ℝ] X} :
    IsLpqStable P p q F A ↔
      0 < p ∧ 0 < q ∧ IsFilterSeq mΩ F ∧
        ∀ x : ℕ → Ω → X, IsAdaptiveSeq P F x → IsLpBounded P q x →
          ∀ n : ℕ,
            (∀ m : ℕ, n < m →
              Integrable (fun ω ↦ ‖opProd (fun k ↦ A k ω) m (n + 1) (x n ω)‖ ^ p) P) ∧
            Tendsto (fun m ↦ ∫ ω, ‖opProd (fun k ↦ A k ω) m (n + 1) (x n ω)‖ ^ p ∂P)
              atTop (𝓝 0) := by
  rfl

/-- Natural filtration `F(k) = ⨆_{i ≤ k} (σ(F(i); τ_S) ⊔ σ(G(i); τ_S) ⊔ σ(u(i); τ_N))` of the
random difference equation (, `ZLCL-arXiv-2026-3-30.tex` L895). -/
def diffEqFiltration {Ω X₁ X₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (F : ℕ → Ω → X₁ →L[ℝ] X₁) (G : ℕ → Ω → X₂ →L[ℝ] X₁) (u : ℕ → Ω → X₂)
    (hF : ∀ i, @Measurable Ω (X₁ →L[ℝ] X₁) mΩ (strongOpBorel X₁ X₁) (F i))
    (hG : ∀ i, @Measurable Ω (X₂ →L[ℝ] X₁) mΩ (strongOpBorel X₂ X₁) (G i))
    (hu : ∀ i, @Measurable Ω X₂ mΩ (@borel X₂ inferInstance) (u i)) :
    Filtration ℕ mΩ where
  seq k := ⨆ i ≤ k,
    (genSigma (strongOpTopology X₁ X₁) (F i) ⊔
      genSigma (strongOpTopology X₂ X₁) (G i) ⊔
      genSigma (inferInstance : TopologicalSpace X₂) (u i))
  mono' _ _ hij := biSup_mono fun _ hi ↦ hi.trans hij
  le' _ := iSup₂_le fun i _ ↦ by
    simp only [genSigma_def, ← strongOpBorel_def]
    exact sup_le (sup_le ((hF i).comap_le) ((hG i).comap_le)) ((hu i).comap_le)

@[simp, grind =]
theorem diffEqFiltration_apply {Ω X₁ X₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (F : ℕ → Ω → X₁ →L[ℝ] X₁) (G : ℕ → Ω → X₂ →L[ℝ] X₁) (u : ℕ → Ω → X₂)
    (hF : ∀ i, @Measurable Ω (X₁ →L[ℝ] X₁) mΩ (strongOpBorel X₁ X₁) (F i))
    (hG : ∀ i, @Measurable Ω (X₂ →L[ℝ] X₁) mΩ (strongOpBorel X₂ X₁) (G i))
    (hu : ∀ i, @Measurable Ω X₂ mΩ (@borel X₂ inferInstance) (u i)) (k : ℕ) :
    diffEqFiltration F G u hF hG hu k =
      ⨆ i ≤ k,
        (genSigma (strongOpTopology X₁ X₁) (F i) ⊔
          genSigma (strongOpTopology X₂ X₁) (G i) ⊔
          genSigma (inferInstance : TopologicalSpace X₂) (u i)) := by
  rfl

/-- Natural filtration `F(k) = ⨆_{i ≤ k} (σ(mathcal H(i); τ_S) ⊔ σ(v(i); τ_N))` of the
decentralized algorithm (`ZLCL-arXiv-2026-3-30.tex` L936). -/
noncomputable def algFiltration {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    (H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j) (v : ℕ → Ω → PiLp 2 Y)
    (hH : ∀ i, @Measurable Ω (NodeSpace V X →L[ℝ] PiLp 2 Y) mΩ
      (strongOpBorel (NodeSpace V X) (PiLp 2 Y)) (fun ω ↦ diagOp fun j ↦ H i j ω))
    (hv : ∀ i, @Measurable Ω (PiLp 2 Y) mΩ (@borel (PiLp 2 Y) inferInstance) (v i)) :
    Filtration ℕ mΩ where
  seq k := ⨆ i ≤ k,
    (genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y)) (fun ω ↦ diagOp fun j ↦ H i j ω) ⊔
      genSigma (inferInstance : TopologicalSpace (PiLp 2 Y)) (v i))
  mono' _ _ hij := biSup_mono fun _ hi ↦ hi.trans hij
  le' _ := iSup₂_le fun i _ ↦ by
    simp only [genSigma_def, ← strongOpBorel_def]
    exact sup_le ((hH i).comap_le) ((hv i).comap_le)

@[simp, grind =]
theorem algFiltration_apply {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    (H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j) (v : ℕ → Ω → PiLp 2 Y)
    (hH : ∀ i, @Measurable Ω (NodeSpace V X →L[ℝ] PiLp 2 Y) mΩ
      (strongOpBorel (NodeSpace V X) (PiLp 2 Y)) (fun ω ↦ diagOp fun j ↦ H i j ω))
    (hv : ∀ i, @Measurable Ω (PiLp 2 Y) mΩ (@borel (PiLp 2 Y) inferInstance) (v i)) (k : ℕ) :
    algFiltration H v hH hv k =
      ⨆ i ≤ k,
        (genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
            (fun ω ↦ diagOp fun j ↦ H i j ω) ⊔
          genSigma (inferInstance : TopologicalSpace (PiLp 2 Y)) (v i)) := by
  rfl

/-! ### 3. Algorithm assumptions and step-size conditions (Section 3.2) -/

/-- Assumption 3.1 (, L941–943): the noise sequence `{v(k), k ≥ 0}` and the
random forward operator sequence `{H(k), k ≥ 0}` are random elements whose generated `σ`-algebras
are mutually independent. -/
def Assumption1 {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (P : Measure Ω) (H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i) (v : ℕ → Ω → PiLp 2 Y) : Prop :=
  (∀ k, IsSOTRandomElement P (fun ω ↦ stackedOp fun i ↦ H k i ω)) ∧
    (∀ k, IsNormRandomElement P (v k)) ∧
    Indep
      (⨆ k : ℕ, genSigma (strongOpTopology X (PiLp 2 Y)) (fun ω ↦ stackedOp fun i ↦ H k i ω))
      (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (PiLp 2 Y)) (v k)) P

@[simp, grind =]
theorem assumption1_iff {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    {P : Measure Ω} {H : ℕ → ∀ i : V, Ω → X →L[ℝ] Y i} {v : ℕ → Ω → PiLp 2 Y} :
    Assumption1 P H v ↔
      (∀ k, IsSOTRandomElement P (fun ω ↦ stackedOp fun i ↦ H k i ω)) ∧
        (∀ k, IsNormRandomElement P (v k)) ∧
        Indep
          (⨆ k : ℕ, genSigma (strongOpTopology X (PiLp 2 Y)) (fun ω ↦ stackedOp fun i ↦ H k i ω))
          (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (PiLp 2 Y)) (v k)) P := by
  rfl

/-- Assumption 3.2 (, L945–947): `{v(k), F(k), k ≥ 0}` is a martingale-
difference sequence and `sup_{k ≥ 0} E[‖v(k)‖^2 | F(k - 1)] ≤ β_v` a.s. for some `β_v > 0`. -/
def Assumption2 {Ω V : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (v : ℕ → Ω → PiLp 2 Y) : Prop :=
  IsMartingaleDiffSeq P ℱ v ∧ (∀ k, MemLp (v k) 2 P) ∧
    ∃ βv : ℝ, 0 < βv ∧ ∀ k : ℕ, P[fun ω ↦ ‖v k ω‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ βv

@[simp, grind =]
theorem assumption2_iff {Ω V : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {v : ℕ → Ω → PiLp 2 Y} :
    Assumption2 P ℱ v ↔
      IsMartingaleDiffSeq P ℱ v ∧ (∀ k, MemLp (v k) 2 P) ∧
        ∃ βv : ℝ, 0 < βv ∧ ∀ k : ℕ, P[fun ω ↦ ‖v k ω‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ βv := by
  rfl

/-- Condition 3.1 (, L954–956): `{a(k)}` and `{b(k)}` are monotonically
decreasing sequences of positive real numbers. -/
def Condition1 (a b : ℕ → ℝ) : Prop :=
  (∀ k, 0 < a k) ∧ (∀ k, 0 < b k) ∧ Antitone a ∧ Antitone b

@[simp, grind =]
theorem condition1_iff {a b : ℕ → ℝ} :
    Condition1 a b ↔ (∀ k, 0 < a k) ∧ (∀ k, 0 < b k) ∧ Antitone a ∧ Antitone b := by
  rfl

/-- Condition 3.2 (, L988–962): `∑ a(k)^2 < ∞` and `∑ b(k)^2 < ∞`. -/
def Condition2 (a b : ℕ → ℝ) : Prop :=
  Summable (fun k ↦ a k ^ 2) ∧ Summable (fun k ↦ b k ^ 2)

@[simp, grind =]
theorem condition2_iff {a b : ℕ → ℝ} :
    Condition2 a b ↔ Summable (fun k ↦ a k ^ 2) ∧ Summable (fun k ↦ b k ^ 2) := by
  rfl

/-- Repaired Condition 3.3 (, L966–968 & L3020/L3558):
`∑ a(k) = ∞` and `max{a(k) - a(k+1), |b(k) - a(k)|} = O(a^2(k) + b^2(k))`. -/
def Condition3 (a b : ℕ → ℝ) : Prop :=
  ¬Summable a ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    max (a k - a (k + 1)) |b k - a k| ≤ C * (a k ^ 2 + b k ^ 2)

@[simp, grind =]
theorem condition3_iff {a b : ℕ → ℝ} :
    Condition3 a b ↔
      ¬Summable a ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        max (a k - a (k + 1)) |b k - a k| ≤ C * (a k ^ 2 + b k ^ 2) := by
  rfl

/-- Literal un-repaired Condition 3.3 as printed at L967 (`b(k) - a(k)` without absolute value),
retained for the disproof counterexamples in `Errata.lean`. -/
def Condition3Unabs (a b : ℕ → ℝ) : Prop :=
  ¬Summable a ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    max (a k - a (k + 1)) (b k - a k) ≤ C * (a k ^ 2 + b k ^ 2)

@[simp, grind =]
theorem condition3Unabs_iff {a b : ℕ → ℝ} :
    Condition3Unabs a b ↔
      ¬Summable a ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        max (a k - a (k + 1)) (b k - a k) ≤ C * (a k ^ 2 + b k ^ 2) := by
  rfl

/-- Mean-square consistency of node estimates `lim_{k → ∞} E[‖f_i(k) - f₀‖_X^2] = 0` for all
`i ∈ V` (`ZLCL-arXiv-2026-3-30.tex` L985). -/
def IsMeanSquareConsistent {Ω V X : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup X] (P : Measure Ω) (f : ℕ → Ω → NodeSpace V X) (f₀ : X) : Prop :=
  ∀ i : V, (∀ k, Integrable (fun ω ↦ ‖(f k ω).ofLp i - f₀‖ ^ 2) P) ∧
    Tendsto (fun k ↦ ∫ ω, ‖(f k ω).ofLp i - f₀‖ ^ 2 ∂P) atTop (𝓝 0)

@[simp, grind =]
theorem isMeanSquareConsistent_iff {Ω V X : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup X] {P : Measure Ω} {f : ℕ → Ω → NodeSpace V X} {f₀ : X} :
    IsMeanSquareConsistent P f f₀ ↔
      ∀ i : V, (∀ k, Integrable (fun ω ↦ ‖(f k ω).ofLp i - f₀‖ ^ 2) P) ∧
        Tendsto (fun k ↦ ∫ ω, ‖(f k ω).ofLp i - f₀‖ ^ 2 ∂P) atTop (𝓝 0) := by
  rfl

/-- Almost-sure strong consistency of node estimates `lim_{k → ∞} ‖f_i(k) - f₀‖_X = 0` a.s. for
all `i ∈ V` (`ZLCL-arXiv-2026-3-30.tex` L988). -/
def IsAlmostSurelyConsistent {Ω V X : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup X] (P : Measure Ω) (f : ℕ → Ω → NodeSpace V X) (f₀ : X) : Prop :=
  ∀ i : V, ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖(f k ω).ofLp i - f₀‖) atTop (𝓝 0)

@[simp, grind =]
theorem isAlmostSurelyConsistent_iff {Ω V X : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup X] {P : Measure Ω} {f : ℕ → Ω → NodeSpace V X} {f₀ : X} :
    IsAlmostSurelyConsistent P f f₀ ↔
      ∀ i : V, ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖(f k ω).ofLp i - f₀‖) atTop (𝓝 0) := by
  rfl

end Papers.arxiv_2303_11789
