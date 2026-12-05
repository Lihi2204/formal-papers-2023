module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andries Steenkamp, "Convex scalarizations
   of the mean-variance-skewness-kurtosis problem in portfolio selection", arXiv:2302.10573
   (v1), https://arxiv.org/abs/2302.10573. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Papers.arxiv_2302_10573.SparseMvsk

import TauCeti.Analysis.Convex.EffectiveDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# FISTA Convergence Rate, Simplex Projection, and MVSK Optimizer Sets

Formalization of Section 4.0 (`\label{sub_sec_fista}`, `MVSK.tex:772-868`) of Andries Steenkamp,
*Convex
scalarizations of the mean-variance-skewness-kurtosis problem in portfolio selection*,
`arXiv:2302.10573v1`.

## Main declarations

- **Indicator FISTA specialization (Beck Theorem 10.34, `MVSK.tex:773-780`)**:
  uses canonical `MonotoneOperator.indicatorEReal` with bridges `indicatorEReal_isProper`,
  `indicatorEReal_lowerSemicontinuous`, `indicatorEReal_convex_epigraph`,
  `compositeObj_indicatorEReal_eq`, and `fista_indicator_rate_of_smooth_convex`. (Note that
  `MVSK.tex:779` calls `L_F` the Lipschitz constant of `F_λ`, whereas Beck Theorem 10.34 requires
  global Lipschitz continuity of `∇ F_λ`.)
- **Unconditional Markowitz quadratic FISTA `O(1 / k^2)` rate**: `mvskGradientSub`,
  `scalarizedMvsk_quadratic_fista_rate`, `scalarizedMvsk_quadratic_fista_rate_portfolioSimplex`,
  `scalarizedMvsk_quadratic_fista_rate_portfolioCube`,
  `scalarizedMvsk_quadratic_fista_rate_subSimplex`.
- **Projection, sparse warm starts & optimizer sets (`MVSK.tex:784,844,851-865`)**:
  `fistaProjection`, `fistaProjection_mem`, `fistaProjection_norm_le`, `fistaProjection_eq_iff`,
  `sparseWarmStartCandidates`, `fistaMvskIter`, `fistaOptimizerSet`, `fistaOptimizerSimplexSet`,
  `fistaOptimizerCubeSet`, `fistaOptimizerSparseSimplexSet`, `fistaOptimizerSparseCubeSet`,
  `fistaSubSimplex_mem_sparseSimplexSet`.

## Formalization Notes

None in this module (`MVSK.tex:779` refers to `L_F` as the Lipschitz constant of `F_λ` rather
than `∇ F_λ`, which is stated directly via `hg_lip` on `g` in
`fista_indicator_rate_of_smooth_convex`).
-/

public section

namespace Papers.arxiv_2302_10573

open Filter MeasureTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### 1. Indicator Function and Beck–Teboulle FISTA `O(1 / k^2)` Specialization -/

section FistaIndicatorRate

private lemma indicatorEReal_ne_top_iff {H : Type*} {S : Set H} {x : H} :
    MonotoneOperator.indicatorEReal S x ≠ ⊤ ↔ x ∈ S := by
  by_cases hx : x ∈ S <;> simp [hx]

private lemma indicatorEReal_ne_bot {H : Type*} (S : Set H) (x : H) :
    MonotoneOperator.indicatorEReal S x ≠ ⊥ := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- `MonotoneOperator.indicatorEReal S` is proper when `S.Nonempty`. -/
theorem indicatorEReal_isProper {H : Type*} {S : Set H} (hs : S.Nonempty) :
    TauCeti.IsProper (MonotoneOperator.indicatorEReal S) :=
  TauCeti.isProper_iff.mpr
    ⟨indicatorEReal_ne_bot S, let ⟨x₀, hx₀⟩ := hs; ⟨x₀, indicatorEReal_ne_top_iff.mpr hx₀⟩⟩

/-- `MonotoneOperator.indicatorEReal S` is lower semicontinuous when `S` is closed. -/
theorem indicatorEReal_lowerSemicontinuous {H : Type*} [TopologicalSpace H] {S : Set H}
    (hs : IsClosed S) : LowerSemicontinuous (MonotoneOperator.indicatorEReal S) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  rcases lt_or_ge a 0 with ha0 | ha0
  · have heq : (MonotoneOperator.indicatorEReal S ⁻¹' Set.Ioi a) = Set.univ := by
      ext x; by_cases hx : x ∈ S <;> simp [hx, ha0, ha0.trans (EReal.coe_lt_top (0 : ℝ))]
    rw [heq]; exact isOpen_univ
  · rcases eq_or_lt_of_le (le_top (a := a)) with rfl | hatop
    · have heq : (MonotoneOperator.indicatorEReal S ⁻¹' Set.Ioi (⊤ : EReal)) = ∅ := by
        ext x; simp
      rw [heq]; exact isOpen_empty
    · have heq : (MonotoneOperator.indicatorEReal S ⁻¹' Set.Ioi a) = Sᶜ := by
        ext x; by_cases hx : x ∈ S
        · simp [hx, ha0.not_gt]
        · simp [hx, hatop]
      rw [heq]; exact hs.isOpen_compl

/-- Epigraph convexity of `MonotoneOperator.indicatorEReal S` when `S` is convex. -/
theorem indicatorEReal_convex_epigraph {H : Type*} [AddCommMonoid H] [Module ℝ H] {S : Set H}
    (hs : Convex ℝ S) :
    Convex ℝ {p : H × ℝ | MonotoneOperator.indicatorEReal S p.1 ≤ p.2} := by
  classical
  have heq : {p : H × ℝ | MonotoneOperator.indicatorEReal S p.1 ≤ p.2} =
      {p : H × ℝ | (if p.1 ∈ S then ((0 : ℝ) : EReal) else ⊤) ≤ p.2} := by
    ext ⟨x, r⟩; by_cases hx : x ∈ S <;> simp [hx]
  rw [heq]
  exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const (0 : ℝ) hs)

/-- Composite objective `f + MonotoneOperator.indicatorEReal S` reduces to `f` on `S`. -/
theorem compositeObj_indicatorEReal_eq {H : Type*} (f : H → ℝ) {S : Set H} {x : H}
    (hx : x ∈ S) : TauCeti.compositeObj f (MonotoneOperator.indicatorEReal S) x = f x := by
  rw [TauCeti.compositeObj_def, MonotoneOperator.indicatorEReal_of_mem hx,
    EReal.toReal_zero, add_zero]

private lemma inner_grad_le_of_convexOn_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_grad : ∀ x, HasGradientAt f (g x) x) (y z : H) :
    f y + ⟪g y, z - y⟫ ≤ f z := by
  let φ : ℝ → ℝ := fun t ↦ f (y + t • (z - y))
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • (z - y)) (z - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
  have hφ : HasDerivAt φ ⟪g y, z - y⟫ 0 := by
    have hd := (hf_grad y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hd
  have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g y, z - y⟫) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hφ.hasDerivWithinAt
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, slope φ 0 t ≤ f z - f y := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : y + t • (z - y) = (1 - t) • y + t • z := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hconv := hf_conv.2 (Set.mem_univ y) (Set.mem_univ z)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hφt : φ t ≤ (1 - t) * f y + t * f z := by simpa only [φ, hcomb, smul_eq_mul] using hconv
    rw [slope_def_field, show φ 0 = f y by simp [φ], sub_zero, div_le_iff₀ ht.1]
    linarith
  linarith [le_of_tendsto hslope hev]

/-- **FISTA `O(1 / k^2)` specialization (Beck Theorem 10.34, `MVSK.tex:773-780`)**. -/
theorem fista_indicator_rate_of_smooth_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty) {f : H → ℝ} {g : H → H} {L : ℝ} (hL : 0 < L)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_grad : ∀ x, HasGradientAt f (g x) x)
    (hg_lip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) {xStar : H} (hxStar : xStar ∈ S)
    {k : ℕ} (hk : 1 ≤ k) :
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
    let x := TauCeti.fistaX g (MonotoneOperator.indicatorEReal S) γ TauCeti.nesterovWeight x₀
    x k ∈ S ∧ f (x k) - f xStar ≤ 2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  intro γ x
  have hγ : 0 < γ := NNReal.coe_pos.mp (inv_pos.mpr hL)
  have hγL : (γ : ℝ) * L ≤ 1 := by change L⁻¹ * L ≤ 1; rw [inv_mul_cancel₀ hL.ne']
  have hψ := indicatorEReal_isProper hS_ne
  have hlsc := indicatorEReal_lowerSemicontinuous hS_closed
  have hconv := indicatorEReal_convex_epigraph hS_conv
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista g (MonotoneOperator.indicatorEReal S) γ
    TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hxk_top := TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hγ htraj m
  have hxk : x (m + 1) ∈ S := indicatorEReal_ne_top_iff.mp hxk_top
  refine ⟨hxk, ?_⟩
  have hf_deriv : ∀ w, HasFDerivAt f (innerSL ℝ (g w)) w := fun w ↦ by
    convert (hf_grad w).hasFDerivAt using 1
    ext v; simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    hψ hlsc hconv hγ
    (fun w y ↦ TauCeti.apply_le_add_inner_add_div_norm_sq hf_deriv hg_lip y w)
    (inner_grad_le_of_convexOn_hasGradientAt hf_conv hf_grad) hγL htraj
    (indicatorEReal_ne_top_iff.mpr hxStar) hk
  rw [compositeObj_indicatorEReal_eq f hxk, compositeObj_indicatorEReal_eq f hxStar] at hrate
  refine hrate.trans_eq ?_
  change 2 * ‖x₀ - xStar‖ ^ 2 / (L⁻¹ * ((↑(m + 1) : ℝ) + 1) ^ 2) =
    2 * L * ‖x₀ - xStar‖ ^ 2 / ((↑(m + 1) : ℝ) + 1) ^ 2
  field_simp [hL.ne']

end FistaIndicatorRate

/-! ### 2. Unconditional Markowitz Quadratic FISTA `O(1 / k^2)` Specialization -/

section QuadraticMvskFista

/-- Restricted MVSK gradient `∇(F_{λ|_U})(x) = (∇F_λ(x(0, U)))|_U` (`MVSK.tex:686,773`). -/
@[expose] noncomputable def mvskGradientSub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (U : Finset (Fin n)) (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ω) (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) : EuclideanSpace ℝ U :=
  restrictSub U (mvskGradient M R μ lam (liftSub U x))

/-- Definitional equality for `mvskGradientSub`. -/
theorem mvskGradientSub_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (U : Finset (Fin n))
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) :
    mvskGradientSub U M R μ lam x = restrictSub U (mvskGradient M R μ lam (liftSub U x)) := rfl

/-- Coordinate evaluation for `mvskGradientSub`. -/
theorem mvskGradientSub_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (U : Finset (Fin n))
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) (i : U) :
    mvskGradientSub U M R μ lam x i =
      -(lam 0 * restrictSub U M i) +
        2 * lam 1 * ∫ ω, restrictSub U (R ω) i * ⟪restrictSub U (R ω), x⟫ ∂μ -
        3 * lam 2 * ∫ ω, restrictSub U (R ω) i * ⟪restrictSub U (R ω), x⟫ ^ 2 ∂μ +
        4 * lam 3 * ∫ ω, restrictSub U (R ω) i * ⟪restrictSub U (R ω), x⟫ ^ 3 ∂μ := by
  simp [mvskGradientSub, mvskGradient_apply, inner_liftSub_eq]

private lemma integrable_coord_mul_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ R ω i * ⟪R ω, z⟫) μ := by
  have hdom : Integrable (fun ω ↦ ‖z‖ * ‖R ω‖ ^ 2) μ :=
    (hR2.integrable_norm_pow (by decide)).const_mul _
  have h1 := (hR2.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω ↦ ⟪R ω, z⟫) μ := by
    have h0 := (hR2.continuousLinearMap_comp
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) z)).aestronglyMeasurable
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h0
  refine hdom.mono (h1.mul h2) (ae_of_all μ fun ω ↦ ?_)
  have hi : |R ω i| ≤ ‖R ω‖ := PiLp.norm_apply_le (R ω) i
  have hin : |⟪R ω, z⟫| ≤ ‖R ω‖ * ‖z‖ := abs_real_inner_le_norm (R ω) z
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
  calc |R ω i| * |⟪R ω, z⟫| ≤ ‖R ω‖ * (‖R ω‖ * ‖z‖) := by gcongr
    _ = ‖z‖ * ‖R ω‖ ^ 2 := by ring

private lemma hasGradientAt_quadratic_mvsk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl2 : lam 2 = 0) (hl3 : lam 3 = 0)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (scalarizedMvsk M R μ lam) (mvskGradient M R μ lam w) w := by
  have hf1 := ((hasGradientAt_meanObj M w).hasFDerivAt.const_mul (lam 0)).neg
  have hf2 := (hasGradientAt_momentObj_two hR2 w).hasFDerivAt.const_mul (lam 1)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf1.add hf2 using 1
  · ext y; simp [scalarizedMvsk_apply, hl2, hl3]
  · ext v
    simp only [FunLike.coe_neg, FunLike.coe_smul, add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mvskGradient_apply, hl2, hl3, zero_mul, mul_zero,
      sub_zero, add_zero]
    have hterm : ∀ i : Fin n,
        v.ofLp i * (-(lam 0 * M.ofLp i) + 2 * lam 1 * ∫ ω, (R ω).ofLp i * ⟪R ω, w⟫ ∂μ) =
          -(lam 0 * (v.ofLp i * M.ofLp i)) +
            lam 1 * (v.ofLp i * (2 * ∫ ω, (R ω).ofLp i * ⟪R ω, w⟫ ∂μ)) := fun i ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma convexOn_quadratic_mvsk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) :
    ConvexOn ℝ Set.univ (scalarizedMvsk M R μ lam) := by
  have h1 : ConvexOn ℝ Set.univ (fun w ↦ -(lam 0 * meanObj M w)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [meanObj_apply, inner_add_right, inner_smul_right, smul_eq_mul]; linarith
  convert h1.add ((convexOn_momentObj_two hR2).smul hl1) using 1
  ext w; simp [scalarizedMvsk_apply, hl2, hl3]

private lemma norm_mvskGradient_quadratic_sub_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖mvskGradient M R μ lam x - mvskGradient M R μ lam y‖ ≤
      (2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖x - y‖ := by
  let v := x - y
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ∫ ω, R ω i * ⟪R ω, v⟫ ∂μ
  have hdiff : mvskGradient M R μ lam x - mvskGradient M R μ lam y = (2 * lam 1) • u := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mvskGradient_apply, hl2, hl3,
      zero_mul, mul_zero, sub_zero, add_zero, u]
    have hsub : ∫ ω, R ω i * ⟪R ω, x⟫ ∂μ - ∫ ω, R ω i * ⟪R ω, y⟫ ∂μ =
        ∫ ω, R ω i * ⟪R ω, v⟫ ∂μ := by
      rw [← integral_sub (integrable_coord_mul_inner hR2 i x)
        (integrable_coord_mul_inner hR2 i y)]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      simp [v, inner_sub_right, mul_sub]
    rw [← hsub]; ring
  have hid : ∀ ω, ⟪R ω, v⟫ * ⟪R ω, u⟫ = ∑ i : Fin n, (R ω i * ⟪R ω, v⟫) * u i := fun ω ↦ by
    rw [PiLp.inner_apply (R ω) u]; simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hu_bound : ‖u‖ ≤ (∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖v‖ := by
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (norm_nonneg _)
    · have hu_pos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' hu0
      have hsq : ‖u‖ ^ 2 = ∫ ω, ⟪R ω, v⟫ * ⟪R ω, u⟫ ∂μ := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp_rw [RCLike.inner_apply, conj_trivial, hid,
          integral_finsetSum _ fun i _ ↦ (integrable_coord_mul_inner hR2 i v).mul_const _,
          integral_mul_const]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [u]
      have hint_uv : Integrable (fun ω ↦ ⟪R ω, v⟫ * ⟪R ω, u⟫) μ := by
        simp_rw [hid]
        exact integrable_finsetSum _ fun i _ ↦ (integrable_coord_mul_inner hR2 i v).mul_const _
      have hdom : Integrable (fun ω ↦ ‖R ω‖ ^ 2 * (‖v‖ * ‖u‖)) μ :=
        (hR2.integrable_norm_pow (by decide)).mul_const _
      have hcs : ∫ ω, ⟪R ω, v⟫ * ⟪R ω, u⟫ ∂μ ≤ (∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖v‖ * ‖u‖ := by
        calc ∫ ω, ⟪R ω, v⟫ * ⟪R ω, u⟫ ∂μ
            ≤ ∫ ω, ‖R ω‖ ^ 2 * (‖v‖ * ‖u‖) ∂μ := integral_mono hint_uv hdom fun ω ↦ by
              have hv := abs_real_inner_le_norm (R ω) v
              have hu := abs_real_inner_le_norm (R ω) u
              calc ⟪R ω, v⟫ * ⟪R ω, u⟫ ≤ |⟪R ω, v⟫| * |⟪R ω, u⟫| :=
                    (le_abs_self _).trans (by rw [abs_mul])
                _ ≤ (‖R ω‖ * ‖v‖) * (‖R ω‖ * ‖u‖) := by gcongr
                _ = ‖R ω‖ ^ 2 * (‖v‖ * ‖u‖) := by ring
          _ = (∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖v‖ * ‖u‖ := by rw [integral_mul_const, mul_assoc]
      rw [← hsq, sq] at hcs
      exact le_of_mul_le_mul_right hcs hu_pos
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 2 * lam 1 * ‖u‖ ≤ 2 * lam 1 * ((∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hu_bound (by positivity)
    _ = (2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖x - y‖ := by ring

/-- **Markowitz quadratic FISTA `O(1 / k^2)` theorem (`MVSK.tex:773-780`)**. -/
theorem scalarizedMvsk_quadratic_fista_rate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ S)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := 2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ + 1
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (by
      have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint])⟩
    let x := TauCeti.fistaX (mvskGradient M R μ lam) (MonotoneOperator.indicatorEReal S) γ
      TauCeti.nesterovWeight x₀
    x k ∈ S ∧
      scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  intro L γ x
  have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hL : 0 < L := by dsimp [L]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint]
  have hlip : ∀ u v : EuclideanSpace ℝ (Fin n),
      ‖mvskGradient M R μ lam u - mvskGradient M R μ lam v‖ ≤ L * ‖u - v‖ := fun u v ↦
    (norm_mvskGradient_quadratic_sub_le hR2 M hl1 hl2 hl3 u v).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  exact fista_indicator_rate_of_smooth_convex hS_closed hS_conv hS_ne hL
    (convexOn_quadratic_mvsk hR2 M hl1 hl2 hl3)
    (hasGradientAt_quadratic_mvsk hR2 M hl2 hl3) hlip x₀ hxStar hk

/-- FISTA `O(1 / k^2)` specialization for Markowitz quadratic MVSK on `portfolioSimplex n`. -/
theorem scalarizedMvsk_quadratic_fista_rate_portfolioSimplex {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) (x₀ : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ portfolioSimplex n)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := 2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ + 1
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (by
      have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint])⟩
    let x := TauCeti.fistaX (mvskGradient M R μ lam)
      (MonotoneOperator.indicatorEReal (portfolioSimplex n)) γ TauCeti.nesterovWeight x₀
    x k ∈ portfolioSimplex n ∧
      scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  scalarizedMvsk_quadratic_fista_rate hR2 M hl1 hl2 hl3
    (isCompact_portfolioSimplex n).isClosed (convex_portfolioSimplex n)
    (portfolioSimplex_nonempty_iff.mpr hn) x₀ hxStar hk

/-- FISTA `O(1 / k^2)` specialization for Markowitz quadratic MVSK on `portfolioCube n`. -/
theorem scalarizedMvsk_quadratic_fista_rate_portfolioCube {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) (x₀ : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ portfolioCube n)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := 2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ + 1
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (by
      have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint])⟩
    let x := TauCeti.fistaX (mvskGradient M R μ lam)
      (MonotoneOperator.indicatorEReal (portfolioCube n)) γ TauCeti.nesterovWeight x₀
    x k ∈ portfolioCube n ∧
      scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  scalarizedMvsk_quadratic_fista_rate hR2 M hl1 hl2 hl3
    (isCompact_portfolioCube n).isClosed (convex_portfolioCube n)
    (portfolioCube_nonempty n) x₀ hxStar hk

/-- FISTA `O(1 / k^2)` specialization for Markowitz quadratic MVSK on `subSimplex U`. -/
theorem scalarizedMvsk_quadratic_fista_rate_subSimplex {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {U : Finset (Fin n)} (hU : U.Nonempty) {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)}
    (hR2 : MemLp R 2 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) (x₀ : EuclideanSpace ℝ U)
    {xStar : EuclideanSpace ℝ U} (hxStar : xStar ∈ subSimplex U) {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := 2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ + 1
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (by
      have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint])⟩
    let x := TauCeti.fistaX (mvskGradientSub U M R μ lam)
      (MonotoneOperator.indicatorEReal (subSimplex U)) γ TauCeti.nesterovWeight x₀
    x k ∈ subSimplex U ∧
      scalarizedMvskSub U M R μ lam (x k) - scalarizedMvskSub U M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  intro L γ x
  have hint_nn : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hL : 0 < L := by dsimp [L]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint_nn]
  have hf_conv : ConvexOn ℝ Set.univ (scalarizedMvskSub U M R μ lam) := by
    have hcomp := (convexOn_quadratic_mvsk hR2 M hl1 hl2 hl3).comp_linearMap (liftSubLinear U)
    rw [Set.preimage_univ] at hcomp
    convert hcomp using 1
    ext w; exact (scalarizedMvsk_liftSub U M R μ lam w).symm
  have hf_grad : ∀ w, HasGradientAt (scalarizedMvskSub U M R μ lam)
      (mvskGradientSub U M R μ lam w) w := fun w ↦ by
    have heq_f : scalarizedMvskSub U M R μ lam =
        fun y ↦ scalarizedMvsk M R μ lam (liftSub U y) := funext fun y ↦
      (scalarizedMvsk_liftSub U M R μ lam y).symm
    rw [heq_f, hasGradientAt_iff_hasFDerivAt]
    have hL_fderiv : HasFDerivAt (liftSubLinear U : EuclideanSpace ℝ U →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) (LinearMap.toContinuousLinearMap (liftSubLinear U)) w :=
      (LinearMap.toContinuousLinearMap (liftSubLinear U)).hasFDerivAt
    convert (hasGradientAt_quadratic_mvsk hR2 M hl2 hl3 (liftSub U w)).hasFDerivAt.comp w
      hL_fderiv using 1
    · rfl
    · ext v
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        liftSubLinear_apply, InnerProductSpace.toDual_apply_apply]
      change ⟪mvskGradientSub U M R μ lam w, v⟫ =
        ⟪mvskGradient M R μ lam (liftSub U w), liftSub U v⟫
      rw [inner_liftSub_eq, mvskGradientSub_def]
  have hlip : ∀ u v : EuclideanSpace ℝ U,
      ‖mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v‖ ≤ L * ‖u - v‖ := by
    intro u v
    have hle : ‖mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v‖ ≤
        ‖mvskGradient M R μ lam (liftSub U u) - mvskGradient M R μ lam (liftSub U v)‖ := by
      have heq : mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v =
          restrictSub U (mvskGradient M R μ lam (liftSub U u) -
            mvskGradient M R μ lam (liftSub U v)) := by ext i; rfl
      rw [heq]; exact norm_restrictSub_le U _
    have hnorm_lift : ‖liftSub U u - liftSub U v‖ = ‖u - v‖ := by
      rw [← liftSubLinear_apply, ← liftSubLinear_apply, ← map_sub,
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, liftSubLinear_apply]
      rw [sum_liftSub_eq U (fun i ↦ ‖liftSub U (u - v) i‖ ^ 2)
        fun i hi ↦ by simp [liftSub_apply_notMem _ hi]]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    calc ‖mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v‖
        ≤ ‖mvskGradient M R μ lam (liftSub U u) - mvskGradient M R μ lam (liftSub U v)‖ := hle
      _ ≤ (2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖liftSub U u - liftSub U v‖ :=
          norm_mvskGradient_quadratic_sub_le hR2 M hl1 hl2 hl3 _ _
      _ ≤ L * ‖u - v‖ := by
          rw [hnorm_lift]
          exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
  exact fista_indicator_rate_of_smooth_convex (isClosed_subSimplex U) (convex_subSimplex U)
    (subSimplex_nonempty_iff.mpr hU) hL hf_conv hf_grad hlip x₀ hxStar hk

end QuadraticMvskFista

/-! ### 3. Euclidean Projection, Sparse Warm Starts, and Optimizer Sets -/

section ProjectionAndOptimizerSets

/-- Proximal projection operator onto `S` via
`proxGradStep 0 (MonotoneOperator.indicatorEReal S) 1 x` (`MVSK.tex:784`). -/
@[expose] noncomputable def fistaProjection {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (S : Set H) (x : H) : H :=
  TauCeti.proxGradStep 0 (MonotoneOperator.indicatorEReal S) 1 x

/-- Definitional equality for `fistaProjection`. -/
theorem fistaProjection_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Set H) (x : H) :
    fistaProjection S x = TauCeti.proxGradStep 0 (MonotoneOperator.indicatorEReal S) 1 x := rfl

/-- Characterization of `fistaProjection` as
`TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x`. -/
theorem fistaProjection_eq_proximalMap {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (S : Set H) (x : H) :
    fistaProjection S x = TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x :=
  TauCeti.proxGradStep_zero_grad (MonotoneOperator.indicatorEReal S) 1 x

/-- Feasibility `fistaProjection S x ∈ S` for closed convex nonempty `S`. -/
theorem fistaProjection_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) (x : H) : fistaProjection S x ∈ S := by
  rw [fistaProjection_eq_proximalMap, ← indicatorEReal_ne_top_iff]
  exact TauCeti.apply_proximalMap_ne_top (indicatorEReal_isProper hS_ne)
    (indicatorEReal_convex_epigraph hS_conv) (indicatorEReal_lowerSemicontinuous hS_closed)
    zero_lt_one x

/-- Nearest-point optimality `‖x - fistaProjection S x‖ ≤ ‖x - y‖` for `y ∈ S`. -/
theorem fistaProjection_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) (x : H) {y : H} (hy : y ∈ S) :
    ‖x - fistaProjection S x‖ ≤ ‖x - y‖ := by
  rw [fistaProjection_eq_proximalMap]
  have hineq := TauCeti.apply_proximalMap_add_add_le_apply_add (indicatorEReal_isProper hS_ne)
    (indicatorEReal_convex_epigraph hS_conv) (indicatorEReal_lowerSemicontinuous hS_closed)
    zero_lt_one x y
  have hp : TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x ∈ S := by
    rw [← fistaProjection_eq_proximalMap]; exact fistaProjection_mem hS_closed hS_conv hS_ne x
  rw [MonotoneOperator.indicatorEReal_of_mem hp, MonotoneOperator.indicatorEReal_of_mem hy,
    zero_add, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff, NNReal.coe_one] at hineq
  have hsq : ‖x - TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
    have : 0 ≤ ‖y - TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x‖ ^ 2 /
        (2 * (1 : ℝ)) := by positivity
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Unique characterization of `fistaProjection S x` (`MVSK.tex:784`). -/
theorem fistaProjection_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {x p : H} :
    p = fistaProjection S x ↔ p ∈ S ∧ ∀ y ∈ S, ‖x - p‖ ≤ ‖x - y‖ := by
  refine ⟨fun h ↦ h ▸ ⟨fistaProjection_mem hS_closed hS_conv hS_ne x,
    fun y hy ↦ fistaProjection_norm_le hS_closed hS_conv hS_ne x hy⟩, fun ⟨hp, hmin⟩ ↦ ?_⟩
  rw [fistaProjection_eq_proximalMap,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (indicatorEReal_isProper hS_ne)
      (indicatorEReal_convex_epigraph hS_conv) (indicatorEReal_lowerSemicontinuous hS_closed)
      zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff]
  refine ⟨edist_ne_top x p, fun z _ ↦ ?_⟩
  by_cases hz : z ∈ S
  · rw [MonotoneOperator.indicatorEReal_of_mem hp, MonotoneOperator.indicatorEReal_of_mem hz,
      zero_add, zero_add, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, EReal.coe_le_coe_iff,
      NNReal.coe_one, dist_eq_norm, dist_eq_norm]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmin z hz) 2
    linarith
  · rw [MonotoneOperator.indicatorEReal_of_notMem hz,
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top

/-- Support-pruned warm-start candidate set `W_{λ, k}` (`MVSK.tex:844`). -/
@[expose] noncomputable def sparseWarmStartCandidates {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ U : Finset (Fin n), U.card = k ∧ U ⊆ portfolioSupport w ∧
    v = liftSub U (fistaProjection (subSimplex U) (restrictSub U w))}

/-- Every candidate in `sparseWarmStartCandidates w k` (`1 ≤ k`) lies in
`sparseSimplexSet n (cardGtSets n k)`. -/
theorem sparseWarmStartCandidates_subset_sparseSimplexSet {n k : ℕ} (hk : 1 ≤ k)
    (w : EuclideanSpace ℝ (Fin n)) :
    sparseWarmStartCandidates w k ⊆ sparseSimplexSet n (cardGtSets n k) := by
  rintro v ⟨U, hcard, -, rfl⟩
  refine liftSub_mem_sparseSimplexSet_of_cFree (fun C hC hsub ↦ ?_)
    (fistaProjection_mem (isClosed_subSimplex U) (convex_subSimplex U)
      (subSimplex_nonempty_iff.mpr (Finset.card_pos.mp (by omega))) _)
  have := Finset.card_le_card hsub; simp only [mem_cardGtSets_iff] at hC; omega

/-- FISTA iterate trajectory on domain `S` for `scalarizedMvsk M R μ lam`. -/
@[expose] noncomputable def fistaMvskIter {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.fistaX (mvskGradient M R μ lam) (MonotoneOperator.indicatorEReal S) γ
    TauCeti.nesterovWeight x₀ k

/-- FISTA optimizer set over `lam ∈ stdSimplexSet 4` on feasible set `S`. -/
@[expose] noncomputable def fistaOptimizerSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (γ : (Fin 4 → ℝ) → ℝ≥0)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ lam ∈ Multiobjective.stdSimplexSet 4, w = fistaMvskIter M R μ lam S (γ lam) (x₀ lam) K}

/-- FISTA simplex optimizer set `W_Δ` (`\label{W_delta}`, `MVSK.tex:853`). -/
@[expose] noncomputable def fistaOptimizerSimplexSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  fistaOptimizerSet M R μ (portfolioSimplex n) γ x₀ K

/-- FISTA cube optimizer set `W_□` (`\label{W_delta}`, `MVSK.tex:854`). -/
@[expose] noncomputable def fistaOptimizerCubeSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  fistaOptimizerSet M R μ (portfolioCube n) γ x₀ K

/-- Sparse FISTA simplex optimizer set `W_{Δ, k}` (`MVSK.tex:862`). -/
@[expose] noncomputable def fistaOptimizerSparseSimplexSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w ∈ fistaOptimizerSimplexSet M R μ γ x₀ K | (portfolioSupport w).card ≤ k}

/-- Sparse FISTA cube optimizer set `W_{□, k}` (`MVSK.tex:863`). -/
@[expose] noncomputable def fistaOptimizerSparseCubeSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w ∈ fistaOptimizerCubeSet M R μ γ x₀ K | (portfolioSupport w).card ≤ k}

/-- Feasibility of `fistaOptimizerSet` (`1 ≤ K`). -/
theorem fistaOptimizerSet_subset {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {γ : (Fin 4 → ℝ) → ℝ≥0} (hγ : ∀ lam, 0 < γ lam)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K) :
    fistaOptimizerSet M R μ S γ x₀ K ⊆ S := by
  rintro w ⟨lam, -, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  exact indicatorEReal_ne_top_iff.mp
    (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq (indicatorEReal_isProper hS_ne)
      (indicatorEReal_lowerSemicontinuous hS_closed) (indicatorEReal_convex_epigraph hS_conv)
      (hγ lam) (TauCeti.isAcceleratedProxGradSeq_fista _ _ _
        TauCeti.isNesterovWeightSeq_nesterovWeight _) m)

/-- Feasibility `fistaOptimizerSimplexSet ⊆ portfolioSimplex n` (`0 < n`, `1 ≤ K`). -/
theorem fistaOptimizerSimplexSet_subset {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    {γ : (Fin 4 → ℝ) → ℝ≥0} (hγ : ∀ lam, 0 < γ lam)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K) :
    fistaOptimizerSimplexSet M R μ γ x₀ K ⊆ portfolioSimplex n :=
  fistaOptimizerSet_subset (isCompact_portfolioSimplex n).isClosed (convex_portfolioSimplex n)
    (portfolioSimplex_nonempty_iff.mpr hn) hγ x₀ hK

/-- Feasibility `fistaOptimizerCubeSet ⊆ portfolioCube n` (`1 ≤ K`). -/
theorem fistaOptimizerCubeSet_subset {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    {γ : (Fin 4 → ℝ) → ℝ≥0} (hγ : ∀ lam, 0 < γ lam)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K) :
    fistaOptimizerCubeSet M R μ γ x₀ K ⊆ portfolioCube n :=
  fistaOptimizerSet_subset (isCompact_portfolioCube n).isClosed (convex_portfolioCube n)
    (portfolioCube_nonempty n) hγ x₀ hK

/-- Feasibility `fistaOptimizerSparseSimplexSet ⊆ sparseSimplexSet n (cardGtSets n k)`. -/
theorem fistaOptimizerSparseSimplexSet_subset {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ω} {γ : (Fin 4 → ℝ) → ℝ≥0} (hγ : ∀ lam, 0 < γ lam)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K) (k : ℕ) :
    fistaOptimizerSparseSimplexSet M R μ γ x₀ K k ⊆ sparseSimplexSet n (cardGtSets n k) :=
  fun _ ⟨hw, hcard⟩ ↦ mem_sparseSet_cardGtSets_iff.mpr
    ⟨fistaOptimizerSimplexSet_subset hn hγ x₀ hK hw, hcard⟩

/-- Feasibility `fistaOptimizerSparseCubeSet ⊆ sparseCubeSet n (cardGtSets n k)`. -/
theorem fistaOptimizerSparseCubeSet_subset {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    {γ : (Fin 4 → ℝ) → ℝ≥0} (hγ : ∀ lam, 0 < γ lam)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K) (k : ℕ) :
    fistaOptimizerSparseCubeSet M R μ γ x₀ K k ⊆ sparseCubeSet n (cardGtSets n k) :=
  fun _ ⟨hw, hcard⟩ ↦ mem_sparseSet_cardGtSets_iff.mpr
    ⟨fistaOptimizerCubeSet_subset hγ x₀ hK hw, hcard⟩

/-- Lifting any `subSimplex U` FISTA iterate (`U.card = k`, `1 ≤ k`) stays in `sparseSimplexSet`
(`MVSK.tex:831-837`). -/
theorem fistaSubSimplex_mem_sparseSimplexSet {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (hk : 1 ≤ k) {U : Finset (Fin n)} (hU : U.card = k) (M : EuclideanSpace ℝ (Fin n))
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ) {γ : ℝ≥0}
    (hγ : 0 < γ) (x₀ : EuclideanSpace ℝ U) {K : ℕ} (hK : 1 ≤ K) :
    liftSub U (TauCeti.fistaX (mvskGradientSub U M R μ lam)
      (MonotoneOperator.indicatorEReal (subSimplex U)) γ TauCeti.nesterovWeight x₀ K) ∈
      sparseSimplexSet n (cardGtSets n k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : TauCeti.fistaX (mvskGradientSub U M R μ lam)
      (MonotoneOperator.indicatorEReal (subSimplex U)) γ
      TauCeti.nesterovWeight x₀ (m + 1) ∈ subSimplex U :=
    indicatorEReal_ne_top_iff.mp
      (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq
        (indicatorEReal_isProper (subSimplex_nonempty_iff.mpr hne))
        (indicatorEReal_lowerSemicontinuous (isClosed_subSimplex U))
        (indicatorEReal_convex_epigraph (convex_subSimplex U)) hγ
        (TauCeti.isAcceleratedProxGradSeq_fista _ _ _
          TauCeti.isNesterovWeightSeq_nesterovWeight _) m)
  refine liftSub_mem_sparseSimplexSet_of_cFree (fun C hC hsub ↦ ?_) hmem
  have := Finset.card_le_card hsub; simp only [mem_cardGtSets_iff] at hC; omega

end ProjectionAndOptimizerSets

end Papers.arxiv_2302_10573

end
