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

import TauCeti.Analysis.Convex.EffectiveDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Indicator FISTA Specialization (Global and Local-Ball Beck Theorem 10.34)

Formalization of the FISTA `O(1 / k^2)` rate statement in Section 4.1 (`MVSK.tex:772-780`)
of Andries Steenkamp, *Convex scalarizations of the mean-variance-skewness-kurtosis problem in
portfolio selection*, `arXiv:2302.10573v1`.

## Main declarations

- **Indicator bridges**: `indicatorEReal_ne_top_iff`, `indicatorEReal_isProper`,
  `indicatorEReal_lowerSemicontinuous`, `indicatorEReal_convex_epigraph`,
  `compositeObj_indicatorEReal_eq`.
- **Global Beck Theorem 10.34 FISTA specialization**:
  `fista_indicator_rate_of_smooth_convex`.
- **Local-ball Beck Theorem 10.34 FISTA specialization**:
  `fista_indicator_rate_of_smooth_convex_closedBall`, requiring convexity and Lipschitz
  continuity of `g = ∇f` only on `Metric.closedBall 0 (3 * r)` containing the bounded
  domain `S ⊆ Metric.closedBall 0 r`.

## Formalization Notes

`MVSK.tex:779` refers to `L_F` as the Lipschitz constant of `F_λ` rather than `∇ F_λ`, which is
stated directly via `hg_lip` on `g` in `fista_indicator_rate_of_smooth_convex` and
`fista_indicator_rate_of_smooth_convex_closedBall`.
-/

public section

namespace Papers.arxiv_2302_10573

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Indicator Function and Beck–Teboulle FISTA `O(1 / k^2)` Specialization -/

section FistaIndicatorRate

/-- Membership equivalence `MonotoneOperator.indicatorEReal S x ≠ ⊤ ↔ x ∈ S`. -/
theorem indicatorEReal_ne_top_iff {H : Type*} {S : Set H} {x : H} :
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

private lemma inner_grad_le_of_convexOn_hasGradientAt_on {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : Set H} (hB : Convex ℝ B) {f : H → ℝ}
    {g : H → H} (hf_conv : ConvexOn ℝ B f) (hf_grad : ∀ x ∈ B, HasGradientAt f (g x) x)
    {y z : H} (hy : y ∈ B) (hz : z ∈ B) : f y + ⟪g y, z - y⟫ ≤ f z := by
  let φ : ℝ → ℝ := fun t ↦ f (y + t • (z - y))
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • (z - y)) (z - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
  have hφ : HasDerivAt φ ⟪g y, z - y⟫ 0 := by
    have hd := (hf_grad y hy).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hd
  have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g y, z - y⟫) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hφ.hasDerivWithinAt
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, slope φ 0 t ≤ f z - f y := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : y + t • (z - y) = (1 - t) • y + t • z := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hconv := hf_conv.2 hy hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hφt : φ t ≤ (1 - t) * f y + t * f z := by
      simpa only [φ, hcomb, smul_eq_mul] using hconv
    rw [slope_def_field, show φ 0 = f y by simp [φ], sub_zero, div_le_iff₀ ht.1]
    linarith
  have _ := hB
  linarith [le_of_tendsto hslope hev]

private lemma apply_le_add_inner_add_div_norm_sq_on {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : Set H} (hB : Convex ℝ B) {f : H → ℝ}
    {g : H → H} {L : ℝ} (hf : ∀ x ∈ B, HasGradientAt f (g x) x)
    (hg : ∀ x ∈ B, ∀ y ∈ B, ‖g x - g y‖ ≤ L * ‖x - y‖)
    {x y : H} (hx : x ∈ B) (hy : y ∈ B) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let Q : ℝ → ℝ := fun t ↦ f x + t * ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (k := ℝ) x y t ∈ B := fun t ht ↦ by
    have hcomb : AffineMap.lineMap (k := ℝ) x y t = (1 - t) • x + t • y := by
      rw [AffineMap.lineMap_apply_module, sub_smul, one_smul]
    rw [hcomb]
    exact hB hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ AffineMap.lineMap (k := ℝ) x y s) (y - x) t :=
    fun t ↦ by
      have heq : (fun s : ℝ ↦ AffineMap.lineMap (k := ℝ) x y s) = fun s ↦ s • (y - x) + x := by
        ext s; exact AffineMap.lineMap_apply_module' x y s
      rw [heq]
      simpa using ((hasDerivAt_id t).smul_const (y - x)).add_const x
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ t :=
    fun t ht ↦ by
      have hfderiv : HasFDerivAt f (innerSL ℝ (g (AffineMap.lineMap (k := ℝ) x y t)))
          (AffineMap.lineMap (k := ℝ) x y t) := by
        convert (hf _ (hmem t ht)).hasFDerivAt using 1
        ext v; simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
      have hd := hfderiv.comp_hasDerivAt t (hline t)
      simpa [φ, innerSL_apply_apply] using hd
  have hQ : ∀ t : ℝ, HasDerivAt Q (⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪g x, y - x⟫; rw [one_mul] at hid
    have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
      HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
    have hcm := (hss.div_const (2 : ℝ)).const_mul (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ ≤ ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (g (AffineMap.lineMap (k := ℝ) x y t) - g x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip := hg (AffineMap.lineMap (k := ℝ) x y t) (hmem t ⟨ht.1, ht.2.le⟩) x hx
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    have hmul : ‖g (AffineMap.lineMap (k := ℝ) x y t) - g x‖ * ‖y - x‖ ≤
        L * ‖y - x‖ ^ 2 * t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
      nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [φ, Q])
    (fun t _ ↦ (hQ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hQ t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hQ1 : Q 1 = f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by simp [Q]; ring
  rwa [hφ1, hQ1] at hle

private lemma two_mul_compositeObj_proxGradStep_sub_le_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {γ : ℝ≥0} {L : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ) (hγL : (γ : ℝ) * L ≤ 1)
    {x z : H} (hz : ψ z ≠ ⊤)
    (hsmooth : f (TauCeti.proxGradStep g ψ γ x) ≤
      f x + ⟪g x, TauCeti.proxGradStep g ψ γ x - x⟫ +
        L / 2 * ‖TauCeti.proxGradStep g ψ γ x - x‖ ^ 2)
    (hconv_pt : f x + ⟪g x, z - x⟫ ≤ f z) :
    2 * (γ : ℝ) * (TauCeti.compositeObj f ψ (TauCeti.proxGradStep g ψ γ x) -
        TauCeti.compositeObj f ψ z) ≤
      ‖x - z‖ ^ 2 - ‖TauCeti.proxGradStep g ψ γ x - z‖ ^ 2 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set xPlus := TauCeti.proxGradStep g ψ γ x
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (TauCeti.gradMapping_sub_mem_subdifferential g hψ hlsc hconv hγ x) hz
  rw [innerₗ_apply_apply, TauCeti.gradMapping_of_pos g ψ hγ x, inner_sub_right,
    real_inner_smul_right] at hsub
  change (ψ xPlus).toReal + ((γ : ℝ)⁻¹ * ⟪z - xPlus, x - xPlus⟫ - ⟪z - xPlus, g x⟫) ≤
    (ψ z).toReal at hsub
  have hcomm1 : ⟪z - xPlus, x - xPlus⟫ = ⟪x - xPlus, z - xPlus⟫ := real_inner_comm _ _
  have hcomm2 : ⟪z - xPlus, g x⟫ = ⟪g x, z - xPlus⟫ := real_inner_comm _ _
  rw [hcomm1, hcomm2] at hsub
  have hinner_g : ⟪g x, xPlus - x⟫ - ⟪g x, z - x⟫ + ⟪g x, z - xPlus⟫ = 0 := by
    rw [← inner_sub_right, ← inner_add_right,
      show (xPlus - x) - (z - x) + (z - xPlus) = (0 : H) by abel, inner_zero_right]
  have hthree : 2 * ⟪x - xPlus, z - xPlus⟫ =
      ‖xPlus - x‖ ^ 2 + ‖xPlus - z‖ ^ 2 - ‖x - z‖ ^ 2 := by
    have h1 : x - z = (x - xPlus) - (z - xPlus) := by abel
    have hexp := norm_sub_sq_real (x - xPlus) (z - xPlus)
    rw [← h1, norm_sub_rev x xPlus, norm_sub_rev z xPlus] at hexp; linarith
  have hsum : TauCeti.compositeObj f ψ xPlus - TauCeti.compositeObj f ψ z ≤
      -(γ : ℝ)⁻¹ * ⟪x - xPlus, z - xPlus⟫ + L / 2 * ‖xPlus - x‖ ^ 2 := by
    simp only [TauCeti.compositeObj_def]; linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * γ)
  have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'
  have hrhs : 2 * (γ : ℝ) * (-(γ : ℝ)⁻¹ * ⟪x - xPlus, z - xPlus⟫ + L / 2 * ‖xPlus - x‖ ^ 2) =
      ‖x - z‖ ^ 2 - ‖xPlus - z‖ ^ 2 - (1 - (γ : ℝ) * L) * ‖xPlus - x‖ ^ 2 := by
    rw [show ⟪x - xPlus, z - xPlus⟫ =
      (‖xPlus - x‖ ^ 2 + ‖xPlus - z‖ ^ 2 - ‖x - z‖ ^ 2) / 2 by linarith]
    field_simp; ring
  rw [hrhs] at hmul
  linarith [mul_nonneg (sub_nonneg.2 hγL) (sq_nonneg ‖xPlus - x‖)]

/-- **Local-ball FISTA `O(1 / k^2)` specialization (Beck Theorem 10.34, `MVSK.tex:773-780`)**:
requires convexity and Lipschitz continuity of `g = ∇f` only on `Metric.closedBall 0 (3 * r)`
containing the bounded feasible domain `S ⊆ Metric.closedBall 0 r`. -/
theorem fista_indicator_rate_of_smooth_convex_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty) {r : ℝ}
    (hS_sub : S ⊆ Metric.closedBall (0 : H) r) {f : H → ℝ} {g : H → H} {L : ℝ} (hL : 0 < L)
    (hf_conv : ConvexOn ℝ (Metric.closedBall (0 : H) (3 * r)) f)
    (hf_grad : ∀ x ∈ Metric.closedBall (0 : H) (3 * r), HasGradientAt f (g x) x)
    (hg_lip : ∀ x ∈ Metric.closedBall (0 : H) (3 * r),
      ∀ y ∈ Metric.closedBall (0 : H) (3 * r), ‖g x - g y‖ ≤ L * ‖x - y‖)
    {x₀ : H} (hx₀ : x₀ ∈ S) {xStar : H} (hxStar : xStar ∈ S) {k : ℕ} (hk : 1 ≤ k) :
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
    let x := TauCeti.fistaX g (MonotoneOperator.indicatorEReal S) γ TauCeti.nesterovWeight x₀
    x k ∈ S ∧ f (x k) - f xStar ≤ 2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  intro γ x
  let ψ := MonotoneOperator.indicatorEReal S
  let y := TauCeti.fistaY g ψ γ TauCeti.nesterovWeight x₀
  let t := TauCeti.nesterovWeight
  have hγ : 0 < γ := NNReal.coe_pos.mp (inv_pos.mpr hL)
  have hγL : (γ : ℝ) * L ≤ 1 := by change L⁻¹ * L ≤ 1; rw [inv_mul_cancel₀ hL.ne']
  have hψ := indicatorEReal_isProper hS_ne
  have hlsc := indicatorEReal_lowerSemicontinuous hS_closed
  have hconv := indicatorEReal_convex_epigraph hS_conv
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista g ψ γ
    TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  have hr_nn : 0 ≤ r := by
    obtain ⟨s, hs⟩ := hS_ne
    have hs_mem := hS_sub hs
    rw [Metric.mem_closedBall, dist_zero_right] at hs_mem
    exact (norm_nonneg s).trans hs_mem
  let B : Set H := Metric.closedBall (0 : H) (3 * r)
  have hB_conv : Convex ℝ B := convex_closedBall (0 : H) (3 * r)
  have hS_B : S ⊆ B := fun w hw ↦ by
    have hw_r := hS_sub hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw_r ⊢
    linarith
  have hx_mem : ∀ m : ℕ, x m ∈ S := fun m ↦ by
    rcases m with _ | m
    · exact hx₀
    · exact indicatorEReal_ne_top_iff.mp
        (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hγ htraj m)
  have hx_norm : ∀ m : ℕ, ‖x m‖ ≤ r := fun m ↦ by
    have hm := hS_sub (hx_mem m)
    rwa [Metric.mem_closedBall, dist_zero_right] at hm
  have hy_mem : ∀ m : ℕ, y m ∈ B := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases m with _ | m
    · dsimp only [y]; rw [htraj.y_zero]; linarith [hx_norm 0]
    · dsimp only [y]; rw [htraj.y_succ m]
      have htm1 : 0 ≤ t m - 1 := sub_nonneg.mpr (TauCeti.one_le_nesterovWeight m)
      have htm_lt : t m < t (m + 1) := TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self m)
      have htm1_pos : 0 < t (m + 1) := TauCeti.nesterovWeight_pos (m + 1)
      have hcoef_nn : 0 ≤ (t m - 1) / t (m + 1) := div_nonneg htm1 htm1_pos.le
      have hcoef_le : (t m - 1) / t (m + 1) ≤ 1 := (div_le_one htm1_pos).mpr (by linarith)
      have hsub_norm : ‖x (m + 1) - x m‖ ≤ 2 * r :=
        (norm_sub_le (x (m + 1)) (x m)).trans (by linarith [hx_norm (m + 1), hx_norm m])
      calc ‖x (m + 1) + ((t m - 1) / t (m + 1)) • (x (m + 1) - x m)‖
          ≤ ‖x (m + 1)‖ + ‖((t m - 1) / t (m + 1)) • (x (m + 1) - x m)‖ := norm_add_le _ _
        _ = ‖x (m + 1)‖ + |(t m - 1) / t (m + 1)| * ‖x (m + 1) - x m‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ = ‖x (m + 1)‖ + ((t m - 1) / t (m + 1)) * ‖x (m + 1) - x m‖ := by
            rw [abs_of_nonneg hcoef_nn]
        _ ≤ r + 1 * (2 * r) := by
            gcongr; exact hx_norm (m + 1)
        _ = 3 * r := by ring
  have hsmooth_on : ∀ u ∈ B, ∀ v ∈ B, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2 :=
    fun u hu v hv ↦ apply_le_add_inner_add_div_norm_sq_on hB_conv hf_grad hg_lip hu hv
  have hconv_on : ∀ u ∈ B, ∀ v ∈ B, f u + ⟪g u, v - u⟫ ≤ f v := fun u hu v hv ↦
    inner_grad_le_of_convexOn_hasGradientAt_on hB_conv hf_conv hf_grad hu hv
  have hlyap1 : TauCeti.nesterovLyapunov f ψ γ x t xStar 1 ≤ ‖x₀ - xStar‖ ^ 2 := by
    have ht0 : t 0 = 1 := htraj.weights.zero_eq
    have hx0_eq : TauCeti.fistaX g ψ γ TauCeti.nesterovWeight x₀ 0 = x₀ := rfl
    dsimp only [x, y]
    rw [TauCeti.nesterovLyapunov_succ, ht0, one_pow, mul_one,
      TauCeti.nesterovAnchor_one ht0, htraj.x_succ 0, htraj.y_zero, hx0_eq]
    have hstep := two_mul_compositeObj_proxGradStep_sub_le_point hψ hlsc hconv hγ hγL
      (indicatorEReal_ne_top_iff.mpr hxStar)
      (hsmooth_on x₀ (hS_B hx₀) _
        (hS_B (by rw [← hx0_eq, ← htraj.y_zero, ← htraj.x_succ 0]; exact hx_mem 1)))
      (hconv_on x₀ (hS_B hx₀) xStar (hS_B hxStar))
    linarith
  have hlyap_step : ∀ m : ℕ,
      TauCeti.nesterovLyapunov f ψ γ x t xStar (m + 2) ≤
        TauCeti.nesterovLyapunov f ψ γ x t xStar (m + 1) := fun m ↦ by
    have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
    set tk := t (m + 1)
    have htk_pos : 0 < tk := htraj.weights.pos (m + 1)
    have htk_ne : tk ≠ 0 := htk_pos.ne'
    have ha_nn : 0 ≤ 1 - tk⁻¹ := sub_nonneg.2 (htraj.weights.inv_le_one (m + 1))
    have hb_nn : 0 ≤ tk⁻¹ := inv_nonneg.2 htk_pos.le
    have hab : (1 - tk⁻¹) + tk⁻¹ = 1 := sub_add_cancel 1 tk⁻¹
    have hxk_S : x (m + 1) ∈ S := hx_mem (m + 1)
    set wk := (1 - tk⁻¹) • x (m + 1) + tk⁻¹ • xStar
    have hwk_S : wk ∈ S := hS_conv hxk_S hxStar ha_nn hb_nn hab
    have hwk_dom : ψ wk ≠ ⊤ := indicatorEReal_ne_top_iff.mpr hwk_S
    have hF_wk : TauCeti.compositeObj f ψ wk ≤
        (1 - tk⁻¹) * TauCeti.compositeObj f ψ (x (m + 1)) +
          tk⁻¹ * TauCeti.compositeObj f ψ xStar := by
      rw [compositeObj_indicatorEReal_eq f hwk_S, compositeObj_indicatorEReal_eq f hxk_S,
        compositeObj_indicatorEReal_eq f hxStar]
      simpa only [smul_eq_mul] using hf_conv.2 (hS_B hxk_S) (hS_B hxStar) ha_nn hb_nn hab
    have hy_scale : y (m + 1) - wk = tk⁻¹ • (TauCeti.nesterovAnchor x t (m + 1) - xStar) := by
      have hsmul : tk • (y (m + 1) - wk) = TauCeti.nesterovAnchor x t (m + 1) - xStar := by
        rw [smul_sub, TauCeti.smul_y_succ_eq_add_nesterovAnchor htraj m]
        simp only [wk, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk_ne, one_smul]
        abel
      rw [← hsmul, inv_smul_smul₀ htk_ne]
    have hx_scale : x (m + 2) - wk = tk⁻¹ • (TauCeti.nesterovAnchor x t (m + 2) - xStar) := by
      have hsmul : tk • (x (m + 2) - wk) = TauCeti.nesterovAnchor x t (m + 2) - xStar := by
        rw [TauCeti.nesterovAnchor_succ x t (m + 1)]
        change tk • (x (m + 2) - ((1 - tk⁻¹) • x (m + 1) + tk⁻¹ • xStar)) =
          x (m + 1) + tk • (x (m + 2) - x (m + 1)) - xStar
        rw [smul_sub, smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk_ne]
        module
      rw [← hsmul, inv_smul_smul₀ htk_ne]
    have hx2_B : TauCeti.proxGradStep g ψ γ (y (m + 1)) ∈ B := by
      rw [← htraj.x_succ (m + 1)]; exact hS_B (hx_mem (m + 2))
    have hprox := two_mul_compositeObj_proxGradStep_sub_le_point hψ hlsc hconv hγ hγL hwk_dom
      (hsmooth_on (y (m + 1)) (hy_mem (m + 1)) _ hx2_B)
      (hconv_on (y (m + 1)) (hy_mem (m + 1)) wk (hS_B hwk_S))
    rw [← htraj.x_succ (m + 1), hy_scale, hx_scale, norm_smul, norm_smul,
      Real.norm_of_nonneg hb_nn, mul_pow, mul_pow] at hprox
    have hmul_prox := mul_le_mul_of_nonneg_left hprox (sq_nonneg tk)
    have hrhs_prox : tk ^ 2 * ((tk⁻¹ ^ 2 * ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖ ^ 2) -
        (tk⁻¹ ^ 2 * ‖TauCeti.nesterovAnchor x t (m + 2) - xStar‖ ^ 2)) =
        ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖ ^ 2 -
          ‖TauCeti.nesterovAnchor x t (m + 2) - xStar‖ ^ 2 := by
      field_simp
    rw [hrhs_prox] at hmul_prox
    have hF_scaled : tk ^ 2 * TauCeti.compositeObj f ψ wk ≤
        (tk ^ 2 - tk) * TauCeti.compositeObj f ψ (x (m + 1)) +
          tk * TauCeti.compositeObj f ψ xStar := by
      have hm := mul_le_mul_of_nonneg_left hF_wk (sq_nonneg tk)
      have hid : tk ^ 2 * ((1 - tk⁻¹) * TauCeti.compositeObj f ψ (x (m + 1)) +
            tk⁻¹ * TauCeti.compositeObj f ψ xStar) =
          (tk ^ 2 - tk) * TauCeti.compositeObj f ψ (x (m + 1)) +
            tk * TauCeti.compositeObj f ψ xStar := by
        field_simp
      rwa [hid] at hm
    have hlin_F := mul_le_mul_of_nonneg_left hF_scaled (by positivity : (0 : ℝ) ≤ 2 * γ)
    have hdec :
        2 * (γ : ℝ) * tk ^ 2 *
            (TauCeti.compositeObj f ψ (x (m + 2)) - TauCeti.compositeObj f ψ xStar) +
          ‖TauCeti.nesterovAnchor x t (m + 2) - xStar‖ ^ 2 ≤
        2 * (γ : ℝ) * (tk ^ 2 - tk) *
            (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) +
          ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖ ^ 2 := by
      linarith
    have hsq_eq : tk ^ 2 - tk = t m ^ 2 := TauCeti.nesterovWeight_sq_sub m
    rw [TauCeti.nesterovLyapunov_succ, TauCeti.nesterovLyapunov_succ]
    change 2 * (γ : ℝ) * tk ^ 2 *
          (TauCeti.compositeObj f ψ (x (m + 2)) - TauCeti.compositeObj f ψ xStar) +
        ‖TauCeti.nesterovAnchor x t (m + 2) - xStar‖ ^ 2 ≤
      2 * (γ : ℝ) * t m ^ 2 *
          (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) +
        ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖ ^ 2
    rw [← hsq_eq]
    exact hdec
  have hlyap_le : ∀ m : ℕ, TauCeti.nesterovLyapunov f ψ γ x t xStar (m + 1) ≤ ‖x₀ - xStar‖ ^ 2 := by
    intro m
    induction m with
    | zero => exact hlyap1
    | succ m ih => exact (hlyap_step m).trans ih
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨hx_mem (m + 1), ?_⟩
  have hbound := hlyap_le m
  rw [TauCeti.nesterovLyapunov_succ, compositeObj_indicatorEReal_eq f (hx_mem (m + 1)),
    compositeObj_indicatorEReal_eq f hxStar] at hbound
  have hdrop : 2 * (γ : ℝ) * t m ^ 2 * (f (x (m + 1)) - f xStar) ≤ ‖x₀ - xStar‖ ^ 2 := by
    linarith [sq_nonneg ‖TauCeti.nesterovAnchor x t (m + 1) - xStar‖]
  have ht_lb : ((↑(m + 1) : ℝ) + 1) / 2 ≤ t m := by
    have h := TauCeti.half_add_two_le_nesterovWeight m
    push_cast at h ⊢
    linarith
  have hpos_half : 0 < ((↑(m + 1) : ℝ) + 1) / 2 := by positivity
  have ht_sq_lb : (((↑(m + 1) : ℝ) + 1) / 2) ^ 2 ≤ t m ^ 2 :=
    sq_le_sq' (by linarith) ht_lb
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have htm_pos : 0 < t m := TauCeti.nesterovWeight_pos m
  have hden_pos : 0 < 2 * (γ : ℝ) * t m ^ 2 := by positivity
  have h1 : f (x (m + 1)) - f xStar ≤ ‖x₀ - xStar‖ ^ 2 / (2 * (γ : ℝ) * t m ^ 2) :=
    (le_div_iff₀ hden_pos).mpr (by linarith)
  have h2 : ‖x₀ - xStar‖ ^ 2 / (2 * (γ : ℝ) * t m ^ 2) ≤
      ‖x₀ - xStar‖ ^ 2 / (2 * (γ : ℝ) * (((↑(m + 1) : ℝ) + 1) / 2) ^ 2) := by
    gcongr
  have h3 : ‖x₀ - xStar‖ ^ 2 / (2 * (γ : ℝ) * (((↑(m + 1) : ℝ) + 1) / 2) ^ 2) =
      2 * L * ‖x₀ - xStar‖ ^ 2 / ((↑(m + 1) : ℝ) + 1) ^ 2 := by
    change ‖x₀ - xStar‖ ^ 2 / (2 * L⁻¹ * (((↑(m + 1) : ℝ) + 1) / 2) ^ 2) =
      2 * L * ‖x₀ - xStar‖ ^ 2 / ((↑(m + 1) : ℝ) + 1) ^ 2
    field_simp [hL.ne']
  exact (h1.trans h2).trans_eq h3

end FistaIndicatorRate

end Papers.arxiv_2302_10573

end
