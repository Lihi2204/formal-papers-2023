module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v4),
   https://arxiv.org/abs/2307.02059v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.SqueezeOps
public import PaperLib.Analysis.Gabor.ShortTimeFourier

/-!
# Phase-Space Wigner Representation and Unitary Channel Covariance

Phase-space Wigner representation on `TraceClassEnd CVHilbert` for `arXiv:2307.02059v4`:

* Displaced parity operator `parityDisplaced x p = D̂(α) Π̂ D̂(α)†` at `α = (x + i p) / √2`, Wigner
  function `wignerOp ρ x p = (1/π) Tr(ρ D̂(α) Π̂ D̂(α)†)`, complex-coordinate `wignerOpℂ`, and dual
  operator Wigner symbol `wignerDual G x p`.
* Uniform phase-space bound `norm_wignerOp_le`, equivalence on rank-one operators with
  `main.tex:113` Eq. `(7)` (`wignerOp_traceClassRankOne`) and Gabor STFT
  (`wignerOp_traceClassRankOne_eq_stft`), joint continuity `continuous_wignerOp`, adjoint /
  reality identities, and negativity of the first Fock state `|1⟩⟨1|` at the origin
  (`wignerOp_hermite_one_origin`).
* Phase-space covariance under `displaceChannel` (repaired `main.tex:145`, Eq. `(14)`),
  `realSqueezeChannel` (repaired `main.tex:153`, Eq. `(16)`), `parityChannel`, and `rotChannel`
  (including quarter-turns `±π/2`).

## Main declarations

* `Papers.arxiv_2307_02059.parityDisplaced`, `wignerOp`, `wignerOpℂ`, `wignerDual`
* `Papers.arxiv_2307_02059.wignerOp_traceClassRankOne`, `wignerOp_traceClassRankOne_eq_stft`
* `Papers.arxiv_2307_02059.continuous_wignerOp`, `wignerOp_hermite_one_origin`
* `Papers.arxiv_2307_02059.wignerOpℂ_displaceChannel`, `wignerOp_realSqueezeChannel`
* `Papers.arxiv_2307_02059.wignerOp_parityChannel`, `wignerOpℂ_rotChannel`

## Source correspondence

* `sec:frame` (`main.tex:113–120`, Eqs. `(7)–(8)`): `wignerOp`, `wignerOpℂ`, `wignerDual`,
  `wignerOp_traceClassRankOne`, `wignerDual_traceClassRankOne`.
* `sec:frame` (`main.tex:145, 153`, Eqs. `(14)`, `(16)`): `wignerOpℂ_displaceChannel`,
  `wignerOp_displaceChannel`, `wignerOp_realSqueezeChannel`.
* `sec:squeezing-noise-real` (`main.tex:473, 512`, Eqs. `(64)`, `(70)`): `wignerOpℂ_rotChannel`,
  `wignerOp_rotHalf_eq`, `wignerOp_rotNegHalf_eq`.

## Formalization Notes

* `main.tex:145` Eq. `(14)` (`eq:T_D`) writes `W_{𝒟(α')[ρ]}(α) = W_ρ(α + α')`; the faithful
  covariance proven in `wignerOpℂ_displaceChannel` is `W_ρ(α - α')`.
* `main.tex:153` Eq. `(16)` (`eq:T_S-real`) writes `W_{𝒮(γ)[ρ]}(x, p) = W_ρ(e^{-γ} x, e^γ p)`; the
  faithful scaling proven in `wignerOp_realSqueezeChannel` is `W_ρ(e^γ x, e^{-γ} p)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap SchwartzMap TauCeti
open Compat
open scoped ENNReal FourierTransform InnerProductSpace Real

/-! ### Displaced parity and Wigner functional -/

/-- Displaced parity unitary `D̂(α) Π̂ D̂(α)†` on `CVHilbert` at `α = phaseCoord x p`. -/
def parityDisplaced (x p : ℝ) : CVHilbert ≃ₗᵢ[ℂ] CVHilbert :=
  (displaceOp (phaseCoord x p)).symm.trans (parityOp.trans (displaceOp (phaseCoord x p)))

theorem parityDisplaced_def (x p : ℝ) :
    parityDisplaced x p =
      (displaceOp (phaseCoord x p)).symm.trans (parityOp.trans (displaceOp (phaseCoord x p))) :=
  parityDisplaced.eq_1 x p

@[simp]
theorem parityDisplaced_apply (x p : ℝ) (ψ : CVHilbert) :
    parityDisplaced x p ψ =
      displaceOp (phaseCoord x p) (parityOp ((displaceOp (phaseCoord x p)).symm ψ)) := by
  rw [parityDisplaced_def]
  rfl

@[simp]
theorem parityDisplaced_symm (x p : ℝ) : (parityDisplaced x p).symm = parityDisplaced x p := by
  ext ψ
  simp [parityDisplaced_def]

@[simp]
theorem parityDisplaced_zero_zero : parityDisplaced 0 0 = parityOp := by
  ext ψ
  simp [parityDisplaced_def]
  rfl

theorem parityDisplaced_eq_displaceOp_two_mul_parityOp (x p : ℝ) (ψ : CVHilbert) :
    parityDisplaced x p ψ = displaceOp (phaseCoord (2 * x) (2 * p)) (parityOp ψ) := by
  rw [parityDisplaced_apply, displaceOp_symm]
  have hswap : parityOp (displaceOp (-phaseCoord x p) ψ) =
      displaceOp (phaseCoord x p) (parityOp ψ) := by
    have h := parityOp_displaceOp_parityOp (-phaseCoord x p) (parityOp ψ)
    rwa [parityOp_parityOp, neg_neg] at h
  rw [hswap]
  have h2 : phaseCoord (2 * x) (2 * p) = phaseCoord x p + phaseCoord x p := by
    rw [← phaseCoord_add]
    ring_nf
  rw [h2, displaceOp_add]
  simp only [phaseCoord_re, phaseCoord_im]
  have hzero : (x / Real.sqrt 2 * (p / Real.sqrt 2) -
      p / Real.sqrt 2 * (x / Real.sqrt 2) : ℝ) = 0 := by ring
  rw [hzero]
  simp

theorem coeFn_parityDisplaced (x p : ℝ) (ψ : CVHilbert) :
    (⇑(parityDisplaced x p ψ) : ℝ → ℂ) =ᵐ[volume] fun t ↦
      Complex.exp (2 * Complex.I * ((p * (t - x) : ℝ) : ℂ)) * ψ (2 * x - t) := by
  have hq := (measurePreserving_sub_right (volume : Measure ℝ) (2 * x)).quasiMeasurePreserving
  filter_upwards [coeFn_displaceOp (phaseCoord (2 * x) (2 * p)) (parityOp ψ),
    hq.ae_eq_comp (coeFn_parityOp ψ)] with t h1 h2
  rw [parityDisplaced_eq_displaceOp_two_mul_parityOp, h1]
  have hre : Real.sqrt 2 * (phaseCoord (2 * x) (2 * p)).re = 2 * x := by
    rw [phaseCoord_re]
    field_simp [(Real.sqrt_pos.2 zero_lt_two).ne']
  have him : Real.sqrt 2 * (phaseCoord (2 * x) (2 * p)).im = 2 * p := by
    rw [phaseCoord_im]
    field_simp [(Real.sqrt_pos.2 zero_lt_two).ne']
  have hreim : (phaseCoord (2 * x) (2 * p)).re * (phaseCoord (2 * x) (2 * p)).im =
      2 * (x * p) := by
    rw [phaseCoord_re, phaseCoord_im]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc
      2 * x / Real.sqrt 2 * (2 * p / Real.sqrt 2)
        = (4 / (Real.sqrt 2 * Real.sqrt 2)) * (x * p) := by ring
      _ = 2 * (x * p) := by rw [hsq]; norm_num
  simp only [Function.comp_apply] at h2
  rw [hre, him, hreim, h2, neg_sub]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Wigner quasi-probability function `W_ρ(x, p) = (1 / π) Tr(ρ D̂(α) Π̂ D̂(α)†)` on
`TraceClassEnd CVHilbert` (Sec. 2.3, `main.tex:113`, Eq. `(7)`). -/
def wignerOp (ρ : TraceClassEnd CVHilbert) (x p : ℝ) : ℂ :=
  ((Real.pi : ℂ)⁻¹) *
    traceClassTraceCLM ℂ CVHilbert (TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p)) ρ)

theorem wignerOp_def (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp ρ x p = ((Real.pi : ℂ)⁻¹) *
      traceClassTraceCLM ℂ CVHilbert (TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p)) ρ) :=
  wignerOp.eq_1 ρ x p

/-- Complex-coordinate Wigner function `W_ρ(α)` matching `α = (x + i p) / √2` (`main.tex:115`).
-/
def wignerOpℂ (ρ : TraceClassEnd CVHilbert) (α : ℂ) : ℂ :=
  wignerOp ρ (Real.sqrt 2 * α.re) (Real.sqrt 2 * α.im)

theorem wignerOpℂ_def (ρ : TraceClassEnd CVHilbert) (α : ℂ) :
    wignerOpℂ ρ α = wignerOp ρ (Real.sqrt 2 * α.re) (Real.sqrt 2 * α.im) :=
  wignerOpℂ.eq_1 ρ α

@[simp]
theorem wignerOpℂ_phaseCoord (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOpℂ ρ (phaseCoord x p) = wignerOp ρ x p := by
  rw [wignerOpℂ_def, phaseCoord_re, phaseCoord_im]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
  rw [mul_div_cancel₀ x hs, mul_div_cancel₀ p hs]

theorem wignerOp_phaseCoord (ρ : TraceClassEnd CVHilbert) (α : ℂ) :
    wignerOp ρ (Real.sqrt 2 * α.re) (Real.sqrt 2 * α.im) = wignerOpℂ ρ α :=
  (wignerOpℂ_def ρ α).symm

/-- Dual Wigner symbol `W^G(x, p)` of a trace-class operator `G`
(Sec. 2.3, `main.tex:119`, Eq. `(8)`). -/
def wignerDual (G : TraceClassEnd CVHilbert) (x p : ℝ) : ℂ :=
  (2 * Real.pi : ℂ) * wignerOp G x p

theorem wignerDual_def (G : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerDual G x p = (2 * Real.pi : ℂ) * wignerOp G x p :=
  wignerDual.eq_1 G x p

@[simp]
theorem wignerOp_zero (x p : ℝ) : wignerOp 0 x p = 0 := by
  simp [wignerOp_def]

@[simp]
theorem wignerOp_add (ρ σ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (ρ + σ) x p = wignerOp ρ x p + wignerOp σ x p := by
  simp only [wignerOp_def, map_add, mul_add]

@[simp]
theorem wignerOp_sub (ρ σ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (ρ - σ) x p = wignerOp ρ x p - wignerOp σ x p := by
  simp only [wignerOp_def, map_sub, mul_sub]

@[simp]
theorem wignerOp_smul (c : ℂ) (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (c • ρ) x p = c * wignerOp ρ x p := by
  simp only [wignerOp_def, map_smul, smul_eq_mul]
  ring

@[simp]
theorem wignerOpℂ_add (ρ σ : TraceClassEnd CVHilbert) (α : ℂ) :
    wignerOpℂ (ρ + σ) α = wignerOpℂ ρ α + wignerOpℂ σ α := by
  simp [wignerOpℂ_def]

@[simp]
theorem wignerOpℂ_smul (c : ℂ) (ρ : TraceClassEnd CVHilbert) (α : ℂ) :
    wignerOpℂ (c • ρ) α = c * wignerOpℂ ρ α := by
  simp [wignerOpℂ_def]

@[simp]
theorem wignerDual_add (G₁ G₂ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerDual (G₁ + G₂) x p = wignerDual G₁ x p + wignerDual G₂ x p := by
  simp [wignerDual_def, mul_add]

@[simp]
theorem wignerDual_smul (c : ℂ) (G : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerDual (c • G) x p = c * wignerDual G x p := by
  simp [wignerDual_def]
  ring

/-- Uniform phase-space bound `‖W_ρ(x, p)‖ ≤ π⁻¹ ‖ρ‖₁`. -/
theorem norm_wignerOp_le (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    ‖wignerOp ρ x p‖ ≤ Real.pi⁻¹ * ‖ρ‖ := by
  rw [wignerOp_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  have h1 : ‖traceClassTraceCLM ℂ CVHilbert
      (TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p)) ρ)‖ ≤
      ‖traceClassTraceCLM ℂ CVHilbert‖ *
        ‖TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p)) ρ‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have htr : ‖traceClassTraceCLM ℂ CVHilbert‖ ≤ 1 := TauCeti.norm_traceClassTraceCLM_le
  have heq_norm : ‖equivToCLM (parityDisplaced x p)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by simp
  have hm : ‖TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p)) ρ‖ ≤ ‖ρ‖ := by
    calc
      ‖TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p)) ρ‖
          ≤ ‖TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p))‖ * ‖ρ‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖equivToCLM (parityDisplaced x p)‖ * ‖ρ‖ := by
            gcongr
            exact TauCeti.norm_mulLeftCLM_le _
      _ ≤ 1 * ‖ρ‖ := by gcongr
      _ = ‖ρ‖ := one_mul _
  exact h1.trans ((mul_le_mul_of_nonneg_right htr (norm_nonneg _)).trans (by simpa using hm))

/-! ### Rank-one Wigner integral, STFT representation, and continuity -/

private lemma mulLeftCLM_rankOne (A : CVHilbert →L[ℂ] CVHilbert) (ψ φ : CVHilbert) :
    TauCeti.mulLeftCLM A (traceClassRankOne ψ φ) = traceClassRankOne (A ψ) φ := by
  apply OperatorGauge.Carrier.ext
  rw [TauCeti.toContinuousLinearMap_mulLeftCLM, TauCeti.toContinuousLinearMap_traceClassRankOne,
    TauCeti.toContinuousLinearMap_traceClassRankOne]
  ext x
  simp [InnerProductSpace.rankOne_apply]

theorem wignerOp_traceClassRankOne_eq_inner (ψ φ : CVHilbert) (x p : ℝ) :
    wignerOp (traceClassRankOne ψ φ) x p =
      ((Real.pi : ℂ)⁻¹) * ⟪φ, parityDisplaced x p ψ⟫_ℂ := by
  rw [wignerOp_def, mulLeftCLM_rankOne, equivToCLM_apply,
    TauCeti.traceClassTraceCLM_traceClassRankOne]

/-- Exact Gabor STFT expression for rank-one Wigner functions. -/
theorem wignerOp_traceClassRankOne_eq_stft (ψ φ : CVHilbert) (x p : ℝ) :
    wignerOp (traceClassRankOne ψ φ) x p =
      ((Real.pi : ℂ)⁻¹) * Complex.exp (Complex.I * ((2 * x * p : ℝ) : ℂ)) *
        Gabor.stft φ (parityOp ψ) (-2 * x) (-p / Real.pi) := by
  rw [wignerOp_traceClassRankOne_eq_inner, parityDisplaced_eq_displaceOp_two_mul_parityOp]
  have hadj : ⟪φ, displaceOp (phaseCoord (2 * x) (2 * p)) (parityOp ψ)⟫_ℂ =
      ⟪(displaceOp (phaseCoord (2 * x) (2 * p))).symm φ, parityOp ψ⟫_ℂ := by
    have h := (displaceOp (phaseCoord (2 * x) (2 * p))).inner_map_map
      ((displaceOp (phaseCoord (2 * x) (2 * p))).symm φ) (parityOp ψ)
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  rw [hadj, displaceOp_symm, displaceOp_eq_smul_gaborTimeFreqShiftLp, inner_smul_left]
  have h1 : Real.sqrt 2 * (-phaseCoord (2 * x) (2 * p)).re = -2 * x := by
    rw [Complex.neg_re, phaseCoord_re]
    field_simp [(Real.sqrt_pos.2 zero_lt_two).ne']
  have h2 : Real.sqrt 2 / (2 * Real.pi) * (-phaseCoord (2 * x) (2 * p)).im = -p / Real.pi := by
    rw [Complex.neg_im, phaseCoord_im]
    field_simp [(Real.sqrt_pos.2 zero_lt_two).ne', Real.pi_ne_zero]
  have h3 : (-phaseCoord (2 * x) (2 * p)).re * (-phaseCoord (2 * x) (2 * p)).im = 2 * x * p := by
    rw [Complex.neg_re, Complex.neg_im, phaseCoord_re, phaseCoord_im, neg_mul_neg]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc
      2 * x / Real.sqrt 2 * (2 * p / Real.sqrt 2)
        = (4 / (Real.sqrt 2 * Real.sqrt 2)) * (x * p) := by ring
      _ = 2 * x * p := by rw [hsq]; ring
  rw [h1, h2, h3, ← Gabor.stft_apply, starRingEnd_apply, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  ring

/-- Rank-one Wigner integral identity (Sec. 2.3, `main.tex:113`, Eq. `(7)`):
`W_{|ψ⟩⟨φ|}(x, p) = (2π)⁻¹ ∫ dy e^{-i p y} ψ(x + y/2) star(φ(x - y/2))`. -/
theorem wignerOp_traceClassRankOne (ψ φ : CVHilbert) (x p : ℝ) :
    wignerOp (traceClassRankOne ψ φ) x p =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ y : ℝ,
        Complex.exp (-Complex.I * ((p * y : ℝ) : ℂ)) *
          (ψ : ℝ → ℂ) (x + y / 2) * star ((φ : ℝ → ℂ) (x - y / 2)) := by
  rw [wignerOp_traceClassRankOne_eq_inner, L2.inner_def]
  have hint_eq : ∫ t : ℝ, ⟪(φ : ℝ → ℂ) t, (⇑(parityDisplaced x p ψ) : ℝ → ℂ) t⟫_ℂ =
      ∫ t : ℝ, Complex.exp (2 * Complex.I * ((p * (t - x) : ℝ) : ℂ)) *
        (ψ : ℝ → ℂ) (2 * x - t) * star ((φ : ℝ → ℂ) t) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_parityDisplaced x p ψ] with t ht
    rw [ht, RCLike.inner_apply, starRingEnd_apply]
  rw [hint_eq]
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (2 * Complex.I * ((p * (t - x) : ℝ) : ℂ)) *
      (ψ : ℝ → ℂ) (2 * x - t) * star ((φ : ℝ → ℂ) t)
  change ((Real.pi : ℂ)⁻¹) * ∫ t : ℝ, g t = _
  have hsub : ∫ t : ℝ, g (x - t) = ∫ t : ℝ, g t :=
    MeasureTheory.integral_sub_left_eq_self g volume x
  have hhalf : ∫ y : ℝ, g (x - (1 / 2 : ℝ) * y) = 2 * ∫ t : ℝ, g (x - t) := by
    rw [MeasureTheory.Measure.integral_comp_mul_left (fun t : ℝ ↦ g (x - t)) (1 / 2 : ℝ)]
    have hnorm : |(1 / 2 : ℝ)⁻¹| = 2 := by norm_num
    rw [hnorm, Complex.real_smul]
    push_cast
    rfl
  have hcomb : ∫ t : ℝ, g t = (2 : ℂ)⁻¹ * ∫ y : ℝ, g (x - (1 / 2 : ℝ) * y) := by
    rw [hhalf, hsub, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
  rw [hcomb, ← mul_assoc]
  have hc : ((Real.pi : ℂ)⁻¹) * (2 : ℂ)⁻¹ = ((2 * Real.pi : ℂ)⁻¹) := by
    rw [mul_inv, mul_comm]
  rw [hc]
  congr 1
  refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
  simp only [g]
  have hx1 : (x - 1 / 2 * y) - x = -(y / 2) := by ring
  have hx2 : 2 * x - (x - 1 / 2 * y) = x + y / 2 := by ring
  have hx3 : x - 1 / 2 * y = x - y / 2 := by ring
  rw [hx1, hx2, hx3]
  have hexp :
      Complex.exp (2 * Complex.I * ((p * -(y / 2) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((p * y : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [hexp]

/-- Dual Wigner integral identity on rank-one operators (Sec. 2.3, `main.tex:119`, Eq. `(8)`):
`W^{|ψ⟩⟨φ|}(x, p) = ∫ dy e^{i p y} ψ(x - y/2) star(φ(x + y/2))`. -/
theorem wignerDual_traceClassRankOne (ψ φ : CVHilbert) (x p : ℝ) :
    wignerDual (traceClassRankOne ψ φ) x p = ∫ y : ℝ,
      Complex.exp (Complex.I * ((p * y : ℝ) : ℂ)) *
        (ψ : ℝ → ℂ) (x - y / 2) * star ((φ : ℝ → ℂ) (x + y / 2)) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [wignerDual_def, wignerOp_traceClassRankOne, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
  have hneg := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp (-Complex.I * ((p * y : ℝ) : ℂ)) *
      (ψ : ℝ → ℂ) (x + y / 2) * star ((φ : ℝ → ℂ) (x - y / 2))) (-1 : ℝ)
  have hnorm : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  rw [hnorm, one_smul] at hneg
  rw [← hneg]
  refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
  dsimp only
  have h0 : -1 * y = -y := by ring
  have h1 : x + -y / 2 = x - y / 2 := by ring
  have h2 : x - -y / 2 = x + y / 2 := by ring
  rw [h0, h1, h2]
  have hexp :
      Complex.exp (-Complex.I * ((p * -y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((p * y : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [hexp]

private lemma continuous_parityDisplaced_apply (ψ : CVHilbert) :
    Continuous (fun q : ℝ × ℝ ↦ parityDisplaced q.1 q.2 ψ) := by
  have heq : (fun q : ℝ × ℝ ↦ parityDisplaced q.1 q.2 ψ) =
      fun q : ℝ × ℝ ↦ displaceOp (phaseCoord (2 * q.1) (2 * q.2)) (parityOp ψ) := by
    funext q
    exact parityDisplaced_eq_displaceOp_two_mul_parityOp q.1 q.2 ψ
  rw [heq]
  have hc_eq : (fun q : ℝ × ℝ ↦ phaseCoord (2 * q.1) (2 * q.2)) =
      fun q : ℝ × ℝ ↦
        (((2 * q.1 : ℝ) : ℂ) + Complex.I * ((2 * q.2 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ) := by
    funext q
    apply Complex.ext <;>
      simp [phaseCoord_re, phaseCoord_im, Complex.add_re, Complex.add_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im]
  have hc : Continuous (fun q : ℝ × ℝ ↦ phaseCoord (2 * q.1) (2 * q.2)) := by
    rw [hc_eq]
    fun_prop
  exact (continuous_displaceOp (parityOp ψ)).comp hc

/-- Joint phase-space continuity `(x, p) ↦ W_ρ(x, p)` for every `ρ : TraceClassEnd CVHilbert`. -/
theorem continuous_wignerOp (ρ : TraceClassEnd CVHilbert) :
    Continuous (fun q : ℝ × ℝ ↦ wignerOp ρ q.1 q.2) := by
  obtain ⟨y, u, _, hhas⟩ := exists_hasSum_traceClassRankOne ρ
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hpi : 0 < Real.pi := Real.pi_pos
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n))
      atTop (𝓝 ρ) := hhas.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (Real.pi * ε / 3) (by positivity)
  let σ : TraceClassEnd CVHilbert := ∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)
  have hσ_dist : ‖ρ - σ‖ < Real.pi * ε / 3 := by
    simpa [σ, dist_eq_norm, norm_sub_rev] using hN N le_rfl
  have hcont_σ : Continuous (fun q : ℝ × ℝ ↦ wignerOp σ q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ wignerOp σ q.1 q.2) =
        fun q : ℝ × ℝ ↦
          ∑ n ∈ Finset.range N, wignerOp (traceClassRankOne (y n) (u n)) q.1 q.2 := by
      funext q
      simp only [σ]
      induction Finset.range N using Finset.induction with
      | empty => simp
      | @insert k s hk ih => simp [Finset.sum_insert hk, ih]
    rw [heq]
    induction Finset.range N using Finset.induction with
    | empty => simpa using continuous_const
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      have hterm :
          Continuous (fun q : ℝ × ℝ ↦ wignerOp (traceClassRankOne (y k) (u k)) q.1 q.2) := by
        have heq2 : (fun q : ℝ × ℝ ↦ wignerOp (traceClassRankOne (y k) (u k)) q.1 q.2) =
            fun q : ℝ × ℝ ↦ ((Real.pi : ℂ)⁻¹) * ⟪u k, parityDisplaced q.1 q.2 (y k)⟫_ℂ := by
          funext q
          exact wignerOp_traceClassRankOne_eq_inner (y k) (u k) q.1 q.2
        rw [heq2]
        exact continuous_const.mul
          (continuous_const.inner (continuous_parityDisplaced_apply (y k)))
      exact hterm.add ih
  have hq_ev := Metric.tendsto_nhds.mp (hcont_σ.continuousAt.tendsto (x := q₀)) (ε / 3)
    (by positivity)
  filter_upwards [hq_ev] with q hq
  have h1 : ‖wignerOp ρ q.1 q.2 - wignerOp σ q.1 q.2‖ < ε / 3 := by
    rw [← wignerOp_sub]
    calc
      ‖wignerOp (ρ - σ) q.1 q.2‖ ≤ Real.pi⁻¹ * ‖ρ - σ‖ := norm_wignerOp_le (ρ - σ) q.1 q.2
      _ < Real.pi⁻¹ * (Real.pi * ε / 3) := by gcongr
      _ = ε / 3 := by field_simp [Real.pi_ne_zero]
  have h2 : ‖wignerOp σ q₀.1 q₀.2 - wignerOp ρ q₀.1 q₀.2‖ < ε / 3 := by
    rw [norm_sub_rev, ← wignerOp_sub]
    calc
      ‖wignerOp (ρ - σ) q₀.1 q₀.2‖ ≤ Real.pi⁻¹ * ‖ρ - σ‖ := norm_wignerOp_le (ρ - σ) q₀.1 q₀.2
      _ < Real.pi⁻¹ * (Real.pi * ε / 3) := by gcongr
      _ = ε / 3 := by field_simp [Real.pi_ne_zero]
  have h3 : ‖wignerOp σ q.1 q.2 - wignerOp σ q₀.1 q₀.2‖ < ε / 3 := by
    simpa [dist_eq_norm] using hq
  rw [dist_eq_norm]
  calc
    ‖wignerOp ρ q.1 q.2 - wignerOp ρ q₀.1 q₀.2‖
        = ‖(wignerOp ρ q.1 q.2 - wignerOp σ q.1 q.2) +
            ((wignerOp σ q.1 q.2 - wignerOp σ q₀.1 q₀.2) +
              (wignerOp σ q₀.1 q₀.2 - wignerOp ρ q₀.1 q₀.2))‖ := by
          congr 1; abel
    _ ≤ ‖wignerOp ρ q.1 q.2 - wignerOp σ q.1 q.2‖ +
          (‖wignerOp σ q.1 q.2 - wignerOp σ q₀.1 q₀.2‖ +
            ‖wignerOp σ q₀.1 q₀.2 - wignerOp ρ q₀.1 q₀.2‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

private lemma adjoint_parityDisplaced (x p : ℝ) :
    ContinuousLinearMap.adjoint (equivToCLM (parityDisplaced x p)) =
      equivToCLM (parityDisplaced x p) := by
  rw [adjoint_equivToCLM, parityDisplaced_symm]

/-- Adjoint identity `W_{ρ†}(x, p) = star (W_ρ(x, p))`. -/
theorem wignerOp_traceClassAdjointLIE (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (TauCeti.traceClassAdjointLIE ρ) x p = star (wignerOp ρ x p) := by
  rw [wignerOp_def, wignerOp_def]
  have hmul : TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p))
      (TauCeti.traceClassAdjointLIE ρ) =
      TauCeti.traceClassAdjointLIE
        (TauCeti.mulRightCLM (equivToCLM (parityDisplaced x p)) ρ) := by
    apply OperatorGauge.Carrier.ext
    rw [TauCeti.toContinuousLinearMap_mulLeftCLM,
      TauCeti.toContinuousLinearMap_traceClassAdjointLIE,
      TauCeti.toContinuousLinearMap_traceClassAdjointLIE,
      TauCeti.toContinuousLinearMap_mulRightCLM, ContinuousLinearMap.adjoint_comp,
      adjoint_parityDisplaced]
  rw [hmul, TauCeti.traceClassTraceCLM_adjoint, TauCeti.traceClassTraceCLM_mulLeft_eq_mulRight]
  simp

theorem wignerOp_im_eq_zero_of_isSelfAdjoint {ρ : TraceClassEnd CVHilbert}
    (hsa : TauCeti.traceClassAdjointLIE ρ = ρ) (x p : ℝ) :
    (wignerOp ρ x p).im = 0 := by
  have h := congrArg Complex.im (wignerOp_traceClassAdjointLIE ρ x p)
  rw [hsa, Complex.star_def, Complex.conj_im] at h
  linarith

theorem wignerOp_im_eq_zero_of_isTraceClassPositive {ρ : TraceClassEnd CVHilbert}
    (hρ : IsTraceClassPositive ρ) (x p : ℝ) :
    (wignerOp ρ x p).im = 0 := by
  refine wignerOp_im_eq_zero_of_isSelfAdjoint ?_ x p
  apply OperatorGauge.Carrier.ext
  rw [TauCeti.toContinuousLinearMap_traceClassAdjointLIE]
  have hpos := TauCeti.isTraceClassPositive_iff.1 hρ
  exact hpos.isSelfAdjoint.adjoint_eq

/-- Non-positivity witness: the first Fock state `|1⟩⟨1|` attains
`W_{|1⟩⟨1|}(0, 0) = -π⁻¹ < 0`. -/
theorem wignerOp_hermite_one_origin :
    wignerOp (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 1)
      (TauCeti.hermiteFunctionLp ℂ 1)) 0 0 = -((Real.pi : ℂ)⁻¹) := by
  rw [wignerOp_traceClassRankOne_eq_inner, parityDisplaced_zero_zero, parityOp_hermiteFunctionLp,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  have hnorm : ‖TauCeti.hermiteFunctionLp ℂ 1‖ = 1 := by
    rw [← TauCeti.coe_hermiteHilbertBasis]
    exact (TauCeti.hermiteHilbertBasis ℂ).orthonormal.1 1
  rw [hnorm]
  norm_num

/-! ### Unitary channel covariance (repaired Eq. `(14)` and Eq. `(16)`) -/

private lemma wignerOp_unitaryConjOfEquiv (U : CVHilbert ≃ₗᵢ[ℂ] CVHilbert)
    (ρ : TraceClassEnd CVHilbert) {x p x' p' : ℝ}
    (hconj : ∀ ψ : CVHilbert, U.symm (parityDisplaced x p (U ψ)) = parityDisplaced x' p' ψ) :
    wignerOp (unitaryConjOfEquiv U ρ) x p = wignerOp ρ x' p' := by
  rw [wignerOp_def, wignerOp_def]
  congr 1
  have htr := TauCeti.traceClassTraceCLM_unitaryConjCLM_of_mem_unitary
    (equivToCLM_mem_unitary U.symm)
    (TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p)) (unitaryConjOfEquiv U ρ))
  rw [← htr]
  congr 1
  apply OperatorGauge.Carrier.ext
  rw [TauCeti.toContinuousLinearMap_unitaryConjCLM, TauCeti.toContinuousLinearMap_mulLeftCLM,
    TauCeti.toContinuousLinearMap_mulLeftCLM, unitaryConjOfEquiv_def,
    TauCeti.toContinuousLinearMap_unitaryConjCLM]
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, adjoint_equivToCLM, equivToCLM_apply,
    LinearIsometryEquiv.symm_symm, hconj, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Repaired Eq. `(14)` (`main.tex:145`, `eq:T_D`): displacement shifts Wigner phase-space
coordinates by `-α'`, `W_{𝒟(α')[ρ]}(α) = W_ρ(α - α')`. -/
theorem wignerOpℂ_displaceChannel (α' : ℂ) (ρ : TraceClassEnd CVHilbert) (α : ℂ) :
    wignerOpℂ (displaceChannel α' ρ) α = wignerOpℂ ρ (α - α') := by
  rw [wignerOpℂ_def, wignerOpℂ_def, displaceChannel_def]
  refine wignerOp_unitaryConjOfEquiv (displaceOp α') ρ fun ψ ↦ ?_
  have hph1 : phaseCoord (Real.sqrt 2 * α.re) (Real.sqrt 2 * α.im) = α := by
    apply Complex.ext <;> [rw [phaseCoord_re]; rw [phaseCoord_im]] <;>
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 zero_lt_two).ne'
  have hph2 : phaseCoord (Real.sqrt 2 * (α - α').re) (Real.sqrt 2 * (α - α').im) = α - α' := by
    apply Complex.ext <;> [rw [phaseCoord_re]; rw [phaseCoord_im]] <;>
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 zero_lt_two).ne'
  rw [parityDisplaced_apply, parityDisplaced_apply, hph1, hph2, displaceOp_symm, displaceOp_symm,
    displaceOp_symm]
  have hL : displaceOp (-α') (displaceOp α (parityOp (displaceOp (-α) (displaceOp α' ψ)))) =
      Complex.exp (-Complex.I * ((-α').re * α.im - (-α').im * α.re : ℝ)) •
        displaceOp (-α' + α) (parityOp (displaceOp (-α) (displaceOp α' ψ))) := by
    have h := displaceOp_add (-α') α (parityOp (displaceOp (-α) (displaceOp α' ψ)))
    have h' := congrArg
      (Complex.exp (-Complex.I * ((-α').re * α.im - (-α').im * α.re : ℝ)) • ·) h
    rw [smul_smul, ← Complex.exp_add] at h'
    have hz : -Complex.I * ((-α').re * α.im - (-α').im * α.re : ℝ) +
        Complex.I * ((-α').re * α.im - (-α').im * α.re : ℝ) = 0 := by ring
    rw [hz, Complex.exp_zero, one_smul] at h'
    exact h'.symm
  have hR : displaceOp (-α) (displaceOp α' ψ) =
      Complex.exp (-Complex.I * ((-α).re * α'.im - (-α).im * α'.re : ℝ)) •
        displaceOp (-α + α') ψ := by
    have h := displaceOp_add (-α) α' ψ
    have h' := congrArg
      (Complex.exp (-Complex.I * ((-α).re * α'.im - (-α).im * α'.re : ℝ)) • ·) h
    rw [smul_smul, ← Complex.exp_add] at h'
    have hz : -Complex.I * ((-α).re * α'.im - (-α).im * α'.re : ℝ) +
        Complex.I * ((-α).re * α'.im - (-α).im * α'.re : ℝ) = 0 := by ring
    rw [hz, Complex.exp_zero, one_smul] at h'
    exact h'.symm
  rw [hL, hR, map_smul, map_smul, smul_smul, ← Complex.exp_add]
  have hsum : -Complex.I * ((-α').re * α.im - (-α').im * α.re : ℝ) +
      -Complex.I * ((-α).re * α'.im - (-α).im * α'.re : ℝ) = 0 := by
    simp only [Complex.neg_re, Complex.neg_im]
    push_cast
    ring
  rw [hsum, Complex.exp_zero, one_smul, show -α' + α = α - α' by ring,
    show -α + α' = -(α - α') by ring]

/-- Real-coordinate form of repaired Eq. `(14)` (`main.tex:145`):
`W_{𝒟(phaseCoord x' p')[ρ]}(x, p) = W_ρ(x - x', p - p')`. -/
theorem wignerOp_displaceChannel (x' p' : ℝ) (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (displaceChannel (phaseCoord x' p') ρ) x p = wignerOp ρ (x - x') (p - p') := by
  rw [← wignerOpℂ_phaseCoord, wignerOpℂ_displaceChannel, sub_eq_add_neg, ← phaseCoord_neg,
    ← phaseCoord_add, wignerOpℂ_phaseCoord]
  simp only [← sub_eq_add_neg]

/-- Repaired Eq. `(16)` (`main.tex:153`, `eq:T_S-real`): real squeezing scales phase-space
coordinates as `W_{𝒮(γ)[ρ]}(x, p) = W_ρ(e^γ x, e^{-γ} p)`. -/
theorem wignerOp_realSqueezeChannel (γ : ℝ) (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (realSqueezeChannel γ ρ) x p = wignerOp ρ (Real.exp γ * x) (Real.exp (-γ) * p) := by
  rw [realSqueezeChannel_def]
  refine wignerOp_unitaryConjOfEquiv (realSqueezeOp γ) ρ fun ψ ↦ ?_
  rw [parityDisplaced_apply, parityDisplaced_apply, realSqueezeOp_symm]
  have h1 : realSqueezeOp (-γ) (displaceOp (phaseCoord x p)
      (parityOp ((displaceOp (phaseCoord x p)).symm (realSqueezeOp γ ψ)))) =
      realSqueezeOp (-γ) (displaceOp (phaseCoord x p)
        (realSqueezeOp γ (parityOp ((realSqueezeOp (-γ))
          ((displaceOp (phaseCoord x p)).symm (realSqueezeOp γ ψ)))))) := by
    rw [parityOp_realSqueezeOp_comm (-γ), ← realSqueezeOp_add, add_neg_cancel,
      realSqueezeOp_zero]
    rfl
  have hsym : ∀ φ : CVHilbert, realSqueezeOp γ φ = (realSqueezeOp (-γ)).symm φ := fun φ ↦ by
    simp
  rw [h1]
  simp_rw [hsym]
  rw [realSqueezeOp_conj_displaceOp, displaceOp_symm, realSqueezeOp_conj_displaceOp, neg_neg]
  have hcoord :
      (Real.exp γ * (phaseCoord x p).re : ℝ) +
          Complex.I * (Real.exp (-γ) * (phaseCoord x p).im : ℝ) =
        phaseCoord (Real.exp γ * x) (Real.exp (-γ) * p) := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      phaseCoord_re, phaseCoord_im] <;> ring
  have hcoord_neg :
      (Real.exp γ * (-phaseCoord x p).re : ℝ) +
          Complex.I * (Real.exp (-γ) * (-phaseCoord x p).im : ℝ) =
        -phaseCoord (Real.exp γ * x) (Real.exp (-γ) * p) := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, phaseCoord_re, phaseCoord_im] <;> ring
  rw [hcoord, hcoord_neg, ← displaceOp_symm]

/-- Parity channel reflects both phase-space quadratures: `W_{Π[ρ]}(x, p) = W_ρ(-x, -p)`. -/
theorem wignerOp_parityChannel (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (parityChannel ρ) x p = wignerOp ρ (-x) (-p) := by
  rw [parityChannel_def]
  refine wignerOp_unitaryConjOfEquiv parityOp ρ fun ψ ↦ ?_
  rw [parityDisplaced_apply, parityDisplaced_apply, parityOp_symm, displaceOp_symm,
    ← parityOp_parityOp ((displaceOp (-phaseCoord x p)) (parityOp ψ)),
    parityOp_displaceOp_parityOp, parityOp_displaceOp_parityOp, neg_neg, phaseCoord_neg,
    displaceOp_symm, neg_neg]

private lemma parityOp_phaseRotationOp_comm (θ : ℝ) (ψ : CVHilbert) :
    parityOp (phaseRotationOp θ ψ) = phaseRotationOp θ (parityOp ψ) := by
  refine (TauCeti.hermiteHilbertBasis ℂ).repr.injective ?_
  ext n
  have hL : ⟪TauCeti.hermiteFunctionLp ℂ n, parityOp (phaseRotationOp θ ψ)⟫_ℂ =
      ⟪parityOp (TauCeti.hermiteFunctionLp ℂ n), phaseRotationOp θ ψ⟫_ℂ := by
    have h := parityOp.inner_map_map (parityOp (TauCeti.hermiteFunctionLp ℂ n))
      (phaseRotationOp θ ψ)
    rwa [parityOp_parityOp] at h
  have hR : ⟪TauCeti.hermiteFunctionLp ℂ n, phaseRotationOp θ (parityOp ψ)⟫_ℂ =
      ⟪(phaseRotationOp θ).symm (TauCeti.hermiteFunctionLp ℂ n), parityOp ψ⟫_ℂ := by
    have h := (phaseRotationOp θ).inner_map_map
      ((phaseRotationOp θ).symm (TauCeti.hermiteFunctionLp ℂ n)) (parityOp ψ)
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  have hL2 : ⟪TauCeti.hermiteFunctionLp ℂ n, phaseRotationOp θ ψ⟫_ℂ =
      ⟪(phaseRotationOp θ).symm (TauCeti.hermiteFunctionLp ℂ n), ψ⟫_ℂ := by
    have h := (phaseRotationOp θ).inner_map_map
      ((phaseRotationOp θ).symm (TauCeti.hermiteFunctionLp ℂ n)) ψ
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  have hR2 : ⟪TauCeti.hermiteFunctionLp ℂ n, parityOp ψ⟫_ℂ =
      ⟪parityOp (TauCeti.hermiteFunctionLp ℂ n), ψ⟫_ℂ := by
    have h := parityOp.inner_map_map (parityOp (TauCeti.hermiteFunctionLp ℂ n)) ψ
    rwa [parityOp_parityOp] at h
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    TauCeti.coe_hermiteHilbertBasis, hL, hR, parityOp_hermiteFunctionLp, inner_smul_left, hL2,
    phaseRotationOp_symm, phaseRotationOp_hermiteFunctionLp, inner_smul_left, inner_smul_left,
    hR2, parityOp_hermiteFunctionLp, inner_smul_left, mul_left_comm]

/-- Phase-rotation covariance: `W_{ℛ_θ[ρ]}(α) = W_ρ(e^{iθ} α)`. -/
theorem wignerOpℂ_rotChannel (θ : ℝ) (ρ : TraceClassEnd CVHilbert) (α : ℂ) :
    wignerOpℂ (rotChannel θ ρ) α = wignerOpℂ ρ (Complex.exp (Complex.I * (θ : ℂ)) * α) := by
  rw [wignerOpℂ_def, wignerOpℂ_def, rotChannel_def]
  refine wignerOp_unitaryConjOfEquiv (phaseRotationOp θ) ρ fun ψ ↦ ?_
  have hph1 : phaseCoord (Real.sqrt 2 * α.re) (Real.sqrt 2 * α.im) = α := by
    apply Complex.ext <;> [rw [phaseCoord_re]; rw [phaseCoord_im]] <;>
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 zero_lt_two).ne'
  have hph2 : phaseCoord (Real.sqrt 2 * (Complex.exp (Complex.I * (θ : ℂ)) * α).re)
      (Real.sqrt 2 * (Complex.exp (Complex.I * (θ : ℂ)) * α).im) =
      Complex.exp (Complex.I * (θ : ℂ)) * α := by
    apply Complex.ext <;> [rw [phaseCoord_re]; rw [phaseCoord_im]] <;>
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 zero_lt_two).ne'
  rw [parityDisplaced_apply, parityDisplaced_apply, hph1, hph2]
  have hL : ∀ φ : CVHilbert,
      (phaseRotationOp θ).symm (displaceOp α (parityOp φ)) =
        displaceOp (Complex.exp (Complex.I * (θ : ℂ)) * α)
          (parityOp ((phaseRotationOp θ).symm φ)) := fun φ ↦ by
    have hcomm : parityOp φ = phaseRotationOp θ (parityOp ((phaseRotationOp θ).symm φ)) := by
      rw [← parityOp_phaseRotationOp_comm, LinearIsometryEquiv.apply_symm_apply]
    rw [hcomm, phaseRotationOp_conj_displaceOp]
  rw [hL, displaceOp_symm, phaseRotationOp_conj_displaceOp, mul_neg, ← displaceOp_symm]

theorem wignerOp_rotHalf_eq (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (rotChannel (Real.pi / 2) ρ) x p = wignerOp ρ (-p) x := by
  rw [← wignerOpℂ_phaseCoord, wignerOpℂ_rotChannel]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hcoord : Complex.I * phaseCoord x p = phaseCoord (-p) x := by
    apply Complex.ext <;> simp [phaseCoord_re, phaseCoord_im, neg_div]
  rw [hexp, hcoord, wignerOpℂ_phaseCoord]

theorem wignerOp_rotNegHalf_eq (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (rotChannel (-(Real.pi / 2)) ρ) x p = wignerOp ρ p (-x) := by
  rw [← wignerOpℂ_phaseCoord, wignerOpℂ_rotChannel]
  have hexp : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    rw [Complex.ofReal_neg, mul_neg, mul_comm, Complex.exp_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hcoord : -Complex.I * phaseCoord x p = phaseCoord p (-x) := by
    apply Complex.ext <;> simp [phaseCoord_re, phaseCoord_im, neg_div]
  rw [hexp, hcoord, wignerOpℂ_phaseCoord]

end Papers.arxiv_2307_02059
