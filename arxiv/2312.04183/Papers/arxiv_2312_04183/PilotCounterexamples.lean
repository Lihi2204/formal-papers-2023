module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Radbord, Italo Atzeni, Antti Tölli,
   "Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
   Detection", arXiv:2312.04183 (v3), https://arxiv.org/abs/2312.04183. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04183.AsymptoticOrthogonality
public import Papers.arxiv_2312_04183.MrcExpectation

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Pilot Counterexamples and Appendix B Errata

Counterexamples to three discrepancies in Section III-B and Appendix B of Amin Radbord, Italo
Atzeni, and Antti Tölli, *"Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs:
Analysis and Joint Detection"* (`arXiv:2312.04183v3`), plus unit-modulus orthogonal pilots
witnessing general non-orthogonality in Lemma 1.

## Main declarations

* `Papers.«arxiv-2312.04183».ae_not_tendsto_normalizedChannelEstInner_zero`,
  `Papers.«arxiv-2312.04183».not_ae_tendsto_normalizedChannelEstInner_zero`: almost-sure
  non-vanishing on `iidRayleighAntennaProductLaw`.
* `Papers.«arxiv-2312.04183».witnessPilotMat_mul_conjTranspose`,
  `Papers.«arxiv-2312.04183».witnessPilotMat_conjTranspose_mul`,
  `Papers.«arxiv-2312.04183».pilotQuantizedCorrMat_witnessPilotMat`,
  `Papers.«arxiv-2312.04183».expectedChannelEstNormSq_offDiag_counterexample`: off-diagonal index
  counterexample for `\eqref{eq:Eh~M}`.
* `Papers.«arxiv-2312.04183».bussgangExpansion_missingRho_counterexample`: omitted $\rho$ factor
  counterexample for `\eqref{eq:h'h (1)}`.
* `Papers.«arxiv-2312.04183».circulantGramPilot`,
  `Papers.«arxiv-2312.04183».circulantGramPilot_asymptoticOrthogonality_counterexample`:
  $3 \times 2$ orthogonal pilots with circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$.
* `Papers.«arxiv-2312.04183».pythPhase`, `Papers.«arxiv-2312.04183».nonCirculantUnitPilot`,
  `Papers.«arxiv-2312.04183».nonCirculantUnitPilot_asymptoticOrthogonality_counterexample`:
  $4 \times 2$ unit-modulus orthogonal pilots.

## Source correspondence

* Section III-B (`\label{lemma1}`, `\eqref{eq:as_orth}`):
  `ae_not_tendsto_normalizedChannelEstInner_zero`,
  `not_ae_tendsto_normalizedChannelEstInner_zero`,
  `circulantGramPilot_asymptoticOrthogonality_counterexample`,
  `nonCirculantUnitPilot_asymptoticOrthogonality_counterexample`.
* Appendix B (`\label{sec:App B}`, `\eqref{eq:Eh~M}`, `\eqref{eq:h'h (2)}`, `\eqref{eq:h'h (6)}`):
  `expectedChannelEstNormSq_offDiag_counterexample`, `bussgangExpansion_missingRho_counterexample`,
  `pilotCorrBilin_circulantGramPilot_ne_zero`.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_04183

open scoped Matrix ComplexConjugate Real ComplexOrder MatrixOrder
open Matrix Complex Real MeasureTheory ProbabilityTheory Filter Topology

/-! ### General Almost-Sure Non-Vanishing Criteria on `iidRayleighAntennaProductLaw` -/

/-- Whenever the inverse quantized pilot correlation bilinear form between two nonzero pilot
columns is nonzero, the normalized BLMMSE channel-estimate inner product converges almost surely
to a nonzero limit, hence almost surely does not converge to `0`. -/
theorem ae_not_tendsto_normalizedChannelEstInner_zero
    {K_idx τ_idx : Type*} [Fintype K_idx] [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq τ_idx]
    {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) (hK : Fintype.card K_idx = K) (P : Matrix τ_idx K_idx ℂ)
    (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) {k k' : K_idx}
    (hk : (fun u ↦ P u k) ≠ 0) (hk' : (fun u ↦ P u k') ≠ 0)
    (hne : pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k' k ≠ 0) :
    ∀ᵐ ω ∂iidRayleighAntennaProductLaw K_idx τ_idx,
      ¬ Tendsto (normalizedChannelEstInner ρ K P k k' ω) atTop (𝓝 0) := by
  set Φ := pilotQuantizedCorrMat ρ K P
  have hden : ((√((pilotCorrBilin Φ⁻¹ P k k).re) *
      √((pilotCorrBilin Φ⁻¹ P k' k').re) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos
    (Real.sqrt_pos.mpr (pilotCorrBilin_self_re_pos hρ.le K P hP hΦ hk))
    (Real.sqrt_pos.mpr (pilotCorrBilin_self_re_pos hρ.le K P hP hΦ hk'))).ne'
  filter_upwards [tendsto_ae_channelEst_normalizedInner_infinitePi hρ K hK P hP hΦ hk hk']
    with ω hω hz; exact div_ne_zero hne hden (tendsto_nhds_unique hω hz)

/-- Under the hypotheses of `ae_not_tendsto_normalizedChannelEstInner_zero`, almost-sure
convergence of the normalized channel-estimate inner product to `0` fails on the probability space
`iidRayleighAntennaProductLaw`. -/
theorem not_ae_tendsto_normalizedChannelEstInner_zero
    {K_idx τ_idx : Type*} [Fintype K_idx] [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq τ_idx]
    {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) (hK : Fintype.card K_idx = K) (P : Matrix τ_idx K_idx ℂ)
    (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) {k k' : K_idx}
    (hk : (fun u ↦ P u k) ≠ 0) (hk' : (fun u ↦ P u k') ≠ 0)
    (hne : pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k' k ≠ 0) :
    ¬ (∀ᵐ ω ∂iidRayleighAntennaProductLaw K_idx τ_idx,
      Tendsto (normalizedChannelEstInner ρ K P k k' ω) atTop (𝓝 0)) := fun h_ae ↦
  let ⟨_, h1, h2⟩ :=
    (h_ae.and (ae_not_tendsto_normalizedChannelEstInner_zero hρ K hK P hP hΦ hk hk' hne)).exists
  h2 h1

/-! ### Private Arithmetic and Analytic Helpers -/

private lemma abs_omegaArcsin_le_third {t : ℝ} (ht : |t| ≤ 1 / 2) : |omegaArcsin t| ≤ 1 / 3 := by
  have hpi : 0 ≤ (2 / π : ℝ) := by positivity
  have h1 : -Real.arcsin (1 / 2) ≤ Real.arcsin t := by
    simpa [Real.arcsin_neg] using Real.arcsin_le_arcsin (abs_le.mp ht).1
  have h2 := Real.arcsin_le_arcsin (abs_le.mp ht).2
  have hhalf : 2 / π * Real.arcsin (1 / 2) = 1 / 3 := by rw [← omegaArcsin_def, omegaArcsin_half]
  rw [abs_le, omegaArcsin_def]; exact ⟨by nlinarith, by nlinarith⟩

private lemma omegaArcsin_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ omegaArcsin t :=
  omegaArcsin_def t ▸ mul_nonneg (by positivity)
    (by simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin ht)

private lemma norm_mk_le_sqrt2_div3 {x y : ℝ} (hx : |x| ≤ 1 / 3) (hy : |y| ≤ 1 / 3) :
    ‖(⟨x, y⟩ : ℂ)‖ ≤ √2 / 3 := by
  have hx2 : x ^ 2 ≤ 1 / 9 := by nlinarith [sq_abs x, abs_nonneg x]
  have hy2 : y ^ 2 ≤ 1 / 9 := by nlinarith [sq_abs y, abs_nonneg y]
  rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq]
  calc √(x ^ 2 + y ^ 2) ≤ √(2 / 9) := Real.sqrt_le_sqrt (by linarith)
    _ = √2 / 3 := by
      rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma inv_sqrt2_sq : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, show (1 / √2 : ℝ) * (1 / √2) = 1 / 2 by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]]; norm_num

private lemma quad_conj_mulVec_id {α γ : Type*} [Fintype α] [Fintype γ]
    (M : Matrix γ α ℂ) (x : α → ℂ) :
    star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma quad_conj_mulVec_herm {α : Type*} [Fintype α] {A : Matrix α α ℂ}
    (hA : A.IsHermitian) (W : Matrix α α ℂ) (x : α → ℂ) :
    star x ⬝ᵥ ((A * W * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (W *ᵥ (A *ᵥ x)) := by
  rw [Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma posDef_ofReal_smul_one {n : Type*} [Finite n] [DecidableEq n] {r : ℝ}
    (hr : 0 < r) : ((r : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
  have := Fintype.ofFinite n
  rw [show (r : ℂ) • (1 : Matrix n n ℂ) = r • 1 by ext i j; simp [Complex.real_smul]]
  exact Matrix.PosDef.one.smul hr

private lemma mono_deriv_pos_nonneg {f f' : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (hf0 : f 0 = 0)
    (hc : Continuous f) (hd : ∀ t ∈ Set.Ioo 0 b, HasDerivAt f (f' t) t ∧ 0 < f' t)
    (hx0 : 0 ≤ x) (hx1 : x ≤ b) : 0 ≤ f x := by
  have hm : StrictMonoOn f (Set.Icc 0 b) := strictMonoOn_of_deriv_pos (convex_Icc 0 b)
    hc.continuousOn fun t ht ↦ by rw [interior_Icc] at ht; exact (hd t ht).1.deriv ▸ (hd t ht).2
  exact hf0 ▸ hx0.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
    (fun h ↦ (hm (Set.left_mem_Icc.mpr hb.le) ⟨hx0, hx1⟩ h).le)

private lemma sqrt3_mul_arcsin_sixth_lt : √3 * Real.arcsin (1 / 6) < Real.arcsin (√3 / 6) := by
  let g : ℝ → ℝ := fun x ↦ Real.arcsin (√3 * x) - √3 * Real.arcsin x
  have hg : StrictMonoOn g (Set.Icc 0 (1 / 6)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 6))
      ((Real.continuous_arcsin.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul Real.continuous_arcsin)).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx; rcases hx with ⟨hx0, hx1⟩
    have h3 : (0 : ℝ) < √3 := by positivity
    have h3lt : √3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hd : HasDerivAt g (1 / √(1 - (√3 * x) ^ 2) * √3 - √3 * (1 / √(1 - x ^ 2))) x :=
      ((Real.hasDerivAt_arcsin (by nlinarith) (by nlinarith)).comp x
        (by simpa using (hasDerivAt_id x).const_mul √3)).sub
        ((Real.hasDerivAt_arcsin (by linarith) (by linarith)).const_mul √3)
    rw [hd.deriv, show (√3 * x) ^ 2 = 3 * x ^ 2 by rw [mul_pow, Real.sq_sqrt (by norm_num)]]
    have hp : 0 < 1 - 3 * x ^ 2 := by nlinarith
    have hr : 1 / √(1 - x ^ 2) < 1 / √(1 - 3 * x ^ 2) := one_div_lt_one_div_of_lt
      (Real.sqrt_pos.mpr hp) (Real.sqrt_lt_sqrt hp.le (by nlinarith [sq_pos_of_pos hx0]))
    nlinarith
  have hlt := hg (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (by norm_num)
  dsimp only [g] at hlt; simp only [mul_zero, Real.arcsin_zero, sub_self] at hlt
  rw [show √3 * (1 / 6 : ℝ) = √3 / 6 by ring] at hlt; linarith

private lemma arcsin_bounds_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 5 / 14) :
    x ≤ Real.arcsin x ∧ Real.arcsin x ≤ x + 4 / 21 * x ^ 3 := by
  have h1 := mono_deriv_pos_nonneg (b := 5 / 14) (f := fun t ↦ Real.arcsin t - t)
    (f' := fun t ↦ 1 / √(1 - t ^ 2) - 1) (by norm_num) (by simp)
    (Real.continuous_arcsin.sub continuous_id) (fun t ⟨ht0, ht1⟩ ↦ ⟨
      (Real.hasDerivAt_arcsin (by linarith) (by linarith)).sub (hasDerivAt_id t), by
      have hp : 0 < 1 - t ^ 2 := by nlinarith
      linarith [(one_lt_div (Real.sqrt_pos.mpr hp)).mpr
        ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by nlinarith [sq_pos_of_pos ht0]))]⟩)
    hx0 hx1
  have h2 := mono_deriv_pos_nonneg (b := 5 / 14) (f := fun t ↦ t + 4 / 21 * t ^ 3 - Real.arcsin t)
    (f' := fun t ↦ 1 + 4 / 7 * t ^ 2 - 1 / √(1 - t ^ 2)) (by norm_num) (by simp)
    ((continuous_id.add (continuous_const.mul (continuous_pow 3))).sub Real.continuous_arcsin)
    (fun t ⟨ht0, ht1⟩ ↦ ⟨
      (((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).const_mul (4 / 21 : ℝ))).congr_deriv
        (by norm_num; ring)).sub (Real.hasDerivAt_arcsin (by linarith) (by linarith)), by
      have hr : 0 < 1 - t ^ 2 := by nlinarith
      have hsq : 1 < ((1 + 4 / 7 * t ^ 2) * √(1 - t ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr.le]
        have hf : (1 + 4 / 7 * t ^ 2) ^ 2 * (1 - t ^ 2) - 1 =
            t ^ 2 * (7 - 40 * t ^ 2 - 16 * (t ^ 2) ^ 2) / 49 := by ring
        have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
        have hi : 0 < 7 - 40 * t ^ 2 - 16 * (t ^ 2) ^ 2 := by nlinarith
        linarith [div_pos (mul_pos ht2 hi) (by norm_num : (0 : ℝ) < 49)]
      have hp : 0 ≤ (1 + 4 / 7 * t ^ 2) * √(1 - t ^ 2) := by positivity
      linarith [(div_lt_iff₀ (Real.sqrt_pos.mpr hr)).mpr (by nlinarith :
        1 < (1 + 4 / 7 * t ^ 2) * √(1 - t ^ 2))]⟩) hx0 hx1
  exact ⟨by linarith, by linarith⟩

/-! ### Discrepancy 1: Off-Diagonal Index in `\eqref{eq:Eh~M}` -/

/-- The $2 \times 2$ Hadamard pilot matrix `witnessPilotMat` has orthogonal rows:
$\mathbf{P}\mathbf{P}^{\mathrm{H}} = 2\mathbf{I}_2$. -/
theorem witnessPilotMat_mul_conjTranspose : witnessPilotMat * witnessPilotMatᴴ = (2 : ℂ) • 1 := by
  ext u v; fin_cases u <;> fin_cases v <;>
    simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, witnessPilotMat_apply]; norm_num

/-- The $2 \times 2$ Hadamard pilot matrix `witnessPilotMat` has orthogonal columns:
$\mathbf{P}^{\mathrm{H}}\mathbf{P} = 2\mathbf{I}_2$. -/
theorem witnessPilotMat_conjTranspose_mul : witnessPilotMatᴴ * witnessPilotMat = (2 : ℂ) • 1 := by
  ext k k'; fin_cases k <;> fin_cases k' <;>
    simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, witnessPilotMat_apply]; norm_num

/-- Because `witnessPilotMat * witnessPilotMatᴴ = 2 • 1`, the quantized pilot correlation
matrix associated with `witnessPilotMat` is the $2 \times 2$ identity matrix for every
$\rho$ and $K$. -/
theorem pilotQuantizedCorrMat_witnessPilotMat (ρ : ℝ) (K : ℕ) :
    pilotQuantizedCorrMat ρ K witnessPilotMat = 1 :=
  pilotQuantizedCorrMat_eq_one_of_mul_conjTranspose_eq_smul_one ρ K witnessPilotMat
    witnessPilotMat_mul_conjTranspose

/-- Counterexample demonstrating that replacing the diagonal index $k$ by an off-diagonal index
$k' \neq k$ in the closed-form expected squared channel-estimate norm produces $0$, whereas the
true expected squared norm at $\rho = 1, K = M = \tau = 2$ under `witnessPilotMat` equals
$\frac{8}{3\pi} \neq 0$. -/
theorem expectedChannelEstNormSq_offDiag_counterexample :
    let C_h : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let A_p := pilotBussgangGain 1 2 C_h witnessPilotMat
    let C_rp := quantizedPilotCovClosedForm 1 2 C_h witnessPilotMat
    let Φ := pilotQuantizedCorrMat 1 2 witnessPilotMat
    (0 : ℝ) < 1 ∧ (0 : Fin 2) ≠ (1 : Fin 2) ∧
      (∀ u m : Fin 2, Complex.normSq (witnessPilotMat u m) = 1) ∧
      Φ = 1 ∧ Φ.PosDef ∧ IsUnit Φ.det ∧ IsUnit C_rp.det ∧
      expectedChannelEstNormSq 1 C_h witnessPilotMat A_p C_rp 0 = ((8 / (3 * π) : ℝ) : ℂ) ∧
      (∫ ω : (Fin 2 × Fin 2 → ℂ) × (Fin 2 × Fin 2 → ℂ) × (Fin 2 → ℂ),
          star (blmmseChannelEstUE 1 (C_h 0) witnessPilotMat 0 A_p C_rp
            (quantizedPilotVec 1 2 (receivedPilotVec 1 witnessPilotMat ω.1 ω.2.1))) ⬝ᵥ
          blmmseChannelEstUE 1 (C_h 0) witnessPilotMat 0 A_p C_rp
            (quantizedPilotVec 1 2 (receivedPilotVec 1 witnessPilotMat ω.1 ω.2.1))
          ∂channelNoiseLaw C_h) = ((8 / (3 * π) : ℝ) : ℂ) ∧
      expectedChannelEstNormSq 1 C_h witnessPilotMat A_p C_rp 0 ≠ 0 ∧
      (Fintype.card (Fin 2) : ℂ) *
        (((2 * (1 : ℝ) / (π * ((1 : ℝ) * (2 : ℕ) + 1)) : ℝ) : ℂ) *
          pilotCorrBilin Φ⁻¹ witnessPilotMat 0 1) = 0 ∧
      expectedChannelEstNormSq 1 C_h witnessPilotMat A_p C_rp 0 ≠
        (Fintype.card (Fin 2) : ℂ) *
          (((2 * (1 : ℝ) / (π * ((1 : ℝ) * (2 : ℕ) + 1)) : ℝ) : ℂ) *
            pilotCorrBilin Φ⁻¹ witnessPilotMat 0 1) := by
  intro C_h A_p C_rp Φ
  have hP : ∀ u : Fin 2, ∑ k : Fin 2, Complex.normSq (witnessPilotMat u k) = (2 : ℝ) :=
    fun u ↦ by simp only [Fin.sum_univ_two, witnessPilotMat_normSq_eq_one]; norm_num
  have hΦ : Φ = 1 := pilotQuantizedCorrMat_witnessPilotMat 1 2
  have hΦ_pos : Φ.PosDef := hΦ ▸ Matrix.PosDef.one
  have hΦ_det : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦ_pos.isUnit
  have hinv := inv_quantizedPilotCovClosedForm_iidRayleigh (by norm_num : (0 : ℝ) ≤ 1) 2
    (M_idx := Fin 2) (Fintype.card_fin 2) witnessPilotMat hΦ_det
  have hb00 : pilotCorrBilin Φ⁻¹ witnessPilotMat 0 0 = 2 := by
    rw [pilotCorrBilin_eq_sum, hΦ, inv_one]; simp [Fin.sum_univ_two, witnessPilotMat_apply]
    norm_num
  have hb01 : pilotCorrBilin Φ⁻¹ witnessPilotMat 0 1 = 0 := by
    rw [pilotCorrBilin_eq_sum, hΦ, inv_one]; simp [Fin.sum_univ_two, witnessPilotMat_apply]
  have htrue : expectedChannelEstNormSq 1 C_h witnessPilotMat A_p C_rp 0 =
      ((8 / (3 * π) : ℝ) : ℂ) := by
    rw [expectedChannelEstNormSq_iidRayleigh (by norm_num) 2 witnessPilotMat hP Φ⁻¹ C_rp hinv.2 0,
      hb00, Fintype.card_fin]; push_cast; ring
  have hne0 : ((8 / (3 * π) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by have := Real.pi_pos; positivity)
  have hint := integral_dotProduct_star_blmmseChannelEstUE_eq_expectedChannelEstInner
    (channelNoiseLaw C_h) (by norm_num : (0 : ℝ) ≤ 1) C_h witnessPilotMat 0 0 A_p C_rp
    (fun ω ↦ quantizedPilotVec 1 2 (receivedPilotVec 1 witnessPilotMat ω.1 ω.2.1))
    Matrix.PosDef.one.isHermitian (isHermitian_pilotBussgangGain 1 2 C_h witnessPilotMat)
    (isHermitian_quantizedPilotCovClosedForm 1 2 (fun _ ↦ Matrix.PosDef.one.isHermitian)
      witnessPilotMat) hinv.1 (integrable_quantizedPilotVec_mul_star 1 2 C_h witnessPilotMat)
    (fun p q ↦ integral_quantizedPilotVec_mul_star_eq_closedForm (by norm_num) 2
      (fun _ ↦ Matrix.PosSemidef.one) witnessPilotMat_normSq_eq_one p q)
  rw [← expectedChannelEstNormSq_def, htrue] at hint
  have hfalse : (Fintype.card (Fin 2) : ℂ) * (((2 * (1 : ℝ) / (π * ((1 : ℝ) * (2 : ℕ) + 1)) :
      ℝ) : ℂ) * pilotCorrBilin Φ⁻¹ witnessPilotMat 0 1) = 0 := by rw [hb01, mul_zero, mul_zero]
  exact ⟨by norm_num, by decide, witnessPilotMat_normSq_eq_one, hΦ, hΦ_pos, hΦ_det, hinv.1,
    htrue, hint, htrue.symm ▸ hne0, hfalse, htrue.symm ▸ hfalse.symm ▸ hne0⟩

/-! ### Discrepancy 2: Missing Factor $\rho$ on the Fourth Term of `\eqref{eq:h'h (1)}` -/

/-- Counterexample demonstrating that omitting the factor $\rho$ from the fourth quadratic term
$\rho\,\bar{\mathbf{n}}^{\mathrm{H}}\mathbf{C}_{\mathbf{n}}^{1/2}\mathbf{X}_k^{\mathrm{H}}
\mathbf{X}_{k'}\mathbf{C}_{\mathbf{n}}^{1/2}\bar{\mathbf{n}}$ in the Bussgang expansion of
$\hat{\mathbf{h}}_k^{\mathrm{H}}\hat{\mathbf{h}}_{k'}$ disagrees with the true value at
$\rho = 2, K = M = \tau = 2$ with `witnessPilotMat` and $\bar{\mathbf{h}} = \mathbf{0}$. -/
theorem bussgangExpansion_missingRho_counterexample :
    let C_h : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let A_p := pilotBussgangGain 2 2 C_h witnessPilotMat
    let C_rp := quantizedPilotCovClosedForm 2 2 C_h witnessPilotMat
    let C_n := bussgangPilotNoiseCov 2 C_h witnessPilotMat A_p C_rp
    let C_h_sqrt := channelBlockCov (fun i ↦ CFC.sqrt (C_h i))
    let C_n_sqrt := CFC.sqrt C_n
    let P_bar := kroneckerPilot (Fin 2) witnessPilotMat
    let W := (blmmseWeightMat (C_h 0) witnessPilotMat 0 A_p C_rp)ᴴ *
      blmmseWeightMat (C_h 0) witnessPilotMat 0 A_p C_rp
    let h_bar : Fin 2 × Fin 2 → ℂ := 0
    let r₀ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else 0
    let n_bar : Fin 2 × Fin 2 → ℂ := C_n_sqrt *ᵥ r₀
    let r_p := (√(2 : ℝ) : ℂ) • ((A_p * P_bar.map star * C_h_sqrt) *ᵥ h_bar) + C_n_sqrt *ᵥ n_bar
    let q := star n_bar ⬝ᵥ ((C_n_sqrt * W * C_n_sqrt) *ᵥ n_bar)
    C_n = ((5 - 8 / π : ℝ) : ℂ) • 1 ∧ C_n.PosDef ∧ C_rp.PosDef ∧ IsUnit C_rp.det ∧
      A_p.IsHermitian ∧ 0 < q.re ∧ q ≠ 0 ∧
      star (blmmseChannelEstUE 2 (C_h 0) witnessPilotMat 0 A_p C_rp r_p) ⬝ᵥ
        blmmseChannelEstUE 2 (C_h 0) witnessPilotMat 0 A_p C_rp r_p = (2 : ℂ) * q ∧
      star (blmmseChannelEstUE 2 (C_h 0) witnessPilotMat 0 A_p C_rp r_p) ⬝ᵥ
        blmmseChannelEstUE 2 (C_h 0) witnessPilotMat 0 A_p C_rp r_p ≠
          (2 : ℂ) ^ 2 * (star h_bar ⬝ᵥ
            ((C_h_sqrt * P_barᵀ * A_p * W * A_p * P_bar.map star * C_h_sqrt) *ᵥ h_bar)) +
          (((2 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (star h_bar ⬝ᵥ
            ((C_h_sqrt * P_barᵀ * A_p * W * C_n_sqrt) *ᵥ n_bar)) +
          (((2 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (star n_bar ⬝ᵥ
            ((C_n_sqrt * W * A_p * P_bar.map star * C_h_sqrt) *ᵥ h_bar)) + q := by
  intro C_h A_p C_rp C_n C_h_sqrt C_n_sqrt P_bar W h_bar r₀ n_bar r_p q
  have hAp : A_p = ((√(2 / π) : ℝ) : ℂ) • 1 := pilotBussgangGain_iidRayleigh_of_normSq_eq_one
    (by norm_num) 2 (Fintype.card_fin 2) witnessPilotMat witnessPilotMat_normSq_eq_one
  have hAp_herm : A_p.IsHermitian := isHermitian_pilotBussgangGain 2 2 C_h witnessPilotMat
  have hCrp : C_rp = ((5 : ℝ) : ℂ) • 1 := by
    ext ⟨u, m⟩ ⟨v, n⟩
    rw [show C_rp = quantizedPilotCovClosedForm 2 2 C_h witnessPilotMat from rfl,
      quantizedPilotCovClosedForm_iidRayleigh (by norm_num) 2 (Fintype.card_fin 2)
        witnessPilotMat u v m n, pilotQuantizedCorrMat_witnessPilotMat]
    by_cases hmn : m = n <;> by_cases huv : u = v <;> simp [hmn, huv, Matrix.one_apply]; norm_num
  have hCrp_pos : C_rp.PosDef := hCrp ▸ posDef_ofReal_smul_one (by norm_num : (0 : ℝ) < 5)
  have hPP : P_bar.map star * channelBlockCov C_h * P_barᵀ = (2 : ℂ) • 1 := by
    apply add_right_cancel (b := (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    rw [← one_smul ℂ (_ * _ * _), ← Complex.ofReal_one, ← pilotSignalCov_def]
    ext ⟨u, m⟩ ⟨v, n⟩; rw [pilotSignalCov_apply]
    fin_cases u <;> fin_cases v <;> by_cases h : m = n <;>
      simp [C_h, h, Fin.sum_univ_two, witnessPilotMat_apply]; norm_num
  have hCn : C_n = ((5 - 8 / π : ℝ) : ℂ) • 1 := by
    have hsq : ((√(2 / π) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) = ((2 / π : ℝ) : ℂ) :=
      mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 / π)
    rw [show C_n = bussgangPilotNoiseCov 2 C_h witnessPilotMat A_p C_rp from rfl,
      bussgangPilotNoiseCov_def, Complex.ofReal_ofNat,
      show A_p * P_bar.map star * channelBlockCov C_h * P_barᵀ * A_p =
        A_p * (P_bar.map star * channelBlockCov C_h * P_barᵀ) * A_p by simp only [Matrix.mul_assoc],
      hCrp, hPP, hAp]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sub_smul]; congr 1
    rw [show ((5 : ℝ) : ℂ) - 2 * (((√(2 / π) : ℝ) : ℂ) * (2 * ((√(2 / π) : ℝ) : ℂ))) =
      5 - 4 * (((√(2 / π) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ)) by push_cast; ring, hsq]
    push_cast; ring
  have hc_pos : (0 : ℝ) < 5 - 8 / π := by
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 8) (by norm_num) Real.pi_gt_three]
  have hCn_pos : C_n.PosDef := hCn ▸ posDef_ofReal_smul_one hc_pos
  let X₀ := blmmseWeightMat (C_h 0) witnessPilotMat 0 A_p C_rp
  have hv0_ne : (X₀ *ᵥ (C_n_sqrt *ᵥ n_bar)) 0 ≠ 0 := by
    have hCrp_inv : C_rp⁻¹ = (5⁻¹ : ℂ) • 1 := by
      rw [hCrp]; apply Matrix.inv_eq_right_inv; ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
    have hX0_r0 : (X₀ *ᵥ r₀) 0 = ((√(2 / π) / 5 : ℝ) : ℂ) := by
      dsimp only [X₀]; rw [blmmseWeightMat_def, hAp, hCrp_inv]
      simp only [C_h, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 2)) (fun _ _ p ↦ by simp [r₀, p]) (by simp)]
      simp [r₀, kroneckerPilotUE_apply, witnessPilotMat_apply]; ring
    rw [show C_n_sqrt *ᵥ n_bar = ((5 - 8 / π : ℝ) : ℂ) • r₀ by
      dsimp only [n_bar]; rw [Matrix.mulVec_mulVec,
        CFC.sqrt_mul_sqrt_self C_n hCn_pos.posSemidef.nonneg, hCn, Matrix.smul_mulVec,
        Matrix.one_mulVec], Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hX0_r0]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne')
      (Complex.ofReal_ne_zero.mpr (by have := Real.pi_pos; positivity))
  have hq_pos : 0 < q.re := by
    have hCn_herm : C_n_sqrt.IsHermitian :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C_n)).isHermitian
    rw [show q = star (X₀ *ᵥ (C_n_sqrt *ᵥ n_bar)) ⬝ᵥ (X₀ *ᵥ (C_n_sqrt *ᵥ n_bar)) by
      dsimp only [q, W, X₀]; rw [quad_conj_mulVec_herm hCn_herm, ← quad_conj_mulVec_id]]
    set v := X₀ *ᵥ (C_n_sqrt *ᵥ n_bar)
    have ht (m : Fin 2) : (star v m * v m).re = Complex.normSq (v m) := by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [dotProduct, Complex.re_sum, Fin.sum_univ_two, ht 0, ht 1]
    linarith [Complex.normSq_pos.mpr hv0_ne, Complex.normSq_nonneg (v 1)]
  have hq_ne : q ≠ 0 := fun h ↦ hq_pos.ne' (by simp [h])
  have hexp : star (blmmseChannelEstUE 2 (C_h 0) witnessPilotMat 0 A_p C_rp r_p) ⬝ᵥ
      blmmseChannelEstUE 2 (C_h 0) witnessPilotMat 0 A_p C_rp r_p = (2 : ℂ) * q := by
    have h := blmmseChannelEstInner_bussgangExpansion (by norm_num : (0 : ℝ) ≤ 2) C_h
      witnessPilotMat 0 0 A_p C_rp hAp_herm h_bar n_bar
    dsimp only [r_p, C_n_sqrt, C_n, W]; rw [h]; simp [h_bar, q, C_n_sqrt, C_n, W]
  refine ⟨hCn, hCn_pos, hCrp_pos, (Matrix.isUnit_iff_isUnit_det C_rp).mp hCrp_pos.isUnit,
    hAp_herm, hq_pos, hq_ne, hexp, ?_⟩
  rw [hexp]; simp only [h_bar, star_zero, Matrix.mulVec_zero, zero_dotProduct, dotProduct_zero,
    mul_zero, add_zero, zero_add]
  exact fun heq ↦ hq_ne (by linear_combination heq)

/-! ### Discrepancy 3: Circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ Counterexample -/

/-- Explicit $3 \times 2$ orthogonal pilot matrix obtained by applying a $2 \times 2$ unitary
rotation to the first two $3$-point DFT modes, so $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ is
circulant while its columns mix distinct eigenspaces of $\boldsymbol{\Phi}$. -/
def circulantGramPilot : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun u k ↦ ((1 / √2 : ℝ) : ℂ) *
    (if k = 0 then dftPilotVec 3 0 u + dftPilotVec 3 1 u else dftPilotVec 3 0 u - dftPilotVec 3 1 u)
/-- Unfolding lemma for `circulantGramPilot`. -/
theorem circulantGramPilot_def : circulantGramPilot = Matrix.of fun u k ↦ ((1 / √2 : ℝ) : ℂ) *
    (if k = 0 then dftPilotVec 3 0 u + dftPilotVec 3 1 u
     else dftPilotVec 3 0 u - dftPilotVec 3 1 u) := (rfl)
@[simp] theorem circulantGramPilot_apply (u : Fin 3) (k : Fin 2) :
    circulantGramPilot u k = ((1 / √2 : ℝ) : ℂ) * (if k = 0 then
      dftPilotVec 3 0 u + dftPilotVec 3 1 u else dftPilotVec 3 0 u - dftPilotVec 3 1 u) := (rfl)

private def dftSubMat3 : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun u k ↦ dftPilotVec 3 (if k = 0 then 0 else 1) u
private def hadamardRot : Matrix (Fin 2) (Fin 2) ℂ := ((1 / √2 : ℝ) : ℂ) • witnessPilotMat
private lemma circulantGramPilot_eq_dft_mul : circulantGramPilot = dftSubMat3 * hadamardRot := by
  ext u k; rw [circulantGramPilot_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases k <;> simp [dftSubMat3, hadamardRot, witnessPilotMat_apply] <;> ring
private lemma hadamardRot_herm_sq : hadamardRotᴴ = hadamardRot ∧ hadamardRot * hadamardRot = 1 := by
  have hh : hadamardRotᴴ = hadamardRot := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamardRot, conjTranspose_apply, witnessPilotMat_apply, Complex.conj_ofReal]
  have hw2 : witnessPilotMat * witnessPilotMat = (2 : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, witnessPilotMat_apply]; norm_num
  refine ⟨hh, ?_⟩
  rw [show hadamardRot = ((1 / √2 : ℝ) : ℂ) • witnessPilotMat from rfl,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt2_sq, hw2, smul_smul]; norm_num

/-- The columns of `circulantGramPilot` are orthogonal:
$\mathbf{P}^{\mathrm{H}}\mathbf{P} = 3\mathbf{I}_2$. -/
theorem circulantGramPilot_conjTranspose_mul :
    circulantGramPilotᴴ * circulantGramPilot = (3 : ℂ) • 1 := by
  have hsum (r : Fin 3) : ∑ u, (starRingEnd ℂ) (dftPilotVec 3 r u) * dftPilotVec 3 r u = 3 :=
    (Finset.sum_congr rfl fun u _ ↦ by
      rw [mul_comm, Complex.mul_conj, normSq_dftPilotVec, Complex.ofReal_one]).trans (by simp)
  have hdft : dftSubMat3ᴴ * dftSubMat3 = (3 : ℂ) • 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j
    · simpa [conjTranspose_apply, dftSubMat3] using hsum 0
    · simpa [conjTranspose_apply, dftSubMat3, dotProduct, mul_comm] using
        dotProduct_dftPilotVec_star_eq_zero (by decide : (1 : Fin 3) ≠ 0)
    · simpa [conjTranspose_apply, dftSubMat3, dotProduct, mul_comm] using
        dotProduct_dftPilotVec_star_eq_zero (by decide : (0 : Fin 3) ≠ 1)
    · simpa [conjTranspose_apply, dftSubMat3] using hsum 1
  rw [circulantGramPilot_eq_dft_mul, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc dftSubMat3ᴴ, hdft, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    hadamardRot_herm_sq.1, hadamardRot_herm_sq.2]

/-- Every row of `circulantGramPilot` has constant squared norm $K = 2$. -/
theorem circulantGramPilot_row_normSq (u : Fin 3) :
    ∑ k : Fin 2, Complex.normSq (circulantGramPilot u k) = 2 := by
  have hsq : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hpar (a b : ℂ) : Complex.normSq (a + b) + Complex.normSq (a - b) =
      2 * (Complex.normSq a + Complex.normSq b) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]; ring
  rw [Fin.sum_univ_two, circulantGramPilot_apply, circulantGramPilot_apply]
  simp only [↓reduceIte, Fin.reduceEq, map_mul, Complex.normSq_ofReal]
  rw [hsq, ← mul_add, hpar, normSq_dftPilotVec, normSq_dftPilotVec]; norm_num

private lemma circulantGramPilot_mul_conjTranspose_eq_dft :
    circulantGramPilot * circulantGramPilotᴴ = dftSubMat3 * dftSubMat3ᴴ := by
  rw [circulantGramPilot_eq_dft_mul, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc hadamardRot, hadamardRot_herm_sq.1, hadamardRot_herm_sq.2, Matrix.one_mul]

/-- The matrix $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ for `circulantGramPilot` is circulant. -/
theorem isCirculant_circulantGramPilot_mul_conjTranspose :
    IsCirculant (circulantGramPilot * circulantGramPilotᴴ) :=
  circulantGramPilot_mul_conjTranspose_eq_dft ▸
    isCirculant_mul_conjTranspose_of_dftPilotVec (fun k ↦ if k = 0 then 0 else 1) dftSubMat3
      (fun _ _ ↦ rfl)

private lemma dftPilotVec_three_one_one : dftPilotVec 3 1 1 = ⟨-1 / 2, √3 / 2⟩ := by
  rw [dftPilotVec_def]; simp only [Fin.val_one, mul_one, pow_one, Nat.cast_ofNat]
  rw [show (2 * π * Complex.I / 3 : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show Real.cos (2 * π / 3) = -1 / 2 by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring,
    show Real.sin (2 * π / 3) = √3 / 2 by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]]
  apply Complex.ext <;> simp

private lemma phi_circulantGramPilot_entries :
    pilotQuantizedCorrMat 1 2 circulantGramPilot 0 1 =
        ⟨omegaArcsin (1 / 6), omegaArcsin (√3 / 6)⟩ ∧
      pilotQuantizedCorrMat 1 2 circulantGramPilot 0 2 =
        ⟨omegaArcsin (1 / 6), -omegaArcsin (√3 / 6)⟩ := by
  have hgram : ∑ k : Fin 2, circulantGramPilot 0 k * star (circulantGramPilot 1 k) =
      ⟨1 / 2, -√3 / 2⟩ := by
    change (circulantGramPilot * circulantGramPilotᴴ) 0 1 = _
    rw [circulantGramPilot_mul_conjTranspose_eq_dft]
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, dftSubMat3,
      Matrix.of_apply, ↓reduceIte, Fin.reduceEq, dftPilotVec_zero, one_mul,
      show dftPilotVec 3 0 1 = 1 by simp [dftPilotVec_def], dftPilotVec_three_one_one]
    apply Complex.ext <;> simp <;> ring
  have hre : ∑ k, (circulantGramPilot 0 k * star (circulantGramPilot 1 k)).re = 1 / 2 := by
    rw [← Complex.re_sum, hgram]
  have him : ∑ k, (circulantGramPilot 0 k * star (circulantGramPilot 1 k)).im = -√3 / 2 := by
    rw [← Complex.im_sum, hgram]
  have h01 : pilotQuantizedCorrMat 1 2 circulantGramPilot 0 1 =
      ⟨omegaArcsin (1 / 6), omegaArcsin (√3 / 6)⟩ := by
    rw [pilotQuantizedCorrMat_apply_offDiag 1 2 circulantGramPilot (by decide : (0 : Fin 3) ≠ 1),
      hre, him, show (1 : ℝ) * (1 / 2) / ((1 : ℝ) * (2 : ℕ) + 1) = 1 / 6 by norm_num,
      show (1 : ℝ) * (-√3 / 2) / ((1 : ℝ) * (2 : ℕ) + 1) = -(√3 / 6) by ring,
      omegaArcsin_neg, neg_neg]
  have hh := congrFun (congrFun (isHermitian_pilotQuantizedCorrMat 1 2 circulantGramPilot).eq 0) 2
  have hc := (isCirculant_def _).mp (isCirculant_pilotQuantizedCorrMat_of_isCirculant 1 2
    circulantGramPilot isCirculant_circulantGramPilot_mul_conjTranspose)
  rw [conjTranspose_apply] at hh; refine ⟨h01, ?_⟩
  rw [← hh, show pilotQuantizedCorrMat 1 2 circulantGramPilot 2 0 =
      pilotQuantizedCorrMat 1 2 circulantGramPilot 0 1 by
    simpa [show (0 : Fin 3) - 2 = 1 by decide] using hc 2 0, h01]
  apply Complex.ext <;> simp

/-- For $\rho = 1, K = 2$, the quantized pilot correlation matrix $\boldsymbol{\Phi}$ of
`circulantGramPilot` is positive definite (hence invertible). -/
theorem posDef_pilotQuantizedCorrMat_circulantGramPilot :
    (pilotQuantizedCorrMat 1 2 circulantGramPilot).PosDef := by
  set Φ := pilotQuantizedCorrMat 1 2 circulantGramPilot
  have hcirc := (isCirculant_def Φ).mp (isCirculant_pilotQuantizedCorrMat_of_isCirculant 1 2
    circulantGramPilot isCirculant_circulantGramPilot_mul_conjTranspose)
  have hent := phi_circulantGramPilot_entries
  have h36 : |(√3 / 6 : ℝ)| ≤ 1 / 2 := by
    have : √3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [abs_of_nonneg (by positivity)]; linarith
  have h1 := abs_omegaArcsin_le_third (by norm_num : |(1 / 6 : ℝ)| ≤ 1 / 2)
  have h2 := abs_omegaArcsin_le_third h36
  have hnorm01 : ‖Φ 0 1‖ ≤ √2 / 3 := (show Φ 0 1 = _ from hent.1) ▸ norm_mk_le_sqrt2_div3 h1 h2
  have hnorm02 : ‖Φ 0 2‖ ≤ √2 / 3 :=
    (show Φ 0 2 = _ from hent.2) ▸ norm_mk_le_sqrt2_div3 h1 (by simpa using h2)
  have hsqrt2 : 2 * √2 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine (isHermitian_pilotQuantizedCorrMat 1 2
    circulantGramPilot).posDef_of_isStrictlyRowDiagDominant
    (fun u ↦ by simp) ((Matrix.isStrictlyRowDiagDominant_iff).mpr fun u ↦ ?_)
  rw [Matrix.offDiagRowSum_def, pilotQuantizedCorrMat_apply_diag, norm_one]
  have hsplit : ∑ v ∈ Finset.univ.erase u, ‖Φ u v‖ = ‖Φ u (u + 1)‖ + ‖Φ u (u + 2)‖ := by
    have hsub := Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) (fun v ↦ ‖Φ u v‖)
      (Finset.mem_univ u)
    rw [Fin.sum_univ_three] at hsub; fin_cases u <;> simp at hsub ⊢ <;> linarith
  rw [hsplit, show Φ u (u + 1) = Φ 0 1 by simpa [add_sub_cancel_left] using hcirc u (u + 1),
    show Φ u (u + 2) = Φ 0 2 by simpa [add_sub_cancel_left] using hcirc u (u + 2)]; linarith

/-- For $\rho = 1, K = 2$, the inverse quantized pilot correlation bilinear form between the two
columns of `circulantGramPilot` is strictly nonzero. -/
theorem pilotCorrBilin_circulantGramPilot_ne_zero :
    pilotCorrBilin (pilotQuantizedCorrMat 1 2 circulantGramPilot)⁻¹ circulantGramPilot 1 0 ≠ 0 := by
  set Φ := pilotQuantizedCorrMat 1 2 circulantGramPilot
  have hΦ_det : IsUnit Φ.det :=
    (Matrix.isUnit_iff_isUnit_det Φ).mp posDef_pilotQuantizedCorrMat_circulantGramPilot.isUnit
  have hcirc : IsCirculant Φ := isCirculant_pilotQuantizedCorrMat_of_isCirculant 1 2
    circulantGramPilot isCirculant_circulantGramPilot_mul_conjTranspose
  have hent := phi_circulantGramPilot_entries
  let w₀ : Fin 3 → ℂ := fun u ↦ star (dftPilotVec 3 0 u)
  let w₂ : Fin 3 → ℂ := fun u ↦ star (dftPilotVec 3 1 u)
  have heig₀ := mulVec_of_isCirculant_of_add_hom (w := w₀) hcirc (star_dftPilotVec_zero 0)
    (star_dftPilotVec_add 0)
  have heig₂ := mulVec_of_isCirculant_of_add_hom (w := w₂) hcirc (star_dftPilotVec_zero 1)
    (star_dftPilotVec_add 1)
  have hne_eig {w : Fin 3 → ℂ} {lam : ℂ} (hw : w 0 = 1) (he : Φ *ᵥ w = lam • w) : lam ≠ 0 :=
    fun h0 ↦ one_ne_zero (hw ▸ congrFun (by
      rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul Φ hΦ_det, ← Matrix.mulVec_mulVec]
      change Φ⁻¹ *ᵥ (Φ *ᵥ w) = 0; rw [he, h0, zero_smul, Matrix.mulVec_zero] : w = 0) 0)
  have hinv₀ := inv_mulVec_of_mulVec_eq_smul hΦ_det (hne_eig (star_dftPilotVec_zero 0) heig₀) heig₀
  have hinv₂ := inv_mulVec_of_mulVec_eq_smul hΦ_det (hne_eig (star_dftPilotVec_zero 1) heig₂) heig₂
  set lam₀ : ℂ := (Matrix.circulantPoly (Φ 0)).eval (w₀ 1)
  set lam₂ : ℂ := (Matrix.circulantPoly (Φ 0)).eval (w₂ 1)
  have hlam₀_val : lam₀ = ((1 + 2 * omegaArcsin (1 / 6) : ℝ) : ℂ) := by
    dsimp only [lam₀]; rw [Matrix.eval_circulantPoly, Fin.sum_univ_three,
      show w₀ 1 = 1 by dsimp only [w₀]; rw [dftPilotVec_def]; simp]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_pow, mul_one]
    dsimp only [Φ]; rw [pilotQuantizedCorrMat_apply_diag, hent.1, hent.2]
    apply Complex.ext <;> simp; ring
  have hlam₂_val : lam₂ = ((1 - omegaArcsin (1 / 6) + √3 * omegaArcsin (√3 / 6) : ℝ) : ℂ) := by
    dsimp only [lam₂]; rw [Matrix.eval_circulantPoly, Fin.sum_univ_three,
      show w₂ 1 = ⟨-1 / 2, -√3 / 2⟩ by
        dsimp only [w₂]; rw [dftPilotVec_three_one_one, Complex.star_def]
        apply Complex.ext <;> simp; ring]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    dsimp only [Φ]; rw [pilotQuantizedCorrMat_apply_diag, hent.1, hent.2]
    have hsq34 : (-√3 / 2 : ℝ) * (-√3 / 2) = 3 / 4 := by
      rw [div_mul_div_comm, neg_mul_neg, Real.mul_self_sqrt (by norm_num)]; norm_num
    apply Complex.ext <;> simp only [sq, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;>
      [rw [hsq34]; rw [hsq34]] <;> ring
  have hlam_ne : lam₀ ≠ lam₂ := by
    rw [hlam₀_val, hlam₂_val]; intro heq
    have hre := congrArg Complex.re heq; simp only [Complex.ofReal_re] at hre
    have h_a : 3 * Real.arcsin (1 / 6) = √3 * Real.arcsin (√3 / 6) := by
      have h3 : 3 * omegaArcsin (1 / 6) = √3 * omegaArcsin (√3 / 6) := by linarith
      simp only [omegaArcsin_def] at h3
      exact mul_left_cancel₀ (by positivity : (2 / π : ℝ) ≠ 0) (by linarith)
    rw [show (3 : ℝ) * Real.arcsin (1 / 6) = √3 * (√3 * Real.arcsin (1 / 6)) by
      rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]] at h_a
    exact sqrt3_mul_arcsin_sixth_lt.ne (mul_left_cancel₀ (by positivity : √3 ≠ 0) h_a)
  have hdot (j : Fin 3) : dftPilotVec 3 j ⬝ᵥ (fun u ↦ star (dftPilotVec 3 j u)) = 3 :=
    (Finset.sum_congr rfl fun u _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, normSq_dftPilotVec, Complex.ofReal_one]).trans
      (by simp)
  rw [pilotCorrBilin_def, show (fun v ↦ star (circulantGramPilot v 0)) =
      ((1 / √2 : ℝ) : ℂ) • (w₀ + w₂) from funext fun v ↦ by simp [circulantGramPilot_apply, w₀, w₂],
    show (fun u ↦ circulantGramPilot u 1) =
      ((1 / √2 : ℝ) : ℂ) • (dftPilotVec 3 0 - dftPilotVec 3 1) from
      funext fun u ↦ by simp [circulantGramPilot_apply],
    Matrix.mulVec_smul, Matrix.mulVec_add, hinv₀, hinv₂, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_sqrt2_sq, sub_dotProduct, dotProduct_add,
    dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hdot 0, hdot 1,
    dotProduct_dftPilotVec_star_eq_zero (by decide : (0 : Fin 3) ≠ 1),
    dotProduct_dftPilotVec_star_eq_zero (by decide : (1 : Fin 3) ≠ 0),
    show (1 / 2 : ℂ) * (lam₀⁻¹ * 3 + lam₂⁻¹ * 0 - (lam₀⁻¹ * 0 + lam₂⁻¹ * 3)) =
      (3 / 2 : ℂ) * (lam₀⁻¹ - lam₂⁻¹) by ring]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h ↦ hlam_ne (inv_injective h))

/-- Counterexample showing that circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ alone does not
imply $\mathbf{p}_k^{\mathrm{T}}\boldsymbol{\Phi}^{-1}\mathbf{p}_{k'}^* = 0$ or almost-sure
asymptotic orthogonality of the BLMMSE channel estimates, even with orthogonal pilot columns and
constant row power. -/
theorem circulantGramPilot_asymptoticOrthogonality_counterexample :
    (0 : ℝ) < 1 ∧ Fintype.card (Fin 2) = 2 ∧
      (∀ u : Fin 3, ∑ k : Fin 2, Complex.normSq (circulantGramPilot u k) = 2) ∧
      circulantGramPilotᴴ * circulantGramPilot = (3 : ℂ) • 1 ∧
      IsCirculant (circulantGramPilot * circulantGramPilotᴴ) ∧
      (pilotQuantizedCorrMat 1 2 circulantGramPilot).PosDef ∧
      IsUnit (pilotQuantizedCorrMat 1 2 circulantGramPilot).det ∧
      pilotCorrBilin (pilotQuantizedCorrMat 1 2 circulantGramPilot)⁻¹ circulantGramPilot 1 0 ≠ 0 ∧
      (∀ᵐ ω ∂iidRayleighAntennaProductLaw (Fin 2) (Fin 3),
        ¬ Tendsto (normalizedChannelEstInner 1 2 circulantGramPilot 0 1 ω) atTop (𝓝 0)) ∧
      ¬ (∀ᵐ ω ∂iidRayleighAntennaProductLaw (Fin 2) (Fin 3),
        Tendsto (normalizedChannelEstInner 1 2 circulantGramPilot 0 1 ω) atTop (𝓝 0)) := by
  have hΦ_pos := posDef_pilotQuantizedCorrMat_circulantGramPilot
  have hΦ_det : IsUnit (pilotQuantizedCorrMat 1 2 circulantGramPilot).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hΦ_pos.isUnit
  have hcol : ∀ k : Fin 2, (fun u ↦ circulantGramPilot u k) ≠ 0 := fun k h ↦ by
    have hk0 : ∀ u : Fin 3, circulantGramPilot u k = 0 := congrFun h
    have hd := congrFun (congrFun circulantGramPilot_conjTranspose_mul k) k
    rw [Matrix.mul_apply] at hd
    simp only [conjTranspose_apply, hk0, mul_zero, Finset.sum_const_zero, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at hd; norm_num at hd
  have hb := pilotCorrBilin_circulantGramPilot_ne_zero
  exact ⟨by norm_num, Fintype.card_fin 2, circulantGramPilot_row_normSq,
    circulantGramPilot_conjTranspose_mul, isCirculant_circulantGramPilot_mul_conjTranspose,
    hΦ_pos, hΦ_det, hb,
    ae_not_tendsto_normalizedChannelEstInner_zero (by norm_num) 2 (Fintype.card_fin 2)
      circulantGramPilot circulantGramPilot_row_normSq hΦ_det (hcol 0) (hcol 1) hb,
    not_ae_tendsto_normalizedChannelEstInner_zero (by norm_num) 2 (Fintype.card_fin 2)
      circulantGramPilot circulantGramPilot_row_normSq hΦ_det (hcol 0) (hcol 1) hb⟩

/-! ### Unit-Modulus Orthogonal Pilots Counterexample for General Non-Orthogonality -/

/-- Unit-modulus Pythagorean phase factor $\frac{3}{5} + \frac{4}{5}j$. -/
def pythPhase : ℂ := ⟨3 / 5, 4 / 5⟩
/-- Unfolding lemma for `pythPhase`. -/
theorem pythPhase_def : pythPhase = ⟨3 / 5, 4 / 5⟩ := (rfl)
/-- `pythPhase` has unit modulus: $|3/5 + 4j/5|^2 = 1$. -/
theorem normSq_pythPhase : Complex.normSq pythPhase = 1 := by
  rw [pythPhase_def, Complex.normSq_mk]; norm_num

/-- Explicit $4 \times 2$ unit-modulus orthogonal pilot matrix constructed by scaling the last row
of the first two $4$-point DFT modes by `pythPhase`. -/
def nonCirculantUnitPilot : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun u k ↦
    if u = 0 then 1 else if u = 1 then (if k = 0 then 1 else Complex.I)
    else if u = 2 then (if k = 0 then 1 else -1)
    else if k = 0 then pythPhase else -Complex.I * pythPhase
/-- Unfolding lemma for `nonCirculantUnitPilot`. -/
theorem nonCirculantUnitPilot_def : nonCirculantUnitPilot = Matrix.of fun u k ↦
    if u = 0 then 1 else if u = 1 then (if k = 0 then 1 else Complex.I)
    else if u = 2 then (if k = 0 then 1 else -1)
    else if k = 0 then pythPhase else -Complex.I * pythPhase := (rfl)
@[simp] theorem nonCirculantUnitPilot_apply (u : Fin 4) (k : Fin 2) :
    nonCirculantUnitPilot u k = if u = 0 then 1 else if u = 1 then (if k = 0 then 1 else Complex.I)
      else if u = 2 then (if k = 0 then 1 else -1)
      else if k = 0 then pythPhase else -Complex.I * pythPhase := (rfl)

/-- Every entry of `nonCirculantUnitPilot` has unit modulus ($|P_{u,k}|^2 = 1$). -/
theorem nonCirculantUnitPilot_normSq_eq_one (u : Fin 4) (k : Fin 2) :
    Complex.normSq (nonCirculantUnitPilot u k) = 1 := by
  fin_cases u <;> fin_cases k <;>
    simp [nonCirculantUnitPilot_apply, pythPhase_def, Complex.normSq_mk] <;> norm_num

/-- The columns of `nonCirculantUnitPilot` are orthogonal:
$\mathbf{P}^{\mathrm{H}}\mathbf{P} = 4\mathbf{I}_2$. -/
theorem nonCirculantUnitPilot_conjTranspose_mul :
    nonCirculantUnitPilotᴴ * nonCirculantUnitPilot = (4 : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_four, nonCirculantUnitPilot_apply,
      pythPhase_def, Complex.ext_iff] <;> norm_num

/-- The Gram matrix $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ of `nonCirculantUnitPilot` is not
circulant. -/
theorem not_isCirculant_nonCirculantUnitPilot_mul_conjTranspose :
    ¬ IsCirculant (nonCirculantUnitPilot * nonCirculantUnitPilotᴴ) := by
  intro hcirc
  have hval : (nonCirculantUnitPilot * nonCirculantUnitPilotᴴ) 2 3 =
      (nonCirculantUnitPilot * nonCirculantUnitPilotᴴ) 0 1 := by
    simpa [show (3 : Fin 4) - 2 = 1 by decide] using (isCirculant_def _).mp hcirc 2 3
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, nonCirculantUnitPilot_apply,
    pythPhase_def, Fin.reduceEq, ↓reduceIte] at hval
  have hre := congrArg Complex.re hval; norm_num at hre

private lemma phi_nc_upper :
    let Φ := pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot
    Φ 0 1 = ⟨omegaArcsin (5 / 14), omegaArcsin (5 / 14)⟩ ∧ Φ 0 2 = 0 ∧
      Φ 0 3 = ⟨1 / 3, omegaArcsin (1 / 14)⟩ ∧
      Φ 1 2 = ⟨omegaArcsin (5 / 14), omegaArcsin (5 / 14)⟩ ∧
      Φ 1 3 = 0 ∧ Φ 2 3 = ⟨-omegaArcsin (1 / 14), 1 / 3⟩ := by
  have hs {u v : Fin 4} (huv : u ≠ v) {z : ℂ}
      (hz : ∑ k : Fin 2, nonCirculantUnitPilot u k * star (nonCirculantUnitPilot v k) = z) :
      pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot u v =
        ⟨omegaArcsin (5 / 14 * z.re), -omegaArcsin (5 / 14 * z.im)⟩ := by
    rw [pilotQuantizedCorrMat_apply_offDiag _ _ _ huv, ← Complex.re_sum, ← Complex.im_sum, hz,
      show ((5 / 4 : ℝ) * z.re) / ((5 / 4 : ℝ) * (2 : ℕ) + 1) = 5 / 14 * z.re by ring,
      show ((5 / 4 : ℝ) * z.im) / ((5 / 4 : ℝ) * (2 : ℕ) + 1) = 5 / 14 * z.im by ring]
  have h1m1 {u v : Fin 4} (h : u ≠ v)
      (hz : ∑ k : Fin 2, nonCirculantUnitPilot u k * star (nonCirculantUnitPilot v k) = ⟨1, -1⟩) :
      pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot u v =
        ⟨omegaArcsin (5 / 14), omegaArcsin (5 / 14)⟩ := by rw [hs h hz]; norm_num [omegaArcsin_neg]
  have h0 {u v : Fin 4} (h : u ≠ v)
      (hz : ∑ k : Fin 2, nonCirculantUnitPilot u k * star (nonCirculantUnitPilot v k) = 0) :
      pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot u v = 0 := by
    rw [hs h hz]; apply Complex.ext <;> simp
  refine ⟨h1m1 (by decide) (by rw [Fin.sum_univ_two]; apply Complex.ext <;> simp),
    h0 (by decide) (by rw [Fin.sum_univ_two]; apply Complex.ext <;> simp), ?_,
    h1m1 (by decide) (by rw [Fin.sum_univ_two]; apply Complex.ext <;> simp),
    h0 (by decide) (by rw [Fin.sum_univ_two]; apply Complex.ext <;> simp [pythPhase_def]), ?_⟩
  · rw [hs (by decide) (z := ⟨7 / 5, -1 / 5⟩)
      (by rw [Fin.sum_univ_two]; apply Complex.ext <;> simp [pythPhase_def] <;> norm_num)]
    norm_num [show (5 / 14 : ℝ) * (7 / 5) = 1 / 2 by norm_num,
      show (5 / 14 : ℝ) * (-1 / 5) = -(1 / 14) by norm_num, omegaArcsin_half, omegaArcsin_neg]
  · rw [hs (by decide) (z := ⟨-1 / 5, -7 / 5⟩)
      (by rw [Fin.sum_univ_two]; apply Complex.ext <;> simp [pythPhase_def] <;> norm_num)]
    norm_num [show (5 / 14 : ℝ) * (-1 / 5) = -(1 / 14) by norm_num,
      show (5 / 14 : ℝ) * (-7 / 5) = -(1 / 2) by norm_num, omegaArcsin_neg, omegaArcsin_half]

private lemma phi_nc_sym (u v : Fin 4) :
    pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot v u =
      star (pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot u v) := by
  have h := congrFun (congrFun (isHermitian_pilotQuantizedCorrMat (5 / 4) 2
    nonCirculantUnitPilot).eq v) u
  rw [conjTranspose_apply] at h; exact h.symm

/-- For $\rho = 5/4, K = 2$, the quantized pilot correlation matrix $\boldsymbol{\Phi}$ of
`nonCirculantUnitPilot` is positive definite (hence invertible). -/
theorem posDef_pilotQuantizedCorrMat_nonCirculantUnitPilot :
    (pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot).PosDef := by
  let Φ := pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ :
      Φ 0 1 = ⟨omegaArcsin (5 / 14), omegaArcsin (5 / 14)⟩ ∧ Φ 0 2 = 0 ∧
        Φ 0 3 = ⟨1 / 3, omegaArcsin (1 / 14)⟩ ∧
        Φ 1 2 = ⟨omegaArcsin (5 / 14), omegaArcsin (5 / 14)⟩ ∧
        Φ 1 3 = 0 ∧ Φ 2 3 = ⟨-omegaArcsin (1 / 14), 1 / 3⟩ := phi_nc_upper
  have hdiag (u : Fin 4) : Φ u u = 1 := pilotQuantizedCorrMat_apply_diag _ _ _ u
  have hsym (u v : Fin 4) : Φ v u = star (Φ u v) := phi_nc_sym u v
  have ha := abs_omegaArcsin_le_third (by norm_num : |(5 / 14 : ℝ)| ≤ 1 / 2)
  have hc := abs_omegaArcsin_le_third (by norm_num : |(1 / 14 : ℝ)| ≤ 1 / 2)
  have h13_le : |(1 / 3 : ℝ)| ≤ 1 / 3 := by norm_num
  have n01 : ‖Φ 0 1‖ ≤ √2 / 3 := h01 ▸ norm_mk_le_sqrt2_div3 ha ha
  have n02 : ‖Φ 0 2‖ = 0 := by rw [h02, norm_zero]
  have n03 : ‖Φ 0 3‖ ≤ √2 / 3 := h03 ▸ norm_mk_le_sqrt2_div3 h13_le hc
  have n12 : ‖Φ 1 2‖ ≤ √2 / 3 := h12 ▸ norm_mk_le_sqrt2_div3 ha ha
  have n13 : ‖Φ 1 3‖ = 0 := by rw [h13, norm_zero]
  have n23 : ‖Φ 2 3‖ ≤ √2 / 3 := h23 ▸ norm_mk_le_sqrt2_div3 (by simpa using hc) h13_le
  have hsqrt2 : 2 * √2 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine (isHermitian_pilotQuantizedCorrMat (5 / 4) 2
    nonCirculantUnitPilot).posDef_of_isStrictlyRowDiagDominant
    (fun u ↦ by simp) ((Matrix.isStrictlyRowDiagDominant_iff).mpr fun u ↦ ?_)
  change ∑ j ∈ Finset.univ.erase u, ‖Φ u j‖ < ‖Φ u u‖; rw [hdiag u, norm_one]
  have hsub := Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) (fun v ↦ ‖Φ u v‖)
    (Finset.mem_univ u)
  rw [Fin.sum_univ_four, hdiag u, norm_one] at hsub
  rw [show ∑ j ∈ Finset.univ.erase u, ‖Φ u j‖ = ‖Φ u 0‖ + ‖Φ u 1‖ + ‖Φ u 2‖ + ‖Φ u 3‖ - 1 by
    linarith]
  fin_cases u
  · change ‖Φ 0 0‖ + ‖Φ 0 1‖ + ‖Φ 0 2‖ + ‖Φ 0 3‖ - 1 < 1; rw [hdiag 0, norm_one]; linarith
  · change ‖Φ 1 0‖ + ‖Φ 1 1‖ + ‖Φ 1 2‖ + ‖Φ 1 3‖ - 1 < 1
    rw [hsym 0 1, norm_star, hdiag 1, norm_one]; linarith
  · change ‖Φ 2 0‖ + ‖Φ 2 1‖ + ‖Φ 2 2‖ + ‖Φ 2 3‖ - 1 < 1
    rw [hsym 0 2, norm_star, hsym 1 2, norm_star, hdiag 2, norm_one]; linarith
  · change ‖Φ 3 0‖ + ‖Φ 3 1‖ + ‖Φ 3 2‖ + ‖Φ 3 3‖ - 1 < 1
    rw [hsym 0 3, norm_star, hsym 1 3, norm_star, hsym 2 3, norm_star, hdiag 3, norm_one]; linarith

/-- For $\rho = 5/4, K = 2$, the inverse quantized pilot correlation bilinear form between the
two unit-modulus orthogonal columns of `nonCirculantUnitPilot` is strictly nonzero. -/
theorem pilotCorrBilin_nonCirculantUnitPilot_ne_zero :
    pilotCorrBilin (pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot)⁻¹
      nonCirculantUnitPilot 1 0 ≠ 0 := by
  let Φ := pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot
  have hΦ_det : IsUnit Φ.det :=
    (Matrix.isUnit_iff_isUnit_det Φ).mp posDef_pilotQuantizedCorrMat_nonCirculantUnitPilot.isUnit
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ :
      Φ 0 1 = ⟨omegaArcsin (5 / 14), omegaArcsin (5 / 14)⟩ ∧ Φ 0 2 = 0 ∧
        Φ 0 3 = ⟨1 / 3, omegaArcsin (1 / 14)⟩ ∧
        Φ 1 2 = ⟨omegaArcsin (5 / 14), omegaArcsin (5 / 14)⟩ ∧
        Φ 1 3 = 0 ∧ Φ 2 3 = ⟨-omegaArcsin (1 / 14), 1 / 3⟩ := phi_nc_upper
  have hdiag (u : Fin 4) : Φ u u = 1 := pilotQuantizedCorrMat_apply_diag _ _ _ u
  have hsym (u v : Fin 4) : Φ v u = star (Φ u v) := phi_nc_sym u v
  let a := omegaArcsin (5 / 14); let c := omegaArcsin (1 / 14)
  have ha_nn : 0 ≤ a := omegaArcsin_nonneg (by norm_num)
  have hc_nn : 0 ≤ c := omegaArcsin_nonneg (by norm_num)
  have ha_le : a ≤ 1 / 3 := (abs_le.mp (abs_omegaArcsin_le_third (by norm_num))).2
  have hc_le : c ≤ 1 / 3 := (abs_le.mp (abs_omegaArcsin_le_third (by norm_num))).2
  have hd₁_pos : (0 : ℝ) < 1 - 4 * a ^ 2 := by nlinarith
  have hd₂_pos : (0 : ℝ) < 7 / 9 - 2 * c ^ 2 := by nlinarith
  let d₁ : ℂ := ⟨1 - 4 * a ^ 2, 0⟩; let d₂ : ℂ := ⟨7 / 9 - 2 * c ^ 2, 0⟩; let d : ℂ := d₁ * d₂
  have hd_ne : d ≠ 0 := mul_ne_zero (fun h ↦ hd₁_pos.ne' (congrArg Complex.re h))
    (fun h ↦ hd₂_pos.ne' (congrArg Complex.re h))
  let w₁ : ℂ := d₂ * ⟨1 - 2 * a, 0⟩; let w₃ : ℂ := d₁ * ⟨4 / 15 + c, -7 / 15 + c⟩
  let w₀ : ℂ := d - (⟨a, a⟩ * w₁ + ⟨1 / 3, c⟩ * w₃)
  let w₂ : ℂ := d - (⟨a, -a⟩ * w₁ + ⟨-c, 1 / 3⟩ * w₃)
  let w : Fin 4 → ℂ := fun u ↦ if u = 0 then w₀ else if u = 1 then w₁ else if u = 2 then w₂ else w₃
  have hsolve : Φ *ᵥ w = d • (fun v ↦ star (nonCirculantUnitPilot v 0)) := by
    ext u; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
    fin_cases u
    · change Φ 0 0 * w 0 + Φ 0 1 * w 1 + Φ 0 2 * w 2 + Φ 0 3 * w 3 =
        d * star (nonCirculantUnitPilot 0 0)
      rw [hdiag 0, h01, h02, h03]; simp [w, w₀, nonCirculantUnitPilot_apply, a, c]; ring
    · change Φ 1 0 * w 0 + Φ 1 1 * w 1 + Φ 1 2 * w 2 + Φ 1 3 * w 3 =
        d * star (nonCirculantUnitPilot 1 0)
      rw [hsym 0 1, h01, hdiag 1, h12, h13]; apply Complex.ext <;>
        simp [w, w₀, w₁, w₂, d, d₁, a, nonCirculantUnitPilot_apply] <;> ring
    · change Φ 2 0 * w 0 + Φ 2 1 * w 1 + Φ 2 2 * w 2 + Φ 2 3 * w 3 =
        d * star (nonCirculantUnitPilot 2 0)
      rw [hsym 0 2, h02, star_zero, hsym 1 2, h12, hdiag 2, h23]; apply Complex.ext <;>
        simp [w, w₂, nonCirculantUnitPilot_apply, a, c] <;> ring
    · change Φ 3 0 * w 0 + Φ 3 1 * w 1 + Φ 3 2 * w 2 + Φ 3 3 * w 3 =
        d * star (nonCirculantUnitPilot 3 0)
      rw [hsym 0 3, h03, hsym 1 3, h13, star_zero, hsym 2 3, h23, hdiag 3]; apply Complex.ext <;>
        simp [w, w₀, w₂, w₃, d, d₂, c, nonCirculantUnitPilot_apply, pythPhase_def] <;> ring
  have hinv_solve : Φ⁻¹ *ᵥ (fun v ↦ star (nonCirculantUnitPilot v 0)) = d⁻¹ • w := by
    rw [← inv_smul_smul₀ hd_ne (Φ⁻¹ *ᵥ _), ← Matrix.mulVec_smul, ← hsolve,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Φ hΦ_det, Matrix.one_mulVec]
  have hdot_im : ((fun u ↦ nonCirculantUnitPilot u 1) ⬝ᵥ w).im =
      (2 / 5 : ℝ) * (1 - 2 * a) * ((-16 / 3 + 2 * c) * a + 11 / 9 + c - 10 * c ^ 2) := by
    rw [dotProduct, Fin.sum_univ_four]; simp [pythPhase_def, w, d, d₁, d₂, w₀, w₁, w₂, w₃]; ring
  have hba := arcsin_bounds_on_Icc (by norm_num : (0 : ℝ) ≤ 5 / 14) le_rfl
  have hbc := arcsin_bounds_on_Icc (by norm_num : (0 : ℝ) ≤ 1 / 14) (by norm_num)
  have hlb : 2 / 3.1416 ≤ 2 / π :=
    div_le_div_of_nonneg_left (by norm_num) Real.pi_pos Real.pi_lt_d4.le
  have hub : 2 / π ≤ 2 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d4.le
  have ha_ub : a ≤ 2 / 3.1415 * (5 / 14 + 4 / 21 * (5 / 14) ^ 3) := by
    dsimp only [a]; rw [omegaArcsin_def]
    nlinarith [hba.2, Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 5 / 14)]
  have hc_lb : 2 / 3.1416 * (1 / 14) ≤ c := by
    dsimp only [c]; rw [omegaArcsin_def]; nlinarith [hbc.1]
  have hc_ub : c ≤ 2 / 3.1415 * (1 / 14 + 4 / 21 * (1 / 14) ^ 3) := by
    dsimp only [c]; rw [omegaArcsin_def]
    nlinarith [hbc.2, Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 14)]
  have hc_sq_ub : c ^ 2 ≤ (2 / 3.1415 * (1 / 14 + 4 / 21 * (1 / 14) ^ 3)) ^ 2 :=
    pow_le_pow_left₀ hc_nn hc_ub 2
  have him_pos : 0 < ((fun u ↦ nonCirculantUnitPilot u 1) ⬝ᵥ w).im := by
    rw [hdot_im]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by nlinarith)
  rw [pilotCorrBilin_def, hinv_solve, dotProduct_smul, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero hd_ne) fun h ↦ him_pos.ne' (by rw [h]; rfl)

/-- Counterexample witnessing that asymptotic orthogonality of the 1-bit BLMMSE channel
estimates fails almost surely in general even for unit-modulus orthogonal pilots, constructed at
$\rho = 5/4, K = 2, \tau = 4$ with `nonCirculantUnitPilot`. -/
theorem nonCirculantUnitPilot_asymptoticOrthogonality_counterexample :
    (0 : ℝ) < 5 / 4 ∧ Fintype.card (Fin 2) = 2 ∧
      (∀ u : Fin 4, ∀ k : Fin 2, Complex.normSq (nonCirculantUnitPilot u k) = 1) ∧
      nonCirculantUnitPilotᴴ * nonCirculantUnitPilot = (4 : ℂ) • 1 ∧
      (pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot).PosDef ∧
      IsUnit (pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot).det ∧
      pilotCorrBilin (pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot)⁻¹
        nonCirculantUnitPilot 1 0 ≠ 0 ∧
      (∀ᵐ ω ∂iidRayleighAntennaProductLaw (Fin 2) (Fin 4),
        ¬ Tendsto (normalizedChannelEstInner (5 / 4) 2 nonCirculantUnitPilot 0 1 ω) atTop (𝓝 0)) ∧
      ¬ (∀ᵐ ω ∂iidRayleighAntennaProductLaw (Fin 2) (Fin 4),
        Tendsto (normalizedChannelEstInner (5 / 4) 2 nonCirculantUnitPilot 0 1 ω) atTop (𝓝 0)) := by
  have hP_row : ∀ u : Fin 4, ∑ k : Fin 2, Complex.normSq (nonCirculantUnitPilot u k) = (2 : ℝ) :=
    fun u ↦ by simp only [Fin.sum_univ_two, nonCirculantUnitPilot_normSq_eq_one]; norm_num
  have hΦ_pos := posDef_pilotQuantizedCorrMat_nonCirculantUnitPilot
  have hΦ_det : IsUnit (pilotQuantizedCorrMat (5 / 4) 2 nonCirculantUnitPilot).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hΦ_pos.isUnit
  have hcol : ∀ k : Fin 2, (fun u ↦ nonCirculantUnitPilot u k) ≠ 0 := fun k h ↦ by
    have h0 := congrFun h 0; fin_cases k <;> simp [nonCirculantUnitPilot_apply] at h0
  have hb := pilotCorrBilin_nonCirculantUnitPilot_ne_zero
  exact ⟨by norm_num, Fintype.card_fin 2, nonCirculantUnitPilot_normSq_eq_one,
    nonCirculantUnitPilot_conjTranspose_mul, hΦ_pos, hΦ_det, hb,
    ae_not_tendsto_normalizedChannelEstInner_zero (by norm_num) 2 (Fintype.card_fin 2)
      nonCirculantUnitPilot hP_row hΦ_det (hcol 0) (hcol 1) hb,
    not_ae_tendsto_normalizedChannelEstInner_zero (by norm_num) 2 (Fintype.card_fin 2)
      nonCirculantUnitPilot hP_row hΦ_det (hcol 0) (hcol 1) hb⟩

end Papers.arxiv_2312_04183
end
