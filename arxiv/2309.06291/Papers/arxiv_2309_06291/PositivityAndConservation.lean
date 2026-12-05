module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "Existence and uniqueness of periodic pseudospherical surfaces emanating from Cauchy
   problems", arXiv:2309.06291v1, https://arxiv.org/abs/2309.06291v1, DOI:
   https://doi.org/10.1098/rspa.2023.0670. Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06291.LocalWellPosedness
public import Papers.arxiv_2309_06291.PseudosphericalForms

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Classical Spacetime Regularity, Positivity Persistence, and Conservation Laws

Formalizes classical `C^{3,1}` spacetime regularity of `H^4(𝕊)` solutions of `(1.0.5)`,
equivalence with `(1.0.1)` / `(1.0.2)` on `ℝ × (0, T)`, the momentum transport-Riccati
identity, Theorem 4.1 (`\label{thm4.1}`), the Green-kernel bounds (`main.tex:944-945`),
and Lemma 4.1 (`\label{lem4.1}`) of Mutlubas–Freire (`arXiv:2309.06291`).

## Main declarations

- `Papers.«arxiv-2309.06291».novikovSpacetime`,
  `Papers.«arxiv-2309.06291».novikovMomentum`,
  `Papers.«arxiv-2309.06291».novikovOpenStrip`.
- `Papers.«arxiv-2309.06291».hasDerivWithinAt_novikovMomentum_eval`,
  `Papers.«arxiv-2309.06291».isC31On_and_residual_novikovSpacetime`.
- `Papers.«arxiv-2309.06291».thm4_1`, `Papers.«arxiv-2309.06291».lem4_1`,
  `Papers.«arxiv-2309.06291».novikovGreenN2`, `Papers.«arxiv-2309.06291».novikovGreenNInf`,
  `Papers.«arxiv-2309.06291».novikovGreenKernel_bounds`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06291

open Filter MeasureTheory MovingFrame PeriodicBessel QuasilinearEvolution Set
open scoped ContDiff ENNReal InnerProductSpace Real RealInnerProductSpace Topology
open scoped Papers.arxiv_2309_06291

/-! ### 1. Spacetime Realization, Momentum Operator, and Classical `(1.0.1)` Regularity -/

/-- Spacetime evaluation `(x, t) ↦ u(t)(x)` of a Sobolev trajectory `u : ℝ → H^s(𝕊)`
(`s > 1 / 2`). -/
@[expose] def novikovSpacetime (s : ℝ) (hs : 1 / 2 < s) (u : ℝ → PeriodicSobolev s)
    (p : ℝ × ℝ) : ℝ :=
  toPeriodicFun 1 hs (u p.2) p.1

@[simp] theorem novikovSpacetime_apply (s : ℝ) (hs : 1 / 2 < s) (u : ℝ → PeriodicSobolev s)
    (x t : ℝ) : novikovSpacetime s hs u (x, t) = toPeriodicFun 1 hs (u t) x := by rfl

/-- Helmholtz momentum `m = u - u_{xx}` (`\label{thm4.1}`, `main.tex:817`) for `u ∈ H^s(𝕊)`
(`s ≥ 2`), valued in `H^{s-2}(𝕊)`. -/
@[expose] def novikovMomentum (s : ℝ) (_hs : 2 ≤ s) (u : PeriodicSobolev s) :
    PeriodicSobolev (s - 2) :=
  inclusion (by linarith : s - 2 ≤ s) u -
    iterDerivCLM 1 2 (by push_cast; linarith : (s - 2) + (2 : ℕ) ≤ s) u

theorem novikovMomentum_def (s : ℝ) (hs : 2 ≤ s) (u : PeriodicSobolev s) :
    novikovMomentum s hs u =
      inclusion (by linarith : s - 2 ≤ s) u -
        iterDerivCLM 1 2 (by push_cast; linarith : (s - 2) + (2 : ℕ) ≤ s) u := rfl

@[simp] theorem coeff_novikovMomentum (s : ℝ) (hs : 2 ≤ s) (u : PeriodicSobolev s) (k : ℤ) :
    (novikovMomentum s hs u).coeff k = (1 + besselFreq 1 k ^ 2) • u.coeff k := by
  have heq : novikovMomentum s hs u =
      helmholtzOp 1 1 (s - 2) (inclusion (by linarith : (s - 2) + 2 ≤ s) u) := by
    ext n; simp [novikovMomentum, helmholtzOp_eq_sub_iterDerivCLM]
  rw [heq, coeff_helmholtzOp, one_mul, coeff_inclusion]

theorem helmholtzInv_novikovMomentum (s : ℝ) (hs : 2 ≤ s) (u : PeriodicSobolev s) :
    inclusion (by linarith : s ≤ (s - 2) + 2)
        (helmholtzInv 1 1 (s - 2) one_ne_zero (novikovMomentum s hs u)) = u := by
  have heq : novikovMomentum s hs u =
      helmholtzOp 1 1 (s - 2) (inclusion (by linarith : (s - 2) + 2 ≤ s) u) := by
    ext n; simp [novikovMomentum, helmholtzOp_eq_sub_iterDerivCLM]
  rw [heq, helmholtzInv_helmholtzOp]
  ext n; simp

theorem toPeriodicFun_novikovMomentum {s : ℝ} (hs : 5 / 2 < s) (u : PeriodicSobolev s) (x : ℝ) :
    toPeriodicFun 1 (by linarith : 1 / 2 < s - 2) (novikovMomentum s (by linarith) u) x =
      toPeriodicFun 1 (by linarith : 1 / 2 < s) u x -
        iteratedDeriv 2 (toPeriodicFun 1 (by linarith : 1 / 2 < s) u) x := by
  rw [novikovMomentum, toPeriodicFun_sub, toPeriodicFun_inclusion,
    iteratedDeriv_toPeriodicFun 1 2 (by linarith : 1 / 2 < s - 2) (by push_cast; linarith) u]

/-- Open positive time interval `(0, T)` (`{t : ℝ | 0 < t ∧ ENNReal.ofReal t < T}`). -/
@[expose] def novikovOpenStrip (T : ℝ≥0∞) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T}

@[simp] theorem novikovOpenStrip_top : novikovOpenStrip ⊤ = Ioi (0 : ℝ) := by
  ext t; simp [novikovOpenStrip]

theorem novikovOpenStrip_subset_lifespanIco (T : ℝ≥0∞) :
    novikovOpenStrip T ⊆ lifespanIco T :=
  fun _ ht ↦ ⟨ht.1.le, ht.2⟩

theorem isOpen_novikovOpenStrip (T : ℝ≥0∞) : IsOpen (novikovOpenStrip T) :=
  (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt ENNReal.continuous_ofReal continuous_const)

theorem isConnected_novikovOpenStrip {T : ℝ≥0∞} (hT : 0 < T) :
    IsConnected (novikovOpenStrip T) := by
  refine ⟨?_, ?_⟩
  · by_cases htop : T = ⊤
    · exact ⟨1, by simp [novikovOpenStrip, htop]⟩
    · refine ⟨T.toReal / 2, ?_, ?_⟩
      · have hpos : 0 < T.toReal := ENNReal.toReal_pos hT.ne' htop
        linarith
      · have hpos : 0 < T.toReal := ENNReal.toReal_pos hT.ne' htop
        calc ENNReal.ofReal (T.toReal / 2) < ENNReal.ofReal T.toReal :=
              ENNReal.ofReal_lt_ofReal_iff hpos |>.mpr (by linarith)
          _ = T := ENNReal.ofReal_toReal htop
  · refine Convex.isPreconnected fun a ha b hb w₁ w₂ hw₁ hw₂ hwsum ↦ ?_
    have hpos : 0 < w₁ * a + w₂ * b := by
      rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
      · simp only [zero_mul, zero_add] at hwsum ⊢
        rw [hwsum, one_mul]; exact hb.1
      · exact add_pos_of_pos_of_nonneg (mul_pos hw₁_pos ha.1) (mul_nonneg hw₂ hb.1.le)
    have hle_max : w₁ * a + w₂ * b ≤ max a b := by
      calc w₁ * a + w₂ * b ≤ w₁ * max a b + w₂ * max a b :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) hw₁)
              (mul_le_mul_of_nonneg_left (le_max_right a b) hw₂)
        _ = (w₁ + w₂) * max a b := by ring
        _ = max a b := by rw [hwsum, one_mul]
    refine ⟨hpos, (ENNReal.ofReal_le_ofReal hle_max).trans_lt ?_⟩
    rcases le_total a b with hab | hba
    · simpa [max_eq_right hab] using hb.2
    · simpa [max_eq_left hba] using ha.2

private lemma continuousOn_spacetime_eval {r : ℝ} (hr : 1 / 2 < r) {S : Set ℝ}
    {F : ℝ → PeriodicSobolev r} (hF : ContinuousOn F S) :
    ContinuousOn (fun p : ℝ × ℝ ↦ toPeriodicFun 1 hr (F p.2) p.1) ((univ : Set ℝ) ×ˢ S) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩ ε hε
  let L := toContinuousMap 1 hr
  have hC_pos : 0 < ‖L‖ + 1 := by positivity
  have hcont_x : ContinuousAt (toPeriodicFun 1 hr (F t₀)) x₀ :=
    (continuous_toPeriodicFun 1 hr (F t₀)).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_x (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hF t₀ ht₀
    ((ε / 2) / (‖L‖ + 1)) (div_pos (half_pos hε) hC_pos)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ⟨x, t⟩ ⟨_, ht⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hdx : dist x x₀ < δ₁ :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdt : dist t t₀ < δ₂ :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 : |toPeriodicFun 1 hr (F t) x - toPeriodicFun 1 hr (F t₀) x| < ε / 2 := by
    rw [← toPeriodicFun_sub]
    calc |toPeriodicFun 1 hr (F t - F t₀) x|
        = ‖L (F t - F t₀) (x : AddCircle (1 : ℝ))‖ := by
          rw [toPeriodicFun_def, Real.norm_eq_abs]
      _ ≤ ‖L‖ * ‖F t - F t₀‖ :=
          (ContinuousMap.norm_coe_le_norm _ _).trans (L.le_opNorm _)
      _ ≤ (‖L‖ + 1) * ‖F t - F t₀‖ := by gcongr; linarith
      _ < (‖L‖ + 1) * ((ε / 2) / (‖L‖ + 1)) := by
          gcongr
          simpa [dist_eq_norm] using hδ₂ t ht hdt
      _ = ε / 2 := mul_div_cancel₀ _ hC_pos.ne'
  have h2 : |toPeriodicFun 1 hr (F t₀) x - toPeriodicFun 1 hr (F t₀) x₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₁ hdx
  rw [Real.dist_eq]
  calc |toPeriodicFun 1 hr (F t) x - toPeriodicFun 1 hr (F t₀) x₀|
      = |(toPeriodicFun 1 hr (F t) x - toPeriodicFun 1 hr (F t₀) x) +
          (toPeriodicFun 1 hr (F t₀) x - toPeriodicFun 1 hr (F t₀) x₀)| := by ring_nf
    _ ≤ |toPeriodicFun 1 hr (F t) x - toPeriodicFun 1 hr (F t₀) x| +
          |toPeriodicFun 1 hr (F t₀) x - toPeriodicFun 1 hr (F t₀) x₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Full `H^{s-1}(𝕊)` evolution vector field `-A_Y(w) w + ι(f(w))` of `(1.0.5)`. -/
@[expose] def novikovRhsFull (s : ℝ) (hs : 3 / 2 < s) (w : PeriodicSobolev s) :
    PeriodicSobolev (s - 1) :=
  -(novikovOpAY s hs w w) + inclusion (by linarith : s - 1 ≤ s) (novikovForcing s hs w)

private lemma continuous_novikovRhsFull (s : ℝ) (hs : 3 / 2 < s) :
    Continuous (novikovRhsFull s hs) := by
  have heq : novikovRhsFull s hs = fun w : PeriodicSobolev s ↦
      (2 : ℝ) • mulCLM 1 (by linarith : 1 / 2 < s - 1)
          (inclusion (by linarith : s - 1 ≤ s) w)
          (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) w) +
        inclusion (by linarith : s - 1 ≤ s)
          (novikovNonlocalLinear s (mulCLM 1 (by linarith : 1 / 2 < s) w w)) := by
    ext w k
    simp [novikovRhsFull, novikovOpAY_apply, novikovForcing_def, coeff_mulCLM]
  rw [heq]
  have hbilin₁ : Continuous (fun w : PeriodicSobolev s ↦
      mulCLM 1 (by linarith : 1 / 2 < s - 1)
        (inclusion (by linarith : s - 1 ≤ s) w)
        (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) w)) :=
    (mulCLM 1 (by linarith : 1 / 2 < s - 1)).isBoundedBilinearMap.continuous.comp
      ((inclusion (T := 1) (by linarith : s - 1 ≤ s)).continuous.prodMk
        (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s)).continuous)
  have hbilin₂ : Continuous (fun w : PeriodicSobolev s ↦
      mulCLM 1 (by linarith : 1 / 2 < s) w w) :=
    (mulCLM 1 (by linarith : 1 / 2 < s)).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)
  exact (hbilin₁.const_smul (2 : ℝ)).add
    ((inclusion (T := 1) (by linarith : s - 1 ≤ s)).continuous.comp
      ((novikovNonlocalLinear s).continuous.comp hbilin₂))

/-- Bounded Helmholtz operator `1 - ∂_x² : H^3(𝕊) →L[ℝ] H^1(𝕊)`. -/
@[expose] def helmholtz4to1 : PeriodicSobolev (4 - 1) →L[ℝ] PeriodicSobolev 1 :=
  inclusion (by norm_num : (1 : ℝ) ≤ 4 - 1) -
    iterDerivCLM 1 2 (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4 - 1)

theorem helmholtz4to1_inclusion (w : PeriodicSobolev 4) :
    helmholtz4to1 (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) w) =
      inclusion (by norm_num : (1 : ℝ) ≤ 4 - 2) (novikovMomentum 4 (by norm_num) w) := by
  ext k; simp [helmholtz4to1, novikovMomentum]

theorem toPeriodicFun_helmholtz4to1_novikovRhsFull (w : PeriodicSobolev 4) (x : ℝ) :
    let U := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) w
    toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
        (helmholtz4to1 (novikovRhsFull 4 (by norm_num) w)) x =
      4 * U x * deriv U x + 2 * deriv U x ^ 2 + 2 * U x * iteratedDeriv 2 U x -
        6 * deriv U x * iteratedDeriv 2 U x - 2 * U x * iteratedDeriv 3 U x := by
  intro U
  have hU_c3 : ContDiff ℝ 3 U :=
    contDiff_toPeriodicFun 1 (m := 3) (by norm_num : (3 : ℝ) + 1 / 2 < 4) w
  have hdU_c2 : ContDiff ℝ 2 (deriv U) := (contDiff_succ_iff_deriv.mp hU_c3).2.2
  have hd2U_c1 : ContDiff ℝ 1 (deriv (deriv U)) := (contDiff_succ_iff_deriv.mp hdU_c2).2.2
  have hdU : deriv U = toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1)
      (derivCLM 1 (by norm_num : (4 - 1 : ℝ) + 1 ≤ 4) w) := by
    ext y; exact (hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1)
      (by norm_num : (4 - 1 : ℝ) + 1 ≤ 4) w y).deriv
  let sq_w : PeriodicSobolev 4 := mulCLM 1 (by norm_num : (1 / 2 : ℝ) < 4) w w
  let q_w : PeriodicSobolev (4 - 1) :=
    mulCLM 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1)
      (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) w)
      (derivCLM 1 (by norm_num : (4 - 1 : ℝ) + 1 ≤ 4) w)
  have hq_eq : -(novikovOpAY 4 (by norm_num) w w) = (2 : ℝ) • q_w := by
    rw [novikovOpAY_apply, neg_smul, neg_neg]
    congr 1; ext k; simp [q_w, coeff_mulCLM]
  have h1 : helmholtz4to1 (novikovRhsFull 4 (by norm_num) w) =
      (2 : ℝ) • inclusion (by norm_num : (1 : ℝ) ≤ 4 - 1) q_w -
        (2 : ℝ) • iterDerivCLM 1 2 (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4 - 1) q_w +
        (derivCLM 1 (by norm_num : (1 : ℝ) + 1 ≤ 4) sq_w +
          iterDerivCLM 1 2 (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4) sq_w) := by
    rw [novikovRhsFull, hq_eq, map_add, map_smul]
    simp only [helmholtz4to1, sub_apply, smul_sub]
    congr 1
    ext k
    have hpos : 0 < 1 + besselFreq 1 k ^ 2 := by positivity
    have hsq2 : ((2 * π * Complex.I * (k : ℂ)) ^ 2) = -((besselFreq 1 k : ℂ) ^ 2) := by
      simp only [besselFreq_def, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_intCast]
      calc (2 * ↑π * Complex.I * ↑k) ^ 2 = Complex.I ^ 2 * (2 * ↑π * ↑k) ^ 2 := by ring
        _ = -((2 * ↑π * ↑k) ^ 2) := by rw [Complex.I_sq]; ring
    simp only [novikovForcing_def, novikovNonlocalLinear_def, sq_w, FunLike.coe_add,
      Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      coeff_add, coeff_sub, coeff_inclusion, coeff_iterDerivCLM, coeff_derivCLM,
      coeff_helmholtzInv, Complex.ofReal_one, div_one, one_mul, Complex.real_smul]
    rw [hsq2]
    have hinv : ((1 + besselFreq 1 k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    push_cast at hinv ⊢
    field_simp [hinv]
    simp only [besselFreq_def, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hUsq : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) sq_w = fun y ↦ U y ^ 2 := by
    ext y; simp [sq_w, U, toPeriodicFun_def, sq]
  have hq : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1) q_w = fun y ↦ U y * deriv U y := by
    ext y
    have hinc_y : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1)
        (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) w) y = U y :=
      congrFun (toPeriodicFun_inclusion 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1)
        (by norm_num : (4 : ℝ) - 1 ≤ 4) w) y
    rw [hdU, ← hinc_y]
    simp [q_w, toPeriodicFun_def]
  have hd_sq : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
      (derivCLM 1 (by norm_num : (1 : ℝ) + 1 ≤ 4) sq_w) x = 2 * U x * deriv U x := by
    rw [← (hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 4) sq_w x).deriv, hUsq]
    have hd := (hU_c3.differentiable (by norm_num) x).hasDerivAt.pow 2
    change deriv (U ^ 2) x = _
    rw [hd.deriv]; ring
  have hd2_sq : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
      (iterDerivCLM 1 2 (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4) sq_w) x =
      2 * deriv U x ^ 2 + 2 * U x * iteratedDeriv 2 U x := by
    have hfun := congrFun (iteratedDeriv_toPeriodicFun 1 2 (by norm_num : (1 / 2 : ℝ) < 1)
      (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4) sq_w) x
    rw [← hfun, hUsq, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun y ↦ U y ^ 2) = fun y ↦ 2 * U y * deriv U y := by
      ext y
      change deriv (U ^ 2) y = _
      rw [((hU_c3.differentiable (by norm_num) y).hasDerivAt.pow 2).deriv]; ring
    rw [hd1]
    have hdU_diff : Differentiable ℝ (deriv U) := hdU_c2.differentiable (by norm_num)
    have hd2 := (((hU_c3.differentiable (by norm_num) x).hasDerivAt.const_mul 2).mul
      (hdU_diff x).hasDerivAt).deriv
    change deriv ((fun y ↦ 2 * U y) * deriv U) x = _
    rw [hd2, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  have hd2_q : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
      (iterDerivCLM 1 2 (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4 - 1) q_w) x =
      3 * deriv U x * iteratedDeriv 2 U x + U x * iteratedDeriv 3 U x := by
    have hfun := congrFun (iteratedDeriv_toPeriodicFun 1 2 (by norm_num : (1 / 2 : ℝ) < 1)
      (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4 - 1) q_w) x
    rw [← hfun, hq, iteratedDeriv_succ, iteratedDeriv_one]
    have hstep1 : deriv (fun y ↦ U y * deriv U y) =
        fun y ↦ deriv U y ^ 2 + U y * deriv (deriv U) y := by
      ext y
      have hd := ((hU_c3.differentiable (by norm_num) y).hasDerivAt.mul
        ((hdU_c2.differentiable (by norm_num) y).hasDerivAt)).deriv
      change deriv (U * deriv U) y = _
      simpa [sq] using hd
    rw [hstep1]
    have hstep2 := (((hdU_c2.differentiable (by norm_num) x).hasDerivAt.pow 2).add
      ((hU_c3.differentiable (by norm_num) x).hasDerivAt.mul
        ((hd2U_c1.differentiable one_ne_zero x).hasDerivAt))).deriv
    change deriv (deriv U ^ 2 + U * deriv (deriv U)) x = _
    rw [hstep2]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    ring
  rw [h1, toPeriodicFun_add, toPeriodicFun_sub, toPeriodicFun_add, toPeriodicFun_smul,
    toPeriodicFun_smul, toPeriodicFun_inclusion, hq, hd2_q, hd_sq, hd2_sq]
  ring

/-- Pointwise transport-Riccati momentum evolution on `lifespanIco T` for any `H^4(𝕊)` solution
of `(1.0.5)`. -/
theorem hasDerivWithinAt_novikovMomentum_eval {u₀ : PeriodicSobolev 4} {T : ℝ≥0∞}
    {u : ℝ → PeriodicSobolev 4}
    (hu : IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
      (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ T u)
    {t : ℝ} (ht : t ∈ lifespanIco T) (x : ℝ) :
    let U := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (u t)
    let M := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
      (novikovMomentum 4 (by norm_num) (u t))
    HasDerivWithinAt
      (fun τ ↦ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
        (novikovMomentum 4 (by norm_num) (u τ)) x)
      (2 * U x * deriv M x + (6 * deriv U x - 2 * U x) * M x + 2 * (U x - deriv U x) ^ 2)
      (lifespanIco T) t := by
  intro U M
  let ev : PeriodicSobolev 1 →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
      (toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 1))
  let L : PeriodicSobolev (4 - 1) →L[ℝ] ℝ := ev.comp helmholtz4to1
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
  have hfun : (L ∘ (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) ∘ u)) =
      fun τ ↦ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
        (novikovMomentum 4 (by norm_num) (u τ)) x := by
    ext τ
    simp only [L, ev, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousMap.evalCLM_apply, ← toPeriodicFun_def, helmholtz4to1_inclusion,
      toPeriodicFun_inclusion]
  have hdM : deriv M x = deriv U x - iteratedDeriv 3 U x := by
    have hM_eq : M = fun y ↦ U y - iteratedDeriv 2 U y := by
      ext y; exact toPeriodicFun_novikovMomentum (by norm_num : (5 / 2 : ℝ) < 4) (u t) y
    have hU_c3 : ContDiff ℝ 3 U :=
      contDiff_toPeriodicFun 1 (m := 3) (by norm_num : (3 : ℝ) + 1 / 2 < 4) (u t)
    have hdU_c2 : ContDiff ℝ 2 (deriv U) := (contDiff_succ_iff_deriv.mp hU_c3).2.2
    have hd2U_c1 : ContDiff ℝ 1 (deriv (deriv U)) := (contDiff_succ_iff_deriv.mp hdU_c2).2.2
    have hd2_diff : DifferentiableAt ℝ (iteratedDeriv 2 U) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hd2U_c1.differentiable one_ne_zero x
    rw [hM_eq]
    change deriv (U - iteratedDeriv 2 U) x = _
    rw [((hU_c3.differentiable (by norm_num) x).hasDerivAt.sub hd2_diff.hasDerivAt).deriv,
      ← iteratedDeriv_succ]
  have hval : L (novikovRhsFull 4 (by norm_num) (u t)) =
      2 * U x * deriv M x + (6 * deriv U x - 2 * U x) * M x + 2 * (U x - deriv U x) ^ 2 := by
    simp only [L, ev, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
      ← toPeriodicFun_def]
    rw [toPeriodicFun_helmholtz4to1_novikovRhsFull (u t) x, hdM,
      show M x = U x - iteratedDeriv 2 U x from
        toPeriodicFun_novikovMomentum (by norm_num : (5 / 2 : ℝ) < 4) (u t) x]
    ring
  rw [hfun] at hd
  exact hval ▸ hd

/-- Every `H^4(𝕊)` solution of `(1.0.5)` on `lifespanIco T` defines an `IsC31On` classical
spacetime function on `ℝ × novikovOpenStrip T` solving `novikovResidual = 0` (`(1.0.1)`). -/
theorem isC31On_and_residual_novikovSpacetime {u₀ : PeriodicSobolev 4} {T : ℝ≥0∞}
    {u : ℝ → PeriodicSobolev 4}
    (hu : IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
      (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ T u) :
    let u_st := novikovSpacetime 4 (by norm_num : (1 / 2 : ℝ) < 4) u
    let U := (univ : Set ℝ) ×ˢ novikovOpenStrip T
    IsC31On U u_st ∧ IsXPeriodic u_st ∧
      (∀ x : ℝ, u_st (x, 0) = toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) u₀ x) ∧
      (∀ p ∈ U, novikovResidual u_st p = 0) := by
  intro u_st U
  let J := novikovOpenStrip T
  have hJ_open : IsOpen J := isOpen_novikovOpenStrip T
  have hU_open : IsOpen U := isOpen_univ.prod hJ_open
  let v : ℝ → PeriodicSobolev (4 - 1) := fun t ↦ novikovRhsFull 4 (by norm_num) (u t)
  have hv_cont : ContinuousOn v J :=
    (continuous_novikovRhsFull 4 (by norm_num)).comp_continuousOn
      (hu.continuousOn.mono (novikovOpenStrip_subset_lifespanIco T))
  have hu_cont : ContinuousOn u J :=
    hu.continuousOn.mono (novikovOpenStrip_subset_lifespanIco T)
  have hderiv_J : ∀ t ∈ J,
      HasDerivAt (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) ∘ u) (v t) t := fun t ht ↦
    (hu.hasDerivWithinAt (novikovOpenStrip_subset_lifespanIco T ht)).hasDerivAt
      (Filter.mem_of_superset (hJ_open.mem_nhds ht) (novikovOpenStrip_subset_lifespanIco T))
  have hpt_eq : ∀ p ∈ U,
      HasDerivAt (fun t ↦ u_st (p.1, t))
        (toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1) (v p.2) p.1) p.2 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    let ev0 : PeriodicSobolev (4 - 1) →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
        (toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1))
    have hd := ev0.hasFDerivAt.comp_hasDerivAt t (hderiv_J t ht)
    have hfun : (ev0 ∘ (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) ∘ u)) =
        fun τ ↦ u_st (x, τ) := by
      ext τ
      simp only [ev0, u_st, novikovSpacetime_apply, Function.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, ← toPeriodicFun_def,
        toPeriodicFun_inclusion]
    have hev0 : ev0 (v t) = toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1) (v t) x := by
      simp only [ev0, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
        ← toPeriodicFun_def]
    rwa [hfun, hev0] at hd
  have hpt_val : ∀ p ∈ U,
      partialT u_st p = toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1) (v p.2) p.1 :=
    fun p hp ↦ by rw [partialT_def]; exact (hpt_eq p hp).deriv
  have hpx_val : ∀ (x t : ℝ),
      partialX u_st (x, t) =
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3)
          (derivCLM 1 (by norm_num : (3 : ℝ) + 1 ≤ 4) (u t)) x := fun x t ↦ by
    rw [partialX_apply]
    exact (hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3)
      (by norm_num : (3 : ℝ) + 1 ≤ 4) (u t) x).deriv
  have hpxx_val : ∀ (x t : ℝ),
      iterPartialX 2 u_st (x, t) =
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 2)
          (iterDerivCLM 1 2 (by push_cast; norm_num : (2 : ℝ) + (2 : ℕ) ≤ 4) (u t)) x := by
    intro x t
    rw [iterPartialX_two, partialX_apply, funext fun y ↦ hpx_val y t,
      (hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 2)
        (by norm_num : (2 : ℝ) + 1 ≤ 3) _ x).deriv]
    exact congrArg (fun q ↦ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 2) q x)
      (by ext k; simp [coeff_iterDerivCLM, pow_two, mul_assoc])
  have hpxxx_val : ∀ (x t : ℝ),
      iterPartialX 3 u_st (x, t) =
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
          (iterDerivCLM 1 3 (by push_cast; norm_num : (1 : ℝ) + (3 : ℕ) ≤ 4) (u t)) x := by
    intro x t
    rw [iterPartialX_succ, partialX_apply, funext fun y ↦ hpxx_val y t,
      (hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) + 1 ≤ 2) _ x).deriv]
    exact congrArg (fun q ↦ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) q x)
      (by ext k; simp [coeff_iterDerivCLM, pow_succ, mul_assoc])
  have hptx_val : ∀ p ∈ U,
      partialX (partialT u_st) p =
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 2)
          (derivCLM 1 (by norm_num : (2 : ℝ) + 1 ≤ 4 - 1) (v p.2)) p.1 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    rw [partialX_apply]
    have heq_slice : (fun y ↦ partialT u_st (y, t)) =
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 1) (v t) :=
      funext fun y ↦ hpt_val (y, t) ⟨trivial, ht⟩
    rw [heq_slice]
    exact (hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 2)
      (by norm_num : (2 : ℝ) + 1 ≤ 4 - 1) (v t) x).deriv
  have hptxx_val : ∀ p ∈ U,
      iterPartialX 2 (partialT u_st) p =
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
          (iterDerivCLM 1 2 (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4 - 1) (v p.2)) p.1 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    rw [iterPartialX_two, partialX_apply]
    have heq_slice : (fun y ↦ partialX (partialT u_st) (y, t)) =
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 2)
          (derivCLM 1 (by norm_num : (2 : ℝ) + 1 ≤ 4 - 1) (v t)) :=
      funext fun y ↦ hptx_val (y, t) ⟨trivial, ht⟩
    rw [heq_slice, (hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) _ x).deriv]
    exact congrArg (fun q ↦ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) q x)
      (by ext k; simp [coeff_iterDerivCLM, pow_two, mul_assoc])
  have hc31 : IsC31On U u_st := by
    refine IsC31On.of_partials hU_open
      (fun t ↦ (contDiff_toPeriodicFun 1 (m := 3)
        (by norm_num : (3 : ℝ) + 1 / 2 < 4) (u t)).contDiffOn)
      (fun t ↦ ?_)
      (fun p hp ↦ (hpt_eq p hp).differentiableAt)
      (fun p hp ↦ ?_)
      (fun p hp ↦ ?_)
      ((continuousOn_spacetime_eval (by norm_num)
        ((derivCLM 1 (by norm_num : (3 : ℝ) + 1 ≤ 4)).continuous.comp_continuousOn hu_cont)).congr
          fun p _ ↦ hpx_val p.1 p.2)
      ((continuousOn_spacetime_eval (by norm_num) hv_cont).congr hpt_val)
      ((continuousOn_spacetime_eval (by norm_num)
        ((iterDerivCLM 1 2 (by push_cast; norm_num : (2 : ℝ) + (2 : ℕ) ≤ 4)).continuous
          |>.comp_continuousOn hu_cont)).congr fun p _ ↦ hpxx_val p.1 p.2)
      ((continuousOn_spacetime_eval (by norm_num)
        ((derivCLM 1 (by norm_num : (2 : ℝ) + 1 ≤ 4 - 1)).continuous.comp_continuousOn
          hv_cont)).congr hptx_val)
      ((continuousOn_spacetime_eval (by norm_num)
        ((iterDerivCLM 1 3 (by push_cast; norm_num : (1 : ℝ) + (3 : ℕ) ≤ 4)).continuous
          |>.comp_continuousOn hu_cont)).congr fun p _ ↦ hpxxx_val p.1 p.2)
      ((continuousOn_spacetime_eval (by norm_num)
        ((iterDerivCLM 1 2 (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4 - 1)).continuous
          |>.comp_continuousOn hv_cont)).congr hptxx_val)
    · by_cases ht : t ∈ J
      · exact ((contDiff_toPeriodicFun 1 (m := 2)
          (by norm_num : (2 : ℝ) + 1 / 2 < 4 - 1) (v t)).contDiffOn).congr
            fun x _ ↦ hpt_val (x, t) ⟨trivial, ht⟩
      · have hemp : {x : ℝ | (x, t) ∈ U} = ∅ := by
          ext x
          exact ⟨fun h ↦ ht h.2, False.elim⟩
        rw [hemp]; exact contDiffOn_empty
    · rcases p with ⟨x, t⟩
      let ev1 : PeriodicSobolev (4 - 1) →L[ℝ] ℝ :=
        (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
          ((toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 2)).comp
            (derivCLM 1 (by norm_num : (2 : ℝ) + 1 ≤ 4 - 1)))
      have hd := ev1.hasFDerivAt.comp_hasDerivAt t (hderiv_J t hp.2)
      have hfun : (ev1 ∘ (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) ∘ u)) =
          fun τ ↦ partialX u_st (x, τ) := by
        ext τ; rw [hpx_val x τ]
        have hcomm : derivCLM 1 (by norm_num : (2 : ℝ) + 1 ≤ 4 - 1)
            (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) (u τ)) =
            inclusion (by norm_num : (2 : ℝ) ≤ 3)
              (derivCLM 1 (by norm_num : (3 : ℝ) + 1 ≤ 4) (u τ)) := by ext k; simp
        simp only [ev1, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousMap.evalCLM_apply, ← toPeriodicFun_def, hcomm, toPeriodicFun_inclusion]
      have hev1 : ev1 (v t) = partialX (partialT u_st) (x, t) := by
        rw [hptx_val (x, t) hp]
        simp only [ev1, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
          ← toPeriodicFun_def]
      rwa [hfun, hev1] at hd
    · rcases p with ⟨x, t⟩
      let ev2 : PeriodicSobolev (4 - 1) →L[ℝ] ℝ :=
        (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
          ((toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 1)).comp
            (iterDerivCLM 1 2 (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4 - 1)))
      have hd := ev2.hasFDerivAt.comp_hasDerivAt t (hderiv_J t hp.2)
      have hfun : (ev2 ∘ (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) ∘ u)) =
          fun τ ↦ iterPartialX 2 u_st (x, τ) := by
        ext τ; rw [hpxx_val x τ]
        have hcomm : iterDerivCLM 1 2 (by push_cast; norm_num : (1 : ℝ) + (2 : ℕ) ≤ 4 - 1)
            (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) (u τ)) =
            inclusion (by norm_num : (1 : ℝ) ≤ 2)
              (iterDerivCLM 1 2 (by push_cast; norm_num : (2 : ℝ) + (2 : ℕ) ≤ 4) (u τ)) := by
          ext k; simp
        simp only [ev2, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousMap.evalCLM_apply, ← toPeriodicFun_def, hcomm, toPeriodicFun_inclusion]
      have hev2 : ev2 (v t) = iterPartialX 2 (partialT u_st) (x, t) := by
        rw [hptxx_val (x, t) hp]
        simp only [ev2, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
          ← toPeriodicFun_def]
      rwa [hfun, hev2] at hd
  refine ⟨hc31, isXPeriodic_iff.mpr (fun x t ↦ periodic_toPeriodicFun 1 _ (u t) x),
    fun x ↦ by simp [u_st, hu.apply_zero], ?_⟩
  rintro ⟨x, t⟩ hp
  have hhelm := toPeriodicFun_helmholtz4to1_novikovRhsFull (u t) x
  have hhelm_lhs : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) (helmholtz4to1 (v t)) x =
      partialT u_st (x, t) - iterPartialX 2 (partialT u_st) (x, t) := by
    rw [hpt_val (x, t) hp, hptxx_val (x, t) hp, ← toPeriodicFun_inclusion 1
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 4 - 1) (v t), ← toPeriodicFun_sub]
    rfl
  let U_fn := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (u t)
  have hd1 : partialX u_st (x, t) = deriv U_fn x := partialX_apply u_st x t
  have hd2 : iterPartialX 2 u_st (x, t) = iteratedDeriv 2 U_fn x :=
    iterPartialX_eq_iteratedDeriv 2 u_st (x, t)
  have hd3 : iterPartialX 3 u_st (x, t) = iteratedDeriv 3 U_fn x :=
    iterPartialX_eq_iteratedDeriv 3 u_st (x, t)
  rw [novikovResidual_def, ← hhelm_lhs, hd1, hd2, hd3]
  dsimp only [u_st, v, U_fn]
  rw [novikovSpacetime_apply, hhelm]; ring

/-! ### 2. Barrier Principle, Helmholtz Resolvent Smoothing, and Theorem 4.1 (`\label{thm4.1}`) -/

private lemma periodic_pos_barrier {T' : ℝ} (_hT' : 0 < T') {F : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn F ((univ : Set ℝ) ×ˢ Icc 0 T'))
    (hper : ∀ x : ℝ, ∀ t ∈ Icc 0 T', F (x + 1, t) = F (x, t))
    (hinit : ∀ x : ℝ, 0 < F (x, 0))
    (hcrit : ∀ x : ℝ, ∀ t ∈ Ioc 0 T',
      (∀ y : ℝ, 0 ≤ F (y, t)) → F (x, t) = 0 →
        ∃ d : ℝ, HasDerivWithinAt (fun τ ↦ F (x, τ)) d (Icc 0 T') t ∧ 0 < d) :
    ∀ x : ℝ, ∀ t ∈ Icc 0 T', 0 < F (x, t) := by
  have hper_int : ∀ (x : ℝ) (k : ℤ) (t : ℝ), t ∈ Icc 0 T' → F (x + (k : ℝ), t) = F (x, t) := by
    intro x k t ht
    have hfun : Function.Periodic (fun y ↦ F (y, t)) 1 := fun y ↦ hper y t ht
    simpa using hfun.int_mul k x
  have hfract_eq : ∀ x : ℝ, ∀ t ∈ Icc 0 T', F (Int.fract x, t) = F (x, t) := by
    intro x t ht
    have h := hper_int (Int.fract x) ⌊x⌋ t ht
    rw [Int.fract_add_floor] at h
    exact h.symm
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨x₀, t₀, ht₀, hle₀⟩
  let R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 T'
  let K : Set (ℝ × ℝ) := {p ∈ R | F p ≤ 0}
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hK_comp : IsCompact K := hR_comp.of_isClosed_subset
    ((isClosed_Icc.prod isClosed_Icc).isClosed_le
      (hcont.mono (prod_mono (subset_univ _) Subset.rfl)) continuousOn_const)
    fun _ hp ↦ hp.1
  have hK_ne : K.Nonempty := ⟨(Int.fract x₀, t₀),
    ⟨⟨Int.fract_nonneg x₀, (Int.fract_lt_one x₀).le⟩, ht₀⟩,
    (hfract_eq x₀ t₀ ht₀).trans_le hle₀⟩
  obtain ⟨⟨x_star, t_star⟩, hmem_star, hmin_star⟩ :=
    hK_comp.exists_isMinOn hK_ne continuous_snd.continuousOn
  have ht_star_Icc : t_star ∈ Icc 0 T' := hmem_star.1.2
  have hF_le : F (x_star, t_star) ≤ 0 := hmem_star.2
  have ht_star_pos : 0 < t_star := by
    rcases eq_or_lt_of_le ht_star_Icc.1 with rfl | hpos
    · linarith [hinit x_star]
    · exact hpos
  have hpos_before : ∀ y : ℝ, ∀ τ ∈ Ico 0 t_star, 0 < F (y, τ) := by
    intro y τ hτ
    by_contra hle
    push Not at hle
    have hmem_y : (Int.fract y, τ) ∈ K :=
      ⟨⟨⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, ⟨hτ.1, hτ.2.le.trans ht_star_Icc.2⟩⟩,
        (hfract_eq y τ ⟨hτ.1, hτ.2.le.trans ht_star_Icc.2⟩).trans_le hle⟩
    exact not_lt_of_ge (hmin_star hmem_y) hτ.2
  have hnonneg_at : ∀ y : ℝ, 0 ≤ F (y, t_star) := by
    intro y
    have hslice_cont : ContinuousWithinAt (fun τ ↦ F (y, τ)) (Icc 0 T') t_star :=
      (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun τ hτ ↦ ⟨trivial, hτ⟩)) t_star ht_star_Icc
    have hlim : Tendsto (fun τ ↦ F (y, τ)) (𝓝[<] t_star) (𝓝 (F (y, t_star))) :=
      hslice_cont.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ⟨ht_star_pos, ht_star_Icc.2⟩)
    exact ge_of_tendsto hlim <| eventually_nhdsWithin_iff.mpr <|
      Filter.eventually_of_mem (Ioo_mem_nhds ht_star_pos (lt_add_one t_star)) fun τ hτ hlt ↦
        (hpos_before y τ ⟨hτ.1.le, hlt⟩).le
  have hF_zero : F (x_star, t_star) = 0 := le_antisymm hF_le (hnonneg_at x_star)
  obtain ⟨d, hd_within, hd_pos⟩ :=
    hcrit x_star t_star ⟨ht_star_pos, ht_star_Icc.2⟩ hnonneg_at hF_zero
  have hd_left : HasDerivWithinAt (fun τ ↦ F (x_star, τ)) d (Iio t_star) t_star :=
    hd_within.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ⟨ht_star_pos, ht_star_Icc.2⟩)
  have hd_nonpos : d ≤ 0 := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t_star)).mp hd_left
    refine le_of_tendsto hslope ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds ht_star_pos (lt_add_one t_star)] with τ hτ hlt
    rw [mem_Iio] at hlt
    rw [slope_def_field, hF_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos_before x_star τ ⟨hτ.1.le, hlt⟩).le (by linarith)
  linarith

private lemma novikovMomentum_h4_lower_bound {u₀ : PeriodicSobolev 4} {T : ℝ≥0∞}
    {u : ℝ → PeriodicSobolev 4}
    (hu : IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
      (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ T u)
    {T' M₁ c₀ : ℝ} (hT'0 : 0 ≤ T') (hT' : ENNReal.ofReal T' < T)
    (hM₁ : ∀ t ∈ Icc 0 T', ∀ x : ℝ,
      |6 * deriv (toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (u t)) x -
        2 * toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (u t) x| ≤ M₁ - 1)
    (hc₀_nn : 0 ≤ c₀)
    (hc₀ : ∀ x : ℝ, c₀ ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
      (novikovMomentum 4 (by norm_num) u₀) x) :
    ∀ t ∈ Icc 0 T', ∀ x : ℝ,
      c₀ * Real.exp (-M₁ * t) ≤
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
          (novikovMomentum 4 (by norm_num) (u t)) x := by
  have hsub_Icc : Icc 0 T' ⊆ lifespanIco T := Icc_subset_lifespanIco hT'
  let m_st : ℝ × ℝ → ℝ := fun p ↦
    toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
      (novikovMomentum 4 (by norm_num) (u p.2)) p.1
  have hm_sob_cont : ContinuousOn (fun t ↦ novikovMomentum 4 (by norm_num) (u t)) (Icc 0 T') := by
    have hclm : Continuous (novikovMomentum 4 (by norm_num)) :=
      (inclusion (T := 1) (by norm_num : (4 : ℝ) - 2 ≤ 4) -
        iterDerivCLM 1 2 (by push_cast; norm_num : (4 - 2 : ℝ) + (2 : ℕ) ≤ 4)).continuous
    exact hclm.comp_continuousOn (hu.continuousOn.mono hsub_Icc)
  have hm_cont : ContinuousOn m_st ((univ : Set ℝ) ×ˢ Icc 0 T') :=
    continuousOn_spacetime_eval (by norm_num) hm_sob_cont
  intro t ht x
  rcases eq_or_lt_of_le hT'0 with rfl | hT'_pos
  · simp only [Icc_self, mem_singleton_iff] at ht
    subst ht
    simp only [mul_zero, Real.exp_zero, mul_one, hu.apply_zero]
    exact hc₀ x
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := ε * Real.exp (-M₁ * t)
    have hδ_pos : 0 < δ := mul_pos hε (Real.exp_pos _)
    let F : ℝ × ℝ → ℝ := fun p ↦
      m_st p - c₀ * Real.exp (-M₁ * p.2) + δ * Real.exp (M₁ * p.2)
    have hF_cont : ContinuousOn F ((univ : Set ℝ) ×ˢ Icc 0 T') :=
      (hm_cont.sub ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd))).continuousOn)).add
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_snd))).continuousOn)
    have hpos := periodic_pos_barrier hT'_pos hF_cont
      (fun y τ _ ↦ by simp [F, m_st, periodic_toPeriodicFun 1 _ _ y])
      (fun y ↦ by
        dsimp [F, m_st]
        simp only [mul_zero, Real.exp_zero, mul_one, hu.apply_zero]
        linarith [hc₀ y, hδ_pos])
      (fun y τ hτ hmin hzero ↦ ?_) x t ht
    · dsimp [F, m_st] at hpos
      have hδ_cancel : δ * Real.exp (M₁ * t) = ε := by
        dsimp [δ]
        rw [mul_assoc, ← Real.exp_add, show -M₁ * t + M₁ * t = 0 by ring, Real.exp_zero, mul_one]
      linarith
    · let U_τ := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (u τ)
      let M_τ := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
        (novikovMomentum 4 (by norm_num) (u τ))
      have hmin_M : IsLocalMin M_τ y := by
        refine Filter.Eventually.of_forall fun z ↦ ?_
        have hz := hmin z
        dsimp [F, m_st] at hz hzero
        linarith
      have hdM_zero : deriv M_τ y = 0 := hmin_M.deriv_eq_zero
      have hM_val : M_τ y = c₀ * Real.exp (-M₁ * τ) - δ * Real.exp (M₁ * τ) := by
        dsimp [F, m_st] at hzero; linarith
      have hdm := (hasDerivWithinAt_novikovMomentum_eval hu
        (hsub_Icc ⟨hτ.1.le, hτ.2⟩) y).mono hsub_Icc
      have hd_exp1 : HasDerivWithinAt (fun s ↦ c₀ * Real.exp (-M₁ * s))
          (c₀ * (Real.exp (-M₁ * τ) * -M₁)) (Icc 0 T') τ := by
        simpa only [id_eq, mul_one] using
          (((hasDerivAt_id τ).const_mul (-M₁)).exp.const_mul c₀).hasDerivWithinAt
      have hd_exp2 : HasDerivWithinAt (fun s ↦ δ * Real.exp (M₁ * s))
          (δ * (Real.exp (M₁ * τ) * M₁)) (Icc 0 T') τ := by
        simpa only [id_eq, mul_one] using
          (((hasDerivAt_id τ).const_mul M₁).exp.const_mul δ).hasDerivWithinAt
      refine ⟨_, (hdm.sub hd_exp1).add hd_exp2, ?_⟩
      have habs := abs_le.mp (hM₁ τ ⟨hτ.1.le, hτ.2⟩ y)
      have hexp1_nn : 0 ≤ c₀ * Real.exp (-M₁ * τ) := mul_nonneg hc₀_nn (Real.exp_nonneg _)
      have hexp2_pos : 0 < δ * Real.exp (M₁ * τ) := mul_pos hδ_pos (Real.exp_pos _)
      have hsq_nn : 0 ≤ 2 * (U_τ y - deriv U_τ y) ^ 2 := by positivity
      change 0 < (2 * U_τ y * deriv M_τ y + (6 * deriv U_τ y - 2 * U_τ y) * M_τ y +
          2 * (U_τ y - deriv U_τ y) ^ 2) - c₀ * (Real.exp (-M₁ * τ) * -M₁) +
          δ * (Real.exp (M₁ * τ) * M₁)
      rw [hdM_zero, mul_zero, zero_add, hM_val]
      have hterm1 : 0 ≤ (M₁ + (6 * deriv U_τ y - 2 * U_τ y)) * (c₀ * Real.exp (-M₁ * τ)) :=
        mul_nonneg (by linarith [habs.1]) hexp1_nn
      have hterm2 : δ * Real.exp (M₁ * τ) ≤
          (M₁ - (6 * deriv U_τ y - 2 * U_τ y)) * (δ * Real.exp (M₁ * τ)) :=
        le_mul_of_one_le_left hexp2_pos.le (by linarith [habs.2])
      linarith

private def helmholtzResolventApprox (n : ℕ) (u₀ : PeriodicSobolev 3) : PeriodicSobolev 4 :=
  let m₀ : PeriodicSobolev (3 - 2) := novikovMomentum 3 (by norm_num) u₀
  let R_n : PeriodicSobolev ((3 - 2) + 2) :=
    helmholtzInv 1 ((n + 1 : ℝ)⁻¹) (3 - 2) (by positivity) m₀
  inclusion (by norm_num : (4 : ℝ) ≤ (2 : ℝ) + 2)
    (helmholtzInv 1 1 2 one_ne_zero (inclusion (by norm_num : (2 : ℝ) ≤ (3 - 2) + 2) R_n))

private lemma coeff_helmholtzResolventApprox (n : ℕ) (u₀ : PeriodicSobolev 3) (k : ℤ) :
    (helmholtzResolventApprox n u₀).coeff k =
      (1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ • u₀.coeff k := by
  have hpos : 0 < 1 + besselFreq 1 k ^ 2 := by positivity
  simp only [helmholtzResolventApprox, coeff_inclusion, coeff_helmholtzInv, coeff_novikovMomentum,
    one_mul, Complex.real_smul]
  have hinv : ((1 + besselFreq 1 k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  push_cast at hinv ⊢
  field_simp [hinv]

private lemma novikovMomentum_helmholtzResolventApprox (n : ℕ) (u₀ : PeriodicSobolev 3) :
    novikovMomentum 4 (by norm_num) (helmholtzResolventApprox n u₀) =
      inclusion (by norm_num : (4 : ℝ) - 2 ≤ (3 - 2) + 2)
        (helmholtzInv 1 ((n + 1 : ℝ)⁻¹) (3 - 2) (by positivity)
          (novikovMomentum 3 (by norm_num) u₀)) := by
  ext k
  simp only [coeff_novikovMomentum, coeff_helmholtzResolventApprox, coeff_inclusion,
    coeff_helmholtzInv, smul_smul]
  rw [mul_comm]

private lemma tendsto_inclusion_helmholtzResolventApprox (u₀ : PeriodicSobolev 3) :
    Tendsto (fun n : ℕ ↦ inclusion (by norm_num : (3 : ℝ) ≤ 4) (helmholtzResolventApprox n u₀))
      atTop (𝓝 u₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htrunc := tendsto_truncProj 1 3 u₀
  rw [Metric.tendsto_atTop] at htrunc
  obtain ⟨N, hN⟩ := htrunc (ε / 2) (half_pos hε)
  have htail_lt : ‖u₀ - truncProj 1 3 3 N u₀‖ < ε / 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using hN N le_rfl
  let M_freq : ℝ := besselFreq 1 N
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (M_freq * √(2 * (‖u₀‖ + 1) / ε))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  let w_n : PeriodicSobolev 3 :=
    inclusion (by norm_num : (3 : ℝ) ≤ 4) (helmholtzResolventApprox n u₀) - u₀
  let w_low : PeriodicSobolev 3 := truncProj 1 3 3 N w_n
  let w_high : PeriodicSobolev 3 := w_n - w_low
  have hhigh_le : ‖w_high‖ ≤ ‖u₀ - truncProj 1 3 3 N u₀‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq w_high)
      (hasSum_norm_sq (u₀ - truncProj 1 3 3 N u₀))
    gcongr
    simp only [w_high, w_low, w_n, coeff_sub, coeff_truncProj, coeff_inclusion,
      coeff_helmholtzResolventApprox]
    split_ifs with hk
    · simp
    · simp only [sub_zero]
      have ha : 0 ≤ ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2 := sq_nonneg _
      have hfactor : (1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ • u₀.coeff k - u₀.coeff k =
          (((1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ - 1 : ℝ) • u₀.coeff k) := by
        rw [sub_smul, one_smul]
      rw [hfactor, norm_smul, Real.norm_eq_abs]
      have habs_le : |(1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ - 1| ≤ 1 := by
        rw [abs_le]
        have hinv_le : (1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith)
        have hinv_nn : 0 ≤ (1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ := by positivity
        exact ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_left (norm_nonneg _) habs_le
  have hlow_lt : ‖w_low‖ < ε / 2 := by
    let α : ℝ := ((n + 1 : ℝ)⁻¹ * M_freq) ^ 2
    have hα_nn : 0 ≤ α := sq_nonneg _
    have hlow_bd : ‖w_low‖ ≤ α * ‖u₀‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hα_nn (norm_nonneg _))
        two_ne_zero).mp ?_
      rw [mul_pow]
      refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq w_low) ((hasSum_norm_sq u₀).mul_left (α ^ 2))
      simp only [w_low, w_n, coeff_truncProj, coeff_sub, coeff_inclusion,
        coeff_helmholtzResolventApprox]
      split_ifs with hk
      · have hfactor : (1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ • u₀.coeff k - u₀.coeff k =
            (((1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ - 1 : ℝ) • u₀.coeff k) := by
          rw [sub_smul, one_smul]
        rw [hfactor, norm_smul, Real.norm_eq_abs]
        have hk_freq : besselFreq 1 k ^ 2 ≤ M_freq ^ 2 := by
          have hk1 : -(N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show -(N : ℤ) ≤ k by omega)
          have hk2 : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k ≤ (N : ℤ) by omega)
          simp only [M_freq, besselFreq_def, div_one, mul_pow, Int.cast_natCast]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have habs_le : |(1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ - 1| ≤ α := by
          have hx_nn : 0 ≤ ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2 := sq_nonneg _
          have hx_le : ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2 ≤ α := by
            dsimp [α]; rw [mul_pow, mul_pow]
            exact mul_le_mul_of_nonneg_left hk_freq (sq_nonneg _)
          have hpos : 0 < 1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2 := by linarith
          have heq_div : (1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ - 1 =
              -(((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2 /
                (1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)) := by
            field_simp [hpos.ne']; ring
          rw [heq_div, abs_neg, abs_of_nonneg (div_nonneg hx_nn hpos.le)]
          exact (div_le_self hx_nn (by linarith)).trans hx_le
        have hsq_le : |(1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ - 1| ^ 2 ≤ α ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        calc (1 + besselFreq 1 k ^ 2) ^ (3 : ℝ) *
              (|(1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ - 1| * ‖u₀.coeff k‖) ^ 2
            = |(1 + ((n + 1 : ℝ)⁻¹ * besselFreq 1 k) ^ 2)⁻¹ - 1| ^ 2 *
                ((1 + besselFreq 1 k ^ 2) ^ (3 : ℝ) * ‖u₀.coeff k‖ ^ 2) := by ring
          _ ≤ α ^ 2 * ((1 + besselFreq 1 k ^ 2) ^ (3 : ℝ) * ‖u₀.coeff k‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hsq_le (by positivity)
      · simp only [norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hn_gt : M_freq * √(2 * (‖u₀‖ + 1) / ε) < (n + 1 : ℝ) := by
      calc M_freq * √(2 * (‖u₀‖ + 1) / ε) < (n₀ : ℝ) := hn₀
        _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
        _ < (n + 1 : ℝ) := by linarith
    have hM_nn : 0 ≤ M_freq := by simp only [M_freq, besselFreq_def]; positivity
    have hprod_lt : (n + 1 : ℝ)⁻¹ * M_freq < √(ε / (2 * (‖u₀‖ + 1))) := by
      have hdiv_pos : 0 < 2 * (‖u₀‖ + 1) / ε := by positivity
      have hsqrt_pos : 0 < √(2 * (‖u₀‖ + 1) / ε) := Real.sqrt_pos.mpr hdiv_pos
      have hlt1 : M_freq < (n + 1 : ℝ) / √(2 * (‖u₀‖ + 1) / ε) :=
        (lt_div_iff₀ hsqrt_pos).mpr hn_gt
      have hlt2 : (n + 1 : ℝ)⁻¹ * M_freq < (√(2 * (‖u₀‖ + 1) / ε))⁻¹ := by
        rw [inv_mul_lt_iff₀ hn_pos]
        simpa [div_eq_mul_inv] using hlt1
      rwa [← Real.sqrt_inv, inv_div] at hlt2
    have hα_lt : α < ε / (2 * (‖u₀‖ + 1)) := by
      dsimp [α]
      have hsq := pow_lt_pow_left₀ hprod_lt (by positivity) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    calc ‖w_low‖ ≤ α * (‖u₀‖ + 1) :=
          hlow_bd.trans (mul_le_mul_of_nonneg_left (by linarith) hα_nn)
      _ < (ε / (2 * (‖u₀‖ + 1))) * (‖u₀‖ + 1) :=
          mul_lt_mul_of_pos_right hα_lt (by positivity)
      _ = ε / 2 := by field_simp [show (‖u₀‖ + 1 : ℝ) ≠ 0 by positivity]
  calc ‖w_n‖ = ‖w_low + w_high‖ := by simp [w_high]
    _ ≤ ‖w_low‖ + ‖w_high‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hlow_lt (hhigh_le.trans htail_lt.le)
    _ = ε := add_halves ε

/-- **Theorem 4.1 (`\label{thm4.1}`, `main.tex:816-818`, Momentum and Solution Positivity).**
Let `u₀ ∈ H^3(𝕊)` and let `u` be any solution of `(1.0.5)` on `lifespanIco T`.
1. If `m₀(x) = u₀(x) - u₀''(x) ≥ 0` for all `x ∈ ℝ`, then `m(x, t) = u(x, t) - u_{xx}(x, t) ≥ 0`
   and `u(x, t) ≥ 0` for all `t ∈ lifespanIco T` and `x ∈ ℝ`.
2. In particular, if `m₀(x) > 0` for all `x ∈ ℝ`, then `m(x, t) > 0` and `u(x, t) > 0` for all
   `t ∈ lifespanIco T` and `x ∈ ℝ`. -/
theorem thm4_1 (u₀ : PeriodicSobolev 3) {T : ℝ≥0∞}
    {u : ℝ → PeriodicSobolev 3}
    (hu : IsQuasilinearSolutionOn (inclusion (by norm_num : (3 : ℝ) - 1 ≤ 3))
      (novikovOpAY 3 (by norm_num)) (novikovForcing 3 (by norm_num)) u₀ T u) :
    ((∀ x : ℝ, 0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) u₀) x) →
      ∀ t ∈ lifespanIco T, ∀ x : ℝ,
        0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
          (novikovMomentum 3 (by norm_num) (u t)) x ∧
        0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t) x) ∧
    ((∀ x : ℝ, 0 < toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) u₀) x) →
      ∀ t ∈ lifespanIco T, ∀ x : ℝ,
        0 < toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
          (novikovMomentum 3 (by norm_num) (u t)) x ∧
        0 < toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t) x) := by
  obtain ⟨sol3, hsol3, _, hmax3, hcont3, _⟩ := thm1_2 3 (by norm_num)
  obtain ⟨sol4, hsol4, _, _, _, _⟩ := thm1_2 4 (by norm_num)
  have hT_le : T ≤ novikovMaxTime 3 (by norm_num) u₀ := (hmax3 u₀ T u hu).1
  have heq_u : EqOn u (sol3 u₀) (lifespanIco T) := (hmax3 u₀ T u hu).2
  let L0 := toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 3)
  let L1 := (toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 2)).comp
    (derivCLM 1 (by norm_num : (2 : ℝ) + 1 ≤ 3))
  let Lmom := (toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)).comp
    (inclusion (by norm_num : (3 : ℝ) - 2 ≤ 3) -
      iterDerivCLM 1 2 (by push_cast; norm_num : (3 - 2 : ℝ) + (2 : ℕ) ≤ 3))
  have hcore : ∀ {c₀ : ℝ}, 0 ≤ c₀ →
      (∀ x : ℝ, c₀ ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) u₀) x) →
      ∀ t ∈ lifespanIco T, ∃ M₁ : ℝ, ∀ x : ℝ,
        c₀ * Real.exp (-M₁ * t) ≤
          toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
            (novikovMomentum 3 (by norm_num) (u t)) x := by
    intro c₀ hc₀_nn hc₀ t ht
    have ht_max : ENNReal.ofReal t < novikovMaxTime 3 (by norm_num) u₀ := ht.2.trans_le hT_le
    obtain ⟨B_u, hB_u⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hsol3 u₀).2.continuousOn.mono (Icc_subset_lifespanIco ht_max))
    let B : ℝ := max B_u 0 + 1
    let M₁ : ℝ := (6 * ‖L1‖ + 2 * ‖L0‖) * B + 1
    refine ⟨M₁, fun x ↦ ?_⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hLmom_pos : 0 < ‖Lmom‖ + 1 := by positivity
    let ε_norm : ℝ := min 1 (ε / (‖Lmom‖ + 1))
    have hε_norm_pos : 0 < ε_norm := lt_min zero_lt_one (div_pos hε hLmom_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont3 u₀ t ht.1 ht_max ε_norm hε_norm_pos
    have hten := tendsto_inclusion_helmholtzResolventApprox u₀
    rw [Metric.tendsto_atTop] at hten
    obtain ⟨N, hN⟩ := hten δ hδ_pos
    let u₀N : PeriodicSobolev 4 := helmholtzResolventApprox N u₀
    let v₀N : PeriodicSobolev 3 := inclusion (by norm_num : (3 : ℝ) ≤ 4) u₀N
    have hv₀N_dist : ‖v₀N - u₀‖ < δ := by
      simpa [v₀N, dist_eq_norm] using hN N le_rfl
    obtain ⟨ht_lt_vN, hclose⟩ := hδ v₀N hv₀N_dist
    have ht_lt_uN : ENNReal.ofReal t < novikovMaxTime 4 (by norm_num) u₀N := by
      rwa [novikovMaxTime_eq_of_le (by norm_num : (3 / 2 : ℝ) < 3) (by norm_num : (3 / 2 : ℝ) < 4)
        (by norm_num : (3 : ℝ) ≤ 4) u₀N]
    have hsol4_inc := isQuasilinearSolutionOn_novikov_inclusion
      (by norm_num : (3 / 2 : ℝ) < 3) (by norm_num : (3 / 2 : ℝ) < 4)
      (by norm_num : (3 : ℝ) ≤ 4) (hsol4 u₀N).2
    have heq_sol43 := (hmax3 v₀N (novikovMaxTime 4 (by norm_num) u₀N) _ hsol4_inc).2
    have hM₁_bd : ∀ τ ∈ Icc 0 t, ∀ y : ℝ,
        |6 * deriv (toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (sol4 u₀N τ)) y -
          2 * toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (sol4 u₀N τ) y| ≤ M₁ - 1 := by
      intro τ hτ y
      have hτ_mem4 : τ ∈ lifespanIco (novikovMaxTime 4 (by norm_num) u₀N) :=
        (Icc_subset_lifespanIco ht_lt_uN) hτ
      have hinc_eq : inclusion (by norm_num : (3 : ℝ) ≤ 4) (sol4 u₀N τ) = sol3 v₀N τ :=
        heq_sol43 hτ_mem4
      have hnorm_vN : ‖sol3 v₀N τ‖ ≤ B := by
        have hdiff : ‖sol3 v₀N τ - sol3 u₀ τ‖ < 1 :=
          (hclose τ hτ).1.trans_le (min_le_left _ _)
        have hbase : ‖sol3 u₀ τ‖ ≤ max B_u 0 := (hB_u τ hτ).trans (le_max_left _ _)
        have htri := norm_sub_norm_le (sol3 v₀N τ) (sol3 u₀ τ)
        dsimp [B]; linarith
      have hu_eq : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (sol4 u₀N τ) y =
          L0 (sol3 v₀N τ) (y : AddCircle (1 : ℝ)) := by
        rw [← hinc_eq, ← toPeriodicFun_def, toPeriodicFun_inclusion]
      have hdu_eq : deriv (toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (sol4 u₀N τ)) y =
          L1 (sol3 v₀N τ) (y : AddCircle (1 : ℝ)) := by
        rw [(hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 2)
          (by norm_num : (2 : ℝ) + 1 ≤ 4) (sol4 u₀N τ) y).deriv]
        have hcomm : derivCLM 1 (by norm_num : (2 : ℝ) + 1 ≤ 4) (sol4 u₀N τ) =
            derivCLM 1 (by norm_num : (2 : ℝ) + 1 ≤ 3)
              (inclusion (by norm_num : (3 : ℝ) ≤ 4) (sol4 u₀N τ)) := by ext k; simp
        rw [hcomm, hinc_eq, toPeriodicFun_def]; rfl
      rw [hu_eq, hdu_eq]
      have hb0 : |L0 (sol3 v₀N τ) (y : AddCircle (1 : ℝ))| ≤ ‖L0‖ * B := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousMap.norm_coe_le_norm _ _).trans
          ((L0.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm_vN (norm_nonneg _)))
      have hb1 : |L1 (sol3 v₀N τ) (y : AddCircle (1 : ℝ))| ≤ ‖L1‖ * B := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousMap.norm_coe_le_norm _ _).trans
          ((L1.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm_vN (norm_nonneg _)))
      calc |6 * L1 (sol3 v₀N τ) (y : AddCircle (1 : ℝ)) -
            2 * L0 (sol3 v₀N τ) (y : AddCircle (1 : ℝ))|
          ≤ |6 * L1 (sol3 v₀N τ) (y : AddCircle (1 : ℝ))| +
              |2 * L0 (sol3 v₀N τ) (y : AddCircle (1 : ℝ))| := abs_sub _ _
        _ = 6 * |L1 (sol3 v₀N τ) (y : AddCircle (1 : ℝ))| +
              2 * |L0 (sol3 v₀N τ) (y : AddCircle (1 : ℝ))| := by
              rw [abs_mul, abs_mul]; norm_num
        _ ≤ 6 * (‖L1‖ * B) + 2 * (‖L0‖ * B) := by gcongr
        _ = M₁ - 1 := by dsimp [M₁]; ring
    have hc₀_N : ∀ y : ℝ, c₀ ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
        (novikovMomentum 4 (by norm_num) u₀N) y := by
      intro y
      rw [novikovMomentum_helmholtzResolventApprox, toPeriodicFun_inclusion]
      have hc_per : Function.Periodic (fun _ : ℝ ↦ c₀) 1 := fun _ ↦ rfl
      let c_el : PeriodicSobolev (3 - 2) :=
        ofSmoothPeriodic 1 (3 - 2) hc_per contDiff_const
      have hc_inv : helmholtzInv 1 ((N + 1 : ℝ)⁻¹) (3 - 2) (by positivity) c_el =
          ofSmoothPeriodic 1 ((3 - 2) + 2) hc_per contDiff_const := by
        apply (helmholtzInv 1 ((N + 1 : ℝ)⁻¹) (3 - 2) (by positivity)).symm.injective
        rw [ContinuousLinearEquiv.symm_apply_apply, helmholtzInv_symm_apply]
        apply toContinuousMap_injective 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        ext z; obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
        dsimp only [c_el]
        rw [← toPeriodicFun_def, ← toPeriodicFun_def, helmholtzOp_eq_sub_iterDerivCLM,
          toPeriodicFun_sub, toPeriodicFun_inclusion, toPeriodicFun_smul,
          ← iteratedDeriv_toPeriodicFun 1 2 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
            (by push_cast; norm_num) _,
          toPeriodicFun_ofSmoothPeriodic, toPeriodicFun_ofSmoothPeriodic]
        simp [iteratedDeriv_succ]
      have hdiff_nn := toPeriodicFun_helmholtzInv_nonneg (T := 1) (a := (N + 1 : ℝ)⁻¹)
        (by positivity) (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) u₀ - c_el)
        (fun z ↦ by
          dsimp only [c_el]
          rw [toPeriodicFun_sub, toPeriodicFun_ofSmoothPeriodic]
          linarith [hc₀ z]) y
      rw [map_sub, hc_inv, toPeriodicFun_sub, toPeriodicFun_ofSmoothPeriodic] at hdiff_nn
      linarith
    have hlow_N := novikovMomentum_h4_lower_bound (hsol4 u₀N).2 ht.1 ht_lt_uN hM₁_bd hc₀_nn
      hc₀_N t ⟨ht.1, le_rfl⟩ x
    have hmom_N_eq : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
        (novikovMomentum 4 (by norm_num) (sol4 u₀N t)) x =
        Lmom (sol3 v₀N t) (x : AddCircle (1 : ℝ)) := by
      have ht_mem4 : t ∈ lifespanIco (novikovMaxTime 4 (by norm_num) u₀N) :=
        (Icc_subset_lifespanIco ht_lt_uN) ⟨ht.1, le_rfl⟩
      have hinc_t : inclusion (by norm_num : (3 : ℝ) ≤ 4) (sol4 u₀N t) = sol3 v₀N t :=
        heq_sol43 ht_mem4
      have hmom_inc : inclusion (by norm_num : (3 : ℝ) - 2 ≤ 4 - 2)
          (novikovMomentum 4 (by norm_num) (sol4 u₀N t)) =
          novikovMomentum 3 (by norm_num) (sol3 v₀N t) := by
        rw [← hinc_t]; ext k; simp [novikovMomentum]
      rw [← toPeriodicFun_inclusion 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (by norm_num : (3 : ℝ) - 2 ≤ 4 - 2), hmom_inc, toPeriodicFun_def]; rfl
    have hmom_u_eq : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) (u t)) x =
        Lmom (sol3 u₀ t) (x : AddCircle (1 : ℝ)) := by
      rw [heq_u ht, toPeriodicFun_def]; rfl
    have hmom_diff : |Lmom (sol3 v₀N t) (x : AddCircle (1 : ℝ)) -
        Lmom (sol3 u₀ t) (x : AddCircle (1 : ℝ))| < ε := by
      rw [← Pi.sub_apply, ← ContinuousMap.coe_sub, ← map_sub, ← Real.norm_eq_abs]
      calc ‖Lmom (sol3 v₀N t - sol3 u₀ t) (x : AddCircle (1 : ℝ))‖
          ≤ ‖Lmom‖ * ‖sol3 v₀N t - sol3 u₀ t‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans (Lmom.le_opNorm _)
        _ ≤ (‖Lmom‖ + 1) * ‖sol3 v₀N t - sol3 u₀ t‖ := by gcongr; linarith
        _ < (‖Lmom‖ + 1) * (ε / (‖Lmom‖ + 1)) :=
            mul_lt_mul_of_pos_left
              ((hclose t ⟨ht.1, le_rfl⟩).1.trans_le (min_le_right _ _)) hLmom_pos
        _ = ε := mul_div_cancel₀ _ hLmom_pos.ne'
    rw [hmom_N_eq] at hlow_N
    rw [hmom_u_eq]
    linarith [(abs_lt.mp hmom_diff).2]
  refine ⟨fun hm₀ t ht x ↦ ?_, fun hm₀_pos t ht x ↦ ?_⟩
  · obtain ⟨M₁, hM₁⟩ := hcore le_rfl hm₀ t ht
    have hm_nn : 0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) (u t)) x := by
      simpa using hM₁ x
    refine ⟨hm_nn, ?_⟩
    have hm_all : ∀ y : ℝ, 0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) (u t)) y := fun y ↦ by
      obtain ⟨M₁', hM₁'⟩ := hcore le_rfl hm₀ t ht
      simpa using hM₁' y
    have hu_inv := helmholtzInv_novikovMomentum 3 (by norm_num) (u t)
    rw [← hu_inv, toPeriodicFun_inclusion]
    exact toPeriodicFun_helmholtzInv_nonneg (T := 1) (a := 1) one_pos
      (by norm_num : (1 / 2 : ℝ) < 3 - 2) _ hm_all x
  · obtain ⟨x_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr zero_le_one)
      (continuous_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) u₀)).continuousOn
    let c₀ : ℝ := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
      (novikovMomentum 3 (by norm_num) u₀) x_min
    have hc₀_pos : 0 < c₀ := hm₀_pos x_min
    have hc₀_all : ∀ y : ℝ, c₀ ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) u₀) y := by
      intro y
      have hper := periodic_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) u₀)
      have hfract : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
          (novikovMomentum 3 (by norm_num) u₀) (Int.fract y) =
          toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
            (novikovMomentum 3 (by norm_num) u₀) y := by
        have h := hper.int_mul ⌊y⌋ (Int.fract y)
        rw [mul_one, Int.fract_add_floor] at h
        exact h.symm
      rw [← hfract]
      exact hmin ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
    obtain ⟨M₁, hM₁⟩ := hcore hc₀_pos.le hc₀_all t ht
    have hm_pos_all : ∀ y : ℝ, 0 < toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) (u t)) y :=
      fun y ↦ (mul_pos hc₀_pos (Real.exp_pos _)).trans_le (hM₁ y)
    refine ⟨hm_pos_all x, ?_⟩
    have hu_inv := helmholtzInv_novikovMomentum 3 (by norm_num) (u t)
    rw [← hu_inv, toPeriodicFun_inclusion]
    exact toPeriodicFun_helmholtzInv_pos_of_pos (T := 1) (a := 1) one_pos
      (by norm_num : (1 / 2 : ℝ) < 3 - 2) _ hm_pos_all x

/-! ### 3. Conservation Law, Lemma 4.1 (`\label{lem4.1}`), and Green-Kernel Constants -/

/-- Explicit Green-kernel $L^2$ constant `n₂ = (1 / 2) √((e² + 2e - 1) / (e² - 2e + 1))`
(`main.tex:944`). -/
@[expose] def novikovGreenN2 : ℝ :=
  √((Real.exp 1 ^ 2 + 2 * Real.exp 1 - 1) / (Real.exp 1 ^ 2 - 2 * Real.exp 1 + 1)) / 2

/-- Explicit Green-kernel $L^\infty$ constant `n_∞ = (1 / 2) ((e + 1) / (e - 1))`
(`main.tex:945`). -/
@[expose] def novikovGreenNInf : ℝ :=
  (Real.exp 1 + 1) / (2 * (Real.exp 1 - 1))

/-- Verification of the Green-kernel bounds `‖g‖_2 = n₂` and `|g(x)| ≤ n_∞` (`main.tex:944-945`)
for `g = helmholtzGreenKernel 1 1` (`\label{1.0.6}`). -/
theorem novikovGreenKernel_bounds :
    0 < novikovGreenN2 ∧ 0 < novikovGreenNInf ∧
      √(∫ x in (0 : ℝ)..1, helmholtzGreenKernel 1 1 x ^ 2) = novikovGreenN2 ∧
      ∀ x : ℝ, |helmholtzGreenKernel 1 1 x| ≤ novikovGreenNInf := by
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hnum : 0 < Real.exp 1 ^ 2 + 2 * Real.exp 1 - 1 := by nlinarith
  have hden : 0 < Real.exp 1 ^ 2 - 2 * Real.exp 1 + 1 := by
    have : 0 < Real.exp 1 - 1 := by linarith
    nlinarith [sq_pos_of_pos this]
  have hn2_pos : 0 < novikovGreenN2 := by
    dsimp [novikovGreenN2]; positivity
  have hninf_pos : 0 < novikovGreenNInf := by
    dsimp [novikovGreenNInf]; positivity
  refine ⟨hn2_pos, hninf_pos, ?_, fun x ↦ ?_⟩
  · rw [integral_sq_helmholtzGreenKernel_one, Real.sqrt_div (div_pos hnum hden).le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rfl
  · rw [abs_of_pos (helmholtzGreenKernel_pos one_pos one_pos x)]
    exact helmholtzGreenKernel_one_le x

private lemma integral_toPeriodicFun_eq_coeff_zero_re {s : ℝ} (hs : 1 / 2 < s)
    (f : PeriodicSobolev s) :
    (∫ x in (0 : ℝ)..1, toPeriodicFun 1 hs f x) = (f.coeff 0).re := by
  have hc := fourierCoeff_toContinuousMap 1 hs f 0
  rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 _ 0, fourierCoeffOn_eq_integral] at hc
  simp only [zero_add, sub_zero, div_one, neg_zero, fourier_zero, one_smul] at hc
  have hre := congrArg Complex.re hc
  have hint_re : (∫ x in (0 : ℝ)..1,
      ((toContinuousMap 1 hs f (x : AddCircle (1 : ℝ)) : ℝ) : ℂ)).re =
      ∫ x in (0 : ℝ)..1, toPeriodicFun 1 hs f x := by
    have hcont_c : Continuous (fun x : ℝ ↦
        ((toContinuousMap 1 hs f (x : AddCircle (1 : ℝ)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (funext (toPeriodicFun_def 1 hs f) ▸ continuous_toPeriodicFun 1 hs f)
    have hclm := Complex.reCLM.intervalIntegral_comp_comm
      (hcont_c.intervalIntegrable (μ := volume) 0 1)
    simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re,
      ← toPeriodicFun_def] using hclm.symm
  exact hint_re.symm.trans hre

private lemma coeff_zero_re_conserved_novikov {u₀ : PeriodicSobolev 3} {T : ℝ≥0∞}
    {u : ℝ → PeriodicSobolev 3}
    (hu : IsQuasilinearSolutionOn (inclusion (by norm_num : (3 : ℝ) - 1 ≤ 3))
      (novikovOpAY 3 (by norm_num)) (novikovForcing 3 (by norm_num)) u₀ T u)
    {t : ℝ} (ht : t ∈ lifespanIco T) :
    ((u t).coeff 0).re = (u₀.coeff 0).re := by
  let mode0 : PeriodicSobolev (3 - 1) →L[ℝ] ℝ :=
    (innerSL ℝ (constEl 1 0 1)).comp
      (besselShiftCLM 1 (-(3 - 1)) (by norm_num : (0 : ℝ) + -(3 - 1) ≤ 3 - 1))
  have hmode0_apply (w : PeriodicSobolev (3 - 1)) : mode0 w = (w.coeff 0).re := by
    dsimp [mode0]
    rw [inner_eq_tsum, tsum_eq_single 0 (fun n hn ↦ by simp [coeff_constEl, hn])]
    simp [coeff_constEl, coeff_besselShiftCLM, besselWeight_def, besselFreq_zero]
  have hrhs0 (w : PeriodicSobolev 3) :
      ((novikovRhsFull 3 (by norm_num) w).coeff 0).re = 0 := by
    have hAY : novikovOpAY 3 (by norm_num) w w =
        -derivCLM 1 (by norm_num : (3 - 1 : ℝ) + 1 ≤ 3)
          (mulCLM 1 (by norm_num : (1 / 2 : ℝ) < 3) w w) := by
      rw [derivCLM_mulCLM 1 (by norm_num : (3 / 2 : ℝ) < 3) w w,
        mulCLM_comm 1 (by norm_num : (1 / 2 : ℝ) < 3 - 1) (derivCLM 1 _ w) (inclusion _ w)]
      ext k; simp [novikovOpAY_apply, coeff_mulCLM, two_smul]
    rw [novikovRhsFull, hAY, neg_neg, novikovForcing_eq_deriv_helmholtzInv]
    simp [coeff_add, coeff_inclusion, coeff_derivCLM]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hu.apply_zero]
  · let g : ℝ → ℝ := fun τ ↦ mode0 (inclusion (by norm_num : (3 : ℝ) - 1 ≤ 3) (u τ))
    have hg_eq (τ : ℝ) : g τ = ((u τ).coeff 0).re := by
      dsimp [g]; rw [hmode0_apply, coeff_inclusion]
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      mode0.continuous.comp_continuousOn
        ((inclusion (T := 1) (by norm_num : (3 : ℝ) - 1 ≤ 3)).continuous.comp_continuousOn
          (hu.continuousOn.mono (Icc_subset_lifespanIco ht.2)))
    have hg_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt g 0 τ := by
      intro τ hτ
      have hτ_mem : τ ∈ lifespanIco T := ⟨hτ.1.le, (ENNReal.ofReal_le_ofReal hτ.2.le).trans_lt ht.2⟩
      have hd_within := mode0.hasFDerivAt.comp_hasDerivWithinAt τ (hu.hasDerivWithinAt hτ_mem)
      have hval : mode0 (novikovRhsFull 3 (by norm_num) (u τ)) = 0 := by
        rw [hmode0_apply, hrhs0]
      rw [show mode0 (-(novikovOpAY 3 (by norm_num) (u τ) (u τ)) +
          inclusion (by norm_num : (3 : ℝ) - 1 ≤ 3) (novikovForcing 3 (by norm_num) (u τ))) = 0
          from hval] at hd_within
      exact hd_within.hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2)
          (fun s hs ↦ ⟨hs.1.le, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt ht.2⟩))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont
      fun τ hτ ↦ hg_deriv τ hτ
    have hgt : g t = g 0 := by
      rw [eq_div_iff (sub_ne_zero.mpr ht_pos.ne')] at hslope
      linarith
    rw [← hg_eq t, hgt, hg_eq 0, hu.apply_zero]

/-- **Lemma 4.1 (`\label{lem4.1}`, `main.tex:825-827`, Momentum Conservation and Uniform
`$L^\infty$` Derivative Bound).** Let `u₀ ∈ H^3(𝕊)` satisfy `m₀(x) = u₀(x) - u₀''(x) ≥ 0` for all
`x ∈ ℝ`, and let `u` be any solution of `(1.0.5)` on `lifespanIco T`. Then:
1. the $L^1(\mathbb{S})$ norm / integral of `m(·, t) = u(·, t) - u_{xx}(·, t)` is conserved:
   `∫₀¹ |m(x, t)| dx = ∫₀¹ m(x, t) dx = ∫₀¹ m₀(x) dx`;
2. `|∂_x u(x, t)| ≤ ∫₀¹ m₀(r) dr` and `0 ≤ u(x, t) ≤ novikovGreenNInf * ∫₀¹ m₀(r) dr` for all
   `t ∈ lifespanIco T` and `x ∈ ℝ`;
3. in particular, there exists a constant `K > 0` such that `|∂_x u(x, t)| ≤ K` for all
   `t ∈ lifespanIco T` and `x ∈ ℝ`. -/
theorem lem4_1 (u₀ : PeriodicSobolev 3)
    (hm₀ : ∀ x : ℝ, 0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
      (novikovMomentum 3 (by norm_num) u₀) x)
    {T : ℝ≥0∞} {u : ℝ → PeriodicSobolev 3}
    (hu : IsQuasilinearSolutionOn (inclusion (by norm_num : (3 : ℝ) - 1 ≤ 3))
      (novikovOpAY 3 (by norm_num)) (novikovForcing 3 (by norm_num)) u₀ T u) :
    let K₁ : ℝ := ∫ r in (0 : ℝ)..1,
      toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2) (novikovMomentum 3 (by norm_num) u₀) r
    (∀ t ∈ lifespanIco T,
      (∫ x in (0 : ℝ)..1,
        |toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
          (novikovMomentum 3 (by norm_num) (u t)) x|) = K₁ ∧
      (∫ x in (0 : ℝ)..1,
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
          (novikovMomentum 3 (by norm_num) (u t)) x) = K₁) ∧
    (∀ t ∈ lifespanIco T, ∀ x : ℝ,
      |deriv (toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t)) x| ≤ K₁ ∧
      0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t) x ∧
      toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t) x ≤ novikovGreenNInf * K₁) ∧
    (∃ K > 0, ∀ t ∈ lifespanIco T, ∀ x : ℝ,
      |deriv (toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t)) x| ≤ K) := by
  intro K₁
  have hpos := (thm4_1 u₀ hu).1 hm₀
  have hK₁_nn : 0 ≤ K₁ :=
    intervalIntegral.integral_nonneg zero_le_one fun r _ ↦ hm₀ r
  have hcons : ∀ t ∈ lifespanIco T,
      (∫ x in (0 : ℝ)..1,
        |toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
          (novikovMomentum 3 (by norm_num) (u t)) x|) = K₁ ∧
      (∫ x in (0 : ℝ)..1,
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
          (novikovMomentum 3 (by norm_num) (u t)) x) = K₁ := by
    intro t ht
    have hint_eq : (∫ x in (0 : ℝ)..1,
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
          (novikovMomentum 3 (by norm_num) (u t)) x) = K₁ := by
      dsimp [K₁]
      rw [integral_toPeriodicFun_eq_coeff_zero_re, integral_toPeriodicFun_eq_coeff_zero_re,
        coeff_novikovMomentum, coeff_novikovMomentum, besselFreq_zero]
      simp [coeff_zero_re_conserved_novikov hu ht]
    refine ⟨?_, hint_eq⟩
    rw [← hint_eq]
    exact intervalIntegral.integral_congr fun x _ ↦ abs_of_nonneg (hpos t ht x).1
  have hpointwise : ∀ t ∈ lifespanIco T, ∀ x : ℝ,
      |deriv (toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t)) x| ≤ K₁ ∧
      0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t) x ∧
      toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t) x ≤ novikovGreenNInf * K₁ := by
    intro t ht x
    let U_fn := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3) (u t)
    let M_fn := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
      (novikovMomentum 3 (by norm_num) (u t))
    have hU_c2 : ContDiff ℝ 2 U_fn :=
      contDiff_toPeriodicFun 1 (m := 2) (by norm_num : (2 : ℝ) + 1 / 2 < 3) (u t)
    have hU_per : Function.Periodic U_fn 1 := periodic_toPeriodicFun 1 _ (u t)
    have hdU_per : Function.Periodic (deriv U_fn) 1 := fun z ↦ by
      rw [← deriv_comp_add_const U_fn 1 z, funext hU_per]
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_deriv_eq_zero zero_lt_one
      hU_c2.continuous.continuousOn (by simpa using (hU_per 0).symm)
    let y : ℝ := ξ + Int.fract (x - ξ)
    have hy_ge : ξ ≤ y := le_add_of_nonneg_right (Int.fract_nonneg _)
    have hy_le : y ≤ ξ + 1 := add_le_add_right (Int.fract_lt_one _).le _
    have hdU_xy : deriv U_fn x = deriv U_fn y := by
      have hshift : y + (⌊x - ξ⌋ : ℝ) = x := by
        dsimp [y]; linarith [Int.fract_add_floor (x - ξ)]
      rw [← hshift]
      simpa using hdU_per.int_mul ⌊x - ξ⌋ y
    have hM_per : Function.Periodic M_fn 1 := periodic_toPeriodicFun 1 _ _
    have hint_per : (∫ r in ξ..(ξ + 1), M_fn r) = K₁ := by
      have hp := hM_per.intervalIntegral_add_eq ξ 0
      rw [zero_add] at hp
      exact hp.trans (hcons t ht).2
    have hdU_c1 : ContDiff ℝ 1 (deriv U_fn) := (contDiff_succ_iff_deriv.mp hU_c2).2.2
    have hddU_eq : ∀ r : ℝ, deriv (deriv U_fn) r = U_fn r - M_fn r := by
      intro r
      have hm_eq := toPeriodicFun_novikovMomentum (by norm_num : (5 / 2 : ℝ) < 3) (u t) r
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hm_eq
      change deriv (deriv U_fn) r = U_fn r - M_fn r
      linarith
    have hM_cont : Continuous M_fn :=
      continuous_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
        (novikovMomentum 3 (by norm_num) (u t))
    have hftc1 : (∫ r in ξ..y, (U_fn r - M_fn r)) = deriv U_fn y := by
      have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := deriv U_fn) (f' := fun r ↦ U_fn r - M_fn r)
        (fun r _ ↦ hddU_eq r ▸ (hdU_c1.differentiable one_ne_zero r).hasDerivAt)
        ((hU_c2.continuous.sub hM_cont).intervalIntegrable ξ y)
      rw [hf, hξ_zero, sub_zero]
    have hftc2 : (∫ r in y..(ξ + 1), (U_fn r - M_fn r)) = -deriv U_fn y := by
      have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := deriv U_fn) (f' := fun r ↦ U_fn r - M_fn r)
        (fun r _ ↦ hddU_eq r ▸ (hdU_c1.differentiable one_ne_zero r).hasDerivAt)
        ((hU_c2.continuous.sub hM_cont).intervalIntegrable y (ξ + 1))
      rw [hf, hdU_per ξ, hξ_zero, zero_sub]
    have hM_int_split : (∫ r in ξ..y, M_fn r) + (∫ r in y..(ξ + 1), M_fn r) = K₁ := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hM_cont.intervalIntegrable ξ y)
        (hM_cont.intervalIntegrable y (ξ + 1)), hint_per]
    have hM_int1_nn : 0 ≤ ∫ r in ξ..y, M_fn r :=
      intervalIntegral.integral_nonneg hy_ge fun r _ ↦ (hpos t ht r).1
    have hM_int2_nn : 0 ≤ ∫ r in y..(ξ + 1), M_fn r :=
      intervalIntegral.integral_nonneg hy_le fun r _ ↦ (hpos t ht r).1
    have hlow : -K₁ ≤ deriv U_fn y := by
      have hsub := intervalIntegral.integral_sub (μ := volume)
        (hU_c2.continuous.intervalIntegrable ξ y)
        (hM_cont.intervalIntegrable ξ y)
      have hU_nn : 0 ≤ ∫ r in ξ..y, U_fn r :=
        intervalIntegral.integral_nonneg hy_ge fun r _ ↦ (hpos t ht r).2
      linarith [hftc1, hsub, hU_nn, hM_int_split, hM_int2_nn]
    have hhigh : deriv U_fn y ≤ K₁ := by
      have hsub := intervalIntegral.integral_sub (μ := volume)
        (hU_c2.continuous.intervalIntegrable y (ξ + 1))
        (hM_cont.intervalIntegrable y (ξ + 1))
      have hU_nn : 0 ≤ ∫ r in y..(ξ + 1), U_fn r :=
        intervalIntegral.integral_nonneg hy_le fun r _ ↦ (hpos t ht r).2
      linarith [hftc2, hsub, hU_nn, hM_int_split, hM_int1_nn]
    have habs_dx : |deriv U_fn x| ≤ K₁ := by
      rw [hdU_xy, abs_le]; exact ⟨hlow, hhigh⟩
    have hu_nn : 0 ≤ U_fn x := (hpos t ht x).2
    have hu_up : U_fn x ≤ novikovGreenNInf * K₁ := by
      have hu_inv := helmholtzInv_novikovMomentum 3 (by norm_num) (u t)
      have hval : U_fn x = toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < (3 - 2) + 2)
          (helmholtzInv 1 1 (3 - 2) one_ne_zero (novikovMomentum 3 (by norm_num) (u t))) x := by
        dsimp [U_fn]; conv_lhs => rw [← hu_inv, toPeriodicFun_inclusion]
      have hl1 := abs_toPeriodicFun_helmholtzInv_le_l1 (T := 1) (a := 1) one_pos
        (by norm_num : (1 / 2 : ℝ) < 3 - 2) (novikovMomentum 3 (by norm_num) (u t)) x
      rw [← hval, abs_of_nonneg hu_nn, (hcons t ht).1] at hl1
      have hconst_eq : Real.cosh (1 / (2 * (1 : ℝ))) / (2 * 1 * Real.sinh (1 / (2 * (1 : ℝ)))) =
          novikovGreenNInf := by
        dsimp [novikovGreenNInf]
        rw [show (1 : ℝ) / (2 * 1) = 1 / 2 by norm_num, Real.cosh_eq, Real.sinh_eq]
        have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
        have hhalf_pos : 0 < Real.exp (1 / 2) - Real.exp (-(1 / 2)) := by
          have : Real.exp (-(1 / 2)) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
          linarith
        have hexp_split : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; norm_num
        have hexp_inv : Real.exp (-(1 / 2)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg (1 / 2)
        have hehalf_ne : Real.exp (1 / 2) ≠ 0 := Real.exp_ne_zero _
        have he1_ne : Real.exp 1 - 1 ≠ 0 := by linarith
        rw [hexp_inv] at hhalf_pos ⊢
        rw [hexp_split] at he1_ne ⊢
        field_simp [hehalf_ne, hhalf_pos.ne', he1_ne]
      rwa [hconst_eq] at hl1
    exact ⟨habs_dx, hu_nn, hu_up⟩
  exact ⟨hcons, hpointwise, ⟨K₁ + 1, by linarith,
    fun t ht x ↦ (hpointwise t ht x).1.trans (by linarith)⟩⟩

end Papers.arxiv_2309_06291

end
