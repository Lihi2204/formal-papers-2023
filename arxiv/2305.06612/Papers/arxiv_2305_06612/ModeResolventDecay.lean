module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06612.ResolventSpectrum

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Absence of Embedded Eigenvalues and High-Mode Resolvent Decay

This module proves that the inhomogeneous ($\mathbf{k} \neq 0$) Fourier-mode linearized Shakhov
operator has no embedded eigenvalues on its essential spectrum line
$\mathrm{Re}\,\lambda = -1/\tau$, completes the spectral decomposition off and on the essential
spectrum, and establishes the uniform large-wave-number resolvent decay required to pass to the full
phase-space operator on $L^2$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.not_mem_pointSpectrum_auxStreamCollOp_of_re_eq_zero`,
  `Papers.arxiv_2305_06612.not_mem_pointSpectrum_shakhovModeOp_of_re_eq_neg_inv_tau`,
  `Papers.arxiv_2305_06612.mem_spectrum_shakhovModeOp_iff`: absence of embedded eigenvalues on
  $\mathrm{Re}\,\lambda = -1/\tau$ and complete spectrum characterization for $\mathbf{k} \neq 0$.
- `Papers.arxiv_2305_06612.exists_norm_shakhovB_comp_resolvent_le`,
  `Papers.arxiv_2305_06612.exists_resolvent_norm_le_of_large_waveNumber`: large-wave-number
  decay of $\mathbb{B}_{8,r} (\mathrm{i}\tau\mathcal{S}_{\mathbf{k}} - z)^{-1}$ and uniform
  high-mode resolvent norm bounds.

## Source correspondence

Formalizes the absence of embedded eigenvalues on the essential spectrum line and
high-wave-number resolvent estimates supporting Theorem 1.1 of Florian
Kogelbauer and Ilya Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the Linearized Shakhov
Model*, `arXiv:2305.06612v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open ComplexConjugate Filter InnerProductSpace MeasureTheory Real Set WithLp
open scoped ENNReal InnerProductSpace LinearPMap Matrix Nat NNReal Topology

private lemma norm_sq_eq_integral_velMeasure (f : VelHilbert) :
    ‖f‖ ^ 2 = ∫ v : VelSpace, ‖f v‖ ^ 2 ∂velMeasure := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hre := congr_arg Complex.re h1
  rw [Complex.ofReal_re, L2.inner_def] at hre
  rw [hre, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (L2.integrable_inner f f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  have h2 : ((‖f v‖ ^ 2 : ℝ) : ℂ) = ⟪f v, f v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact (congr_arg Complex.re h2).symm

/-! ### 1. Absence of Embedded Eigenvalues on the Essential Spectrum (`k ≠ 0`) -/

private def velBox (x₀ y₀ w₀ δ η : ℝ) : Set VelSpace :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
    Set.univ.pi ![Set.Ioo (x₀ - δ) (x₀ + δ), Set.Ioo (y₀ - δ) (y₀ + δ),
      Set.Ioo (w₀ + η) (w₀ + 2 * η)]

private lemma velBox_measurableSet (x₀ y₀ w₀ δ η : ℝ) :
    MeasurableSet (velBox x₀ y₀ w₀ δ η) :=
  (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo).preimage
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable

private lemma volume_velBox {x₀ y₀ w₀ δ η : ℝ} (hδ : 0 < δ) (_hη : 0 < η) :
    volume (velBox x₀ y₀ w₀ δ η) = ENNReal.ofReal (4 * δ ^ 2 * η) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [velBox, hmp.measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.volume_Ioo]
  rw [show x₀ + δ - (x₀ - δ) = 2 * δ by ring, show y₀ + δ - (y₀ - δ) = 2 * δ by ring,
    show w₀ + 2 * η - (w₀ + η) = η by ring, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma poly_eq_zero_on_slice_of_memLp {κ w₀ : ℝ} (hκ : κ ≠ 0) {h P : VelSpace → ℂ}
    (hh : MemLp h 2 velMeasure) (hP_cont : Continuous P)
    (hae : ∀ᵐ w ∂velMeasure, Complex.I * (κ : ℂ) * ((w 2 - w₀ : ℝ) : ℂ) * h w = P w)
    (x₀ y₀ : ℝ) :
    P (toLp 2 ![x₀, y₀, w₀]) = 0 := by
  by_contra hP0
  set p₀ : VelSpace := toLp 2 ![x₀, y₀, w₀]
  set ε : ℝ := ‖P p₀‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr hP0)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.continuous_iff.mp hP_cont p₀ ε hε
  set δ : ℝ := r₀ / 2
  have hδ : 0 < δ := half_pos hr₀
  have h2δ : r₀ = 2 * δ := by dsimp only [δ]; ring
  have hP_ge : ∀ w : VelSpace, |w 0 - x₀| < δ → |w 1 - y₀| < δ → |w 2 - w₀| < δ →
      ε ≤ ‖P w‖ := fun w h0 h1 h2 ↦ by
    have hdist : dist w p₀ < r₀ := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 3, ‖(w - p₀) i‖ ^ 2 < r₀ ^ 2 := by
        rw [Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, p₀]
        change |w 0 - x₀| ^ 2 + |w 1 - y₀| ^ 2 + |w 2 - w₀| ^ 2 < r₀ ^ 2
        have s0 := sq_lt_sq' (by linarith [abs_nonneg (w 0 - x₀)]) h0
        have s1 := sq_lt_sq' (by linarith [abs_nonneg (w 1 - y₀)]) h1
        have s2 := sq_lt_sq' (by linarith [abs_nonneg (w 2 - w₀)]) h2
        rw [h2δ]
        nlinarith [sq_nonneg δ]
      exact (Real.sqrt_lt' hr₀).mpr hsq
    have hclose := hball w hdist
    rw [dist_eq_norm] at hclose
    have htri := norm_sub_norm_le (P p₀) (P w)
    have hsym : ‖P p₀ - P w‖ = ‖P w - P p₀‖ := norm_sub_rev _ _
    have hpε : ‖P p₀‖ = 2 * ε := by dsimp only [ε]; ring
    linarith
  set M : ℝ := (|x₀| + δ) ^ 2 + (|y₀| + δ) ^ 2 + (|w₀| + δ) ^ 2
  set m_dens : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-M / 2)
  have hm_pos : 0 < m_dens := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hint_h : Integrable (fun w ↦ ‖h w‖ ^ 2) velMeasure := hh.norm.integrable_sq
  set I_tot : ℝ := ∫ w : VelSpace, ‖h w‖ ^ 2 ∂velMeasure
  have hI_nn : 0 ≤ I_tot := integral_nonneg fun _ ↦ sq_nonneg _
  set C : ℝ := m_dens * (ε / (2 * |κ|)) ^ 2 * (4 * δ ^ 2)
  have hC : 0 < C := by
    have hκ_pos : 0 < |κ| := abs_pos.mpr hκ
    positivity
  set η : ℝ := min (δ / 3) (C / (2 * (I_tot + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt : 2 * η < δ := by linarith [min_le_left (δ / 3) (C / (2 * (I_tot + 1)))]
  set B := velBox x₀ y₀ w₀ δ η
  have hB_meas : MeasurableSet B := velBox_measurableSet x₀ y₀ w₀ δ η
  have hB_lower : ∀ᵐ w ∂(velMeasure.restrict B),
      (ε / (2 * |κ| * η)) ^ 2 ≤ ‖h w‖ ^ 2 := by
    have hae_B : ∀ᵐ w ∂(velMeasure.restrict B),
        Complex.I * (κ : ℂ) * ((w 2 - w₀ : ℝ) : ℂ) * h w = P w :=
      ae_restrict_of_ae hae
    filter_upwards [hae_B, ae_restrict_mem hB_meas] with w hw hmem
    have hu0 : w 0 ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := hmem 0 (Set.mem_univ _)
    have hu1 : w 1 ∈ Set.Ioo (y₀ - δ) (y₀ + δ) := hmem 1 (Set.mem_univ _)
    have hu2 : w 2 ∈ Set.Ioo (w₀ + η) (w₀ + 2 * η) := hmem 2 (Set.mem_univ _)
    have ha0 : |w 0 - x₀| < δ := abs_lt.mpr ⟨by linarith [hu0.1], by linarith [hu0.2]⟩
    have ha1 : |w 1 - y₀| < δ := abs_lt.mpr ⟨by linarith [hu1.1], by linarith [hu1.2]⟩
    have ha2 : |w 2 - w₀| < δ := abs_lt.mpr ⟨by linarith [hu2.1], by linarith [hu2.2]⟩
    have hPw : ε ≤ ‖P w‖ := hP_ge w ha0 ha1 ha2
    have hnorm_eq : |κ| * |w 2 - w₀| * ‖h w‖ = ‖P w‖ := by
      have := congr_arg norm hw
      simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using this
    have hu2_lt : |w 2 - w₀| < 2 * η := by
      rw [abs_of_pos (by linarith [hu2.1])]; linarith [hu2.2]
    have hκ_pos : 0 < |κ| := abs_pos.mpr hκ
    have hbound : ε / (2 * |κ| * η) ≤ ‖h w‖ := by
      rw [div_le_iff₀ (by positivity)]
      calc ε ≤ ‖P w‖ := hPw
        _ = |κ| * |w 2 - w₀| * ‖h w‖ := hnorm_eq.symm
        _ ≤ |κ| * (2 * η) * ‖h w‖ := by gcongr
        _ = ‖h w‖ * (2 * |κ| * η) := by ring
    exact pow_le_pow_left₀ (by positivity) hbound 2
  have hB_dens : ∀ w ∈ B, m_dens ≤ gaussDensity3D w := by
    intro w hmem
    have hu0 : w 0 ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := hmem 0 (Set.mem_univ _)
    have hu1 : w 1 ∈ Set.Ioo (y₀ - δ) (y₀ + δ) := hmem 1 (Set.mem_univ _)
    have hu2 : w 2 ∈ Set.Ioo (w₀ + η) (w₀ + 2 * η) := hmem 2 (Set.mem_univ _)
    have hnorm_le : ‖w‖ ^ 2 ≤ M := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h0 : |w 0| ≤ |x₀| + δ := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le x₀, le_abs_self x₀, hu0.1, hu0.2]
      have h1 : |w 1| ≤ |y₀| + δ := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le y₀, le_abs_self y₀, hu1.1, hu1.2]
      have h2 : |w 2| ≤ |w₀| + δ := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le w₀, le_abs_self w₀, hu2.1, hu2.2]
      have hs0 : w 0 ^ 2 ≤ (|x₀| + δ) ^ 2 := by rw [← sq_abs]; gcongr
      have hs1 : w 1 ^ 2 ≤ (|y₀| + δ) ^ 2 := by rw [← sq_abs]; gcongr
      have hs2 : w 2 ^ 2 ≤ (|w₀| + δ) ^ 2 := by rw [← sq_abs]; gcongr
      dsimp only [M]
      change w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (|x₀| + δ) ^ 2 + (|y₀| + δ) ^ 2 + (|w₀| + δ) ^ 2
      linarith
    rw [gaussDensity3D_def]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hmeas_ge : m_dens * (4 * δ ^ 2 * η) ≤ velMeasure.real B := by
    have hvol : volume.real B = 4 * δ ^ 2 * η := by
      rw [Measure.real, volume_velBox hδ hη, ENNReal.toReal_ofReal (by positivity)]
    have hl : ENNReal.ofReal (m_dens * (4 * δ ^ 2 * η)) ≤ velMeasure B := by
      rw [velMeasure_def, withDensity_apply _ hB_meas,
        ENNReal.ofReal_mul hm_pos.le, ← volume_velBox hδ hη, ← setLIntegral_const (μ := volume)]
      refine setLIntegral_mono_ae (μ := volume)
        continuous_gaussDensity3D.measurable.ennreal_ofReal.aemeasurable
        (Filter.Eventually.of_forall fun w hw ↦ ENNReal.ofReal_le_ofReal (hB_dens w hw))
    rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ m_dens * (4 * δ ^ 2 * η))]
    exact ENNReal.toReal_mono (measure_ne_top velMeasure B) hl
  have hI_ge : (ε / (2 * |κ| * η)) ^ 2 * velMeasure.real B ≤ I_tot := by
    calc (ε / (2 * |κ| * η)) ^ 2 * velMeasure.real B
        = ∫ _ in B, (ε / (2 * |κ| * η)) ^ 2 ∂velMeasure := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in B, ‖h w‖ ^ 2 ∂velMeasure :=
            integral_mono_ae (integrableOn_const (hs := measure_ne_top velMeasure B))
              hint_h.integrableOn hB_lower
      _ ≤ I_tot := setIntegral_le_integral hint_h (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hC_div : C / η ≤ I_tot := by
    calc C / η = (ε / (2 * |κ| * η)) ^ 2 * (m_dens * (4 * δ ^ 2 * η)) := by
          dsimp only [C]; field_simp [hη.ne', (abs_pos.mpr hκ).ne']
      _ ≤ (ε / (2 * |κ| * η)) ^ 2 * velMeasure.real B := by gcongr
      _ ≤ I_tot := hI_ge
  have hcontra : 2 * (I_tot + 1) ≤ C / η := by
    rw [le_div_iff₀ hη]
    have hη_le : η ≤ C / (2 * (I_tot + 1)) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hη_le (by positivity : 0 ≤ 2 * (I_tot + 1))
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  linarith

private lemma coeff_eq_zero_of_cubic_zero {a b c d : ℂ}
    (h : ∀ x : ℝ, a + b * (x : ℂ) + c * (x : ℂ) ^ 2 + d * (x : ℂ) ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  push_cast at h0 h1 hm1 h2
  have ha : a = 0 := by linear_combination h0
  subst ha
  have hc : c = 0 := by linear_combination (h1 + hm1) / 2
  subst hc
  have hd : d = 0 := by linear_combination (h2 - 2 * h1) / 6
  subst hd
  have hb : b = 0 := by linear_combination h1
  exact ⟨rfl, hb, rfl, rfl⟩

/-- For $\mathbf{k} \neq 0$ and $\tau \neq 0$, `auxStreamCollOp τ r k` has no embedded eigenvalues
on the imaginary axis $\mathrm{Re}\,z = 0$ for any real parameter $r$. -/
theorem not_mem_pointSpectrum_auxStreamCollOp_of_re_eq_zero {k : WaveVec} (hk : k ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (r : ℝ) {z : ℂ} (hz : z.re = 0) :
    z ∉ (auxStreamCollOp τ r k).pointSpectrum := by
  intro hpt
  obtain ⟨f, hf0, hfeq⟩ := (LinearPMap.mem_pointSpectrum_iff _).mp hpt
  set Q := waveRot k
  set R := basisRotMatrix Q
  set κ : ℝ := τ * waveNumber k
  have hκ : κ ≠ 0 := mul_ne_zero hτ ((waveNumber_pos_iff k).mpr hk).ne'
  set w₀ : ℝ := z.im / κ
  have hz_eq : z = Complex.I * (κ : ℂ) * (w₀ : ℂ) := by
    have hzI : z = Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hz]
    rw [hzI]
    dsimp only [w₀]
    push_cast
    field_simp [hκ]
  set h : VelSpace → ℂ := fun w ↦ (f : VelHilbert) (Q w)
  have hh_memLp : MemLp h 2 velMeasure :=
    (Lp.memLp (f : VelHilbert)).comp_measurePreserving (measurePreserving_velMeasure Q)
  set bh : Fin 8 → ℂ := fun m ↦ ∫ w : VelSpace, (shakhovBasisFun m w : ℂ) * h w ∂velMeasure
  set c : Fin 8 → ℂ := fun m ↦ diagDr r m m * bh m
  have hbf_eq : ∀ j : Fin 8, shakhovCoeff (f : VelHilbert) j = ∑ l : Fin 8, R j l * bh l := by
    intro j
    rw [shakhovCoeff_eq_integral, ← integral_velMeasure_comp_linearIsometryEquiv Q]
    have hfun : ∀ w : VelSpace, (shakhovBasisFun j (Q w) : ℂ) * h w =
        ∑ l : Fin 8, R j l * ((shakhovBasisFun l w : ℂ) * h w) := fun w ↦ by
      have hrot := congr_fun (shakhovBasisFun_comp_eq_basisRotMatrix_mulVec Q w) j
      dsimp only [Matrix.mulVec, dotProduct] at hrot
      rw [hrot, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by dsimp only [R]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun),
      integral_finsetSum Finset.univ
        (f := fun (l : Fin 8) (w : VelSpace) ↦ R j l * ((shakhovBasisFun l w : ℂ) * h w))
        fun l _ ↦ ((memLp_shakhovBasisFun l).integrable_mul hh_memLp).const_mul (R j l)]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]
  have hstream_eq : (Complex.I * (τ : ℂ)) •
        streamOp k ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩ - z • f.1 =
      shakhovB r f.1 := by
    have haux := auxStreamCollOp_apply τ r k f
    rw [hfeq] at haux
    calc (Complex.I * (τ : ℂ)) •
          streamOp k ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩ - z • f.1
        = (Complex.I * (τ : ℂ)) •
            streamOp k ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩ -
          ((Complex.I * (τ : ℂ)) •
            streamOp k ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩ -
            shakhovB r f.1) := by rw [← haux]
      _ = shakhovB r f.1 := by abel
  have hae_v : ∀ᵐ v ∂velMeasure,
      (Complex.I * (τ : ℂ) * streamSymbol k v - z) * (f : VelHilbert) v =
        ∑ j : Fin 8, (diagDr r j j * shakhovCoeff f.1 j) * (shakhovBasisFun j v : ℂ) := by
    have hBf_ae : ⇑(shakhovB r f.1) =ᵐ[velMeasure]
        fun v ↦ ∑ j : Fin 8, (diagDr r j j * shakhovCoeff f.1 j) * (shakhovBasisFun j v : ℂ) := by
      rw [shakhovB_apply_eq_sum_diagDr]
      have hsum : ∀ s : Finset (Fin 8),
          ⇑(∑ j ∈ s, (diagDr r j j * shakhovCoeff f.1 j) • shakhovBasis j) =ᵐ[velMeasure]
            fun v ↦ ∑ j ∈ s, (diagDr r j j * shakhovCoeff f.1 j) * (shakhovBasisFun j v : ℂ) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 velMeasure] with v hv
          rw [Finset.sum_empty, Finset.sum_empty, hv, Pi.zero_apply]
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add ((diagDr r a a * shakhovCoeff f.1 a) • shakhovBasis a)
              (∑ j ∈ s, (diagDr r j j * shakhovCoeff f.1 j) • shakhovBasis j),
            Lp.coeFn_smul (diagDr r a a * shakhovCoeff f.1 a) (shakhovBasis a),
            coeFn_shakhovBasis a, ih] with v hadd hsmul hae_a hs
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hae_a, hs, Finset.sum_cons]
      exact hsum Finset.univ
    have hL_ae : ⇑((Complex.I * (τ : ℂ)) •
          streamOp k ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩ - z • f.1) =ᵐ[velMeasure]
        fun v ↦ (Complex.I * (τ : ℂ) * streamSymbol k v - z) * (f : VelHilbert) v := by
      filter_upwards [Lp.coeFn_sub
          ((Complex.I * (τ : ℂ)) • streamOp k ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩)
          (z • f.1),
        Lp.coeFn_smul (Complex.I * (τ : ℂ))
          (streamOp k ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩),
        Lp.coeFn_smul z f.1,
        streamOp_apply_ae k ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩] with
        v hsub hs1 hs2 hst
      rw [hsub, Pi.sub_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul, hst]
      ring
    filter_upwards [hL_ae, hBf_ae] with v hL hB
    rw [← hL, hstream_eq, hB]
  set P : VelSpace → ℂ := fun w ↦ ∑ m : Fin 8, c m * (shakhovBasisFun m w : ℂ)
  have hP_cont : Continuous P := by
    have hs : ∀ s : Finset (Fin 8), Continuous fun w : VelSpace ↦
        ∑ m ∈ s, c m * (shakhovBasisFun m w : ℂ) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s _ ih =>
        simp_rw [Finset.sum_cons]
        exact (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_shakhovBasisFun a))).add ih
    exact hs Finset.univ
  have hae_w : ∀ᵐ w ∂velMeasure,
      Complex.I * (κ : ℂ) * ((w 2 - w₀ : ℝ) : ℂ) * h w = P w := by
    filter_upwards [(measurePreserving_velMeasure Q).quasiMeasurePreserving.ae hae_v] with w hw
    have hden : Complex.I * (τ : ℂ) * streamSymbol k (Q w) - z =
        Complex.I * (κ : ℂ) * ((w 2 - w₀ : ℝ) : ℂ) := by
      rw [streamSymbol_eq_ofReal, streamRealSymbol_eq_inner, inner_waveVecToVel_waveRot, hz_eq]
      dsimp only [κ]
      push_cast
      ring
    have hrhs : ∑ j : Fin 8, (diagDr r j j * shakhovCoeff f.1 j) * (shakhovBasisFun j (Q w) : ℂ) =
        P w := by
      have hcomm : (basisRotMatrix Q).transpose * diagDr r * basisRotMatrix Q = diagDr r := by
        rw [Matrix.mul_assoc, diagDr_mul_basisRotMatrix r Q, ← Matrix.mul_assoc,
          basisRotMatrix_transpose_mul Q, Matrix.one_mul]
      have hrot : ∀ j : Fin 8, (shakhovBasisFun j (Q w) : ℂ) =
          ∑ m : Fin 8, R j m * (shakhovBasisFun m w : ℂ) := fun j ↦
        congr_fun (shakhovBasisFun_comp_eq_basisRotMatrix_mulVec Q w) j
      simp_rw [hrot, hbf_eq, Finset.mul_sum, Finset.sum_mul]
      have hswap1 :
          (∑ j : Fin 8, ∑ m : Fin 8, ∑ l : Fin 8,
            diagDr r j j * (R j l * bh l) * (R j m * (shakhovBasisFun m w : ℂ))) =
          ∑ m : Fin 8, ∑ l : Fin 8,
            (((basisRotMatrix Q).transpose * diagDr r * basisRotMatrix Q) m l * bh l) *
              (shakhovBasisFun m w : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [R]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j
          (fun i _ hij ↦ by simp [diagDr_apply_of_ne r hij]) (by simp)]
        ring
      rw [hswap1, hcomm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single m
        (fun l _ hlm ↦ by rw [diagDr_apply_of_ne r hlm.symm, zero_mul, zero_mul]) (by simp)]
    rw [← hden, ← hrhs]
    exact hw
  have hP_zero : ∀ x y : ℝ, P (toLp 2 ![x, y, w₀]) = 0 :=
    poly_eq_zero_on_slice_of_memLp hκ hh_memLp hP_cont hae_w
  have hnorm_vec : ∀ x y w : ℝ, ‖(toLp 2 ![x, y, w] : VelSpace)‖ ^ 2 = x ^ 2 + y ^ 2 + w ^ 2 :=
    fun x y w ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      rfl
  have hx_cubic : ∀ x : ℝ,
      (c 0 + c 3 * (w₀ : ℂ) + c 4 * ((w₀ : ℂ) ^ 2 - 3) / (Real.sqrt 6 : ℂ) +
          c 7 * (w₀ : ℂ) * ((w₀ : ℂ) ^ 2 - 5) / (Real.sqrt 10 : ℂ)) +
        (c 1 + c 5 * ((w₀ : ℂ) ^ 2 - 5) / (Real.sqrt 10 : ℂ)) * (x : ℂ) +
        (c 4 / (Real.sqrt 6 : ℂ) + c 7 * (w₀ : ℂ) / (Real.sqrt 10 : ℂ)) * (x : ℂ) ^ 2 +
        (c 5 / (Real.sqrt 10 : ℂ)) * (x : ℂ) ^ 3 = 0 := fun x ↦ by
    have hx := hP_zero x 0
    dsimp only [P] at hx
    rw [Fin.sum_univ_eight] at hx
    simp only [shakhovBasisFun_zero, shakhovBasisFun_one, shakhovBasisFun_two,
      shakhovBasisFun_three, shakhovBasisFun_four, shakhovBasisFun_five, shakhovBasisFun_six,
      shakhovBasisFun_seven, hnorm_vec] at hx
    change c 0 * (1 : ℂ) + c 1 * (x : ℂ) + c 2 * ((0 : ℝ) : ℂ) + c 3 * (w₀ : ℂ) +
      c 4 * (((x ^ 2 + 0 ^ 2 + w₀ ^ 2 - 3) / Real.sqrt 6 : ℝ) : ℂ) +
      c 5 * ((x * (x ^ 2 + 0 ^ 2 + w₀ ^ 2 - 5) / Real.sqrt 10 : ℝ) : ℂ) +
      c 6 * ((0 * (x ^ 2 + 0 ^ 2 + w₀ ^ 2 - 5) / Real.sqrt 10 : ℝ) : ℂ) +
      c 7 * ((w₀ * (x ^ 2 + 0 ^ 2 + w₀ ^ 2 - 5) / Real.sqrt 10 : ℝ) : ℂ) = 0 at hx
    push_cast at hx
    linear_combination hx
  obtain ⟨hA0, hB0, hC0, hD0⟩ := coeff_eq_zero_of_cubic_zero hx_cubic
  have hs6_ne : (Real.sqrt 6 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs10_ne : (Real.sqrt 10 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc5 : c 5 = 0 := by
    calc c 5 = (c 5 / (Real.sqrt 10 : ℂ)) * (Real.sqrt 10 : ℂ) := (div_mul_cancel₀ _ hs10_ne).symm
      _ = 0 := by rw [hD0, zero_mul]
  have hc1 : c 1 = 0 := by rw [hc5, zero_mul, zero_div, add_zero] at hB0; exact hB0
  have hy_cubic : ∀ y : ℝ,
      (c 0 + c 3 * (w₀ : ℂ) + c 4 * ((w₀ : ℂ) ^ 2 - 3) / (Real.sqrt 6 : ℂ) +
          c 7 * (w₀ : ℂ) * ((w₀ : ℂ) ^ 2 - 5) / (Real.sqrt 10 : ℂ)) +
        (c 2 + c 6 * ((w₀ : ℂ) ^ 2 - 5) / (Real.sqrt 10 : ℂ)) * (y : ℂ) +
        (c 4 / (Real.sqrt 6 : ℂ) + c 7 * (w₀ : ℂ) / (Real.sqrt 10 : ℂ)) * (y : ℂ) ^ 2 +
        (c 6 / (Real.sqrt 10 : ℂ)) * (y : ℂ) ^ 3 = 0 := fun y ↦ by
    have hy := hP_zero 0 y
    dsimp only [P] at hy
    rw [Fin.sum_univ_eight] at hy
    simp only [shakhovBasisFun_zero, shakhovBasisFun_one, shakhovBasisFun_two,
      shakhovBasisFun_three, shakhovBasisFun_four, shakhovBasisFun_five, shakhovBasisFun_six,
      shakhovBasisFun_seven, hnorm_vec] at hy
    change c 0 * (1 : ℂ) + c 1 * ((0 : ℝ) : ℂ) + c 2 * (y : ℂ) + c 3 * (w₀ : ℂ) +
      c 4 * (((0 ^ 2 + y ^ 2 + w₀ ^ 2 - 3) / Real.sqrt 6 : ℝ) : ℂ) +
      c 5 * ((0 * (0 ^ 2 + y ^ 2 + w₀ ^ 2 - 5) / Real.sqrt 10 : ℝ) : ℂ) +
      c 6 * ((y * (0 ^ 2 + y ^ 2 + w₀ ^ 2 - 5) / Real.sqrt 10 : ℝ) : ℂ) +
      c 7 * ((w₀ * (0 ^ 2 + y ^ 2 + w₀ ^ 2 - 5) / Real.sqrt 10 : ℝ) : ℂ) = 0 at hy
    push_cast at hy
    linear_combination hy
  obtain ⟨_, hBy0, _, hDy0⟩ := coeff_eq_zero_of_cubic_zero hy_cubic
  have hc6 : c 6 = 0 := by
    calc c 6 = (c 6 / (Real.sqrt 10 : ℂ)) * (Real.sqrt 10 : ℂ) := (div_mul_cancel₀ _ hs10_ne).symm
      _ = 0 := by rw [hDy0, zero_mul]
  have hc2 : c 2 = 0 := by rw [hc6, zero_mul, zero_div, add_zero] at hBy0; exact hBy0
  set α : ℂ := (Complex.I * (κ : ℂ))⁻¹ * (c 3 - 2 * c 7 / (Real.sqrt 10 : ℂ))
  set β : ℂ := (Complex.I * (κ : ℂ))⁻¹ * (c 7 * (Real.sqrt 6 : ℂ) / (Real.sqrt 10 : ℂ))
  have hP_fact : ∀ w : VelSpace,
      P w = Complex.I * (κ : ℂ) * ((w 2 - w₀ : ℝ) : ℂ) *
        (α * (shakhovBasisFun 0 w : ℂ) + β * (shakhovBasisFun 4 w : ℂ)) := fun w ↦ by
    have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
    have hIκ : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hκC
    dsimp only [P, α, β]
    rw [Fin.sum_univ_eight, hc1, hc2, hc5, hc6]
    simp only [shakhovBasisFun_zero, shakhovBasisFun_one, shakhovBasisFun_two,
      shakhovBasisFun_three, shakhovBasisFun_four, shakhovBasisFun_five, shakhovBasisFun_six,
      shakhovBasisFun_seven, zero_mul, add_zero]
    have hc4_rel : c 4 / (Real.sqrt 6 : ℂ) = -(c 7 * (w₀ : ℂ) / (Real.sqrt 10 : ℂ)) :=
      eq_neg_of_add_eq_zero_left hC0
    have hc0_rel : c 0 = -c 3 * (w₀ : ℂ) + 2 * c 7 * (w₀ : ℂ) / (Real.sqrt 10 : ℂ) := by
      have h1 : c 4 * ((w₀ : ℂ) ^ 2 - 3) / (Real.sqrt 6 : ℂ) =
          (c 4 / (Real.sqrt 6 : ℂ)) * ((w₀ : ℂ) ^ 2 - 3) := by ring
      rw [h1, hc4_rel] at hA0
      linear_combination hA0
    push_cast
    have h4_split : c 4 * (((‖w‖ : ℂ) ^ 2 - 3) / (Real.sqrt 6 : ℂ)) =
        (c 4 / (Real.sqrt 6 : ℂ)) * ((‖w‖ : ℂ) ^ 2 - 3) := by ring
    rw [h4_split, hc4_rel, hc0_rel]
    field_simp [hIκ, hκC, hs6_ne, hs10_ne]
    ring
  have hnull : ∀ᵐ w ∂velMeasure, (w 2 : ℝ) ≠ w₀ := by
    have heq : {w : VelSpace | w 2 = w₀} =
        {w : VelSpace | streamRealSymbol ![0, 0, 1] w = w₀} := by
      ext w
      simp [streamRealSymbol_apply, Fin.sum_univ_three]
    have hne : (![0, 0, 1] : WaveVec) ≠ 0 := fun h ↦ by
      have := congr_fun h 2; norm_num at this
    have hvol0 : velMeasure {w : VelSpace | w 2 = w₀} = 0 := by
      rw [heq]
      let L : VelSpace →ₗ[ℝ] ℝ := (innerSL ℝ (waveVecToVel ![0, 0, 1])).toLinearMap
      let v₀ : VelSpace := w₀ • waveVecToVel ![0, 0, 1]
      have hS_ne : AffineSubspace.mk' v₀ (LinearMap.ker L) ≠ ⊤ := by
        intro htop
        have hker : LinearMap.ker L = ⊤ := by
          have := congr_arg AffineSubspace.direction htop
          rwa [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
        have hz0 : L (waveVecToVel ![0, 0, 1]) = 0 :=
          LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top)
        change ⟪waveVecToVel ![0, 0, 1], waveVecToVel ![0, 0, 1]⟫_ℝ = 0 at hz0
        have hwv : waveVecToVel ![0, 0, 1] ≠ 0 := by
          rw [← norm_pos_iff, ← waveNumber_eq_norm]
          exact (waveNumber_pos_iff _).mpr hne
        exact hwv (inner_self_eq_zero.mp hz0)
      have hsub : {w : VelSpace | streamRealSymbol ![0, 0, 1] w = w₀} ⊆
          (AffineSubspace.mk' v₀ (LinearMap.ker L) : Set VelSpace) := by
        intro w hw
        change w ∈ AffineSubspace.mk' v₀ (LinearMap.ker L)
        rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub]
        have hv₀ : L v₀ = w₀ := by
          change ⟪waveVecToVel ![0, 0, 1], w₀ • waveVecToVel ![0, 0, 1]⟫_ℝ = w₀
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← waveNumber_eq_norm,
            waveNumber_sq, Fin.sum_univ_three]
          norm_num
        have hLw : L w = w₀ := by
          change ⟪waveVecToVel ![0, 0, 1], w⟫_ℝ = w₀
          rw [← streamRealSymbol_eq_inner]; exact hw
        rw [hLw, hv₀, sub_self]
      rw [velMeasure_def]
      exact measure_mono_null hsub
        (withDensity_absolutelyContinuous volume _ (Measure.addHaar_affineSubspace volume _ hS_ne))
    rw [ae_iff]
    simpa [not_not] using hvol0
  have hh_eq : ∀ᵐ w ∂velMeasure,
      h w = α * (shakhovBasisFun 0 w : ℂ) + β * (shakhovBasisFun 4 w : ℂ) := by
    have hIκ : Complex.I * (κ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ)
    filter_upwards [hae_w, hnull] with w hw hne
    rw [hP_fact w] at hw
    have hfac_ne : Complex.I * (κ : ℂ) * ((w 2 - w₀ : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero hIκ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
    exact mul_left_cancel₀ hfac_ne hw
  have hbh_orth : ∀ m : Fin 8, m ≠ 0 → m ≠ 4 → bh m = 0 := fun m hm0 hm4 ↦ by
    dsimp only [bh]
    have hae_m : (fun w ↦ (shakhovBasisFun m w : ℂ) * h w) =ᵐ[velMeasure]
        fun w ↦ α * ((shakhovBasisFun m w * shakhovBasisFun 0 w : ℝ) : ℂ) +
          β * ((shakhovBasisFun m w * shakhovBasisFun 4 w : ℝ) : ℂ) := by
      filter_upwards [hh_eq] with w hw
      rw [hw]
      push_cast
      ring
    have hint0 : Integrable
        (fun w ↦ α * ((shakhovBasisFun m w * shakhovBasisFun 0 w : ℝ) : ℂ)) velMeasure :=
      (((memLp_shakhovBasisFun m).integrable_mul (memLp_shakhovBasisFun 0)).congr
        (Filter.Eventually.of_forall fun w ↦ by push_cast; rfl)).const_mul α
    have hint4 : Integrable
        (fun w ↦ β * ((shakhovBasisFun m w * shakhovBasisFun 4 w : ℝ) : ℂ)) velMeasure :=
      (((memLp_shakhovBasisFun m).integrable_mul (memLp_shakhovBasisFun 4)).congr
        (Filter.Eventually.of_forall fun w ↦ by push_cast; rfl)).const_mul β
    rw [integral_congr_ae hae_m, integral_add hint0 hint4,
      integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      integral_shakhovBasisFun_mul_velMeasure m 0, integral_shakhovBasisFun_mul_velMeasure m 4,
      ite_eq_right_iff.mpr fun h ↦ absurd h hm0, ite_eq_right_iff.mpr fun h ↦ absurd h hm4]
    simp
  have hc3 : c 3 = 0 := by simp [c, hbh_orth 3 (by decide) (by decide)]
  have hc7 : c 7 = 0 := by simp [c, hbh_orth 7 (by decide) (by decide)]
  have hα0 : α = 0 := by simp [α, hc3, hc7]
  have hβ0 : β = 0 := by simp [β, hc7]
  have hf_zero : (f : VelHilbert) = 0 := by
    have hnorm0 : ‖(f : VelHilbert)‖ ^ 2 = 0 := by
      rw [norm_sq_eq_integral_velMeasure, ← integral_velMeasure_comp_linearIsometryEquiv Q]
      have hae0 : (fun w ↦ ‖h w‖ ^ 2) =ᵐ[velMeasure] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hh_eq] with w hw
        rw [hw, hα0, hβ0]
        simp
      rw [integral_congr_ae hae0, integral_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  exact hf0 hf_zero

/-- For $\mathbf{k} \neq 0$ and $\tau \neq 0$, `shakhovModeOp τ r k` has no embedded eigenvalues
on the essential line $\mathrm{Re}\,\lambda = -1/\tau$. -/
theorem not_mem_pointSpectrum_shakhovModeOp_of_re_eq_neg_inv_tau {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {lam : ℂ} (hre : lam.re = -(1 / τ)) :
    lam ∉ (shakhovModeOp τ r k).pointSpectrum := by
  rw [mem_pointSpectrum_shakhovModeOp_iff_auxStreamCollOp hτ r k lam]
  refine not_mem_pointSpectrum_auxStreamCollOp_of_re_eq_zero hk hτ r ?_
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.one_re, hre]
  field_simp [hτ]
  ring

/-- Complete spectral characterization of `shakhovModeOp τ r k` for $\mathbf{k} \neq 0$ and
$\tau \neq 0$: $\lambda \in \sigma(\hat{\mathcal{L}}_{\mathbf{k}})$ iff either
$\mathrm{Re}\,\lambda = -1/\tau$ or $\mathrm{Re}\,\lambda \neq -1/\tau$ and
$\Sigma_{\mathbf{k},\tau}(\lambda) = 0$. -/
theorem mem_spectrum_shakhovModeOp_iff {k : WaveVec} (hk : k ≠ 0) {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    (lam : ℂ) :
    lam ∈ (shakhovModeOp τ r k).spectrum ↔
      lam.re = -(1 / τ) ∨ (lam.re ≠ -(1 / τ) ∧ spectralFunction k τ r lam = 0) := by
  by_cases hre : lam.re = -(1 / τ)
  · simp only [hre, true_or, iff_true]
    exact LinearPMap.essentialSpectrum_subset_spectrum _ <| by
      rw [shakhovModeOp_essentialSpectrum hk hτ r]
      exact hre
  · simp only [hre, false_or, ne_eq, not_false_eq_true, true_and]
    exact mem_spectrum_shakhovModeOp_iff_spectralFunction hτ r k hre

/-! ### 2. Large-Wave-Number Norm Decay and Uniform Resolvent Bounds -/

private lemma shakhovBasisFun_sq_le_radial (j : Fin 8) (v : VelSpace) :
    shakhovBasisFun j v ^ 2 ≤ 54 * (1 + ‖v‖ ^ 6) := by
  set s : ℝ := ‖v‖ ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg _
  have hs6 : ‖v‖ ^ 6 = s ^ 3 := by dsimp only [s]; ring
  rw [hs6]
  have hs1 : s ≤ 1 + s ^ 3 := by
    rcases le_total s 1 with h | h
    · linarith [pow_nonneg hs_nn 3]
    · have hs2 : 1 ≤ s ^ 2 := by nlinarith
      have : s ≤ s ^ 3 := by nlinarith
      linarith
  have hcoord : ∀ i : Fin 3, (v i) ^ 2 ≤ s := fun i ↦ by
    have hs_eq : s = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      dsimp only [s]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [hs_eq]
    fin_cases i
    · change v 0 ^ 2 ≤ _; linarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    · change v 1 ^ 2 ≤ _; linarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    · change v 2 ^ 2 ≤ _; linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  fin_cases j
  · change shakhovBasisFun 0 v ^ 2 ≤ 54 * (1 + s ^ 3)
    rw [shakhovBasisFun_zero]; nlinarith [pow_nonneg hs_nn 3]
  · change shakhovBasisFun 1 v ^ 2 ≤ 54 * (1 + s ^ 3)
    rw [shakhovBasisFun_one]; linarith [hcoord 0]
  · change shakhovBasisFun 2 v ^ 2 ≤ 54 * (1 + s ^ 3)
    rw [shakhovBasisFun_two]; linarith [hcoord 1]
  · change shakhovBasisFun 3 v ^ 2 ≤ 54 * (1 + s ^ 3)
    rw [shakhovBasisFun_three]; linarith [hcoord 2]
  · change shakhovBasisFun 4 v ^ 2 ≤ 54 * (1 + s ^ 3)
    rw [shakhovBasisFun_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    nlinarith [pow_nonneg hs_nn 3, hs1]
  · change shakhovBasisFun 5 v ^ 2 ≤ 54 * (1 + s ^ 3)
    rw [shakhovBasisFun_five, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
    have hmul : v 0 ^ 2 * (s - 5) ^ 2 ≤ s * (s - 5) ^ 2 :=
      mul_le_mul_of_nonneg_right (hcoord 0) (sq_nonneg _)
    nlinarith [pow_nonneg hs_nn 3, hs1]
  · change shakhovBasisFun 6 v ^ 2 ≤ 54 * (1 + s ^ 3)
    rw [shakhovBasisFun_six, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
    have hmul : v 1 ^ 2 * (s - 5) ^ 2 ≤ s * (s - 5) ^ 2 :=
      mul_le_mul_of_nonneg_right (hcoord 1) (sq_nonneg _)
    nlinarith [pow_nonneg hs_nn 3, hs1]
  · change shakhovBasisFun 7 v ^ 2 ≤ 54 * (1 + s ^ 3)
    rw [shakhovBasisFun_seven, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
    have hmul : v 2 ^ 2 * (s - 5) ^ 2 ≤ s * (s - 5) ^ 2 :=
      mul_le_mul_of_nonneg_right (hcoord 2) (sq_nonneg _)
    nlinarith [pow_nonneg hs_nn 3, hs1]

private lemma one_add_norm_pow_six_le (w : VelSpace) :
    1 + ‖w‖ ^ 6 ≤ 27 * (1 + (w 0) ^ 6 + (w 1) ^ 6) * (1 + (w 2) ^ 6) := by
  have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  set a : ℝ := (w 0) ^ 2
  set b : ℝ := (w 1) ^ 2
  set c : ℝ := (w 2) ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hc : 0 ≤ c := sq_nonneg _
  have hcube : (a + b + c) ^ 3 ≤ 27 * (a ^ 3 + b ^ 3 + c ^ 3) := by
    set m : ℝ := max a (max b c)
    have hm : 0 ≤ m := le_trans ha (le_max_left _ _)
    have hsum : a + b + c ≤ 3 * m := by
      have h1 : a ≤ m := le_max_left _ _
      have h2 : b ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
      have h3 : c ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hm3 : m ^ 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
      rcases max_choice a (max b c) with h | h
      · dsimp only [m]; rw [h]; linarith [pow_nonneg hb 3, pow_nonneg hc 3]
      · dsimp only [m]; rw [h]
        rcases max_choice b c with h' | h'
        · rw [h']; linarith [pow_nonneg ha 3, pow_nonneg hc 3]
        · rw [h']; linarith [pow_nonneg ha 3, pow_nonneg hb 3]
    calc (a + b + c) ^ 3 ≤ (3 * m) ^ 3 := pow_le_pow_left₀ (by positivity) hsum 3
      _ = 27 * m ^ 3 := by ring
      _ ≤ 27 * (a ^ 3 + b ^ 3 + c ^ 3) := by linarith
  have h6 : ‖w‖ ^ 6 = (a + b + c) ^ 3 := by rw [show ‖w‖ ^ 6 = (‖w‖ ^ 2) ^ 3 by ring, hsq]
  rw [h6]
  have ha3 : a ^ 3 = (w 0) ^ 6 := by dsimp only [a]; ring
  have hb3 : b ^ 3 = (w 1) ^ 6 := by dsimp only [b]; ring
  have hc3 : c ^ 3 = (w 2) ^ 6 := by dsimp only [c]; ring
  rw [ha3, hb3, hc3] at hcube
  have h0 : 0 ≤ (w 0) ^ 6 := by positivity
  have h1 : 0 ≤ (w 1) ^ 6 := by positivity
  have h2 : 0 ≤ (w 2) ^ 6 := by positivity
  nlinarith

private lemma gaussDensity1D_mul_one_add_pow_six_le (t : ℝ) :
    gaussDensity1D t * (1 + t ^ 6) ≤ 49 := by
  have hpow : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [Real.two_le_pi]) (by norm_num))
  have hexp_ge : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hexp_ge6 : t ^ 6 / 48 ≤ Real.exp (t ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2) 4
    have hterm : (t ^ 2 / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤
        ∑ i ∈ Finset.range 4, (t ^ 2 / 2) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (t ^ 2 / 2) ^ i / (Nat.factorial i : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num : 3 < 4))
    have hcalc : (t ^ 2 / 2) ^ 3 / (Nat.factorial 3 : ℝ) = t ^ 6 / 48 := by
      simp [Nat.factorial]; ring
    linarith
  have h1 : Real.exp (-t ^ 2 / 2) * (1 + t ^ 6) ≤ 49 := by
    rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  rw [gaussDensity1D_def, mul_assoc]
  calc (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (Real.exp (-t ^ 2 / 2) * (1 + t ^ 6))
      ≤ 1 * 49 := mul_le_mul hpow h1 (by positivity) (by positivity)
    _ = 49 := one_mul 49

private lemma norm_resolvent_shakhovBasis_sq_le {τ : ℝ} (hτ : τ ≠ 0) {k : WaveVec} (hk : k ≠ 0)
    {z : ℂ} (hz : z.re ≠ 0) (j : Fin 8) {δ : ℝ} (hδ : 0 < δ) :
    ‖((Complex.I * (τ : ℂ)) • streamOp k).resolvent z (shakhovBasis j)‖ ^ 2 ≤
      45198 * (98 * δ / z.re ^ 2 + 16 / ((τ * waveNumber k) ^ 2 * δ ^ 2)) := by
  set κ : ℝ := τ * waveNumber k
  have hκ : κ ≠ 0 := mul_ne_zero hτ ((waveNumber_pos_iff k).mpr hk).ne'
  set Q := waveRot k
  rw [norm_sq_eq_integral_velMeasure]
  have hae_norm :
      (fun v ↦ ‖((Complex.I * (τ : ℂ)) • streamOp k).resolvent z (shakhovBasis j) v‖ ^ 2)
      =ᵐ[velMeasure]
      fun v ↦ shakhovBasisFun j v ^ 2 / (z.re ^ 2 + (z.im - τ * streamRealSymbol k v) ^ 2) := by
    filter_upwards [resolvent_I_mul_tau_smul_streamOp_apply_ae hτ k hz (shakhovBasis j),
      coeFn_shakhovBasis j] with v hres hj
    rw [hres, hj, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, streamSymbol_eq_ofReal]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, Complex.ofReal_re, sub_zero, Complex.sub_im,
      Complex.mul_im, one_mul, zero_add]
    rw [div_eq_inv_mul]
    ring
  rw [integral_congr_ae hae_norm, ← integral_velMeasure_comp_linearIsometryEquiv Q]
  have hden_pos : ∀ t : ℝ, 0 < z.re ^ 2 + (z.im - κ * t) ^ 2 := fun t ↦ by
    have : 0 < z.re ^ 2 := sq_pos_of_ne_zero hz
    positivity
  have h_one_int : Integrable (fun t : ℝ ↦ gaussDensity1D t * 1) := by
    simpa [mul_one] using integrable_gaussDensity1D_mul_pow 0
  have h_six_int : Integrable (fun t : ℝ ↦ gaussDensity1D t * t ^ 6) :=
    integrable_gaussDensity1D_mul_pow 6
  set g1D : ℝ → ℝ := fun t ↦ (1 + t ^ 6) / (z.re ^ 2 + (z.im - κ * t) ^ 2)
  have hg1D_int : Integrable (fun t : ℝ ↦ gaussDensity1D t * g1D t) := by
    have hdom : Integrable (fun t : ℝ ↦ (z.re ^ 2)⁻¹ * (gaussDensity1D t * (1 + t ^ 6))) :=
      ((h_one_int.add h_six_int).congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp only [Pi.add_apply]; ring)).const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · have hcont : Continuous (fun t : ℝ ↦ gaussDensity1D t * g1D t) := by
        refine continuous_gaussDensity1D.mul (Continuous.div (by fun_prop) (by fun_prop) ?_)
        intro t; exact (hden_pos t).ne'
      exact hcont.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (gaussDensity1D_nonneg t)
          (div_nonneg (by positivity) (hden_pos t).le))]
      rw [div_eq_inv_mul,
        show gaussDensity1D t * ((z.re ^ 2 + (z.im - κ * t) ^ 2)⁻¹ * (1 + t ^ 6)) =
          (z.re ^ 2 + (z.im - κ * t) ^ 2)⁻¹ * (gaussDensity1D t * (1 + t ^ 6)) by ring]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_ne_zero hz) (by linarith [sq_nonneg (z.im - κ * t)]))
        (mul_nonneg (gaussDensity1D_nonneg t) (by positivity))
  have hprod_int : ∀ a : Fin 3 → ℝ → ℝ, (∀ i, Integrable (fun t ↦ gaussDensity1D t * a i t)) →
      Integrable (fun w : VelSpace ↦ ∏ i : Fin 3, a i (w i)) velMeasure := fun a ha ↦ by
    rw [integrable_velMeasure_iff]
    simp_rw [smul_eq_mul, gaussDensity3D_eq_prod, ← Finset.prod_mul_distrib]
    rw [integrable_velSpace_iff_pi]
    exact Integrable.fintype_prod ha
  have hint_rhs : Integrable (fun w : VelSpace ↦
      1458 * ((1 + (w 0) ^ 6 + (w 1) ^ 6) * g1D (w 2))) velMeasure := by
    have h1 := hprod_int ![fun _ ↦ 1, fun _ ↦ 1, g1D] (fun i ↦ by fin_cases i <;> assumption)
    have h2 := hprod_int ![fun t ↦ t ^ 6, fun _ ↦ 1, g1D] (fun i ↦ by fin_cases i <;> assumption)
    have h3 := hprod_int ![fun _ ↦ 1, fun t ↦ t ^ 6, g1D] (fun i ↦ by fin_cases i <;> assumption)
    refine (((h1.add h2).add h3).const_mul 1458).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [Pi.add_apply]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hint_lhs : Integrable (fun w : VelSpace ↦
      shakhovBasisFun j (Q w) ^ 2 / (z.re ^ 2 + (z.im - τ * streamRealSymbol k (Q w)) ^ 2))
      velMeasure := by
    have hmem : MemLp
        (fun w : VelSpace ↦
          ((Complex.I * (τ : ℂ)) • streamOp k).resolvent z (shakhovBasis j) (Q w))
        2 velMeasure :=
      (Lp.memLp (((Complex.I * (τ : ℂ)) • streamOp k).resolvent z
        (shakhovBasis j))).comp_measurePreserving (measurePreserving_velMeasure Q)
    exact hmem.norm.integrable_sq.congr
      ((measurePreserving_velMeasure Q).quasiMeasurePreserving.ae hae_norm)
  have hle_vel : (∫ w : VelSpace,
        shakhovBasisFun j (Q w) ^ 2 / (z.re ^ 2 + (z.im - τ * streamRealSymbol k (Q w)) ^ 2)
          ∂velMeasure) ≤
      ∫ w : VelSpace, 1458 * ((1 + (w 0) ^ 6 + (w 1) ^ 6) * g1D (w 2)) ∂velMeasure := by
    refine integral_mono hint_lhs hint_rhs fun w ↦ ?_
    have hsym : τ * streamRealSymbol k (Q w) = κ * w 2 := by
      rw [streamRealSymbol_eq_inner, inner_waveVecToVel_waveRot]; ring
    rw [hsym]
    have hnum : shakhovBasisFun j (Q w) ^ 2 ≤
        1458 * ((1 + (w 0) ^ 6 + (w 1) ^ 6) * (1 + (w 2) ^ 6)) := by
      calc shakhovBasisFun j (Q w) ^ 2
          ≤ 54 * (1 + ‖Q w‖ ^ 6) := shakhovBasisFun_sq_le_radial j (Q w)
        _ = 54 * (1 + ‖w‖ ^ 6) := by rw [Q.norm_map]
        _ ≤ 54 * (27 * (1 + (w 0) ^ 6 + (w 1) ^ 6) * (1 + (w 2) ^ 6)) := by
            gcongr; exact one_add_norm_pow_six_le w
        _ = 1458 * ((1 + (w 0) ^ 6 + (w 1) ^ 6) * (1 + (w 2) ^ 6)) := by ring
    dsimp only [g1D]
    rw [mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right hnum (hden_pos (w 2)).le
  have hfactor : (∫ w : VelSpace, 1458 * ((1 + (w 0) ^ 6 + (w 1) ^ 6) * g1D (w 2)) ∂velMeasure) =
      45198 * ∫ t : ℝ, gaussDensity1D t * g1D t := by
    have h1 := hprod_int ![fun _ ↦ 1, fun _ ↦ 1, g1D] (fun i ↦ by fin_cases i <;> assumption)
    have h2 := hprod_int ![fun t ↦ t ^ 6, fun _ ↦ 1, g1D] (fun i ↦ by fin_cases i <;> assumption)
    have h3 := hprod_int ![fun _ ↦ 1, fun t ↦ t ^ 6, g1D] (fun i ↦ by fin_cases i <;> assumption)
    have h12 : Integrable (fun w : VelSpace ↦
        (∏ i : Fin 3, (![fun _ ↦ 1, fun _ ↦ 1, g1D] i) (w i)) +
          (∏ i : Fin 3, (![fun t ↦ t ^ 6, fun _ ↦ 1, g1D] i) (w i))) velMeasure :=
      (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [integral_const_mul]
    have hsplit : (fun w : VelSpace ↦ (1 + (w 0) ^ 6 + (w 1) ^ 6) * g1D (w 2)) =
        fun w : VelSpace ↦
          ((∏ i : Fin 3, (![fun _ ↦ 1, fun _ ↦ 1, g1D] i) (w i)) +
            (∏ i : Fin 3, (![fun t ↦ t ^ 6, fun _ ↦ 1, g1D] i) (w i))) +
          (∏ i : Fin 3, (![fun _ ↦ 1, fun t ↦ t ^ 6, g1D] i) (w i)) := by
      ext w
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hsplit, integral_add h12 h3, integral_add h1 h2,
      integral_velMeasure_prod, integral_velMeasure_prod, integral_velMeasure_prod]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one, integral_gaussDensity1D,
      integral_gaussDensity1D_mul_pow_six]
    ring
  set w₀ : ℝ := z.im / κ
  set S : Set ℝ := Set.Ioo (w₀ - δ) (w₀ + δ)
  have h1D_split : (∫ t : ℝ, gaussDensity1D t * g1D t) =
      (∫ t in S, gaussDensity1D t * g1D t) + ∫ t in Sᶜ, gaussDensity1D t * g1D t :=
    (integral_add_compl measurableSet_Ioo hg1D_int).symm
  have hnear : (∫ t in S, gaussDensity1D t * g1D t) ≤ 98 * δ / z.re ^ 2 := by
    have hS_fin : volume S ≠ ⊤ := by
      simp [S, Real.volume_Ioo]
    calc (∫ t in S, gaussDensity1D t * g1D t)
        ≤ ∫ _ in S, (49 / z.re ^ 2) := by
            refine setIntegral_mono_on hg1D_int.integrableOn (integrableOn_const (hs := hS_fin))
              measurableSet_Ioo fun t _ ↦ ?_
            dsimp only [g1D]
            rw [mul_div_assoc']
            exact div_le_div₀ (by positivity) (gaussDensity1D_mul_one_add_pow_six_le t)
              (sq_pos_of_ne_zero hz) (by linarith [sq_nonneg (z.im - κ * t)])
      _ = (49 / z.re ^ 2) * volume.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = 98 * δ / z.re ^ 2 := by
            rw [Measure.real, show volume S = ENNReal.ofReal (2 * δ) by
                simp only [S, Real.volume_Ioo]; congr 1; ring,
              ENNReal.toReal_ofReal (by positivity)]
            ring
  have hfar : (∫ t in Sᶜ, gaussDensity1D t * g1D t) ≤ 16 / (κ ^ 2 * δ ^ 2) := by
    have hdom_int : Integrable (fun t : ℝ ↦ (κ ^ 2 * δ ^ 2)⁻¹ * (gaussDensity1D t * (1 + t ^ 6))) :=
      ((h_one_int.add h_six_int).congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp only [Pi.add_apply]; ring)).const_mul _
    calc (∫ t in Sᶜ, gaussDensity1D t * g1D t)
        ≤ ∫ t in Sᶜ, (κ ^ 2 * δ ^ 2)⁻¹ * (gaussDensity1D t * (1 + t ^ 6)) := by
            refine setIntegral_mono_on hg1D_int.integrableOn hdom_int.integrableOn
              measurableSet_Ioo.compl fun t ht ↦ ?_
            have hdist : δ ≤ |t - w₀| := by
              rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
              rcases ht with hle | hge
              · rw [abs_of_nonpos (by linarith)]; linarith
              · rw [abs_of_nonneg (by linarith)]; linarith
            have hden_ge : κ ^ 2 * δ ^ 2 ≤ z.re ^ 2 + (z.im - κ * t) ^ 2 := by
              have him_eq : z.im - κ * t = -(κ * (t - w₀)) := by
                dsimp only [w₀]; field_simp [hκ]; ring
              rw [him_eq, neg_sq, mul_pow]
              have hsq : δ ^ 2 ≤ (t - w₀) ^ 2 := by
                rw [← sq_abs (t - w₀)]
                exact pow_le_pow_left₀ hδ.le hdist 2
              nlinarith [sq_nonneg z.re, sq_nonneg κ]
            dsimp only [g1D]
            rw [div_eq_inv_mul, show gaussDensity1D t *
                ((z.re ^ 2 + (z.im - κ * t) ^ 2)⁻¹ * (1 + t ^ 6)) =
                (z.re ^ 2 + (z.im - κ * t) ^ 2)⁻¹ * (gaussDensity1D t * (1 + t ^ 6)) by ring]
            exact mul_le_mul_of_nonneg_right
              (inv_anti₀ (by positivity) hden_ge)
              (mul_nonneg (gaussDensity1D_nonneg t) (by positivity))
      _ ≤ ∫ t : ℝ, (κ ^ 2 * δ ^ 2)⁻¹ * (gaussDensity1D t * (1 + t ^ 6)) :=
            setIntegral_le_integral hdom_int
              (Filter.Eventually.of_forall fun t ↦
                mul_nonneg (by positivity) (mul_nonneg (gaussDensity1D_nonneg t) (by positivity)))
      _ = 16 / (κ ^ 2 * δ ^ 2) := by
            rw [integral_const_mul,
              show (fun t : ℝ ↦ gaussDensity1D t * (1 + t ^ 6)) =
                fun t : ℝ ↦ gaussDensity1D t * 1 + gaussDensity1D t * t ^ 6 from
                funext fun t ↦ by ring,
              integral_add h_one_int h_six_int]
            simp only [mul_one, integral_gaussDensity1D, integral_gaussDensity1D_mul_pow_six]
            ring
  linarith [hle_vel, hfactor, h1D_split, hnear, hfar]

private lemma inner_shakhovBasis_resolvent_eq {τ : ℝ} (hτ : τ ≠ 0) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) (j : Fin 8) (f : VelHilbert) :
    ⟪shakhovBasis j, ((Complex.I * (τ : ℂ)) • streamOp k).resolvent z f⟫_ℂ =
      ⟪-(((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(starRingEnd ℂ z)) (shakhovBasis j)),
        f⟫_ℂ := by
  have hz' : (-(starRingEnd ℂ z)).re ≠ 0 := by simp [hz]
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shakhovBasis j,
    resolvent_I_mul_tau_smul_streamOp_apply_ae hτ k hz f,
    Lp.coeFn_neg (((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(starRingEnd ℂ z))
      (shakhovBasis j)),
    resolvent_I_mul_tau_smul_streamOp_apply_ae hτ k hz' (shakhovBasis j)] with v hj hres hneg hres'
  rw [hj, hres, hneg, Pi.neg_apply, hres', hj, RCLike.inner_apply, RCLike.inner_apply,
    streamSymbol_eq_ofReal, map_neg, map_mul, map_inv₀, map_sub, map_neg,
    RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul, map_mul, Complex.conj_I]
  simp only [Complex.conj_ofReal]
  have hden : -z - -Complex.I * (τ : ℂ) * (streamRealSymbol k v : ℂ) =
      -(z - Complex.I * (τ : ℂ) * (streamRealSymbol k v : ℂ)) := by ring
  rw [hden, inv_neg]
  ring

/-- For fixed $\tau \neq 0$, $r \in \mathbb{R}$, and $\mathrm{Re}\,z \neq 0$, the finite-rank
perturbation norm $\|\mathbb{B}_{8,r} (\mathrm{i}\tau\mathcal{S}_{\mathbf{k}} - z)^{-1}\|$ is
at most $1/2$ for all sufficiently large wave numbers $|\mathbf{k}|$. -/
theorem exists_norm_shakhovB_comp_resolvent_le {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {z : ℂ}
    (hz : z.re ≠ 0) :
    ∃ K : ℝ, ∀ k : WaveVec, K < waveNumber k →
      ‖(shakhovB r) ∘L ((Complex.I * (τ : ℂ)) • streamOp k).resolvent z‖ ≤ 1 / 2 := by
  set M_r : ℝ := ∑ j : Fin 8, ‖diagDr r j j‖
  have hMr_pos : 0 < M_r := by
    have h0 : (0 : ℝ) < ‖diagDr r 0 0‖ := by rw [diagDr_apply_same]; norm_num
    dsimp only [M_r]
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (diagDr r j j)) (Finset.mem_univ (0 : Fin 8)))
  set ε : ℝ := (1 / 2) / M_r
  have hε : 0 < ε := by positivity
  set δ : ℝ := ε ^ 2 * z.re ^ 2 / (2 * 45198 * 98)
  have hδ : 0 < δ := by
    have hre2 : 0 < z.re ^ 2 := sq_pos_of_ne_zero hz
    positivity
  set K : ℝ := max 0 (Real.sqrt (2 * 45198 * 16 / (ε ^ 2 * δ ^ 2)) / |τ|)
  refine ⟨K, fun k hkK ↦ ?_⟩
  have hk_pos : 0 < waveNumber k := lt_of_le_of_lt (le_max_left _ _) hkK
  have hk : k ≠ 0 := (waveNumber_pos_iff k).mp hk_pos
  have hz' : (-(starRingEnd ℂ z)).re ≠ 0 := by simp [hz]
  have hre_sq : (-(starRingEnd ℂ z)).re ^ 2 = z.re ^ 2 := by simp
  have hκ_gt : Real.sqrt (2 * 45198 * 16 / (ε ^ 2 * δ ^ 2)) < |τ * waveNumber k| := by
    have h1 : Real.sqrt (2 * 45198 * 16 / (ε ^ 2 * δ ^ 2)) / |τ| < waveNumber k :=
      lt_of_le_of_lt (le_max_right _ _) hkK
    rw [abs_mul, abs_of_pos hk_pos, mul_comm |τ|]
    exact (div_lt_iff₀ (abs_pos.mpr hτ)).mp h1
  have hκ_sq : 2 * 45198 * 16 / (ε ^ 2 * δ ^ 2) < (τ * waveNumber k) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * 45198 * 16 / (ε ^ 2 * δ ^ 2))]) hκ_gt
    rw [Real.sq_sqrt (by positivity), sq_abs] at hsq
    exact hsq
  have hterm_le : ∀ j : Fin 8,
      ‖((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(starRingEnd ℂ z)) (shakhovBasis j)‖ ≤
        ε := fun j ↦ by
    have hsq := norm_resolvent_shakhovBasis_sq_le hτ hk hz' j hδ
    rw [hre_sq] at hsq
    have hpart1 : 45198 * (98 * δ / z.re ^ 2) = ε ^ 2 / 2 := by
      dsimp only [δ]; field_simp [hz]
    have hpart2 : 45198 * (16 / ((τ * waveNumber k) ^ 2 * δ ^ 2)) ≤ ε ^ 2 / 2 := by
      have hdiv : 2 * 45198 * 16 ≤ ε ^ 2 * ((τ * waveNumber k) ^ 2 * δ ^ 2) := by
        have h := (div_lt_iff₀ (by positivity : 0 < ε ^ 2 * δ ^ 2)).mp hκ_sq
        linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hle_sq :
        ‖((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(starRingEnd ℂ z)) (shakhovBasis j)‖ ^ 2 ≤
          ε ^ 2 := by
      linarith [mul_add (45198 : ℝ) (98 * δ / z.re ^ 2) (16 / ((τ * waveNumber k) ^ 2 * δ ^ 2))]
    exact nonneg_le_nonneg_of_sq_le_sq hε.le (by simpa only [sq] using hle_sq)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, shakhovB_apply_eq_sum_diagDr]
  calc ‖∑ j : Fin 8, (diagDr r j j *
          shakhovCoeff (((Complex.I * (τ : ℂ)) • streamOp k).resolvent z f) j) • shakhovBasis j‖
      ≤ ∑ j : Fin 8, ‖(diagDr r j j *
          shakhovCoeff (((Complex.I * (τ : ℂ)) • streamOp k).resolvent z f) j) •
            shakhovBasis j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 8, ‖diagDr r j j‖ * (ε * ‖f‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, norm_shakhovBasis, mul_one, norm_mul, shakhovCoeff_def,
          inner_shakhovBasis_resolvent_eq hτ k hz j f]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖⟪-(((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(starRingEnd ℂ z))
                (shakhovBasis j)), f⟫_ℂ‖
            ≤ ‖-(((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(starRingEnd ℂ z))
                (shakhovBasis j))‖ * ‖f‖ := norm_inner_le_norm _ _
          _ ≤ ε * ‖f‖ := by
              rw [norm_neg]
              exact mul_le_mul_of_nonneg_right (hterm_le j) (norm_nonneg f)
    _ = (1 / 2) * ‖f‖ := by
        have hsum_ne : (∑ j : Fin 8, ‖diagDr r j j‖) ≠ 0 := hMr_pos.ne'
        dsimp only [M_r, ε]
        rw [← Finset.sum_mul]
        field_simp [hsum_ne]

/-- For fixed $\tau \neq 0$, $r \in \mathbb{R}$, and $\mathrm{Re}\,z \neq 0$, every sufficiently
large wave number $|\mathbf{k}|$ places $z$ in the resolvent set of `auxStreamCollOp τ r k` with
uniform resolvent norm bound `‖(auxStreamCollOp τ r k).resolvent z‖ ≤ 2 / |Re z|`. -/
theorem exists_resolvent_norm_le_of_large_waveNumber {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {z : ℂ}
    (hz : z.re ≠ 0) :
    ∃ K : ℝ, ∀ k : WaveVec, K < waveNumber k →
      z ∈ (auxStreamCollOp τ r k).resolventSet ∧
        ‖(auxStreamCollOp τ r k).resolvent z‖ ≤ 2 / |z.re| := by
  obtain ⟨K, hK⟩ := exists_norm_shakhovB_comp_resolvent_le hτ r hz
  refine ⟨K, fun k hkK ↦ ?_⟩
  set A := (Complex.I * (τ : ℂ)) • streamOp k
  have hA : z ∈ A.resolventSet := mem_resolventSet_I_mul_tau_smul_streamOp hτ k hz
  have hnorm_half : ‖(-shakhovB r) * A.resolvent z‖ ≤ 1 / 2 := by
    have h := hK k hkK
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp, norm_neg] using h
  have hnorm_lt : ‖(-shakhovB r) * A.resolvent z‖ < 1 := lt_of_le_of_lt hnorm_half (by norm_num)
  have hresAt : LinearPMap.IsResolventAt (auxStreamCollOp τ r k) z
      (A.resolvent z * Ring.inverse (1 - (-shakhovB r) * A.resolvent z)) := by
    rw [auxStreamCollOp_def]
    exact ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one
      (-shakhovB r) hA hnorm_lt
  refine ⟨hresAt.mem_resolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hresAt]
  have hinv_le : ‖Ring.inverse (1 - (-shakhovB r) * A.resolvent z)‖ ≤ 2 := by
    have h1 := NormedRing.norm_inverse_one_sub_le hnorm_lt
    have hone : ‖(1 : VelHilbert →L[ℂ] VelHilbert)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hinv2 : (1 - ‖(-shakhovB r) * A.resolvent z‖)⁻¹ ≤ 2 := by
      rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hA_le : ‖A.resolvent z‖ ≤ |z.re|⁻¹ := norm_resolvent_I_mul_tau_smul_streamOp_le hτ k hz
  calc ‖A.resolvent z * Ring.inverse (1 - (-shakhovB r) * A.resolvent z)‖
      ≤ ‖A.resolvent z‖ * ‖Ring.inverse (1 - (-shakhovB r) * A.resolvent z)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ |z.re|⁻¹ * 2 := mul_le_mul hA_le hinv_le (norm_nonneg _) (by positivity)
    _ = 2 / |z.re| := by ring

end Papers.arxiv_2305_06612

end
