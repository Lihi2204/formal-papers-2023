module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2302_13772.ProductEstimates

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Multilinear Difference Bounds for Integer Fourier Powers

This module formalizes the multilinear telescoping difference bounds for integer Fourier powers
`u^p - v^p` in cone-supported Sobolev spaces `H^s_Γ(E)` used in Section 6
of Heiko Gimperlein and Michael Oberguggenberger, *"Solutions to semilinear wave equations of
very low regularity"* (`arXiv:2302.13772`):

* `Papers.arxiv_2302_13772.coneFourierPow_sub_bound`: multilinear Lipschitz estimate
  `‖u^p - v^p‖_{H^{s-1}} ≤ C (‖u‖_{H^s} + ‖v‖_{H^s})^{p-1} ‖u - v‖_{H^s}` under
  `LowRegularityAdmissible p s` (`\eqref{eq:rangesPS}`).

## Source correspondence

`main.tex`:
* Section 6 (`\label{sec:1DNLW}`, Theorem `\ref{thm:1DNLW}`, lines 565–585).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace BoundedContinuousFunction ContDiff Distributions ENNReal
  FourierTransform NNReal RealInnerProductSpace SchwartzMap

private theorem japaneseBracket_continuous {E : Type*} [SeminormedAddCommGroup E] :
    Continuous (japaneseBracket : E → ℝ) :=
  continuous_japaneseBracket

/-! ### Multilinear difference bounds for integer Fourier powers -/

section MultilinearDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem isPolyLocInt_add {f g : E → ℂ} (hf : IsPolyLocInt f) (hg : IsPolyLocInt g) :
    IsPolyLocInt (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  obtain ⟨N₁, hN₁⟩ := hf.2
  obtain ⟨N₂, hN₂⟩ := hg.2
  refine ⟨max N₁ N₂, ?_⟩
  have h1 : Integrable (fun x : E ↦
      ‖f x‖ * japaneseBracket x ^ (-(max N₁ N₂ : ℝ)) +
        ‖g x‖ * japaneseBracket x ^ (-(max N₁ N₂ : ℝ))) volume := by
    refine Integrable.add ?_ ?_
    · refine hN₁.mono' (hf.1.norm.mul (Continuous.rpow_const japaneseBracket_continuous
        (fun _ ↦ Or.inl (japaneseBracket_pos _).ne')).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (japaneseBracket_pos _).le _))]
      have hexp : -(max N₁ N₂ : ℝ) ≤ -(N₁ : ℝ) := by
        have : (N₁ : ℝ) ≤ (max N₁ N₂ : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
        rw [Nat.cast_max] at this
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) hexp) (norm_nonneg _)
    · refine hN₂.mono' (hg.1.norm.mul (Continuous.rpow_const japaneseBracket_continuous
        (fun _ ↦ Or.inl (japaneseBracket_pos _).ne')).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (japaneseBracket_pos _).le _))]
      have hexp : -(max N₁ N₂ : ℝ) ≤ -(N₂ : ℝ) := by
        have : (N₂ : ℝ) ≤ (max N₁ N₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
        rw [Nat.cast_max] at this
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) hexp) (norm_nonneg _)
  refine h1.mono' ((hf.1.add hg.1).norm.mul (Continuous.rpow_const japaneseBracket_continuous
    (fun _ ↦ Or.inl (japaneseBracket_pos _).ne')).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (japaneseBracket_pos _).le _)), ← add_mul, Nat.cast_max]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _)
    (Real.rpow_nonneg (japaneseBracket_pos _).le _)

private theorem isPolyLocInt_integrable_mul {f : E → ℂ} (hf : IsPolyLocInt f) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ φ x * f x) volume := by
  obtain ⟨hmeas, N, hint⟩ := hf
  let s : Finset (ℕ × ℕ) := {(0, 0), (N, 0)}
  let C : ℝ := 2 ^ (N + 1) * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ)
  refine (hint.mul_const C).mono' (φ.continuous.aestronglyMeasurable.mul hmeas)
    (.of_forall fun x ↦ ?_)
  have hbr_le : japaneseBracket x ≤ 1 + ‖x‖ := by
    rw [japaneseBracket_def]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩
  have hpow : japaneseBracket x ^ (N : ℝ) ≤ (1 + ‖x‖) ^ N := by
    calc
      japaneseBracket x ^ (N : ℝ) ≤ (1 + ‖x‖) ^ (N : ℝ) :=
        Real.rpow_le_rpow (japaneseBracket_pos x).le hbr_le (Nat.cast_nonneg N)
      _ = (1 + ‖x‖) ^ N := Real.rpow_natCast _ _
  have h1plus : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
    by_cases hx1 : ‖x‖ ≤ 1
    · calc
        (1 + ‖x‖) ^ N ≤ (2 : ℝ) ^ N := by gcongr; linarith
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
          nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N, pow_nonneg (norm_nonneg x) N]
    · push Not at hx1
      calc
        (1 + ‖x‖) ^ N ≤ (2 * ‖x‖) ^ N := by gcongr; linarith
        _ = 2 ^ N * ‖x‖ ^ N := mul_pow 2 ‖x‖ N
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N]
  have h0 : ‖φ x‖ ≤ (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
    have hle0 : ‖φ x‖ ≤ (schwartzSeminormFamily ℂ E ℂ (0, 0)) φ := by
      simpa using SchwartzMap.le_seminorm ℂ 0 0 φ x
    exact hle0.trans (Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (by simp [s] : (0, 0) ∈ s)) φ)
  have hN : ‖x‖ ^ N * ‖φ x‖ ≤ (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
    have hleN : ‖x‖ ^ N * ‖φ x‖ ≤ (schwartzSeminormFamily ℂ E ℂ (N, 0)) φ := by
      simpa using SchwartzMap.le_seminorm ℂ N 0 φ x
    exact hleN.trans (Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (by simp [s] : (N, 0) ∈ s)) φ)
  have hsemi : ‖φ x‖ * japaneseBracket x ^ (N : ℝ) ≤ C := by
    calc
      ‖φ x‖ * japaneseBracket x ^ (N : ℝ) ≤ ‖φ x‖ * (1 + ‖x‖) ^ N :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ ≤ ‖φ x‖ * (2 ^ N * (1 + ‖x‖ ^ N)) :=
        mul_le_mul_of_nonneg_left h1plus (norm_nonneg _)
      _ = 2 ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖) := by ring
      _ ≤ 2 ^ N * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ +
            (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) := by gcongr
      _ = C := by dsimp [C]; rw [pow_succ]; ring
  rw [norm_mul]
  have hcancel : japaneseBracket x ^ (N : ℝ) * japaneseBracket x ^ (-(N : ℝ)) = 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
  calc
    ‖φ x‖ * ‖f x‖ = (‖φ x‖ * japaneseBracket x ^ (N : ℝ)) *
        (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) := by
      calc
        ‖φ x‖ * ‖f x‖ = ‖φ x‖ * 1 * ‖f x‖ := by ring
        _ = ‖φ x‖ * (japaneseBracket x ^ (N : ℝ) * japaneseBracket x ^ (-(N : ℝ))) * ‖f x‖ := by
              rw [hcancel]
        _ = _ := by ring
    _ ≤ C * (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) :=
      mul_le_mul_of_nonneg_right hsemi
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos x).le _))
    _ = ‖f x‖ * japaneseBracket x ^ (-(N : ℝ)) * C := by ring

private theorem fourierProduct_add_right_of_hasFourierProduct {A B C w₁ w₂ : 𝓢'(E, ℂ)}
    (h1 : HasFourierProduct A B w₁) (h2 : HasFourierProduct A C w₂) :
    fourierProduct A (B + C) = fourierProduct A B + fourierProduct A C := by
  rw [fourierProduct_eq_of_hasFourierProduct h1, fourierProduct_eq_of_hasFourierProduct h2]
  obtain ⟨fA, fB, fw₁, hfA, hfB, hfw₁, h𝓕A, h𝓕B, hconv₁, h𝓕w₁⟩ := h1
  obtain ⟨gA, gC, fw₂, hgA, hgC, hfw₂, h𝓕A', h𝓕C, hconv₂, h𝓕w₂⟩ := h2
  have hae_A : fA =ᵐ[volume] gA := by
    refine ae_eq_of_integral_contDiff_smul_eq hfA.locallyIntegrable hgA.locallyIntegrable
      fun ψ hψ hψc ↦ ?_
    let ψs : 𝓢(E, ℂ) :=
      (hψc.comp_left rfl).toSchwartzMap (by fun_prop : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ))
    have hpair := congrFun (congrArg DFunLike.coe (h𝓕A.symm.trans h𝓕A')) ψs
    rw [temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply] at hpair
    exact hpair
  refine fourierProduct_eq_of_hasFourierProduct
    ⟨fA, fun η ↦ fB η + gC η, fun ξ ↦ fw₁ ξ + fw₂ ξ, hfA, isPolyLocInt_add hfB hgC,
      isPolyLocInt_add hfw₁ hfw₂, h𝓕A, ?_, ?_, ?_⟩
  · rw [FourierTransform.fourier_add, h𝓕B, h𝓕C]
    ext φ
    simp only [add_apply, temperedOfPolyLocInt_apply]
    rw [← integral_add (isPolyLocInt_integrable_mul hfB φ) (isPolyLocInt_integrable_mul hgC φ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  · filter_upwards [hconv₁, hconv₂] with ξ h1c h2c
    have hae_shift : (fun η ↦ fA (ξ - η)) =ᵐ[volume] (fun η ↦ gA (ξ - η)) :=
      (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae_eq_comp hae_A
    have hint₂ : Integrable (fun η ↦ fA (ξ - η) * gC η) volume := by
      refine h2c.1.congr ?_
      filter_upwards [hae_shift] with η hη
      rw [hη]
    refine ⟨(h1c.1.add hint₂).congr
      (.of_forall fun η ↦ by simp only [Pi.add_apply]; ring), ?_⟩
    have hint₂_eq : (∫ η : E, gA (ξ - η) * gC η) = ∫ η : E, fA (ξ - η) * gC η := by
      refine integral_congr_ae ?_
      filter_upwards [hae_shift] with η hη
      rw [hη]
    rw [h1c.2, h2c.2, hint₂_eq, ← integral_add h1c.1 hint₂]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    ring
  · rw [FourierTransform.fourier_add, h𝓕w₁, h𝓕w₂]
    ext φ
    simp only [add_apply, temperedOfPolyLocInt_apply]
    rw [← integral_add (isPolyLocInt_integrable_mul hfw₁ φ) (isPolyLocInt_integrable_mul hfw₂ φ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring

private theorem fourierProduct_add_left_of_hasFourierProduct {A B C w₁ w₂ : 𝓢'(E, ℂ)}
    (h1 : HasFourierProduct A C w₁) (h2 : HasFourierProduct B C w₂) :
    fourierProduct (A + B) C = fourierProduct A C + fourierProduct B C := by
  rw [fourierProduct_eq_of_hasFourierProduct h1, fourierProduct_eq_of_hasFourierProduct h2]
  obtain ⟨fA, fC, fw₁, hfA, hfC, hfw₁, h𝓕A, h𝓕C, hconv₁, h𝓕w₁⟩ := h1
  obtain ⟨fB, gC, fw₂, hfB, hgC, hfw₂, h𝓕B, h𝓕C', hconv₂, h𝓕w₂⟩ := h2
  have hae_C : fC =ᵐ[volume] gC := by
    refine ae_eq_of_integral_contDiff_smul_eq hfC.locallyIntegrable hgC.locallyIntegrable
      fun ψ hψ hψc ↦ ?_
    let ψs : 𝓢(E, ℂ) :=
      (hψc.comp_left rfl).toSchwartzMap (by fun_prop : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ))
    have hpair := congrFun (congrArg DFunLike.coe (h𝓕C.symm.trans h𝓕C')) ψs
    rw [temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply] at hpair
    exact hpair
  refine fourierProduct_eq_of_hasFourierProduct
    ⟨fun ξ ↦ fA ξ + fB ξ, fC, fun ξ ↦ fw₁ ξ + fw₂ ξ, isPolyLocInt_add hfA hfB, hfC,
      isPolyLocInt_add hfw₁ hfw₂, ?_, h𝓕C, ?_, ?_⟩
  · rw [FourierTransform.fourier_add, h𝓕A, h𝓕B]
    ext φ
    simp only [add_apply, temperedOfPolyLocInt_apply]
    rw [← integral_add (isPolyLocInt_integrable_mul hfA φ) (isPolyLocInt_integrable_mul hfB φ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  · filter_upwards [hconv₁, hconv₂] with ξ h1c h2c
    have hint₂ : Integrable (fun η ↦ fB (ξ - η) * fC η) volume := by
      refine h2c.1.congr ?_
      filter_upwards [hae_C] with η hη
      rw [hη]
    refine ⟨(h1c.1.add hint₂).congr
      (.of_forall fun η ↦ by simp only [Pi.add_apply]; ring), ?_⟩
    have hint₂_eq : (∫ η : E, fB (ξ - η) * gC η) = ∫ η : E, fB (ξ - η) * fC η := by
      refine integral_congr_ae ?_
      filter_upwards [hae_C] with η hη
      rw [hη]
    rw [h1c.2, h2c.2, hint₂_eq, ← integral_add h1c.1 hint₂]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    ring
  · rw [FourierTransform.fourier_add, h𝓕w₁, h𝓕w₂]
    ext φ
    simp only [add_apply, temperedOfPolyLocInt_apply]
    rw [← integral_add (isPolyLocInt_integrable_mul hfw₁ φ) (isPolyLocInt_integrable_mul hfw₂ φ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring

private theorem coneFourierPow_sub_gt_half_dim
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (k : ℕ) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u v : ConeSobolevSpace E Γ s),
        ∃ (diff_sob : ConeSobolevSpace E Γ s),
          (diff_sob.1 : 𝓢'(E, ℂ)) =
            coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ)) -
              coneFourierPow (k + 1) (v.1 : 𝓢'(E, ℂ)) ∧
            ‖diff_sob‖ ≤ C * (‖u‖ + ‖v‖) ^ k * ‖u - v‖ := by
  obtain ⟨C₀, hC₀, hprod⟩ := prop_product_gt_half_dim hΓ hs
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun u v ↦ ⟨u - v, ?_, by simp⟩⟩
    change ((u.1 - v.1 : H^{s}(E)) : 𝓢'(E, ℂ)) = _
    rw [BesselPotentialSpace.toDistr_sub]
    rfl
  | succ k ih =>
    obtain ⟨C₁, hC₁, ih₁⟩ := ih
    obtain ⟨C_pow, hC_pow, hpow⟩ := rem_integerPowers_gt_half_dim hΓ hs (Nat.succ_pos k)
    refine ⟨C₀ * (C_pow + C₁), by positivity, fun u v ↦ ?_⟩
    obtain ⟨up, hup_eq, hnorm_up⟩ := hpow u
    obtain ⟨vp, hvp_eq, _⟩ := hpow v
    obtain ⟨d_prev, hd_prev_eq, hnorm_prev⟩ := ih₁ u v
    obtain ⟨hfp₁, w₁, hw₁_eq, hnorm₁⟩ := hprod up (u - v)
    obtain ⟨hfp₂, w₂, hw₂_eq, hnorm₂⟩ := hprod d_prev v
    obtain ⟨hfp_uv, _, _, _⟩ := hprod up v
    obtain ⟨hfp_vv, _, _, _⟩ := hprod vp v
    refine ⟨w₁ + w₂, ?_, ?_⟩
    · change ((w₁.1 + w₂.1 : H^{s}(E)) : 𝓢'(E, ℂ)) = _
      rw [BesselPotentialSpace.toDistr_add, hw₁_eq, hw₂_eq, coneFourierPow_succ_succ,
        coneFourierPow_succ_succ]
      have hsub_eq : ((u - v).1 : 𝓢'(E, ℂ)) = (u.1 : 𝓢'(E, ℂ)) - (v.1 : 𝓢'(E, ℂ)) := by
        change ((u.1 - v.1 : H^{s}(E)) : 𝓢'(E, ℂ)) = _
        rw [BesselPotentialSpace.toDistr_sub]
      have hstep1 :
          fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (u.1 : 𝓢'(E, ℂ)) -
            fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) =
          fourierProduct (up.1 : 𝓢'(E, ℂ)) ((u - v).1 : 𝓢'(E, ℂ)) := by
        have hadd := fourierProduct_add_right_of_hasFourierProduct hfp₁ hfp_uv
        rw [hsub_eq, sub_add_cancel] at hadd
        rw [← hsub_eq] at hadd
        simpa only [← hup_eq] using (eq_sub_of_add_eq hadd.symm).symm
      have hstep2 :
          fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) -
            fourierProduct (coneFourierPow (k + 1) (v.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) =
          fourierProduct (d_prev.1 : 𝓢'(E, ℂ)) (v.1 : 𝓢'(E, ℂ)) := by
        have hadd := fourierProduct_add_left_of_hasFourierProduct hfp₂ hfp_vv
        rw [hd_prev_eq, hvp_eq, sub_add_cancel] at hadd
        rw [← hd_prev_eq] at hadd
        exact (eq_sub_of_add_eq hadd.symm).symm
      calc
        fourierProduct (up.1 : 𝓢'(E, ℂ)) ((u - v).1 : 𝓢'(E, ℂ)) +
            fourierProduct (d_prev.1 : 𝓢'(E, ℂ)) (v.1 : 𝓢'(E, ℂ))
            = (fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (u.1 : 𝓢'(E, ℂ)) -
                fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ))) +
              (fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) -
                fourierProduct (coneFourierPow (k + 1) (v.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ))) := by
              rw [hstep1, hstep2]
        _ = fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (u.1 : 𝓢'(E, ℂ)) -
              fourierProduct (coneFourierPow (k + 1) (v.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) := by
              abel
    · have hu_le : ‖u‖ ≤ ‖u‖ + ‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
      have hv_le : ‖v‖ ≤ ‖u‖ + ‖v‖ := le_add_of_nonneg_left (norm_nonneg _)
      calc
        ‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le _ _
        _ ≤ C₀ * ‖up‖ * ‖u - v‖ + C₀ * ‖d_prev‖ * ‖v‖ := add_le_add hnorm₁ hnorm₂
        _ ≤ C₀ * (C_pow * ‖u‖ ^ (k + 1)) * ‖u - v‖ +
              C₀ * (C₁ * (‖u‖ + ‖v‖) ^ k * ‖u - v‖) * ‖v‖ := by gcongr
        _ ≤ C₀ * (C_pow * (‖u‖ + ‖v‖) ^ (k + 1)) * ‖u - v‖ +
              C₀ * (C₁ * (‖u‖ + ‖v‖) ^ k * ‖u - v‖) * (‖u‖ + ‖v‖) := by gcongr
        _ = (C₀ * (C_pow + C₁)) * (‖u‖ + ‖v‖) ^ (k + 1) * ‖u - v‖ := by
              rw [pow_succ]; ring

private theorem coneFourierPow_sub_pos_le_half_dim
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s : ℝ} (hs_pos : 0 < s) (hs_half : s ≤ (Module.finrank ℝ E : ℝ) / 2)
    (k : ℕ) {σ : ℝ}
    (hσ : σ < -((Module.finrank ℝ E : ℝ) / 2) * (k : ℝ) + (k : ℝ) * s) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u v : ConeSobolevSpace E Γ s),
        ∃ (diff_sob : ConeSobolevSpace E Γ σ),
          (diff_sob.1 : 𝓢'(E, ℂ)) =
            coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ)) -
              coneFourierPow (k + 1) (v.1 : 𝓢'(E, ℂ)) ∧
            ‖diff_sob‖ ≤ C * (‖u‖ + ‖v‖) ^ k * ‖u - v‖ := by
  induction k generalizing σ with
  | zero =>
    simp only [Nat.cast_zero, neg_mul, zero_mul, add_zero] at hσ
    have hσ_le : σ ≤ s := by linarith
    refine ⟨1, zero_lt_one, fun u v ↦ ?_⟩
    refine ⟨coneSobolevEmbed hσ_le (u - v), ?_, ?_⟩
    · change (sobolevEmbed hσ_le (u.1 - v.1) : 𝓢'(E, ℂ)) = _
      rw [sobolevEmbed_toDistr, BesselPotentialSpace.toDistr_sub]
      rfl
    · simpa [pow_zero] using norm_coneSobolevEmbed_le hσ_le (u - v)
  | succ k ih =>
    let δ : ℝ :=
      (-((Module.finrank ℝ E : ℝ) / 2) * ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) * s - σ) / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      push_cast at hσ ⊢
      linarith
    let σ' : ℝ := -((Module.finrank ℝ E : ℝ) / 2) * (k : ℝ) + (k : ℝ) * s - δ
    have hσ' : σ' < -((Module.finrank ℝ E : ℝ) / 2) * (k : ℝ) + (k : ℝ) * s := by
      dsimp [σ']; linarith
    obtain ⟨C₁, hC₁, ih₁⟩ := ih hσ'
    obtain ⟨C_pow, hC_pow, hpow⟩ := rem_integerPowers_pos_le_half_dim hΓ hs_pos hs_half
      (Nat.succ_pos k) (by simpa using hσ')
    have hσ'_le0 : σ' ≤ 0 := by
      dsimp [σ']
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hσ_step : σ < -((Module.finrank ℝ E : ℝ) / 2) + σ' + s := by
      dsimp [σ', δ]
      push_cast at hσ ⊢
      linarith
    obtain ⟨C₂, hC₂, hprod⟩ := prop_product_part_a hΓ hσ'_le0 hs_half hσ_step
    refine ⟨C₂ * (C_pow + C₁), by positivity, fun u v ↦ ?_⟩
    obtain ⟨up, hup_eq, hnorm_up⟩ := hpow u
    obtain ⟨vp, hvp_eq, _⟩ := hpow v
    obtain ⟨d_prev, hd_prev_eq, hnorm_prev⟩ := ih₁ u v
    obtain ⟨hfp₁, w₁, hw₁_eq, hnorm₁⟩ := hprod up (u - v)
    obtain ⟨hfp₂, w₂, hw₂_eq, hnorm₂⟩ := hprod d_prev v
    obtain ⟨hfp_uv, _, _, _⟩ := hprod up v
    obtain ⟨hfp_vv, _, _, _⟩ := hprod vp v
    refine ⟨w₁ + w₂, ?_, ?_⟩
    · change ((w₁.1 + w₂.1 : H^{σ}(E)) : 𝓢'(E, ℂ)) = _
      rw [BesselPotentialSpace.toDistr_add, hw₁_eq, hw₂_eq, coneFourierPow_succ_succ,
        coneFourierPow_succ_succ]
      have hsub_eq : ((u - v).1 : 𝓢'(E, ℂ)) = (u.1 : 𝓢'(E, ℂ)) - (v.1 : 𝓢'(E, ℂ)) := by
        change ((u.1 - v.1 : H^{s}(E)) : 𝓢'(E, ℂ)) = _
        rw [BesselPotentialSpace.toDistr_sub]
      have hstep1 :
          fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (u.1 : 𝓢'(E, ℂ)) -
            fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) =
          fourierProduct (up.1 : 𝓢'(E, ℂ)) ((u - v).1 : 𝓢'(E, ℂ)) := by
        have hadd := fourierProduct_add_right_of_hasFourierProduct hfp₁ hfp_uv
        rw [hsub_eq, sub_add_cancel] at hadd
        rw [← hsub_eq] at hadd
        simpa only [← hup_eq] using (eq_sub_of_add_eq hadd.symm).symm
      have hstep2 :
          fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) -
            fourierProduct (coneFourierPow (k + 1) (v.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) =
          fourierProduct (d_prev.1 : 𝓢'(E, ℂ)) (v.1 : 𝓢'(E, ℂ)) := by
        have hadd := fourierProduct_add_left_of_hasFourierProduct hfp₂ hfp_vv
        rw [hd_prev_eq, hvp_eq, sub_add_cancel] at hadd
        rw [← hd_prev_eq] at hadd
        exact (eq_sub_of_add_eq hadd.symm).symm
      calc
        fourierProduct (up.1 : 𝓢'(E, ℂ)) ((u - v).1 : 𝓢'(E, ℂ)) +
            fourierProduct (d_prev.1 : 𝓢'(E, ℂ)) (v.1 : 𝓢'(E, ℂ))
            = (fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (u.1 : 𝓢'(E, ℂ)) -
                fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ))) +
              (fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) -
                fourierProduct (coneFourierPow (k + 1) (v.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ))) := by
              rw [hstep1, hstep2]
        _ = fourierProduct (coneFourierPow (k + 1) (u.1 : 𝓢'(E, ℂ))) (u.1 : 𝓢'(E, ℂ)) -
              fourierProduct (coneFourierPow (k + 1) (v.1 : 𝓢'(E, ℂ))) (v.1 : 𝓢'(E, ℂ)) := by
              abel
    · have hu_le : ‖u‖ ≤ ‖u‖ + ‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
      have hv_le : ‖v‖ ≤ ‖u‖ + ‖v‖ := le_add_of_nonneg_left (norm_nonneg _)
      calc
        ‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le _ _
        _ ≤ C₂ * ‖up‖ * ‖u - v‖ + C₂ * ‖d_prev‖ * ‖v‖ := add_le_add hnorm₁ hnorm₂
        _ ≤ C₂ * (C_pow * ‖u‖ ^ (k + 1)) * ‖u - v‖ +
              C₂ * (C₁ * (‖u‖ + ‖v‖) ^ k * ‖u - v‖) * ‖v‖ := by gcongr
        _ ≤ C₂ * (C_pow * (‖u‖ + ‖v‖) ^ (k + 1)) * ‖u - v‖ +
              C₂ * (C₁ * (‖u‖ + ‖v‖) ^ k * ‖u - v‖) * (‖u‖ + ‖v‖) := by gcongr
        _ = (C₂ * (C_pow + C₁)) * (‖u‖ + ‖v‖) ^ (k + 1) * ‖u - v‖ := by
              rw [pow_succ]; ring

/-- **Multilinear difference estimate in 1D** (`arXiv:2302.13772`, Section 6,
Eq. `\eqref{eq:rangesPS}`):
for any closed half-ray `Γ` and any `(p, s)` in `LowRegularityAdmissible p s`,
`‖u^p - v^p‖_{H^{s-1}} ≤ C (‖u‖_{H^s} + ‖v‖_{H^s})^{p-1} ‖u - v‖_{H^s}`. -/
theorem coneFourierPow_sub_bound
    {Γ : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))} (hΓ : IsAcuteCone Γ)
    {p : ℕ} {s : ℝ} (hadm : LowRegularityAdmissible p s) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u v : ConeSobolevSpace (EuclideanSpace ℝ (Fin 1)) Γ s),
        ∃ (diff_sob : ConeSobolevSpace (EuclideanSpace ℝ (Fin 1)) Γ (s - 1)),
          (diff_sob.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) =
            coneFourierPow p (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) -
              coneFourierPow p (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) ∧
            ‖diff_sob‖ ≤ C * (‖u‖ + ‖v‖) ^ (p - 1) * ‖u - v‖ := by
  have hp2 : 2 ≤ p := hadm.two_le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp2
  have hk_sub : 2 + k - 1 = k + 1 := by omega
  have h2k : 2 + k = (k + 1) + 1 := by ring
  rw [hk_sub, h2k]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 = 1 / 2 := by simp
  by_cases hs_gt : (1 : ℝ) / 2 < s
  · obtain ⟨C, hC, hdiff⟩ :=
      coneFourierPow_sub_gt_half_dim hΓ (by rw [hfin]; exact hs_gt) (k + 1)
    refine ⟨C, hC, fun u v ↦ ?_⟩
    obtain ⟨ds, hds_eq, hnorm_s⟩ := hdiff u v
    refine ⟨coneSobolevEmbed (by linarith : s - 1 ≤ s) ds, ?_, ?_⟩
    · change (sobolevEmbed (by linarith : s - 1 ≤ s) ds.1 :
        𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) = _
      rw [sobolevEmbed_toDistr, hds_eq]
    · exact (norm_coneSobolevEmbed_le (by linarith : s - 1 ≤ s) ds).trans hnorm_s
  · push Not at hs_gt
    by_cases hs_nonpos : s ≤ 0
    · rcases hadm with ⟨hp_eq, hs_neg_half⟩ | ⟨hp3, hs_adm⟩
      · have hk0 : k = 0 := by omega
        subst hk0
        have hstrict :
            s - 1 < -((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) + s + s := by
          rw [hfin]; linarith
        obtain ⟨C, hC, hprod⟩ :=
          prop_product_part_a hΓ hs_nonpos (by rw [hfin]; exact hs_gt) hstrict
        refine ⟨C, hC, fun u v ↦ ?_⟩
        obtain ⟨hfp₁, w₁, hw₁_eq, hnorm₁⟩ := hprod u (u - v)
        obtain ⟨hfp₂, w₂, hw₂_eq, hnorm₂⟩ := hprod (u - v) v
        obtain ⟨hfp_uv, _, _, _⟩ := hprod u v
        obtain ⟨hfp_vv, _, _, _⟩ := hprod v v
        refine ⟨w₁ + w₂, ?_, ?_⟩
        · change ((w₁.1 + w₂.1 : H^{s - 1}(EuclideanSpace ℝ (Fin 1))) :
            𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) = _
          rw [BesselPotentialSpace.toDistr_add, hw₁_eq, hw₂_eq, coneFourierPow_succ_succ,
            coneFourierPow_succ_succ, coneFourierPow_one, coneFourierPow_one]
          have hsub_eq : ((u - v).1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) =
              (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) -
                (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := by
            change ((u.1 - v.1 : H^{s}(EuclideanSpace ℝ (Fin 1))) :
              𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) = _
            rw [BesselPotentialSpace.toDistr_sub]
          have hstep1 :
              fourierProduct (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                  (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) -
                fourierProduct (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                  (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) =
              fourierProduct (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                ((u - v).1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := by
            have hadd := fourierProduct_add_right_of_hasFourierProduct hfp₁ hfp_uv
            rw [hsub_eq, sub_add_cancel] at hadd
            rw [← hsub_eq] at hadd
            exact (eq_sub_of_add_eq hadd.symm).symm
          have hstep2 :
              fourierProduct (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                  (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) -
                fourierProduct (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                  (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) =
              fourierProduct ((u - v).1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := by
            have hadd := fourierProduct_add_left_of_hasFourierProduct hfp₂ hfp_vv
            rw [hsub_eq, sub_add_cancel] at hadd
            rw [← hsub_eq] at hadd
            exact (eq_sub_of_add_eq hadd.symm).symm
          calc
            fourierProduct (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                ((u - v).1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) +
              fourierProduct ((u - v).1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                = (fourierProduct (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                      (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) -
                    fourierProduct (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                      (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))) +
                  (fourierProduct (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                      (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) -
                    fourierProduct (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                      (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))) := by rw [hstep1, hstep2]
            _ = fourierProduct (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                  (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) -
                fourierProduct (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
                  (v.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := by abel
        · calc
            ‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le _ _
            _ ≤ C * ‖u‖ * ‖u - v‖ + C * ‖u - v‖ * ‖v‖ := add_le_add hnorm₁ hnorm₂
            _ = C * (‖u‖ + ‖v‖) ^ (0 + 1) * ‖u - v‖ := by simp; ring
      · exfalso
        have hp_ge3 : (3 : ℝ) ≤ ((2 + k : ℕ) : ℝ) := by exact_mod_cast hp3
        have hden_pos : (0 : ℝ) < 2 * ((2 + k : ℕ) : ℝ) - 4 := by linarith
        have hmul : (1 / 2 - 1 / (2 * ((2 + k : ℕ) : ℝ) - 4)) *
            (2 * ((2 + k : ℕ) : ℝ) - 4) <
            s * (2 * ((2 + k : ℕ) : ℝ) - 4) := mul_lt_mul_of_pos_right hs_adm hden_pos
        have hsimp : (1 / 2 - 1 / (2 * ((2 + k : ℕ) : ℝ) - 4)) *
            (2 * ((2 + k : ℕ) : ℝ) - 4) = ((2 + k : ℕ) : ℝ) - 3 := by
          field_simp; ring
        nlinarith
    · push Not at hs_nonpos
      have hs_half : s ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 := by
        rw [hfin]; exact hs_gt
      have hstrict : s - 1 < -((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) *
          ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) * s := by
        rw [hfin]
        rcases hadm with ⟨hp_eq, hs_neg_half⟩ | ⟨hp3, hs_adm⟩
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [zero_add, Nat.cast_one, mul_one]
          linarith
        · have hp_ge3 : (3 : ℝ) ≤ ((2 + k : ℕ) : ℝ) := by exact_mod_cast hp3
          have hden_pos : (0 : ℝ) < 2 * ((2 + k : ℕ) : ℝ) - 4 := by linarith
          have hmul : (1 / 2 - 1 / (2 * ((2 + k : ℕ) : ℝ) - 4)) *
              (2 * ((2 + k : ℕ) : ℝ) - 4) <
              s * (2 * ((2 + k : ℕ) : ℝ) - 4) := mul_lt_mul_of_pos_right hs_adm hden_pos
          have hsimp : (1 / 2 - 1 / (2 * ((2 + k : ℕ) : ℝ) - 4)) *
              (2 * ((2 + k : ℕ) : ℝ) - 4) = ((2 + k : ℕ) : ℝ) - 3 := by
            field_simp; ring
          push_cast at hmul hsimp ⊢
          nlinarith
      exact coneFourierPow_sub_pos_le_half_dim hΓ hs_nonpos hs_half (k + 1) hstrict

end MultilinearDifference


end Papers.arxiv_2302_13772
