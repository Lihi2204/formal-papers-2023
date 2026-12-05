module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xiao, Haiye Huo, Xiang-Gen Xia, "Robust
   Multidimentional Chinese Remainder Theorem for Integer Vector Reconstruction",
   arXiv:2311.11804 (v1), https://arxiv.org/abs/2311.11804v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_11804/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_11804.RedundantModuli
public import Papers.arxiv_2311_11804.RobustMdCrt

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Multidimensional DFT Frequency Estimation and Sub-Nyquist Sampling Experiments

Formalizes the multidimensional discrete Fourier transform (MD-DFT) of sub-Nyquist sampled
complex sinusoidal signals in noise, the exact remainder-peak identity and noisy argmax detection
criterion, exact and robust MD-CRT frequency recovery bridges, and the two `2 × 2` non-commuting
sub-Nyquist sampling experiments from the simulations section:

1. **MD-DFT signal, clean remainder-peak identity, and noisy peak detection**:
   `setFinite_intParallelepiped`, `mdDftTransform`, `mdDftSinusoid`, `mdDftClean`,
   `mdDftPhase_eq_transpose_inv_dotProduct`, `mdDftClean_eq_sum_exp`,
   `mdDftClean_eq_det_mul_delta`, `mdDftNoisy_eq_clean_add_noise`,
   `mdDftNoisy_eq_det_mul_delta_add`, `mdDftNoisy_argmax_eq_intRemainder`,
   `mdDft_exact_freq_recovery`, and `mdDft_robust_freq_recovery`.
2. **Two-scale sub-Nyquist sampling family (`sec6_subnyquist_two_base_witness`)**:
   non-commuting left-coprime `2 × 2` matrices `Γ₀, Γ₁` with shared LCRM `R_Γ`, scaled base
   matrices `M_a` and `M_b = 2 • M_a` yielding exact Euclidean minimum distances `√1808` and
   `√7232`, robustness bounds `√1808 / 4` and `√7232 / 4 = 2 * (√1808 / 4)`, common robust
   dynamic range membership for `f = ![443, 388]`, and strict sub-Nyquist sampling density
   reductions.
3. **Sampling strategy comparison (`sec6_sampling_strategy_comparison`)**:
   comparison of Strategy I and Strategy II sharing the identical LCRM `R` (`|det R| = 331200`),
   exact robustness bounds `√9000 / 4 = 3 * (√1000 / 4)`, sub-Nyquist sampling densities
   `|det M_II,i| < |det M_I,i| < |det R|`, and common membership of `f = ![810, 1181]` in
   `intParallelepiped R` and both robust reconstruction ranges.

## Main declarations

* `Papers.arxiv_2311_11804.setFinite_intParallelepiped`,
  `Papers.arxiv_2311_11804.mdDftTransform`, `Papers.arxiv_2311_11804.mdDftSinusoid`,
  `Papers.arxiv_2311_11804.mdDftClean`: MD-DFT transform and complex sinusoidal signal.
* `Papers.arxiv_2311_11804.mdDftClean_eq_det_mul_delta`,
  `Papers.arxiv_2311_11804.mdDftNoisy_eq_det_mul_delta_add`,
  `Papers.arxiv_2311_11804.mdDftNoisy_argmax_eq_intRemainder`: exact clean peak identity and
  half-determinant noisy peak detection criterion.
* `Papers.arxiv_2311_11804.mdDft_exact_freq_recovery`,
  `Papers.arxiv_2311_11804.mdDft_robust_freq_recovery`: exact and robust MD-CRT frequency
  reconstruction from detected remainders.
* `Papers.arxiv_2311_11804.sec6_subnyquist_two_base_witness`,
  `Papers.arxiv_2311_11804.sec6_sampling_strategy_comparison`: verified `2 × 2` sub-Nyquist
  sampling experiments.

## Source correspondence

Corresponds to `two-column.tex` (`arXiv:2311.11804v1`),
Section `\label{sec6}` (lines 1007–1139):
* Lines 1007–1023: `setFinite_intParallelepiped`,
  `mdDftTransform`, `mdDftSinusoid`, `mdDftClean`, `mdDftPhase_eq_transpose_inv_dotProduct`,
  `mdDftClean_eq_sum_exp`, `mdDftClean_eq_det_mul_delta`, `mdDftNoisy_eq_clean_add_noise`,
  `mdDftNoisy_eq_det_mul_delta_add`, `mdDftNoisy_argmax_eq_intRemainder`,
  `mdDft_exact_freq_recovery`, `mdDft_robust_freq_recovery`.
* Lines 1038–1068: `sec6_subnyquist_two_base_witness`.
* Lines 1076–1120: `sec6_sampling_strategy_comparison`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11804

open scoped Matrix

/-! ### Section 1: MD-DFT, exact remainder-peak identity, and noisy peak detection -/

/-- Set-level finiteness of `intParallelepiped M` when `M.det ≠ 0`. -/
theorem setFinite_intParallelepiped {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0) :
    (intParallelepiped M).Finite :=
  Set.finite_coe_iff.mp (finite_intParallelepiped hM)

/-- Multidimensional discrete Fourier transform of `x : (Fin D → ℤ) → ℂ` over
`intParallelepiped Mᵀ` evaluated at frequency bin `k : Fin D → ℤ`. -/
noncomputable def mdDftTransform {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (hMT : Mᵀ.det ≠ 0)
    (x : (Fin D → ℤ) → ℂ) (k : Fin D → ℤ) : ℂ :=
  ∑ n ∈ (setFinite_intParallelepiped hMT).toFinset,
    x n * Complex.exp (-2 * ↑Real.pi * Complex.I *
      ↑(intVecToReal k ⬝ᵥ ((intMatToReal Mᵀ)⁻¹ *ᵥ intVecToReal n)))

/-- Definitional equation for `mdDftTransform`. -/
theorem mdDftTransform_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (hMT : Mᵀ.det ≠ 0)
    (x : (Fin D → ℤ) → ℂ) :
    mdDftTransform M hMT x = fun k ↦
      ∑ n ∈ (setFinite_intParallelepiped hMT).toFinset,
        x n * Complex.exp (-2 * ↑Real.pi * Complex.I *
          ↑(intVecToReal k ⬝ᵥ ((intMatToReal Mᵀ)⁻¹ *ᵥ intVecToReal n))) := by
  rfl

/-- Evaluation of `mdDftTransform` at frequency bin `k : Fin D → ℤ`. -/
@[simp, grind =]
theorem mdDftTransform_apply {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (hMT : Mᵀ.det ≠ 0)
    (x : (Fin D → ℤ) → ℂ) (k : Fin D → ℤ) :
    mdDftTransform M hMT x k =
      ∑ n ∈ (setFinite_intParallelepiped hMT).toFinset,
        x n * Complex.exp (-2 * ↑Real.pi * Complex.I *
          ↑(intVecToReal k ⬝ᵥ ((intMatToReal Mᵀ)⁻¹ *ᵥ intVecToReal n))) := by
  rfl

/-- Clean complex multidimensional sinusoidal sample `exp(j 2π fᵀ M⁻ᵀ n)` on the sampling
lattice generated by `M⁻ᵀ`. -/
noncomputable def mdDftSinusoid {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ)
    (f n : Fin D → ℤ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I *
    ↑(intVecToReal f ⬝ᵥ ((intMatToReal Mᵀ)⁻¹ *ᵥ intVecToReal n)))

/-- Definitional equation for `mdDftSinusoid`. -/
theorem mdDftSinusoid_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (f n : Fin D → ℤ) :
    mdDftSinusoid M f n = Complex.exp (2 * ↑Real.pi * Complex.I *
      ↑(intVecToReal f ⬝ᵥ ((intMatToReal Mᵀ)⁻¹ *ᵥ intVecToReal n))) := by
  rfl

/-- Clean multidimensional DFT of `mdDftSinusoid M f` over `intParallelepiped Mᵀ` at bin `k`. -/
noncomputable def mdDftClean {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (hMT : Mᵀ.det ≠ 0)
    (f k : Fin D → ℤ) : ℂ :=
  mdDftTransform M hMT (mdDftSinusoid M f) k

/-- Definitional equation for `mdDftClean`. -/
theorem mdDftClean_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (hMT : Mᵀ.det ≠ 0)
    (f k : Fin D → ℤ) :
    mdDftClean M hMT f k = mdDftTransform M hMT (mdDftSinusoid M f) k := by
  rfl

/-- Equivalence of the MD-DFT phase sum `(M⁻¹ (k - f)) ⬝ᵥ n` with `(k - f)ᵀ M⁻ᵀ n`. -/
theorem mdDftPhase_eq_transpose_inv_dotProduct {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ)
    (f k n : Fin D → ℤ) :
    (∑ d : Fin D, ((intMatToReal M)⁻¹ *ᵥ intVecToReal (k - f)) d * (n d : ℝ)) =
      intVecToReal (k - f) ⬝ᵥ ((intMatToReal Mᵀ)⁻¹ *ᵥ intVecToReal n) := by
  rw [show (∑ d : Fin D, ((intMatToReal M)⁻¹ *ᵥ intVecToReal (k - f)) d * (n d : ℝ)) =
      ((intMatToReal M)⁻¹ *ᵥ intVecToReal (k - f)) ⬝ᵥ intVecToReal n by
    simp [dotProduct]]
  rw [intMatToReal_transpose, ← Matrix.transpose_nonsing_inv, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Exponential-sum representation of `mdDftClean` via the phase `(M⁻¹ (k - f)) ⬝ᵥ n`. -/
theorem mdDftClean_eq_sum_exp {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (hMT : Mᵀ.det ≠ 0)
    (f k : Fin D → ℤ) :
    mdDftClean M hMT f k =
      ∑ n ∈ (setFinite_intParallelepiped hMT).toFinset,
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          ↑(∑ d : Fin D, ((intMatToReal M)⁻¹ *ᵥ intVecToReal (k - f)) d * (n d : ℝ))) := by
  rw [mdDftClean_def, mdDftTransform_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mdDftSinusoid_def, ← Complex.exp_add, mdDftPhase_eq_transpose_inv_dotProduct,
    intVecToReal_sub, sub_dotProduct, Complex.ofReal_sub]
  congr 1; ring

/-- Exact MD-DFT remainder-peak identity: for nonsingular `M`, any integer frequency `f`, and any
`k ∈ intParallelepiped M`, `mdDftClean` evaluates to `|det M|` at `k = intRemainder M f` and `0`
everywhere else in `intParallelepiped M`. -/
theorem mdDftClean_eq_det_mul_delta {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hMT : Mᵀ.det ≠ 0)
    (f : Fin D → ℤ) {k : Fin D → ℤ} (hk : k ∈ intParallelepiped M) :
    mdDftClean M hMT f k = if k = intRemainder M f then (M.det.natAbs : ℂ) else 0 := by
  have hM : M.det ≠ 0 := by rwa [← Matrix.det_transpose]
  have hMreal : (intMatToReal M).det ≠ 0 := intMatToReal_det_ne_zero_iff.mpr hM
  rw [mdDftClean_eq_sum_exp]
  let α : Fin D → ℝ := (intMatToReal M)⁻¹ *ᵥ intVecToReal (k - f)
  let χ : (Fin D → ℤ) → ℂ := fun n ↦
    Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(∑ d : Fin D, α d * (n d : ℝ)))
  let S : Finset (Fin D → ℤ) := (setFinite_intParallelepiped hMT).toFinset
  have hχ_add : ∀ u v : Fin D → ℤ, χ (u + v) = χ u * χ v := fun u v ↦ by
    have hsum : (∑ d : Fin D, α d * ((u + v) d : ℝ)) =
        (∑ d : Fin D, α d * (u d : ℝ)) + ∑ d : Fin D, α d * (v d : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [Pi.add_apply, mul_add]
    dsimp only [χ]; rw [hsum, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hχ_lat : ∀ v ∈ Mᵀ.intLatticeSubgroup, χ v = 1 := by
    rintro v ⟨m, rfl⟩
    have hdot : (∑ d : Fin D, α d * ((Mᵀ *ᵥ m) d : ℝ)) = (((k - f) ⬝ᵥ m : ℤ) : ℝ) := by
      rw [show (∑ d : Fin D, α d * ((Mᵀ *ᵥ m) d : ℝ)) = α ⬝ᵥ intVecToReal (Mᵀ *ᵥ m) by
        simp [dotProduct]]
      rw [← intMatToReal_mulVec_intVecToReal, intMatToReal_transpose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMreal.isUnit,
        Matrix.one_mulVec]
      simp [intVecToReal_apply, dotProduct]
    dsimp [χ]; rw [hdot, Complex.ofReal_intCast]
    have hexp : -2 * ↑Real.pi * Complex.I * (((k - f) ⬝ᵥ m : ℤ) : ℂ) =
        (-((k - f) ⬝ᵥ m) : ℤ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hχ_congr : ∀ {u v : Fin D → ℤ}, ModCongr Mᵀ u v → χ u = χ v := fun {u v} huv ↦ by
    have h := hχ_add (u - v) v
    rw [sub_add_cancel, hχ_lat (u - v) (modCongr_iff.mp huv), one_mul] at h
    exact h
  change ∑ n ∈ S, χ n = _
  split_ifs with hkeq
  · have hmod : ModCongr M k f := hkeq ▸ (modCongr_intRemainder_self M f).symm
    rcases Matrix.mem_intLatticeSubgroup_iff.mp (modCongr_iff.mp hmod) with ⟨m, hm⟩
    have hα : α = intVecToReal m := by
      dsimp [α]
      rw [← hm, ← intMatToReal_mulVec_intVecToReal, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hMreal.isUnit, Matrix.one_mulVec]
    have hχ1 : ∀ n : Fin D → ℤ, χ n = 1 := fun n ↦ by
      have hdot : (∑ d : Fin D, α d * (n d : ℝ)) = ((m ⬝ᵥ n : ℤ) : ℝ) := by
        simp [hα, intVecToReal_apply, dotProduct]
      dsimp [χ]; rw [hdot, Complex.ofReal_intCast]
      have hexp : -2 * ↑Real.pi * Complex.I * ((m ⬝ᵥ n : ℤ) : ℂ) =
          (-(m ⬝ᵥ n) : ℤ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hcard : S.card = M.det.natAbs := by
      let _ : Fintype (intParallelepiped Mᵀ) :=
        Fintype.ofFinset S fun _ ↦ (setFinite_intParallelepiped hMT).mem_toFinset
      have hc : Nat.card (intParallelepiped Mᵀ) = S.card := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_ofFinset S fun _ ↦ (setFinite_intParallelepiped hMT).mem_toFinset
      rw [← hc, natCard_intParallelepiped hMT, Matrix.det_transpose]
    simp [hχ1, hcard]
  · have hnot_int : ∃ d₀ : Fin D, ∀ z : ℤ, α d₀ ≠ (z : ℝ) := by
      by_contra hall
      push Not at hall
      choose z hz using hall
      have hαz : α = intVecToReal z := funext fun d ↦ (hz d).trans (intVecToReal_apply z d).symm
      have hkf : intVecToReal (k - f) = intVecToReal (M *ᵥ z) := by
        calc intVecToReal (k - f) = intMatToReal M *ᵥ α := by
                dsimp [α]
                rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMreal.isUnit,
                  Matrix.one_mulVec]
          _ = intVecToReal (M *ᵥ z) := by rw [hαz, intMatToReal_mulVec_intVecToReal]
      have hmod : ModCongr M k f := modCongr_iff.mpr
        (Matrix.mem_intLatticeSubgroup_iff.mpr ⟨z, (intVecToReal_injective hkf).symm⟩)
      have heq := (modCongr_iff_intRemainder_eq hM).mp hmod
      rw [(intRemainder_eq_self_iff hM).mpr hk] at heq
      exact hkeq heq
    obtain ⟨d₀, hd₀⟩ := hnot_int
    let n₀ : Fin D → ℤ := Pi.single d₀ 1
    have hχn₀ : χ n₀ ≠ 1 := by
      intro h1
      have hsum : (∑ d : Fin D, α d * (n₀ d : ℝ)) = α d₀ := by
        rw [Finset.sum_eq_single d₀]
        · simp [n₀]
        · intro d _ hd; simp [n₀, hd]
        · exact fun h ↦ False.elim (h (Finset.mem_univ d₀))
      dsimp [χ] at h1
      rw [hsum, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨z, hz⟩
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hz' : -(α d₀ : ℂ) * (2 * ↑Real.pi * Complex.I) =
          (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by linear_combination hz
      have hcz : (α d₀ : ℂ) = ((-z : ℤ) : ℂ) := by
        have h := mul_right_cancel₀ h2pi hz'
        push_cast; linear_combination -h
      exact hd₀ (-z) (Complex.ofReal_injective (by simpa using hcz))
    have hbij : ∑ n ∈ S, χ n * χ n₀ = ∑ n ∈ S, χ n := by
      refine Finset.sum_nbij' (fun n ↦ intRemainder Mᵀ (n + n₀))
        (fun m ↦ intRemainder Mᵀ (m - n₀)) ?_ ?_ ?_ ?_ ?_
      · exact fun m _ ↦ (setFinite_intParallelepiped hMT).mem_toFinset.mpr
          (intRemainder_mem_intParallelepiped hMT (m + n₀))
      · exact fun m _ ↦ (setFinite_intParallelepiped hMT).mem_toFinset.mpr
          (intRemainder_mem_intParallelepiped hMT (m - n₀))
      · intro n hn
        have hnP := (setFinite_intParallelepiped hMT).mem_toFinset.mp hn
        have hmod : ModCongr Mᵀ (intRemainder Mᵀ (n + n₀) - n₀) n := by
          simpa using (modCongr_intRemainder_self Mᵀ (n + n₀)).symm.sub (ModCongr.refl Mᵀ n₀)
        rw [(modCongr_iff_intRemainder_eq hMT).mp hmod, (intRemainder_eq_self_iff hMT).mpr hnP]
      · intro m hm
        have hmP := (setFinite_intParallelepiped hMT).mem_toFinset.mp hm
        have hmod : ModCongr Mᵀ (intRemainder Mᵀ (m - n₀) + n₀) m := by
          simpa using (modCongr_intRemainder_self Mᵀ (m - n₀)).symm.add (ModCongr.refl Mᵀ n₀)
        rw [(modCongr_iff_intRemainder_eq hMT).mp hmod, (intRemainder_eq_self_iff hMT).mpr hmP]
      · intro n _
        rw [← hχ_add, hχ_congr (modCongr_intRemainder_self Mᵀ (n + n₀))]
    rw [← Finset.sum_mul] at hbij
    have hzero : (∑ n ∈ S, χ n) * (χ n₀ - 1) = 0 := by linear_combination hbij
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hχn₀)

/-- Additivity of the MD-DFT on a noisy complex sinusoidal sample `mdDftSinusoid M f + ω`. -/
theorem mdDftNoisy_eq_clean_add_noise {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (hMT : Mᵀ.det ≠ 0)
    (f k : Fin D → ℤ) (ω : (Fin D → ℤ) → ℂ) :
    mdDftTransform M hMT (fun n ↦ mdDftSinusoid M f n + ω n) k =
      mdDftClean M hMT f k + mdDftTransform M hMT ω k := by
  rw [mdDftClean_def, mdDftTransform_apply, mdDftTransform_apply, mdDftTransform_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ add_mul _ _ _

/-- Exact noisy MD-DFT decomposition `|det M| δ[k - intRemainder M f] + mdDftTransform M hMT ω k`
for `k ∈ intParallelepiped M`. -/
theorem mdDftNoisy_eq_det_mul_delta_add {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hMT : Mᵀ.det ≠ 0)
    (f : Fin D → ℤ) {k : Fin D → ℤ} (hk : k ∈ intParallelepiped M) (ω : (Fin D → ℤ) → ℂ) :
    mdDftTransform M hMT (fun n ↦ mdDftSinusoid M f n + ω n) k =
      (if k = intRemainder M f then (M.det.natAbs : ℂ) else 0) +
        mdDftTransform M hMT ω k := by
  rw [mdDftNoisy_eq_clean_add_noise, mdDftClean_eq_det_mul_delta hMT f hk]

/-- When the MD-DFT noise magnitude is strictly below `|det M| / 2` across `intParallelepiped M`,
the noisy MD-DFT magnitude attains its strict unique maximum on `intParallelepiped M` at
`intRemainder M f`. -/
theorem mdDftNoisy_argmax_eq_intRemainder {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hMT : Mᵀ.det ≠ 0) (f : Fin D → ℤ) {ω : (Fin D → ℤ) → ℂ}
    (hnoise : ∀ k ∈ intParallelepiped M, ‖mdDftTransform M hMT ω k‖ < (M.det.natAbs : ℝ) / 2)
    {k : Fin D → ℤ} (hk : k ∈ intParallelepiped M) (hne : k ≠ intRemainder M f) :
    ‖mdDftTransform M hMT (fun n ↦ mdDftSinusoid M f n + ω n) k‖ <
      ‖mdDftTransform M hMT (fun n ↦ mdDftSinusoid M f n + ω n) (intRemainder M f)‖ := by
  have hM : M.det ≠ 0 := by rwa [← Matrix.det_transpose]
  have hr := intRemainder_mem_intParallelepiped hM f
  rw [mdDftNoisy_eq_det_mul_delta_add hMT f hk, mdDftNoisy_eq_det_mul_delta_add hMT f hr]
  simp only [hne, ↓reduceIte, zero_add]
  have hΩk := hnoise k hk
  have hΩr := hnoise (intRemainder M f) hr
  have htri : (M.det.natAbs : ℝ) ≤
      ‖(M.det.natAbs : ℂ) + mdDftTransform M hMT ω (intRemainder M f)‖ +
        ‖mdDftTransform M hMT ω (intRemainder M f)‖ := by
    have h := norm_sub_le
      ((M.det.natAbs : ℂ) + mdDftTransform M hMT ω (intRemainder M f))
      (mdDftTransform M hMT ω (intRemainder M f))
    simpa using h
  linarith

/-- Exact MD-CRT frequency recovery from sub-Nyquist noisy MD-DFT peak detection: when
`f ∈ intParallelepiped R` for an LCRM `R` of `M`, every channel's MD-DFT noise magnitude is
strictly below `|det (M i)| / 2`, and `r_hat i ∈ intParallelepiped (M i)` maximizes the noisy
MD-DFT magnitude in channel `i`, then `r_hat` equals `fun i ↦ intRemainder (M i) f` and
`mdCrtSolve M R r_hat = f`. -/
theorem mdDft_exact_freq_recovery {D L : ℕ} {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    {R : Matrix (Fin D) (Fin D) ℤ} (hMT : ∀ i, (M i)ᵀ.det ≠ 0) (hR : Matrix.IsLcrmFamily M R)
    {f : Fin D → ℤ} (hf : f ∈ intParallelepiped R) {ω : Fin L → (Fin D → ℤ) → ℂ}
    (hnoise : ∀ i, ∀ k ∈ intParallelepiped (M i),
      ‖mdDftTransform (M i) (hMT i) (ω i) k‖ < ((M i).det.natAbs : ℝ) / 2)
    {r_hat : Fin L → Fin D → ℤ} (hr_mem : ∀ i, r_hat i ∈ intParallelepiped (M i))
    (hr_max : ∀ i, ∀ k ∈ intParallelepiped (M i),
      ‖mdDftTransform (M i) (hMT i) (fun n ↦ mdDftSinusoid (M i) f n + ω i n) k‖ ≤
        ‖mdDftTransform (M i) (hMT i) (fun n ↦ mdDftSinusoid (M i) f n + ω i n) (r_hat i)‖) :
    r_hat = (fun i ↦ intRemainder (M i) f) ∧ mdCrtSolve M R r_hat = f := by
  have hM : ∀ i, (M i).det ≠ 0 := fun i ↦ by rw [← Matrix.det_transpose]; exact hMT i
  have hr_eq : r_hat = fun i ↦ intRemainder (M i) f := by
    ext i : 1
    by_contra hne
    have hlt := mdDftNoisy_argmax_eq_intRemainder (hMT i) f (hnoise i) (hr_mem i) hne
    have hle := hr_max i (intRemainder (M i) f) (intRemainder_mem_intParallelepiped (hM i) f)
    linarith
  exact ⟨hr_eq, hr_eq ▸ mdCrtSolve_intRemainder hM hR hf⟩

/-- Robust MD-CRT frequency estimation from erroneous remainders `r_hat = perturbedRem M f Δr`
when the remainder error satisfies `ν (intVecToReal (Δr i)) ≤ τ < robustnessBound ν M` and `f`
lies in `InRobustRange (M l₀) R f` for an optimal reference modulus `l₀`. -/
theorem mdDft_robust_freq_recovery {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R)
    {l₀ : Fin L} (hopt : IsOptimalRef ν M l₀) {f : Fin D → ℤ} (hrange : InRobustRange (M l₀) R f)
    {r_hat Δr : Fin L → Fin D → ℤ} (hr_eq : r_hat = perturbedRem M f Δr) {τ : ℝ}
    (herr : ∀ i, ν (intVecToReal (Δr i)) ≤ τ) (hτ : τ < robustnessBound ν M) :
    algo1FoldingVec ν M R l₀ r_hat = (fun i ↦ foldingVec (M i) f) ∧
      algo1Terms ν M R l₀ r_hat = (fun i ↦ M i *ᵥ foldingVec (M i) f) ∧
      ν (algo1Est ν M R l₀ r_hat - intVecToReal f) ≤ τ := by
  subst hr_eq
  obtain ⟨_, _, hterms, hfold, hest⟩ :=
    theo1_of_error_lt_robustnessBound hν hM hR hopt hrange herr hτ
  exact ⟨hfold, hterms, hest⟩

/-! ### Section 2: Helper lemmas for `2 × 2` sampling-matrix experiments -/

private lemma pairwise_isLeftCoprime_fin_two {Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ}
    {P Q : Matrix (Fin 2) (Fin 2) ℤ} (hPQ : Γ 0 * P + Γ 1 * Q = 1) :
    (Γ 0).IsLeftCoprime (Γ 1) ∧ Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j) := by
  have h01 : (Γ 0).IsLeftCoprime (Γ 1) := Matrix.isLeftCoprime_iff_bezout.mpr ⟨P, Q, hPQ⟩
  refine ⟨h01, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact h01 | exact h01.symm

private lemma isLcrmFamily_fin_two_of_bezout
    {M : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ} {R P Q U V : Matrix (Fin 2) (Fin 2) ℤ}
    (hM0 : (M 0).det ≠ 0) (hP : P.det ≠ 0) (hMP : M 0 * P = R) (hNQ : M 1 * Q = R)
    (hUV : U * P + V * Q = 1) :
    (M 0).IsLcrm (M 1) R ∧ Matrix.IsLcrmFamily M R := by
  have hcop : P.IsRightCoprime Q := Matrix.isRightCoprime_iff_bezout.mpr ⟨U, V, hUV⟩
  have hlcrm : (M 0).IsLcrm (M 1) R :=
    hMP ▸ Matrix.isLcrm_mul_of_isRightCoprime hM0 hP hcop (hMP.trans hNQ.symm)
  rcases Matrix.isLcrm_iff.mp hlcrm with ⟨hRM0, hRM1, hmin⟩
  rcases Matrix.isRightMultiple_iff.mp hRM0 with ⟨hRdet, hR0⟩
  rcases Matrix.isRightMultiple_iff.mp hRM1 with ⟨_, hR1⟩
  refine ⟨hlcrm, Matrix.isLcrmFamily_iff.mpr ⟨hRdet, fun k ↦ ?_, fun C hC hCdiv ↦ ?_⟩⟩
  · fin_cases k
    · exact hR0
    · exact hR1
  · exact (Matrix.isRightMultiple_iff.mp (hmin C (Matrix.isRightMultiple_iff.mpr ⟨hC, hCdiv 0⟩)
      (Matrix.isRightMultiple_iff.mpr ⟨hC, hCdiv 1⟩))).2

private lemma latticeMinDist_intMatToReal_fin_two_of_gauss_reduced
    {M U : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) (hU : IsUnit U.det)
    {b₁Sq b₂Sq twoIP : ℕ}
    (hb₁ : (M * U) 0 0 ^ 2 + (M * U) 1 0 ^ 2 = (b₁Sq : ℤ))
    (hb₂ : (M * U) 0 1 ^ 2 + (M * U) 1 1 ^ 2 = (b₂Sq : ℤ))
    (hip : 2 * |(M * U) 0 0 * (M * U) 0 1 + (M * U) 1 0 * (M * U) 1 1| = (twoIP : ℤ))
    (h12 : b₁Sq ≤ b₂Sq) (hred : twoIP ≤ b₁Sq) :
    latticeMinDist (l2Seminorm 2) (intMatToReal M) = Real.sqrt (b₁Sq : ℝ) := by
  let A := intMatToReal M * intMatToReal U
  have hA : A = intMatToReal (M * U) := (intMatToReal_mul M U).symm
  have hcol0 : l2Seminorm 2 (A.col 0) = Real.sqrt (b₁Sq : ℝ) := by
    rw [hA, l2Seminorm_apply, Fin.sum_univ_two]
    simp only [Matrix.col_apply, intMatToReal_apply]
    congr 1; exact_mod_cast hb₁
  have hcol1 : l2Seminorm 2 (A.col 1) = Real.sqrt (b₂Sq : ℝ) := by
    rw [hA, l2Seminorm_apply, Fin.sum_univ_two]
    simp only [Matrix.col_apply, intMatToReal_apply]
    congr 1; exact_mod_cast hb₂
  have h12' : l2Seminorm 2 (A.col 0) ≤ l2Seminorm 2 (A.col 1) := by
    rw [hcol0, hcol1]; exact Real.sqrt_le_sqrt (by exact_mod_cast h12)
  have hip' : 2 * |A.col 0 0 * A.col 1 0 + A.col 0 1 * A.col 1 1| = (twoIP : ℝ) := by
    rw [hA]; simp only [Matrix.col_apply, intMatToReal_apply]; exact_mod_cast hip
  have hred' : 2 * |A.col 0 0 * A.col 1 0 + A.col 0 1 * A.col 1 1| ≤
      l2Seminorm 2 (A.col 0) ^ 2 := by
    rw [hip', hcol0, Real.sq_sqrt (Nat.cast_nonneg _)]; exact_mod_cast hred
  exact (latticeMinDist_l2_fin_two_of_gauss_reduced
    (intMatToReal_det_ne_zero_iff.mpr hM) hU h12' hred').trans hcol0

private lemma mem_intParallelepiped_of_mulVec_smul {D : ℕ} {K : Matrix (Fin D) (Fin D) ℤ}
    {v n : Fin D → ℤ} {d : ℤ} (hd : 0 < d) (hn : ∀ i, 0 ≤ n i ∧ n i < d)
    (hmul : K *ᵥ n = d • v) : v ∈ intParallelepiped K := by
  rw [mem_intParallelepiped_iff_exists]
  refine ⟨fun i ↦ (n i : ℝ) / (d : ℝ), fun i ↦ ?_, ?_⟩
  · have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h0 : (0 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast (hn i).1
    have h1 : (n i : ℝ) < (d : ℝ) := by exact_mod_cast (hn i).2
    exact ⟨div_nonneg h0 hdR.le, (div_lt_one hdR).mpr h1⟩
  · have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
    have hreal : intMatToReal K *ᵥ intVecToReal n = (d : ℝ) • intVecToReal v := by
      rw [intMatToReal_mulVec_intVecToReal, hmul, intVecToReal_smul]
    calc intMatToReal K *ᵥ (fun i ↦ (n i : ℝ) / (d : ℝ))
        = intMatToReal K *ᵥ ((d : ℝ)⁻¹ • intVecToReal n) := by
            congr 1; ext i; simp [div_eq_inv_mul]
      _ = (d : ℝ)⁻¹ • (intMatToReal K *ᵥ intVecToReal n) := Matrix.mulVec_smul _ _ _
      _ = intVecToReal v := by rw [hreal, smul_smul, inv_mul_cancel₀ hdR, one_smul]

private lemma inRobustRange_of_witness {D : ℕ} {M_ref R K : Matrix (Fin D) (Fin D) ℤ}
    (hM : M_ref.det ≠ 0) (hR : R = M_ref * K) {m n r n_r n_k : Fin D → ℤ} {d_r d_k : ℤ}
    (hd_r : 0 < d_r) (hn_r : ∀ i, 0 ≤ n_r i ∧ n_r i < d_r) (hmul_r : M_ref *ᵥ n_r = d_r • r)
    (hd_k : 0 < d_k) (hn_k : ∀ i, 0 ≤ n_k i ∧ n_k i < d_k) (hmul_k : K *ᵥ n_k = d_k • n)
    (hm : m = M_ref *ᵥ n + r) : InRobustRange M_ref R m := by
  have hr_mem : r ∈ intParallelepiped M_ref := mem_intParallelepiped_of_mulVec_smul hd_r hn_r hmul_r
  have hn_mem : n ∈ intParallelepiped K := mem_intParallelepiped_of_mulVec_smul hd_k hn_k hmul_k
  have hfold : foldingVec M_ref m = n :=
    (eq_foldingVec_and_intRemainder_of_mem hM hr_mem hm).1.symm
  exact (inRobustRange_iff_foldingVec_mem hM hR m).mpr (hfold ▸ hn_mem)

/-! ### Section 3: Section 6 sub-Nyquist sampling-matrix experiments -/

/-- First sub-Nyquist frequency-estimation experiment: non-commuting left-coprime matrices
`Γ 0, Γ 1` with shared LCRM `R_Γ` and two scaled base matrices `M_a` and `M_b = (2 : ℤ) • M_a`
yielding `robustnessBound` values `√1808 / 4` and `√7232 / 4 = 2 * (√1808 / 4)`, common robust
dynamic range membership for `f = ![443, 388]`, and strict sub-Nyquist sampling density
reductions. -/
theorem sec6_subnyquist_two_base_witness :
    let Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![Matrix.of ![![2, 1], ![1, 2]], Matrix.of ![![2, 2], ![1, 3]]]
    let R_Γ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![4, -10], ![8, -17]]
    let M_a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![48, 20], ![8, 40]]
    let M_b : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![96, 40], ![16, 80]]
    let M₁ := specialModuli M_a Γ
    let M₂ := specialModuli M_b Γ
    let R_a := M_a * R_Γ
    let R_b := M_b * R_Γ
    let f : Fin 2 → ℤ := ![443, 388]
    ¬ Commute (Γ 0) (Γ 1) ∧ (Γ 0).IsLeftCoprime (Γ 1) ∧ (Γ 0).IsLcrm (Γ 1) R_Γ ∧
      M_b = (2 : ℤ) • M_a ∧
      (M₁ 0).IsGcld (M₁ 1) M_a ∧ (M₂ 0).IsGcld (M₂ 1) M_b ∧
      Matrix.IsLcrmFamily M₁ R_a ∧ Matrix.IsLcrmFamily M₂ R_b ∧
      latticeMinDist (l2Seminorm 2) (intMatToReal M_a) = Real.sqrt 1808 ∧
      robustnessBound (l2Seminorm 2) M₁ = Real.sqrt 1808 / 4 ∧
      latticeMinDist (l2Seminorm 2) (intMatToReal M_b) = Real.sqrt 7232 ∧
      robustnessBound (l2Seminorm 2) M₂ = Real.sqrt 7232 / 4 ∧
      robustnessBound (l2Seminorm 2) M₂ = 2 * robustnessBound (l2Seminorm 2) M₁ ∧
      IsOptimalRef (l2Seminorm 2) M₁ 0 ∧ IsOptimalRef (l2Seminorm 2) M₂ 0 ∧
      InRobustRange (M₁ 0) R_a f ∧ InRobustRange (M₂ 0) R_b f ∧
      (∀ i, (M₁ i).det.natAbs < R_a.det.natAbs) ∧
      (∀ i, (M₂ i).det.natAbs < R_b.det.natAbs) := by
  intro Γ R_Γ M_a M_b M₁ M₂ R_a R_b f
  have hnc : ¬ Commute (Γ 0) (Γ 1) := fun h ↦ by
    have h00 := congr_fun₂ h.eq 0 0; revert h00; decide
  obtain ⟨hcop01, hcop⟩ := pairwise_isLeftCoprime_fin_two (Γ := Γ)
    (P := Matrix.of ![![0, 0], ![-3, 2]]) (Q := Matrix.of ![![0, 0], ![2, -1]]) (by decide)
  let P_Γ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![4, -8]]
  let Q_Γ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 1], ![3, -6]]
  let U_Γ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 0], ![-1, 0]]
  let V_Γ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 0], ![0, 0]]
  have hΓ0_P : Γ 0 * P_Γ = R_Γ := by decide
  obtain ⟨hΓ_lcrm, hΓ_fam⟩ := isLcrmFamily_fin_two_of_bezout (M := Γ) (R := R_Γ)
    (P := P_Γ) (Q := Q_Γ) (U := U_Γ) (V := V_Γ)
    (by decide) (by decide) hΓ0_P (by decide) (by decide)
  have hMb_eq : M_b = (2 : ℤ) • M_a := by decide
  have hMa_det : M_a.det ≠ 0 := by decide
  have hMb_det : M_b.det ≠ 0 := by decide
  have hgcld₁ : (M₁ 0).IsGcld (M₁ 1) M_a := by
    simp only [M₁, specialModuli_apply]
    exact Matrix.isGcld_mul_left_of_isLeftCoprime M_a hcop01
  have hgcld₂ : (M₂ 0).IsGcld (M₂ 1) M_b := by
    simp only [M₂, specialModuli_apply]
    exact Matrix.isGcld_mul_left_of_isLeftCoprime M_b hcop01
  have hLcrm₁ : Matrix.IsLcrmFamily M₁ R_a := by
    rw [show M₁ = fun i ↦ M_a * Γ i from specialModuli_def M_a Γ]
    exact (Matrix.isLcrmFamily_mul_left_iff hMa_det).mpr hΓ_fam
  have hLcrm₂ : Matrix.IsLcrmFamily M₂ R_b := by
    rw [show M₂ = fun i ↦ M_b * Γ i from specialModuli_def M_b Γ]
    exact (Matrix.isLcrmFamily_mul_left_iff hMb_det).mpr hΓ_fam
  let U₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-1, 1]]
  have hU₁ : IsUnit U₁.det := by rw [show U₁.det = 1 by decide]; exact isUnit_one
  have hmin_a : latticeMinDist (l2Seminorm 2) (intMatToReal M_a) = Real.sqrt 1808 :=
    latticeMinDist_intMatToReal_fin_two_of_gauss_reduced hMa_det hU₁
      (b₁Sq := 1808) (b₂Sq := 2000) (twoIP := 1440)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmin_b : latticeMinDist (l2Seminorm 2) (intMatToReal M_b) = Real.sqrt 7232 :=
    latticeMinDist_intMatToReal_fin_two_of_gauss_reduced hMb_det hU₁
      (b₁Sq := 7232) (b₂Sq := 8000) (twoIP := 5760)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, hopt₁, hrob₁⟩ :=
    specialModuli_refMinDist_and_optimalRef (l2Seminorm 2) M_a hcop (by decide)
  obtain ⟨_, _, hopt₂, hrob₂⟩ :=
    specialModuli_refMinDist_and_optimalRef (l2Seminorm 2) M_b hcop (by decide)
  have hrob₁_eq : robustnessBound (l2Seminorm 2) M₁ = Real.sqrt 1808 / 4 := by
    rw [hrob₁, hmin_a]
  have hrob₂_eq : robustnessBound (l2Seminorm 2) M₂ = Real.sqrt 7232 / 4 := by
    rw [hrob₂, hmin_b]
  have hrob_scale : robustnessBound (l2Seminorm 2) M₂ = 2 * robustnessBound (l2Seminorm 2) M₁ := by
    rw [hrob₁_eq, hrob₂_eq]
    have hsq : Real.sqrt 7232 = 2 * Real.sqrt 1808 := by
      rw [show (7232 : ℝ) = (2 : ℝ) ^ 2 * 1808 by norm_num, Real.sqrt_mul (sq_nonneg 2),
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; ring
  have hrange₁ : InRobustRange (M₁ 0) R_a f := by
    have hR₁ : R_a = M₁ 0 * P_Γ := by
      simp only [M₁, specialModuli_apply, R_a, Matrix.mul_assoc, hΓ0_P]
    exact inRobustRange_of_witness (by simp only [M₁, specialModuli_apply]; decide) hR₁
      (n := ![0, 3]) (r := ![179, 124]) (n_r := ![121, 109]) (n_k := ![3, 0]) (d_r := 132)
      (d_k := 4) (by decide) (fun i ↦ by fin_cases i <;> decide)
      (by simp only [M₁, specialModuli_apply]; decide) (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide)
      (by simp only [M₁, specialModuli_apply]; decide)
  have hrange₂ : InRobustRange (M₂ 0) R_b f := by
    have hR₂ : R_b = M₂ 0 * P_Γ := by
      simp only [M₂, specialModuli_apply, R_b, Matrix.mul_assoc, hΓ0_P]
    exact inRobustRange_of_witness (by simp only [M₂, specialModuli_apply]; decide) hR₂
      (n := ![0, 1]) (r := ![267, 212]) (n_r := ![121, 241]) (n_k := ![1, 0]) (d_r := 264)
      (d_k := 4) (by decide) (fun i ↦ by fin_cases i <;> decide)
      (by simp only [M₂, specialModuli_apply]; decide) (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide)
      (by simp only [M₂, specialModuli_apply]; decide)
  have hsub₁ : ∀ i, (M₁ i).det.natAbs < R_a.det.natAbs := fun i ↦ by
    simp only [M₁, specialModuli_apply]; fin_cases i <;> decide
  have hsub₂ : ∀ i, (M₂ i).det.natAbs < R_b.det.natAbs := fun i ↦ by
    simp only [M₂, specialModuli_apply]; fin_cases i <;> decide
  exact ⟨hnc, hcop01, hΓ_lcrm, hMb_eq, hgcld₁, hgcld₂, hLcrm₁, hLcrm₂, hmin_a, hrob₁_eq, hmin_b,
    hrob₂_eq, hrob_scale, hopt₁ 0, hopt₂ 0, hrange₁, hrange₂, hsub₁, hsub₂⟩

/-- Second sub-Nyquist frequency-estimation experiment comparing Strategy I and Strategy II over
a shared LCRM `R` (`|det R| = 331200`): both `Γ_I` and `Γ_II` are non-commuting and left-coprime,
Strategy I attains three times the robustness bound of Strategy II (`√9000 / 4` vs. `√1000 / 4`),
Strategy II achieves strictly lower sub-Nyquist sampling densities
`(M₂ i).det.natAbs < (M₁ i).det.natAbs < R.det.natAbs`, and `f = ![810, 1181]` lies in
`intParallelepiped R` and both robust reconstruction ranges. -/
theorem sec6_sampling_strategy_comparison :
    let M_I : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![96, 30], ![12, 90]]
    let Γ_I : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![Matrix.of ![![1, 3], ![3, 1]], Matrix.of ![![5, 2], ![5, 3]]]
    let M_II : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![10, 32], ![30, 4]]
    let Γ_II : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![Matrix.of ![![7, 5], ![5, 7]], Matrix.of ![![5, 1], ![5, 4]]]
    let R : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-4782, 5712], ![-6894, 8304]]
    let f : Fin 2 → ℤ := ![810, 1181]
    let M₁ := specialModuli M_I Γ_I
    let M₂ := specialModuli M_II Γ_II
    ¬ Commute (Γ_I 0) (Γ_I 1) ∧ (Γ_I 0).IsLeftCoprime (Γ_I 1) ∧
      ¬ Commute (Γ_II 0) (Γ_II 1) ∧ (Γ_II 0).IsLeftCoprime (Γ_II 1) ∧
      (M₁ 0).IsGcld (M₁ 1) M_I ∧ (M₂ 0).IsGcld (M₂ 1) M_II ∧
      Matrix.IsLcrmFamily M₁ R ∧ Matrix.IsLcrmFamily M₂ R ∧
      robustnessBound (l2Seminorm 2) M₁ = Real.sqrt 9000 / 4 ∧
      robustnessBound (l2Seminorm 2) M₂ = Real.sqrt 1000 / 4 ∧
      robustnessBound (l2Seminorm 2) M₂ < robustnessBound (l2Seminorm 2) M₁ ∧
      robustnessBound (l2Seminorm 2) M₁ = 3 * robustnessBound (l2Seminorm 2) M₂ ∧
      IsOptimalRef (l2Seminorm 2) M₁ 0 ∧ IsOptimalRef (l2Seminorm 2) M₂ 0 ∧
      (∀ i, (M₂ i).det.natAbs < (M₁ i).det.natAbs) ∧
      (∀ i, (M₁ i).det.natAbs < R.det.natAbs) ∧
      R.det.natAbs = 331200 ∧
      f ∈ intParallelepiped R ∧ InRobustRange (M₁ 0) R f ∧ InRobustRange (M₂ 0) R f := by
  intro M_I Γ_I M_II Γ_II R f M₁ M₂
  have hnc₁ : ¬ Commute (Γ_I 0) (Γ_I 1) := fun h ↦ by
    have h00 := congr_fun₂ h.eq 0 0; revert h00; decide
  have hnc₂ : ¬ Commute (Γ_II 0) (Γ_II 1) := fun h ↦ by
    have h00 := congr_fun₂ h.eq 0 0; revert h00; decide
  obtain ⟨hcopI_01, hcopI⟩ := pairwise_isLeftCoprime_fin_two (Γ := Γ_I)
    (P := Matrix.of ![![-8, 3], ![-3, 1]]) (Q := Matrix.of ![![0, 0], ![9, -3]]) (by decide)
  obtain ⟨hcopII_01, hcopII⟩ := pairwise_isLeftCoprime_fin_two (Γ := Γ_II)
    (P := Matrix.of ![![16, -4], ![-28, 7]]) (Q := Matrix.of ![![0, 0], ![29, -7]]) (by decide)
  have hgcld₁ : (M₁ 0).IsGcld (M₁ 1) M_I := by
    simp only [M₁, specialModuli_apply]
    exact Matrix.isGcld_mul_left_of_isLeftCoprime M_I hcopI_01
  have hgcld₂ : (M₂ 0).IsGcld (M₂ 1) M_II := by
    simp only [M₂, specialModuli_apply]
    exact Matrix.isGcld_mul_left_of_isLeftCoprime M_II hcopII_01
  let P_I : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-24, 29], ![-1, 1]]
  let Q_I : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![13, -16], ![-46, 56]]
  let U_I_bez : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -8], ![0, -7]]
  let V_I_bez : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![3, 1], ![3, 1]]
  have hM₁_P : M₁ 0 * P_I = R := by
    simp only [M₁, specialModuli_apply]; decide
  have hM₁_Q : M₁ 1 * Q_I = R := by
    simp only [M₁, specialModuli_apply]; decide
  obtain ⟨_, hLcrm₁⟩ := isLcrmFamily_fin_two_of_bezout (M := M₁) (R := R)
    (P := P_I) (Q := Q_I) (U := U_I_bez) (V := V_I_bez)
    (by simp only [M₁, specialModuli_apply]; decide) (by decide) hM₁_P hM₁_Q (by decide)
  let P_II : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-47, 57], ![22, -27]]
  let Q_II : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-53, 64], ![46, -56]]
  let U_II_bez : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-5, -15], ![-1, -6]]
  let V_II_bez : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![6, 9], ![1, 3]]
  have hM₂_P : M₂ 0 * P_II = R := by
    simp only [M₂, specialModuli_apply]; decide
  have hM₂_Q : M₂ 1 * Q_II = R := by
    simp only [M₂, specialModuli_apply]; decide
  obtain ⟨_, hLcrm₂⟩ := isLcrmFamily_fin_two_of_bezout (M := M₂) (R := R)
    (P := P_II) (Q := Q_II) (U := U_II_bez) (V := V_II_bez)
    (by simp only [M₂, specialModuli_apply]; decide) (by decide) hM₂_P hM₂_Q (by decide)
  let U_I : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
  have hU_I : IsUnit U_I.det := by
    rw [show U_I.det = -1 by decide]; exact isUnit_one.neg
  have hmin_I : latticeMinDist (l2Seminorm 2) (intMatToReal M_I) = Real.sqrt 9000 :=
    latticeMinDist_intMatToReal_fin_two_of_gauss_reduced (by decide) hU_I
      (b₁Sq := 9000) (b₂Sq := 9360) (twoIP := 7920)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmin_II : latticeMinDist (l2Seminorm 2) (intMatToReal M_II) = Real.sqrt 1000 :=
    latticeMinDist_intMatToReal_fin_two_of_gauss_reduced (by decide) (U := 1) isUnit_one
      (b₁Sq := 1000) (b₂Sq := 1040) (twoIP := 880)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, hopt₁, hrob₁⟩ :=
    specialModuli_refMinDist_and_optimalRef (l2Seminorm 2) M_I hcopI (by decide)
  obtain ⟨_, _, hopt₂, hrob₂⟩ :=
    specialModuli_refMinDist_and_optimalRef (l2Seminorm 2) M_II hcopII (by decide)
  have hrob₁_eq : robustnessBound (l2Seminorm 2) M₁ = Real.sqrt 9000 / 4 := by
    rw [hrob₁, hmin_I]
  have hrob₂_eq : robustnessBound (l2Seminorm 2) M₂ = Real.sqrt 1000 / 4 := by
    rw [hrob₂, hmin_II]
  have hrob_ratio : robustnessBound (l2Seminorm 2) M₁ = 3 * robustnessBound (l2Seminorm 2) M₂ := by
    rw [hrob₁_eq, hrob₂_eq]
    have hsq : Real.sqrt 9000 = 3 * Real.sqrt 1000 := by
      rw [show (9000 : ℝ) = (3 : ℝ) ^ 2 * 1000 by norm_num, Real.sqrt_mul (sq_nonneg 3),
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; ring
  have hrob_lt : robustnessBound (l2Seminorm 2) M₂ < robustnessBound (l2Seminorm 2) M₁ := by
    rw [hrob_ratio]
    have hpos : 0 < robustnessBound (l2Seminorm 2) M₂ := by
      rw [hrob₂_eq]; positivity
    linarith
  have hdens₁₂ : ∀ i, (M₂ i).det.natAbs < (M₁ i).det.natAbs := fun i ↦ by
    simp only [M₁, M₂, specialModuli_apply]; fin_cases i <;> decide
  have hdens₁R : ∀ i, (M₁ i).det.natAbs < R.det.natAbs := fun i ↦ by
    simp only [M₁, specialModuli_apply]; fin_cases i <;> decide
  have hRdet : R.det.natAbs = 331200 := by decide
  have hf_in_R : f ∈ intParallelepiped R :=
    mem_intParallelepiped_of_mulVec_smul (n := ![3272, 10567]) (d := 55200) (by decide)
      (fun i ↦ by fin_cases i <;> decide)
      (by ext i; fin_cases i <;> simp [R, f, Matrix.mulVec, dotProduct])
  have hrange₁ : InRobustRange (M₁ 0) R f :=
    inRobustRange_of_witness (by simp only [M₁, specialModuli_apply]; decide) hM₁_P.symm
      (n := ![4, 0]) (r := ![66, 53]) (n_r := ![1423, 1459]) (n_k := ![4, 4]) (d_r := 11040)
      (d_k := 5) (by decide) (fun i ↦ by fin_cases i <;> decide)
      (by ext i; fin_cases i <;>
        simp [M₁, M_I, Γ_I, specialModuli_apply, Matrix.mulVec, dotProduct])
      (by decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
      (by simp only [M₁, specialModuli_apply]; decide)
  have hrange₂ : InRobustRange (M₂ 0) R f :=
    inRobustRange_of_witness (by simp only [M₂, specialModuli_apply]; decide) hM₂_P.symm
      (n := ![8, -4]) (r := ![66, 53]) (n_r := ![1387, 1495]) (n_k := ![4, 4]) (d_r := 11040)
      (d_k := 5) (by decide) (fun i ↦ by fin_cases i <;> decide)
      (by ext i; fin_cases i <;>
        simp [M₂, M_II, Γ_II, specialModuli_apply, Matrix.mulVec, dotProduct])
      (by decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
      (by simp only [M₂, specialModuli_apply]; decide)
  exact ⟨hnc₁, hcopI_01, hnc₂, hcopII_01, hgcld₁, hgcld₂, hLcrm₁, hLcrm₂, hrob₁_eq, hrob₂_eq,
    hrob_lt, hrob_ratio, hopt₁ 0, hopt₂ 0, hdens₁₂, hdens₁R, hRdet, hf_in_R, hrange₁, hrange₂⟩

end Papers.arxiv_2311_11804
