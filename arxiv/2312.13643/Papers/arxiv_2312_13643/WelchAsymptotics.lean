module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lachlan C. Astfalck, Adam M. Sykulski,
   Edward J. Cripps, "Debiasing Welch's Method for Spectral Density Estimation",
   arXiv:2312.13643 (v1), https://arxiv.org/abs/2312.13643. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13643.WelchVariance
public import PaperLib.Statistics.TimeSeries.MixingCLT

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Welch's Spectral Density Estimator: Asymptotic Convergence, Distribution, and Fejér Bias

Asymptotic convergence, variance proportionality, nondegenerate Gaussian limit refutation,
centered CLT, and Fejér bias bounds (`arXiv:2312.13643v1`), proved under standard Lean axioms.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_13643

/-! ### Bounded-variation taper kernel bounds and Abel summation by parts -/
section BoundedVarTaperBounds

private lemma norm_exp_neg_I_mul_int (ω : ℝ) (x : ℤ) (Δ : ℝ) :
    ‖Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ) * (Δ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (ω : ℂ) * (x : ℂ) * (Δ : ℂ) = ((-(ω * (x : ℝ) * Δ) : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by
    norm_num, Real.rpow_neg_one]
private lemma tendsto_zero_of_eventually_le_div {f : ℕ → ℝ} (c : ℝ) (hnn : ∀ n, 0 ≤ f n)
    (hle : ∀ᶠ n : ℕ in atTop, f n ≤ c / (n : ℝ)) : Tendsto f atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c) (.of_forall hnn) hle
private lemma sum_le_tsum_of_injOn {α β : Type*} (s : Finset α) (f : α → β) (g : β → ℝ)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) (hnn : ∀ b, 0 ≤ g b) (hg : Summable g) :
    ∑ a ∈ s, g (f a) ≤ ∑' b : β, g b := by
  classical exact (sum_image hinj).symm.trans_le (hg.sum_le_tsum (s.image f) fun b _ ↦ hnn b)
private lemma sum_shift_abs_diff_le {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv) {L : ℕ} (k m : ℕ) (hm : m + k ≤ L - 1) :
    ∑ t ∈ range m, |h L (t + k + 1) - h L (t + k)| ≤ C_tv / Real.sqrt (L : ℝ) := by
  rw [← sum_image (f := fun s ↦ |h L (s + 1) - h L s|) (g := (· + k))
    fun _ _ _ _ heq ↦ by dsimp at heq; omega]
  refine (sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun _ _ _ ↦ abs_nonneg _).trans
    ((isBoundedVarTaperFamily_iff.mp hh).2.2.2.2 L)
  rcases mem_image.mp hs with ⟨t, ht, rfl⟩
  exact mem_range.mpr (by have := mem_range.mp ht; omega)
private lemma sum_range_sum_range_eq_sum_Icc (L : ℕ) (Φ : ℕ → ℕ → ℂ) :
    ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, Φ t₁ t₂ = ∑ u ∈ Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1),
      ∑ t ∈ range (L - u.natAbs), if 0 ≤ u then Φ (t + u.natAbs) t else Φ t (t + u.natAbs) := by
  have hmaps : ∀ p ∈ range L ×ˢ range L,
      (p.1 : ℤ) - p.2 ∈ Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1) := fun p hp ↦ by
    simp only [mem_product, mem_range] at hp; simp only [mem_Icc]; omega
  have hmf (u : ℤ) (p : ℕ × ℕ) : p ∈ (range L ×ˢ range L).filter (fun p ↦ (p.1 : ℤ) - p.2 = u) ↔
      p.1 < L ∧ p.2 < L ∧ (p.1 : ℤ) - p.2 = u := by
    simp only [mem_filter, mem_product, mem_range, and_assoc]
  rw [← sum_product', ← sum_fiberwise_of_maps_to hmaps]; refine sum_congr rfl fun u _ ↦ ?_
  rcases le_or_gt 0 u with hu | hu
  · refine sum_bij (fun p _ ↦ p.2) (fun p hp ↦ mem_range.mpr (by rw [hmf] at hp; omega))
      (fun _ hp₁ _ hp₂ h ↦ Prod.ext (by rw [hmf] at hp₁ hp₂; omega) h) (fun t ht ↦
        ⟨(t + u.natAbs, t), (hmf _ _).mpr (by rw [mem_range] at ht; omega), rfl⟩)
      (fun p hp ↦ by rw [hmf] at hp; simp [hu, show p.1 = p.2 + u.natAbs by omega])
  · refine sum_bij (fun p _ ↦ p.1) (fun p hp ↦ mem_range.mpr (by rw [hmf] at hp; omega))
      (fun _ hp₁ _ hp₂ h ↦ Prod.ext h (by rw [hmf] at hp₁ hp₂; omega)) (fun t ht ↦
        ⟨(t, t + u.natAbs), (hmf _ _).mpr (by rw [mem_range] at ht; omega), rfl⟩)
      (fun p hp ↦ by rw [hmf] at hp; simp [not_le.mpr hu, show p.2 = p.1 + u.natAbs by omega])
private lemma abel_summation_by_parts (m : ℕ) (a : ℕ → ℝ) (r : ℂ) :
    ∑ t ∈ range m, (a t : ℂ) * r ^ t = if m = 0 then 0 else (a (m - 1) : ℂ) *
      (∑ j ∈ range m, r ^ j) - ∑ t ∈ range (m - 1), ((a (t + 1) - a t : ℝ) : ℂ) *
        (∑ j ∈ range (t + 1), r ^ j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | n; · simp
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      at ih ⊢
    rw [sum_range_succ, ih, sum_range_succ (fun t ↦ ((a (t + 1) - a t : ℝ) : ℂ) *
      ∑ j ∈ range (t + 1), r ^ j) n, show r ^ (n + 1) = (∑ j ∈ range (n + 2), r ^ j) -
        ∑ j ∈ range (n + 1), r ^ j by rw [sum_range_succ]; ring]; push_cast; ring
private lemma norm_geom_sum_exp_le {ω Δ : ℝ} (hsin : Real.sin (ω * Δ) ≠ 0) (k : ℕ) :
    ‖∑ j ∈ range k, Complex.exp (-Complex.I * ((2 * (ω * Δ) : ℝ) : ℂ)) ^ j‖ ≤
      1 / |Real.sin (ω * Δ)| := by
  have hsin_pos : 0 < |Real.sin (ω * Δ)| := abs_pos.mpr hsin
  let r : ℂ := Complex.exp (-Complex.I * ((2 * (ω * Δ) : ℝ) : ℂ))
  have hr_sub : ‖r - 1‖ = 2 * |Real.sin (ω * Δ)| := by
    suffices ‖r - 1‖ ^ 2 = (2 * |Real.sin (ω * Δ)|) ^ 2 by
      nlinarith [norm_nonneg (r - 1), hsin_pos]
    dsimp only [r]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, show -Complex.I *
      ((2 * (ω * Δ) : ℝ) : ℂ) = ((-(2 * (ω * Δ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      mul_pow, sq_abs]
    have h1 := Real.sin_sq_add_cos_sq (2 * (ω * Δ))
    rw [Real.cos_two_mul] at h1 ⊢; nlinarith [Real.sin_sq_add_cos_sq (ω * Δ)]
  have hr_norm : ‖r ^ k‖ = 1 := by
    rw [norm_pow, show r = Complex.exp (((-(2 * (ω * Δ)) : ℝ) : ℂ) * Complex.I) by
      dsimp only [r]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hmul := congrArg norm (geom_sum_mul r k); rw [norm_mul, hr_sub] at hmul
  rw [le_div_iff₀ hsin_pos]; linarith [(norm_sub_le (r ^ k) 1).trans (by rw [hr_norm, norm_one])]
/-- Taper overlap autocorrelation $\sum_{t=0}^{L - k - 1} h_{t + k} h_t$ at lag $k$. -/
noncomputable def taperOverlapCorr (L k : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range (L - k), h (t + k) * h t
/-- Definitional equality for `taperOverlapCorr`. -/
lemma taperOverlapCorr_def (L k : ℕ) :
    taperOverlapCorr L k = fun h : ℕ → ℝ ↦ ∑ t ∈ range (L - k), h (t + k) * h t := by rfl
/-- Pointwise evaluation of `taperOverlapCorr`. -/
@[simp, grind =] lemma taperOverlapCorr_apply (L k : ℕ) (h : ℕ → ℝ) :
    taperOverlapCorr L k h = ∑ t ∈ range (L - k), h (t + k) * h t := by rfl
/-- At lag $0$, `taperOverlapCorr` equals $1$ for any unit data taper. -/
theorem taperOverlapCorr_zero_of_isUnitTaper {L : ℕ} {h : ℕ → ℝ} (hh : IsUnitTaper L h) :
    taperOverlapCorr L 0 h = 1 := by
  simpa [taperOverlapCorr_apply, sq] using isUnitTaper_iff.mp hh
/-- For the uniform taper with $L > 0$, `taperOverlapCorr` equals $\max(0, 1 - k / L)$. -/
theorem taperOverlapCorr_uniformTaper {L : ℕ} (hL : 0 < L) (k : ℕ) :
    taperOverlapCorr L k (uniformTaper L) = max 0 (1 - (k : ℝ) / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [taperOverlapCorr_apply]; simp only [uniformTaper_apply, show (Real.sqrt (L : ℝ))⁻¹ *
    (Real.sqrt (L : ℝ))⁻¹ = (L : ℝ)⁻¹ by rw [← mul_inv, Real.mul_self_sqrt hL_pos.le],
    sum_const, card_range, nsmul_eq_mul]
  rcases le_or_gt k L with hk | hk
  · rw [Nat.cast_sub hk, sub_mul, mul_inv_cancel₀ hL_pos.ne', ← div_eq_mul_inv, eq_comm,
      max_eq_right (sub_nonneg.mpr ((div_le_one hL_pos).mpr (Nat.cast_le.mpr hk)))]
  · rw [Nat.sub_eq_zero_of_le hk.le, Nat.cast_zero, zero_mul, eq_comm,
      max_eq_left (sub_nonpos.mpr ((one_le_div hL_pos).mpr (Nat.cast_le.mpr hk.le)))]
private lemma abs_taperOverlapCorr_le_one {L : ℕ} {g : ℕ → ℝ} (hg : IsUnitTaper L g) (k : ℕ) :
    |taperOverlapCorr L k g| ≤ 1 := by
  have hsub (k' : ℕ) (hk' : ∀ t ∈ range (L - k), t + k' < L) :
      ∑ t ∈ range (L - k), g (t + k') ^ 2 ≤ 1 := by
    rw [← sum_image (f := fun s ↦ g s ^ 2) (g := (· + k')) fun _ _ _ _ h ↦ by dsimp at h; omega]
    refine (sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun _ _ _ ↦ sq_nonneg _).trans_eq
      (isUnitTaper_iff.mp hg)
    rcases mem_image.mp hs with ⟨t, ht, rfl⟩; exact mem_range.mpr (hk' t ht)
  have hsum : ∑ t ∈ range (L - k), |g (t + k) * g t| ≤
      ∑ t ∈ range (L - k), (g (t + k) ^ 2 + g t ^ 2) / 2 := sum_le_sum fun t _ ↦ by
    rw [abs_mul, ← sq_abs (g (t + k)), ← sq_abs (g t)]
    nlinarith [sq_nonneg (|g (t + k)| - |g t|)]
  rw [taperOverlapCorr_apply]
  refine (abs_sum_le_sum_abs _ _).trans (hsum.trans ?_); rw [← sum_div, sum_add_distrib]
  linarith [hsub k fun t ht ↦ by have := mem_range.mp ht; omega,
    (by simpa only [add_zero] using hsub 0 fun t ht ↦ by have := mem_range.mp ht; omega :
      ∑ t ∈ range (L - k), g t ^ 2 ≤ 1)]
/-- Bounded-variation $O(1/L)$ bound on `blockCompCovDFT` via Abel summation by parts. -/
theorem norm_blockCompCovDFT_boundedVar_le {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv) {Δ : ℝ} (hΔ : 0 ≤ Δ) {L : ℕ} (hL : 0 < L)
    (S : ℕ) (d : ℤ) {γ : ℤ → ℝ} (hγ : Summable (fun τ : ℤ ↦ |γ τ|)) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) : ‖blockCompCovDFT Δ L S d (h L) γ ω‖ ≤
      (((C_sup ^ 2 + 2 * C_sup * C_tv) * (Δ / |Real.sin (ω * Δ)|)) * ∑' τ : ℤ, |γ τ|) /
        (L : ℝ) := by
  rcases isBoundedVarTaperFamily_iff.mp hh with ⟨hCsup_nn, hCtv_nn, _, hh_sup, _⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let r : ℂ := Complex.exp (-Complex.I * ((2 * (ω * Δ) : ℝ) : ℂ))
  let E (u : ℤ) : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (u.natAbs : ℂ) * (Δ : ℂ))
  let inner (u : ℤ) : ℂ :=
    ∑ t ∈ range (L - u.natAbs), ((h L (t + u.natAbs) * h L t : ℝ) : ℂ) * r ^ t
  let B0 : ℝ := ((C_sup ^ 2 + 2 * C_sup * C_tv) / (L : ℝ)) * (1 / |Real.sin (ω * Δ)|)
  have hinner (u : ℤ) (hu : u ∈ Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1)) : ‖inner u‖ ≤ B0 := by
    let m := L - u.natAbs; let a : ℕ → ℝ := fun t ↦ h L (t + u.natAbs) * h L t
    change ‖∑ t ∈ range m, (a t : ℂ) * r ^ t‖ ≤ _; rw [abel_summation_by_parts]
    split_ifs with hm0; · rw [norm_zero]; positivity
    have hu_le : u.natAbs < L := by simp only [mem_Icc] at hu; omega
    have ha_end : |a (m - 1)| ≤ C_sup ^ 2 / (L : ℝ) := by
      rw [show a (m - 1) = h L (m - 1 + u.natAbs) * h L (m - 1) from rfl, abs_mul]
      exact (mul_le_mul (hh_sup L _ (by omega)) (hh_sup L _ (by omega)) (abs_nonneg _)
        (by positivity)).trans_eq (by rw [← sq, div_pow, Real.sq_sqrt hL_pos.le])
    have hdiff_sum : ∑ t ∈ range (m - 1), |a (t + 1) - a t| ≤ 2 * C_sup * C_tv / (L : ℝ) :=
      (((sum_le_sum fun t ht ↦ by
        have := mem_range.mp ht
        rw [show a (t + 1) - a t = (h L (t + u.natAbs + 1) - h L (t + u.natAbs)) * h L (t + 1) +
          h L (t + u.natAbs) * (h L (t + 1) - h L t) by dsimp [a]; rw [Nat.add_right_comm]; ring]
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, mul_add]
        exact add_le_add ((mul_le_mul_of_nonneg_left (hh_sup L _ (by omega))
          (abs_nonneg _)).trans_eq (mul_comm _ _)) (mul_le_mul_of_nonneg_right (hh_sup L _
          (by omega)) (abs_nonneg _))).trans_eq (mul_sum _ _ _).symm).trans (by
        rw [sum_add_distrib]
        exact (mul_le_mul_of_nonneg_left (add_le_add (sum_shift_abs_diff_le hh u.natAbs (m - 1)
          (by omega)) (sum_shift_abs_diff_le hh 0 (m - 1) (by omega))) (by positivity)).trans_eq
          (by rw [← two_mul, mul_div_assoc', div_mul_div_comm,
                Real.mul_self_sqrt hL_pos.le]; ring)))
    refine ((norm_sub_le _ _).trans ((add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun
        t _ ↦ ?_))).trans_eq (by rw [← sum_mul, add_mul]))).trans (mul_le_mul_of_nonneg_right
        ((add_le_add ha_end hdiff_sum).trans_eq (add_div _ _ _).symm) (by positivity)) <;>
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_geom_sum_exp_le hsin _) (abs_nonneg _)
  have hrewrite : blockCompCovDFT Δ L S d (h L) γ ω = (Δ : ℂ) *
      ∑ u ∈ Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), (γ (u - d * S) : ℂ) * E u * inner u := by
    rw [blockCompCovDFT_apply, sum_range_sum_range_eq_sum_Icc]; congr 1
    refine sum_congr rfl fun u _ ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_
    have hexp : Complex.exp (-Complex.I * (ω : ℂ) * ((((t + u.natAbs : ℕ) : ℤ) + t : ℤ) : ℂ) *
        (Δ : ℂ)) = E u * r ^ t := by
      dsimp only [E, r]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
      simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat]; ring
    split_ifs <;> [rw [show ((t + u.natAbs : ℕ) : ℤ) - t = u by omega, hexp]; rw [show (t : ℤ) -
      ((t + u.natAbs : ℕ) : ℤ) = u by omega, show (t : ℤ) + ((t + u.natAbs : ℕ) : ℤ) =
      ((t + u.natAbs : ℕ) : ℤ) + t by omega, hexp]] <;> (push_cast; ring)
  rw [hrewrite, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ]
  refine (mul_le_mul_of_nonneg_left (((norm_sum_le _ _).trans (sum_le_sum fun u hu ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖E u‖ = 1 by
      dsimp only [E]; simpa using norm_exp_neg_I_mul_int ω u.natAbs Δ, mul_one,
      mul_comm _ |γ (u - d * S)|]
    exact mul_le_mul_of_nonneg_left (hinner u hu) (abs_nonneg _))).trans ((mul_sum _
      (fun u : ℤ ↦ |γ (u - d * S)|) B0).symm.le.trans (mul_le_mul_of_nonneg_left
      (sum_le_tsum_of_injOn _ (fun u : ℤ ↦ u - d * S) (fun τ : ℤ ↦ |γ τ|) (fun _ _ _ _ heq ↦ by
        linarith) (fun _ ↦ abs_nonneg _) hγ) (by positivity)))) hΔ).trans_eq (by dsimp [B0]; ring)
/-- Uniform-taper $O(1/L)$ bound on `blockCompCovDFT` when $\sin(\omega \Delta) \ne 0$. -/
theorem norm_blockCompCovDFT_uniformTaper_le {Δ : ℝ} (hΔ : 0 ≤ Δ) {L : ℕ} (hL : 0 < L)
    (S : ℕ) (d : ℤ) {γ : ℤ → ℝ} (hγ : Summable (fun τ : ℤ ↦ |γ τ|)) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) : ‖blockCompCovDFT Δ L S d (uniformTaper L) γ ω‖ ≤
      ((Δ / |Real.sin (ω * Δ)|) * ∑' τ : ℤ, |γ τ|) / (L : ℝ) := by
  simpa using
    norm_blockCompCovDFT_boundedVar_le isBoundedVarTaperFamily_uniformTaper hΔ hL S d hγ hsin
/-- Bounded-variation $O(1/L)$ bound on `blockCumulantCov`. -/
theorem abs_blockCumulantCov_boundedVar_le {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv) (Δ : ℝ) {L : ℕ} (hL : 0 < L) (S : ℕ) (d : ℤ)
    {K : ℤ → ℤ → ℤ → ℝ} (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |K q.1 q.2.1 q.2.2|)) (ω : ℝ) :
    |blockCumulantCov Δ L S d (h L) K ω| ≤
      (Δ ^ 2 * C_sup ^ 4 * ∑' q : ℤ × ℤ × ℤ, |K q.1 q.2.1 q.2.2|) / (L : ℝ) := by
  rcases isBoundedVarTaperFamily_iff.mp hh with ⟨hCsup_nn, _, _, hh_sup, _⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let idx (t₁ : ℕ) (p : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
    ((p.1 : ℤ) - t₁, (p.2.1 : ℤ) - t₁ + d * S, (p.2.2 : ℤ) - t₁ + d * S)
  let g (t₁ t₂ t₃ t₄ : ℕ) : ℝ := h L t₁ * h L t₂ * h L t₃ * h L t₄ *
    Real.cos (ω * ((t₁ : ℝ) - t₂) * Δ) * Real.cos (ω * ((t₃ : ℝ) - t₄) * Δ) *
      K ((t₂ : ℤ) - t₁) ((t₃ : ℤ) - t₁ + d * S) ((t₄ : ℤ) - t₁ + d * S)
  let b : ℝ := C_sup / Real.sqrt (L : ℝ)
  have hpt {t : ℕ} (ht : t ∈ range L) : |h L t| ≤ b := hh_sup L _ (mem_range.mp ht)
  have hinner (t₁ : ℕ) (ht₁ : t₁ ∈ range L) :
      |∑ t₂ ∈ range L, ∑ t₃ ∈ range L, ∑ t₄ ∈ range L, g t₁ t₂ t₃ t₄| ≤
        b ^ 4 * ∑' q : ℤ × ℤ × ℤ, |K q.1 q.2.1 q.2.2| := by
    have hsum4 : |∑ t₂ ∈ range L, ∑ t₃ ∈ range L, ∑ t₄ ∈ range L, g t₁ t₂ t₃ t₄| ≤
        ∑ t₂ ∈ range L, ∑ t₃ ∈ range L, ∑ t₄ ∈ range L, b ^ 4 * |K (idx t₁ (t₂, t₃, t₄)).1
          (idx t₁ (t₂, t₃, t₄)).2.1 (idx t₁ (t₂, t₃, t₄)).2.2| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t₂ ht₂ ↦ (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun t₃ ht₃ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t₄ ht₄ ↦
          (by dsimp only [g]; simp only [abs_mul]; gcongr <;> [exact hpt ht₁; exact hpt ht₂;
            exact hpt ht₃; exact hpt ht₄; exact Real.abs_cos_le_one _;
            exact Real.abs_cos_le_one _] : |g t₁ t₂ t₃ t₄| ≤ b * b * b * b * 1 * 1 *
              |K ((t₂ : ℤ) - t₁) ((t₃ : ℤ) - t₁ + d * S) ((t₄ : ℤ) - t₁ + d * S)|).trans_eq
            (by dsimp [idx]; ring))))
    refine hsum4.trans ?_; simp_rw [← mul_sum, ← sum_product']
    exact mul_le_mul_of_nonneg_left (sum_le_tsum_of_injOn _ (idx t₁) (fun q : ℤ × ℤ × ℤ ↦
      |K q.1 q.2.1 q.2.2|) (fun x _ y _ heq ↦ by
        dsimp only [idx] at heq; rw [Prod.mk.injEq, Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
      (fun _ ↦ abs_nonneg _) hK) (by positivity)
  rw [blockCumulantCov_apply, abs_mul, abs_of_nonneg (sq_nonneg Δ)]
  exact (mul_le_mul_of_nonneg_left (((abs_sum_le_sum_abs _ _).trans (sum_le_sum hinner)).trans_eq
    (by simp only [sum_const, card_range, nsmul_eq_mul] : _ = (L : ℝ) * (b ^ 4 *
      ∑' q : ℤ × ℤ × ℤ, |K q.1 q.2.1 q.2.2|))) (sq_nonneg Δ)).trans_eq (by
    rw [show b ^ 4 = ((C_sup / Real.sqrt (L : ℝ)) ^ 2) ^ 2 by dsimp [b]; ring, div_pow,
      Real.sq_sqrt hL_pos.le]; field_simp [hL_pos.ne'])
/-- Uniform-taper $O(1/L)$ bound on `blockCumulantCov`. -/
theorem abs_blockCumulantCov_uniformTaper_le (Δ : ℝ) {L : ℕ} (hL : 0 < L) (S : ℕ) (d : ℤ)
    {K : ℤ → ℤ → ℤ → ℝ} (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |K q.1 q.2.1 q.2.2|)) (ω : ℝ) :
    |blockCumulantCov Δ L S d (uniformTaper L) K ω| ≤
      (Δ ^ 2 * ∑' q : ℤ × ℤ × ℤ, |K q.1 q.2.1 q.2.2|) / (L : ℝ) := by
  simpa using
    abs_blockCumulantCov_boundedVar_le isBoundedVarTaperFamily_uniformTaper Δ hL S d hK ω
private lemma blockCrossCovDFT_eq_tsum_taperOverlapCorr (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ)
    (γ : ℤ → ℝ) (ω : ℝ) : blockCrossCovDFT Δ L S d h γ ω = Complex.exp (-Complex.I * (ω : ℂ) *
      ((d * (S : ℤ) : ℤ) : ℂ) * (Δ : ℂ)) * ((Δ : ℂ) * ∑' τ : ℤ,
        ((taperOverlapCorr L (τ + d * (S : ℤ)).natAbs h : ℝ) : ℂ) * (γ τ : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))) := by
  rw [blockCrossCovDFT_apply, sum_range_sum_range_eq_sum_Icc, mul_left_comm (Complex.exp _)]
  congr 1; rw [tsum_eq_sum (s := (Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1)).map
      ⟨fun u ↦ u - d * (S : ℤ), sub_left_injective⟩) fun τ hτ ↦ by
    have hnot : τ + d * S ∉ Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1) :=
      fun hmem ↦ hτ (mem_map.mpr ⟨τ + d * S, hmem, by dsimp; ring⟩)
    simp only [mem_Icc] at hnot
    rw [taperOverlapCorr_apply, Nat.sub_eq_zero_of_le (by omega), range_zero, sum_empty]; simp,
    sum_map, mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [sub_add_cancel, taperOverlapCorr_apply, Complex.ofReal_sum, sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ) * (Δ : ℂ)) =
      Complex.exp (-Complex.I * (ω : ℂ) * ((d * (S : ℤ) : ℤ) : ℂ) * (Δ : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * ((u - d * (S : ℤ) : ℤ) : ℂ) * (Δ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  split_ifs <;> [rw [show ((t + u.natAbs : ℕ) : ℤ) - t = u by omega, hexp];
    rw [show (t : ℤ) - ((t + u.natAbs : ℕ) : ℤ) = u by omega, hexp]] <;> (push_cast; ring)
/-- Exact lag-series representation of `blockCrossCovDFT` for the uniform taper. -/
theorem blockCrossCovDFT_uniformTaper_eq_tsum {L : ℕ} (hL : 0 < L) (Δ : ℝ) (S : ℕ) (d : ℤ)
    (γ : ℤ → ℝ) (ω : ℝ) : blockCrossCovDFT Δ L S d (uniformTaper L) γ ω =
      Complex.exp (-Complex.I * (ω : ℂ) * ((d * (S : ℤ) : ℤ) : ℂ) * (Δ : ℂ)) *
        ((Δ : ℂ) * ∑' τ : ℤ, ((max 0 (1 - |((τ : ℝ) + (d : ℝ) * (S : ℝ))| / (L : ℝ)) : ℝ) : ℂ) *
          (γ τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))) := by
  rw [blockCrossCovDFT_eq_tsum_taperOverlapCorr Δ L S d (uniformTaper L) γ ω]
  congr 2; refine tsum_congr fun τ ↦ ?_; rw [taperOverlapCorr_uniformTaper hL,
    show ((τ + d * (S : ℤ)).natAbs : ℝ) = |((τ : ℝ) + (d : ℝ) * (S : ℝ))| by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]; push_cast; rfl]
end BoundedVarTaperBounds

/-! ### Stochastic $\mathcal{O}_p(M^{-1/2})$ convergence in probability -/
section Theorem1a
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Fixed-$L$ $\mathcal{O}_p(M^{-1/2})$ convergence of Welch's estimator for any unit taper. -/
theorem theorem1a_welchEstimator_isBigOInProb {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ)
    {L S : ℕ} (hS : 0 < S) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) (ω : ℝ) :
    IsBigOInProb P atTop (fun (M : ℕ) ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω -
        ∫ u in (-Real.pi / Δ)..(Real.pi / Δ),
          spectralDensity Δ (processAutocov X P) (ω - u) * spectralWindow Δ L h u)
      (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rcases variance_welchEstimator_le_div_M hX hΔ.le L hS hh hγ hK ω with ⟨C_L, hCL_nn, hCL⟩
  refine isBigOInProb_of_L2_bound (.of_forall fun M ↦ ((hX.memLp_two_welchEstimator hΔ.le M L S h
    ω).sub (memLp_const _)).integrable_sq) ((eventually_gt_atTop 0).mono fun M hM ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _).ne') ⟨C_L, hCL_nn, (eventually_gt_atTop
    0).mono fun M hM ↦ by rw [← integral_welchEstimator_eq_conv_spectralWindow hX hΔ hM S hh hγ ω,
      ← variance_eq_integral (hX.memLp_two_welchEstimator hΔ.le M L S h ω).aemeasurable,
      rpow_neg_half_sq (Nat.cast_pos.mpr hM), ← div_eq_mul_inv]; exact hCL M hM⟩
/-- Joint $(M, L)$ $\mathcal{O}_p(M^{-1/2})$ convergence for BV tapers when $L \le \kappa S_L$. -/
theorem theorem1a_welchEstimator_isBigOInProb_joint {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ)
    {S : ℕ → ℕ} {κ : ℕ} (hS_pos : ∀ L : ℕ, 0 < S L) (hS_ov : ∀ L : ℕ, L ≤ κ * S L)
    {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ} (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) (ω : ℝ) :
    IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ)) (fun p ω' ↦ welchEstimator Δ p.1 p.2 (S p.2)
      (h p.2) (fun t ↦ X t ω') ω - ∫ u in (-Real.pi / Δ)..(Real.pi / Δ),
        spectralDensity Δ (processAutocov X P) (ω - u) * spectralWindow Δ p.2 (h p.2) u)
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let C : ℝ := 2 * (κ : ℝ) * C_sup ^ 4 * (Δ * ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 +
    Δ ^ 2 * C_sup ^ 4 * ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2|
  have h11 : ∀ᶠ p : ℕ × ℕ in atTop, 0 < p.1 ∧ 0 < p.2 :=
    (eventually_ge_atTop (1, 1)).mono fun p hp ↦ ⟨hp.1, hp.2⟩
  refine isBigOInProb_of_L2_bound (.of_forall fun p ↦ ((hX.memLp_two_welchEstimator hΔ.le p.1 p.2
    (S p.2) (h p.2) ω).sub (memLp_const _)).integrable_sq) (h11.mono fun p hp ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.1) _).ne') ⟨C, by positivity,
    h11.mono fun p ⟨hp1, hp2⟩ ↦ by
      rw [← integral_welchEstimator_eq_conv_spectralWindow hX hΔ hp1 (S p.2)
        ((isBoundedVarTaperFamily_iff.mp hh).2.2.1 p.2 hp2) hγ ω, ← variance_eq_integral
        (hX.memLp_two_welchEstimator hΔ.le p.1 p.2 (S p.2) (h p.2) ω).aemeasurable,
        rpow_neg_half_sq (Nat.cast_pos.mpr hp1), ← div_eq_mul_inv]
      exact variance_welchEstimator_le_div_M_of_boundedVar hX hΔ.le hp1 hp2 (hS_pos p.2)
        (hS_ov p.2) hh hγ hK ω⟩
end Theorem1a

/-! ### Asymptotic variance proportionality for bounded-variation, uniform, and Hann tapers -/
section Theorem1b
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Asymptotic variance scaling factor $c(M, \rho)$ for $M$ blocks and overlap limits $\rho$. -/
noncomputable def welchTaperVarConst (M : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  (1 / (M : ℝ)) * (1 + (2 / (M : ℝ)) * ∑ m ∈ range M, ∑ m' ∈ Ioo m M, ρ (m' - m) ^ 2)
/-- Definitional equality for `welchTaperVarConst`. -/
lemma welchTaperVarConst_def (M : ℕ) : welchTaperVarConst M = fun ρ : ℕ → ℝ ↦
    (1 / (M : ℝ)) * (1 + (2 / (M : ℝ)) * ∑ m ∈ range M, ∑ m' ∈ Ioo m M, ρ (m' - m) ^ 2) := by rfl
/-- Pointwise evaluation of `welchTaperVarConst`. -/
@[simp, grind =] lemma welchTaperVarConst_apply (M : ℕ) (ρ : ℕ → ℝ) : welchTaperVarConst M ρ =
    (1 / (M : ℝ)) * (1 + (2 / (M : ℝ)) * ∑ m ∈ range M, ∑ m' ∈ Ioo m M, ρ (m' - m) ^ 2) := by rfl
/-- Asymptotic variance scaling factor $c(M, p)$ for $M$ blocks and uniform-taper overlap $p$. -/
noncomputable def welchAsymptoticVarConst (M : ℕ) (p : ℝ) : ℝ :=
  (1 / (M : ℝ)) * (1 + (2 / (M : ℝ)) *
    ∑ m ∈ range M, ∑ m' ∈ Ioo m M, (max 0 (1 - ((m' - m : ℕ) : ℝ) * (1 - p))) ^ 2)
/-- Definitional equality for `welchAsymptoticVarConst`. -/
lemma welchAsymptoticVarConst_def (M : ℕ) : welchAsymptoticVarConst M = fun p : ℝ ↦
    (1 / (M : ℝ)) * (1 + (2 / (M : ℝ)) * ∑ m ∈ range M, ∑ m' ∈ Ioo m M,
      (max 0 (1 - ((m' - m : ℕ) : ℝ) * (1 - p))) ^ 2) := by rfl
/-- Pointwise evaluation of `welchAsymptoticVarConst`. -/
@[simp, grind =] lemma welchAsymptoticVarConst_apply (M : ℕ) (p : ℝ) :
    welchAsymptoticVarConst M p = (1 / (M : ℝ)) * (1 + (2 / (M : ℝ)) *
      ∑ m ∈ range M, ∑ m' ∈ Ioo m M, (max 0 (1 - ((m' - m : ℕ) : ℝ) * (1 - p))) ^ 2) := by rfl
/-- Equivalence between `welchAsymptoticVarConst` and `welchTaperVarConst`. -/
theorem welchAsymptoticVarConst_eq_welchTaperVarConst (M : ℕ) (p : ℝ) :
    welchAsymptoticVarConst M p =
      welchTaperVarConst M (fun d ↦ max 0 (1 - (d : ℝ) * (1 - p))) := by
  simp [welchAsymptoticVarConst_apply, welchTaperVarConst_apply]
private lemma abs_taperOverlapCorr_succ_sub_le {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv) {L : ℕ} (hL : 0 < L) (k : ℕ) :
    |taperOverlapCorr L (k + 1) (h L) - taperOverlapCorr L k (h L)| ≤
      (C_sup * C_tv + C_sup ^ 2) / (L : ℝ) := by
  rcases isBoundedVarTaperFamily_iff.mp hh with ⟨hCsup_nn, hCtv_nn, _, hh_sup, _⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [taperOverlapCorr_apply, taperOverlapCorr_apply]
  rcases lt_trichotomy (k + 1) L with hlt | heq | hgt
  · rw [show L - k = (L - (k + 1)) + 1 by omega, sum_range_succ, sub_add_eq_sub_sub,
      ← sum_sub_distrib]
    have hstep : ∀ t ∈ range (L - (k + 1)), |h L (t + (k + 1)) * h L t - h L (t + k) * h L t| ≤
        (C_sup / Real.sqrt (L : ℝ)) * |h L (t + k + 1) - h L (t + k)| := fun t ht ↦ by
      rw [← sub_mul, abs_mul, mul_comm, show t + (k + 1) = t + k + 1 by omega]
      exact mul_le_mul_of_nonneg_right (hh_sup L t (by have := mem_range.mp ht; omega))
        (abs_nonneg _)
    have hsum1 := (abs_sum_le_sum_abs _ _).trans (((sum_le_sum hstep).trans_eq
      (mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left (sum_shift_abs_diff_le hh k
      (L - (k + 1)) (by omega)) (by positivity)).trans_eq
      (by rw [div_mul_div_comm, Real.mul_self_sqrt hL_pos.le])))
    have htail : |h L (L - (k + 1) + k) * h L (L - (k + 1))| ≤ C_sup ^ 2 / (L : ℝ) := by
      rw [abs_mul]; exact (mul_le_mul (hh_sup L _ (by omega)) (hh_sup L _ (by omega))
        (abs_nonneg _) (by positivity)).trans_eq (by rw [← sq, div_pow, Real.sq_sqrt hL_pos.le])
    exact (abs_sub _ _).trans (by linarith [add_div (C_sup * C_tv) (C_sup ^ 2) (L : ℝ)])
  · rw [show L - (k + 1) = 0 by omega, show L - k = 1 by omega, range_zero, sum_empty,
      range_one, sum_singleton, zero_sub, abs_neg, abs_mul]
    exact ((mul_le_mul (hh_sup L _ (by omega)) (hh_sup L _ hL) (abs_nonneg _) (by positivity)
      ).trans_eq (by rw [← sq, div_pow, Real.sq_sqrt hL_pos.le])).trans
      (div_le_div_of_nonneg_right (by linarith [mul_nonneg hCsup_nn hCtv_nn]) hL_pos.le)
  · rw [show L - (k + 1) = 0 by omega, show L - k = 0 by omega, range_zero, sum_empty,
      sum_empty, sub_self, abs_zero]; positivity
private lemma abs_taperOverlapCorr_natAbs_sub_le {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv) {L : ℕ} (hL : 0 < L) (u v : ℤ) :
    |taperOverlapCorr L u.natAbs (h L) - taperOverlapCorr L v.natAbs (h L)| ≤
      |(u - v : ℝ)| * (C_sup * C_tv + C_sup ^ 2) / (L : ℝ) := by
  rcases isBoundedVarTaperFamily_iff.mp hh with ⟨hCsup_nn, hCtv_nn, _⟩
  let M_bv : ℝ := (C_sup * C_tv + C_sup ^ 2) / (L : ℝ)
  have hnat (a n : ℕ) :
      |taperOverlapCorr L (a + n) (h L) - taperOverlapCorr L a (h L)| ≤ (n : ℝ) * M_bv := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc]; exact (abs_sub_le _ (taperOverlapCorr L (a + n) (h L)) _).trans
        ((add_le_add (abs_taperOverlapCorr_succ_sub_le hh hL _) ih).trans_eq (by push_cast; ring))
  have hgap : |taperOverlapCorr L u.natAbs (h L) - taperOverlapCorr L v.natAbs (h L)| ≤
      (((u.natAbs : ℤ) - v.natAbs).natAbs : ℝ) * M_bv := by
    rcases le_total u.natAbs v.natAbs with hab | hba
    · have h1 := hnat u.natAbs (v.natAbs - u.natAbs)
      rwa [abs_sub_comm, show u.natAbs + (v.natAbs - u.natAbs) = v.natAbs by omega,
        show v.natAbs - u.natAbs = ((u.natAbs : ℤ) - v.natAbs).natAbs by omega] at h1
    · have h1 := hnat v.natAbs (u.natAbs - v.natAbs)
      rwa [show v.natAbs + (u.natAbs - v.natAbs) = u.natAbs by omega,
        show u.natAbs - v.natAbs = ((u.natAbs : ℤ) - v.natAbs).natAbs by omega] at h1
  have hle_abs : (((u.natAbs : ℤ) - v.natAbs).natAbs : ℝ) ≤ |(u - v : ℝ)| :=
    ((Nat.cast_le (α := ℝ)).mpr (by omega : _ ≤ (u - v).natAbs)).trans_eq
      (by rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub])
  exact (hgap.trans (mul_le_mul_of_nonneg_right hle_abs (by positivity))).trans_eq
    (by dsimp [M_bv]; ring)
/-- Convergence of `‖blockCrossCovDFT Δ L (S L) d (h L) γ ω‖ ^ 2` for BV taper families. -/
theorem tendsto_blockCrossCovDFT_boundedVar {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv) (Δ : ℝ) (S : ℕ → ℕ) (d : ℤ)
    {γ : ℤ → ℝ} (hsym : ∀ τ : ℤ, γ (-τ) = γ τ) (hγ : Summable (fun τ : ℤ ↦ |γ τ|))
    (ω : ℝ) {ρ : ℝ}
    (hcorr : Tendsto (fun L : ℕ ↦ taperOverlapCorr L (d.natAbs * S L) (h L)) atTop (nhds ρ)) :
    Tendsto (fun L : ℕ ↦ ‖blockCrossCovDFT Δ L (S L) d (h L) γ ω‖ ^ 2)
      atTop (nhds (ρ ^ 2 * spectralDensity Δ γ ω ^ 2)) := by
  let E (τ : ℤ) : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))
  let F : ℕ → ℤ → ℂ := fun L τ ↦ if 0 < L then
    ((taperOverlapCorr L (τ + d * (S L : ℤ)).natAbs (h L) : ℝ) : ℂ) * (γ τ : ℂ) * E τ else 0
  have hF_lim (τ : ℤ) : Tendsto (fun L : ℕ ↦ F L τ) atTop (nhds ((ρ : ℂ) * (γ τ : ℂ) * E τ)) := by
    have hdiff0 : Tendsto (fun L : ℕ ↦ taperOverlapCorr L (τ + d * (S L : ℤ)).natAbs (h L) -
        taperOverlapCorr L (d.natAbs * S L) (h L)) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_zero_of_eventually_le_div (|(τ : ℝ)| *
        (C_sup * C_tv + C_sup ^ 2)) (fun _ ↦ norm_nonneg _) ((eventually_gt_atTop 0).mono
        fun L hL ↦ by
          rw [Real.norm_eq_abs, show d.natAbs * S L = (d * (S L : ℤ)).natAbs by
            rw [Int.natAbs_mul, Int.natAbs_natCast]]
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_cancel_right] using
            abs_taperOverlapCorr_natAbs_sub_le hh hL (τ + d * (S L : ℤ)) (d * (S L : ℤ))))
    have hterm := ((Complex.continuous_ofReal.tendsto _).comp
      (by simpa using hdiff0.add hcorr)).mul_const ((γ τ : ℂ) * E τ)
    simp only [mul_assoc] at hterm ⊢; exact hterm.congr' ((eventually_gt_atTop 0).mono fun L hL ↦
      by dsimp only [F, Function.comp_apply]; simp [hL, mul_assoc])
  have htannery := ((tendsto_tsum_of_dominated_convergence hγ hF_lim
    ((eventually_gt_atTop 0).mono fun L hL τ ↦ by
      dsimp only [F, E]; simp only [hL, ↓reduceIte]; rw [norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, norm_exp_neg_I_mul_int, mul_one]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_taperOverlapCorr_le_one
        ((isBoundedVarTaperFamily_iff.mp hh).2.2.1 L hL) _))).const_mul (Δ : ℂ)).norm.pow 2
  rw [show (Δ : ℂ) * ∑' τ : ℤ, (ρ : ℂ) * (γ τ : ℂ) * E τ = (ρ : ℂ) * (spectralDensity Δ γ ω : ℂ)
      by rw [tsum_congr (fun _ ↦ mul_assoc _ _ _), tsum_mul_left, mul_left_comm,
        ← ofReal_spectralDensity_eq_tsum Δ hsym hγ ω], norm_mul, mul_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at htannery
  refine htannery.congr' ((eventually_gt_atTop 0).mono fun L hL ↦ by
    dsimp only; rw [blockCrossCovDFT_eq_tsum_taperOverlapCorr Δ L (S L) d (h L) γ ω,
      norm_mul (Complex.exp _), norm_exp_neg_I_mul_int, one_mul]
    congr 3; exact tsum_congr fun τ ↦ by dsimp [F, E]; simp [hL])
private lemma tendsto_covariance_blockPeriodogram_boundedVar {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ} (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ} (hsin : Real.sin (ω * Δ) ≠ 0) (S : ℕ → ℕ)
    (m m' : ℕ) (hmm' : m ≤ m') {ρ : ℝ}
    (hcorr : Tendsto (fun L : ℕ ↦ taperOverlapCorr L ((m' - m) * S L) (h L)) atTop (nhds ρ)) :
    Tendsto (fun L : ℕ ↦ cov[fun ω' ↦ blockPeriodogram Δ L (S L) m (h L) (fun t ↦ X t ω') ω,
      fun ω' ↦ blockPeriodogram Δ L (S L) m' (h L) (fun t ↦ X t ω') ω; P])
      atTop (nhds (ρ ^ 2 * spectralDensity Δ (processAutocov X P) ω ^ 2)) := by
  let d : ℤ := (m' : ℤ) - m
  simp_rw [fun L ↦ hX.covariance_blockPeriodogram_eq hΔ L (S L) m m' (h L) ω]
  have hcomp : Tendsto (fun L : ℕ ↦ ‖blockCompCovDFT Δ L (S L) d (h L) (processAutocov X P) ω‖
      ^ 2) atTop (nhds 0) := by
    simpa using (tendsto_zero_of_eventually_le_div ((C_sup ^ 2 + 2 * C_sup * C_tv) *
      (Δ / |Real.sin (ω * Δ)|) * ∑' τ : ℤ, |processAutocov X P τ|) (fun _ ↦ norm_nonneg _)
      ((eventually_gt_atTop 0).mono fun L hL ↦
        norm_blockCompCovDFT_boundedVar_le hh hΔ hL (S L) d hγ hsin)).pow 2
  have hcum : Tendsto (fun L : ℕ ↦ blockCumulantCov Δ L (S L) d (h L) (fourthCumulant X P) ω)
      atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_zero_of_eventually_le_div
    (Δ ^ 2 * C_sup ^ 4 * ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2|)
    (fun _ ↦ norm_nonneg _) ((eventually_gt_atTop 0).mono fun L hL ↦ by
      rw [Real.norm_eq_abs]; exact abs_blockCumulantCov_boundedVar_le hh Δ hL (S L) d hK ω))
  simpa using ((tendsto_blockCrossCovDFT_boundedVar hh Δ S d hX.processAutocov_neg hγ ω
    (by rwa [show d.natAbs = m' - m by omega])).add hcomp).add hcum
/-- Asymptotic variance limit $\mathrm{Var}[I_L(\omega; h_L)] \to f(\omega)^2$ (BV). -/
theorem tendsto_variance_taperedPeriodogram_boundedVar {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ} (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ} (hsin : Real.sin (ω * Δ) ≠ 0) :
    Tendsto (fun L : ℕ ↦ Var[fun ω' ↦ taperedPeriodogram Δ L (h L) (fun t ↦ X t ω') ω; P])
      atTop (nhds (spectralDensity Δ (processAutocov X P) ω ^ 2)) := by
  simpa only [one_pow, one_mul, blockPeriodogram_zero, covariance_self
    (hX.memLp_two_taperedPeriodogram hΔ _ _ ω).aemeasurable] using
    tendsto_covariance_blockPeriodogram_boundedVar hX hΔ hh hγ hK hsin id 0 0 (le_refl 0) (ρ := 1)
      (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun L hL ↦ by
        dsimp only; rw [Nat.sub_self, zero_mul, taperOverlapCorr_zero_of_isUnitTaper
          ((isBoundedVarTaperFamily_iff.mp hh).2.2.1 L hL)]))
private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    simp_rw [sum_insert hj]; exact (hf j (mem_insert_self j t)).add (ih fun i hi ↦ hf i
      (mem_insert_of_mem hi))
/-- Variance proportionality $\mathrm{Var}[\bar{I}_L] - c(M,\rho)\mathrm{Var}[I_L] \to 0$ (BV). -/
theorem theorem1b_tendsto_variance_welchEstimator_sub_of_boundedVar {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) {M : ℕ} (hM : 0 < M) {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv) (hγ : Summable (fun τ : ℤ ↦
      |processAutocov X P τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ} (hsin : Real.sin (ω * Δ) ≠ 0) {S : ℕ → ℕ}
    {ρ : ℕ → ℝ}
    (hcorr : ∀ d < M, Tendsto (fun L ↦ taperOverlapCorr L (d * S L) (h L)) atTop (nhds (ρ d))) :
    Tendsto (fun L : ℕ ↦ Var[fun ω' ↦ welchEstimator Δ M L (S L) (h L) (fun t ↦ X t ω') ω; P] -
        welchTaperVarConst M ρ * Var[fun ω' ↦ taperedPeriodogram Δ L (h L) (fun t ↦ X t ω') ω; P])
      atTop (nhds 0) := by
  have hvar1 := tendsto_variance_taperedPeriodogram_boundedVar hX hΔ hh hγ hK hsin
  have htot := (((tendsto_finset_sum_real (range M) fun _ _ ↦ hvar1).const_mul (1 / (M : ℝ) ^ 2)
    ).add ((tendsto_finset_sum_real (range M) fun m _ ↦ tendsto_finset_sum_real (Ioo m M)
      fun m' hm' ↦ tendsto_covariance_blockPeriodogram_boundedVar hX hΔ hh hγ hK hsin S m m'
        (mem_Ioo.mp hm').1.le (hcorr (m' - m) (by have := mem_Ioo.mp hm'; omega))).const_mul
      (2 / (M : ℝ) ^ 2))).congr fun L ↦ by
    rw [sum_congr rfl fun m _ ↦ (hX.variance_blockPeriodogram_eq hΔ L (S L) m (h L) ω).symm,
      ← variance_welchEstimator_eq_sum_add_two_sum_cov hX hΔ M L (S L) (h L) ω]
  rw [show (1 / (M : ℝ) ^ 2) * (∑ _m ∈ range M, spectralDensity Δ (processAutocov X P) ω ^ 2) +
      (2 / (M : ℝ) ^ 2) * (∑ m ∈ range M, ∑ m' ∈ Ioo m M, ρ (m' - m) ^ 2 *
        spectralDensity Δ (processAutocov X P) ω ^ 2) = welchTaperVarConst M ρ *
        spectralDensity Δ (processAutocov X P) ω ^ 2 by
      simp_rw [← sum_mul]; rw [sum_const, card_range, nsmul_eq_mul, welchTaperVarConst_apply]
      field_simp [(Nat.cast_pos.mpr hM).ne']] at htot
  simpa using htot.sub (hvar1.const_mul (welchTaperVarConst M ρ))
private lemma tendsto_taperOverlapCorr_uniformTaper {S : ℕ → ℕ} {p : ℝ}
    (hS_lim : Tendsto (fun L : ℕ ↦ (S L : ℝ) / (L : ℝ)) atTop (nhds (1 - p))) (d : ℕ) :
    Tendsto (fun L : ℕ ↦ taperOverlapCorr L (d * S L) (uniformTaper L))
      atTop (nhds (max 0 (1 - (d : ℝ) * (1 - p)))) :=
  (tendsto_const_nhds.max (tendsto_const_nhds.sub (hS_lim.const_mul (d : ℝ)))).congr'
    ((eventually_gt_atTop 0).mono fun L hL ↦ by
      dsimp only; rw [taperOverlapCorr_uniformTaper hL, Nat.cast_mul, mul_div_assoc])
/-- Asymptotic limit of cross-block covariance for the uniform taper as $L \to \infty$. -/
theorem tendsto_covariance_blockPeriodogram_uniformTaper {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ} (hsin : Real.sin (ω * Δ) ≠ 0) {S : ℕ → ℕ}
    {p : ℝ} (hS_lim : Tendsto (fun L : ℕ ↦ (S L : ℝ) / (L : ℝ)) atTop (nhds (1 - p)))
    (m m' : ℕ) (hmm' : m ≤ m') : Tendsto (fun L : ℕ ↦
      cov[fun ω' ↦ blockPeriodogram Δ L (S L) m (uniformTaper L) (fun t ↦ X t ω') ω,
        fun ω' ↦ blockPeriodogram Δ L (S L) m' (uniformTaper L) (fun t ↦ X t ω') ω; P])
      atTop (nhds ((max 0 (1 - ((m' - m : ℕ) : ℝ) * (1 - p))) ^ 2 *
        spectralDensity Δ (processAutocov X P) ω ^ 2)) :=
  tendsto_covariance_blockPeriodogram_boundedVar hX hΔ isBoundedVarTaperFamily_uniformTaper
    hγ hK hsin S m m' hmm' (tendsto_taperOverlapCorr_uniformTaper hS_lim (m' - m))
/-- Asymptotic variance limit $\mathrm{Var}[I_L(\omega)] \to f(\omega)^2$ (uniform taper). -/
theorem tendsto_variance_taperedPeriodogram_uniformTaper {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ} (hsin : Real.sin (ω * Δ) ≠ 0) :
    Tendsto (fun L : ℕ ↦ Var[fun ω' ↦ taperedPeriodogram Δ L (uniformTaper L)
      (fun t ↦ X t ω') ω; P]) atTop (nhds (spectralDensity Δ (processAutocov X P) ω ^ 2)) :=
  tendsto_variance_taperedPeriodogram_boundedVar hX hΔ isBoundedVarTaperFamily_uniformTaper
    hγ hK hsin
/-- Welch variance proportionality $\mathrm{Var}[\bar{I}_L]-c(M,p)\mathrm{Var}[I_L]\to 0$. -/
theorem theorem1b_tendsto_variance_welchEstimator_sub {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {M : ℕ} (hM : 0 < M) (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|))
    {ω : ℝ} (hsin : Real.sin (ω * Δ) ≠ 0) {S : ℕ → ℕ} {p : ℝ}
    (hS_lim : Tendsto (fun L : ℕ ↦ (S L : ℝ) / (L : ℝ)) atTop (nhds (1 - p))) :
    Tendsto (fun L : ℕ ↦ Var[fun ω' ↦ welchEstimator Δ M L (S L) (uniformTaper L)
      (fun t ↦ X t ω') ω; P] - welchAsymptoticVarConst M p *
        Var[fun ω' ↦ taperedPeriodogram Δ L (uniformTaper L) (fun t ↦ X t ω') ω; P])
      atTop (nhds 0) := by
  rw [welchAsymptoticVarConst_eq_welchTaperVarConst]
  exact theorem1b_tendsto_variance_welchEstimator_sub_of_boundedVar hX hΔ hM
    isBoundedVarTaperFamily_uniformTaper hγ hK hsin
    (fun d _ ↦ tendsto_taperOverlapCorr_uniformTaper hS_lim d)
/-- Asymptotic variance $\mathrm{Var}[\bar{I}_L(\omega)] \to c(M, p) f(\omega)^2$ (uniform). -/
theorem tendsto_variance_welchEstimator_uniformTaper {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {M : ℕ} (hM : 0 < M) (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|))
    {ω : ℝ} (hsin : Real.sin (ω * Δ) ≠ 0) {S : ℕ → ℕ} {p : ℝ}
    (hS_lim : Tendsto (fun L : ℕ ↦ (S L : ℝ) / (L : ℝ)) atTop (nhds (1 - p))) :
    Tendsto (fun L : ℕ ↦ Var[fun ω' ↦ welchEstimator Δ M L (S L) (uniformTaper L)
      (fun t ↦ X t ω') ω; P]) atTop (nhds (welchAsymptoticVarConst M p *
        spectralDensity Δ (processAutocov X P) ω ^ 2)) := by
  simpa using (theorem1b_tendsto_variance_welchEstimator_sub hX hΔ hM hγ hK hsin hS_lim).add
    ((tendsto_variance_taperedPeriodogram_uniformTaper hX hΔ hγ hK hsin).const_mul
      (welchAsymptoticVarConst M p))
/-- Zero-overlap asymptotic proportionality for the Hann taper with $S_L = L$. -/
theorem theorem1b_tendsto_variance_welchEstimator_hannTaper_zero_overlap {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) {M : ℕ} (hM : 0 < M) (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|))
    {ω : ℝ} (hsin : Real.sin (ω * Δ) ≠ 0) : Tendsto (fun L : ℕ ↦
      Var[fun ω' ↦ welchEstimator Δ M L L (hannTaper L) (fun t ↦ X t ω') ω; P] - (1 / (M : ℝ)) *
        Var[fun ω' ↦ taperedPeriodogram Δ L (hannTaper L) (fun t ↦ X t ω') ω; P])
      atTop (nhds 0) := by
  let ρ : ℕ → ℝ := fun d ↦ if d = 0 then 1 else 0
  rw [show (1 / (M : ℝ)) = welchTaperVarConst M ρ by
    rw [welchTaperVarConst_apply, sum_eq_zero fun m _ ↦ sum_eq_zero fun m' hm' ↦ by
      simp [ρ, show m' - m ≠ 0 by have := mem_Ioo.mp hm'; omega], mul_zero, add_zero, mul_one]]
  refine theorem1b_tendsto_variance_welchEstimator_sub_of_boundedVar hX hΔ hM
    isBoundedVarTaperFamily_hannTaper hγ hK hsin (S := id) fun d _ ↦
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun L hL ↦ by
      rcases eq_or_ne d 0 with rfl | hd
      · simpa [ρ] using (taperOverlapCorr_zero_of_isUnitTaper (isUnitTaper_hannTaper hL)).symm
      · simp [ρ, hd, taperOverlapCorr_apply, Nat.sub_eq_zero_of_le
          (Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero hd))])

/-- Fixed two-point $\ell^2$-normalized unit taper $h_t = 2^{-1/2}(\mathbf{1}_{t=0} +
\mathbf{1}_{t=1})$, satisfying `IsUnitTaper L twoPointUnitTaper` for all $L \ge 2$. -/
noncomputable def twoPointUnitTaper (t : ℕ) : ℝ :=
  if t = 0 ∨ t = 1 then 1 / Real.sqrt 2 else 0

/-- Function-level definitional equality for `twoPointUnitTaper`. -/
lemma twoPointUnitTaper_def :
    twoPointUnitTaper = fun t : ℕ ↦ if t = 0 ∨ t = 1 then 1 / Real.sqrt 2 else 0 := by rfl

/-- Pointwise evaluation of `twoPointUnitTaper`. -/
@[simp, grind =] lemma twoPointUnitTaper_apply (t : ℕ) :
    twoPointUnitTaper t = if t = 0 ∨ t = 1 then 1 / Real.sqrt 2 else 0 := by rfl

/-- `twoPointUnitTaper` is a unit taper for every length $L \ge 2$. -/
theorem isUnitTaper_twoPointUnitTaper {L : ℕ} (hL : 2 ≤ L) :
    IsUnitTaper L twoPointUnitTaper := by
  rw [isUnitTaper_iff]
  have hsub : ({0, 1} : Finset ℕ) ⊆ range L := fun t ht ↦ by
    simp only [mem_insert, mem_singleton, mem_range] at ht ⊢; omega
  rw [← sum_subset hsub (fun t _ ht ↦ by
    simp only [mem_insert, mem_singleton, not_or] at ht
    simp [twoPointUnitTaper_apply, ht.1, ht.2])]
  rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp [twoPointUnitTaper_apply]; norm_num

private lemma comp_cov_twoPoint_eq {L : ℕ} (hL : 2 ≤ L) {γ : ℤ → ℝ}
    (hγ0 : ∀ τ : ℤ, γ τ = if τ = 0 then 1 else 0) (ω : ℝ) :
    blockCompCovDFT 1 L 1 0 twoPointUnitTaper γ ω =
      (1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * (2 * (ω : ℂ)))) := by
  rw [blockCompCovDFT_apply, Complex.ofReal_one, one_mul]
  have hdiag : (∑ t₁ ∈ range L, ∑ t₂ ∈ range L,
      (twoPointUnitTaper t₁ : ℂ) * (twoPointUnitTaper t₂ : ℂ) *
        (γ ((t₁ : ℤ) - (t₂ : ℤ) - 0 * ((1 : ℕ) : ℤ)) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (((t₁ : ℤ) + (t₂ : ℤ) : ℤ) : ℂ) * (1 : ℂ))) =
      ∑ t₁ ∈ range L, (if t₁ = 0 ∨ t₁ = 1 then (1 / 2 : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (2 * (t₁ : ℂ))) else 0) := by
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    by_cases ht₁ : t₁ = 0 ∨ t₁ = 1
    · have ht₁_mem : t₁ ∈ range L := mem_range.mpr (by omega)
      simp only [ht₁, ↓reduceIte]
      rw [Finset.sum_eq_single t₁]
      · rw [show (t₁ : ℤ) - (t₁ : ℤ) - 0 * ((1 : ℕ) : ℤ) = 0 by ring, hγ0]
        simp only [↓reduceIte, Complex.ofReal_one, mul_one, twoPointUnitTaper_apply, ht₁]
        rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by
          rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
          norm_num]
        congr 2; push_cast; ring
      · exact fun t₂ _ hne ↦ by
          rw [show (t₁ : ℤ) - (t₂ : ℤ) - 0 * ((1 : ℕ) : ℤ) = (t₁ : ℤ) - (t₂ : ℤ) by ring, hγ0]
          simp [show (t₁ : ℤ) - (t₂ : ℤ) ≠ 0 by omega]
      · exact fun hnot ↦ (hnot ht₁_mem).elim
    · simp only [ht₁, ↓reduceIte]
      exact Finset.sum_eq_zero fun t₂ _ ↦ by
        simp only [twoPointUnitTaper_apply, ht₁, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  rw [hdiag]
  have hsub : ({0, 1} : Finset ℕ) ⊆ range L := fun t ht ↦ by
    simp only [mem_insert, mem_singleton, mem_range] at ht ⊢; omega
  rw [← sum_subset hsub (fun t _ ht ↦ by
    simp only [mem_insert, mem_singleton, not_or] at ht
    simp only [ht.1, ht.2, or_self, ↓reduceIte])]
  rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [or_true, true_or, ↓reduceIte, Nat.cast_zero, mul_zero, Complex.exp_zero,
    Nat.cast_one, mul_one]
  rw [mul_assoc (-Complex.I) (ω : ℂ) 2, mul_comm (ω : ℂ) 2]; ring

private lemma twoPoint_cross_comp_one {L : ℕ} (hL : 2 ≤ L) {γ : ℤ → ℝ}
    (hγ0 : ∀ τ : ℤ, γ τ = if τ = 0 then 1 else 0) (ω : ℝ) :
    ‖blockCrossCovDFT 1 L 1 1 twoPointUnitTaper γ ω‖ ^ 2 = 1 / 4 ∧
      ‖blockCompCovDFT 1 L 1 1 twoPointUnitTaper γ ω‖ ^ 2 = 1 / 4 := by
  have heval (f : ℕ → ℕ → ℂ)
      (hzero : ∀ t₁ t₂ : ℕ, ¬(t₁ = 1 ∧ t₂ = 0) → f t₁ t₂ = 0)
      (h10 : ‖f 1 0‖ = 1 / 2) : ‖∑ t₁ ∈ range L, ∑ t₂ ∈ range L, f t₁ t₂‖ ^ 2 = 1 / 4 := by
    have h1_mem : 1 ∈ range L := mem_range.mpr (by omega)
    have h0_mem : 0 ∈ range L := mem_range.mpr (by omega)
    have hsum : ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, f t₁ t₂ = f 1 0 := by
      rw [Finset.sum_eq_single 1 _ (fun h ↦ (h h1_mem).elim)]
      · rw [Finset.sum_eq_single 0 _ (fun h ↦ (h h0_mem).elim)]
        exact fun t₂ _ ht₂ ↦ hzero 1 t₂ (by simp [ht₂])
      · exact fun t₁ _ ht₁ ↦ Finset.sum_eq_zero fun t₂ _ ↦ hzero t₁ t₂ (by simp [ht₁])
    rw [hsum, h10]; norm_num
  have hzero_c (t₁ t₂ : ℕ) (hne : ¬(t₁ = 1 ∧ t₂ = 0)) :
      (twoPointUnitTaper t₁ : ℂ) * (twoPointUnitTaper t₂ : ℂ) *
        (γ ((t₁ : ℤ) - (t₂ : ℤ) - 1 * ((1 : ℕ) : ℤ)) : ℂ) = 0 := by
    by_cases ht₁ : t₁ = 0 ∨ t₁ = 1
    · by_cases ht₂ : t₂ = 0 ∨ t₂ = 1
      · have hlag : (t₁ : ℤ) - (t₂ : ℤ) - 1 * ((1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [hγ0, hlag, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      · simp only [twoPointUnitTaper_apply, ht₂, ↓reduceIte, Complex.ofReal_zero, mul_zero,
          zero_mul]
    · simp only [twoPointUnitTaper_apply, ht₁, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  have hcoeff10 : (twoPointUnitTaper 1 : ℂ) * (twoPointUnitTaper 0 : ℂ) *
      (γ (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 * ((1 : ℕ) : ℤ)) : ℂ) = (1 / 2 : ℂ) := by
    rw [show (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 * ((1 : ℕ) : ℤ)) = 0 by ring, hγ0]
    simp only [↓reduceIte, Complex.ofReal_one, mul_one, twoPointUnitTaper_apply, one_ne_zero,
      false_or, true_or]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  constructor
  · rw [blockCrossCovDFT_apply, Complex.ofReal_one, one_mul]
    refine heval _ (fun t₁ t₂ hne ↦ by rw [hzero_c t₁ t₂ hne, zero_mul]) ?_
    rw [hcoeff10, norm_mul,
      show ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℂ) = (1 : ℂ) by norm_num, mul_one, mul_one,
      show -Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  · rw [blockCompCovDFT_apply, Complex.ofReal_one, one_mul]
    refine heval _ (fun t₁ t₂ hne ↦ by rw [hzero_c t₁ t₂ hne, zero_mul]) ?_
    rw [hcoeff10, norm_mul,
      show ((((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℂ) = (1 : ℂ) by norm_num, mul_one, mul_one,
      show -Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num

private lemma twoPoint_var_eval {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFourthOrderStationary X P)
    (hγ0 : ∀ τ : ℤ, processAutocov X P τ = if τ = 0 then 1 else 0)
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0)
    {L : ℕ} (hL : 2 ≤ L) (ω : ℝ) :
    Var[fun ω' ↦ taperedPeriodogram 1 L twoPointUnitTaper (fun t ↦ X t ω') ω; P] =
      1 + ‖(1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * (2 * (ω : ℂ))))‖ ^ 2 ∧
      Var[fun ω' ↦ welchEstimator 1 2 L 1 twoPointUnitTaper (fun t ↦ X t ω') ω; P] =
        (1 + ‖(1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * (2 * (ω : ℂ))))‖ ^ 2) / 2 + 1 / 4 := by
  have hcross0 : blockCrossCovDFT 1 L 1 0 twoPointUnitTaper (processAutocov X P) ω = 1 := by
    rw [blockCrossCovDFT_apply, Complex.ofReal_one, one_mul]
    trans (∑ t₁ ∈ range L, ((twoPointUnitTaper t₁ ^ 2 : ℝ) : ℂ))
    · refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
      rw [Finset.sum_eq_single t₁]
      · rw [show (t₁ : ℤ) - (t₁ : ℤ) - 0 * ((1 : ℕ) : ℤ) = 0 by ring, hγ0]
        simp only [↓reduceIte, Complex.ofReal_one, mul_one, sub_self, Int.cast_zero, mul_zero,
          Complex.exp_zero]
        push_cast; ring
      · exact fun t₂ _ hne ↦ by
          rw [show (t₁ : ℤ) - (t₂ : ℤ) - 0 * ((1 : ℕ) : ℤ) = (t₁ : ℤ) - (t₂ : ℤ) by ring, hγ0]
          simp [show (t₁ : ℤ) - (t₂ : ℤ) ≠ 0 by omega]
      · exact fun hnot ↦ (hnot ht₁).elim
    · rw [← Complex.ofReal_sum, isUnitTaper_iff.mp (isUnitTaper_twoPointUnitTaper hL),
        Complex.ofReal_one]
  have hcum0 (d : ℤ) : blockCumulantCov 1 L 1 d twoPointUnitTaper (fourthCumulant X P) ω = 0 := by
    simp only [blockCumulantCov_apply, hK0, mul_zero, sum_const_zero]
  have hv_single : Var[fun ω' ↦ taperedPeriodogram 1 L twoPointUnitTaper (fun t ↦ X t ω') ω; P] =
      1 + ‖(1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * (2 * (ω : ℂ))))‖ ^ 2 := by
    have hcov := hX.covariance_blockPeriodogram_eq zero_le_one L 1 0 0 twoPointUnitTaper ω
    simp only [blockPeriodogram_zero, sub_self, covariance_self
      (hX.memLp_two_taperedPeriodogram zero_le_one L twoPointUnitTaper ω).aemeasurable] at hcov
    rw [hcov, hcross0, norm_one, one_pow, comp_cov_twoPoint_eq hL hγ0 ω, hcum0, add_zero]
  have hv_welch : Var[fun ω' ↦ welchEstimator 1 2 L 1 twoPointUnitTaper (fun t ↦ X t ω') ω; P] =
      (1 + ‖(1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * (2 * (ω : ℂ))))‖ ^ 2) / 2 + 1 / 4 := by
    rw [variance_welchEstimator_eq_sum_add_two_sum_cov hX zero_le_one 2 L 1 twoPointUnitTaper ω]
    have hsum_d : ∑ m ∈ range 2, Var[fun ω' ↦ blockPeriodogram 1 L 1 m twoPointUnitTaper
        (fun t ↦ X t ω') ω; P] =
        2 * (1 + ‖(1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * (2 * (ω : ℂ))))‖ ^ 2) := by
      simp_rw [hX.variance_blockPeriodogram_eq zero_le_one L 1 _ twoPointUnitTaper ω, hv_single]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    have hsum_od : (∑ m ∈ range 2, ∑ m' ∈ Ioo m 2, cov[fun ω' ↦ blockPeriodogram 1 L 1 m
        twoPointUnitTaper (fun t ↦ X t ω') ω,
        fun ω' ↦ blockPeriodogram 1 L 1 m' twoPointUnitTaper (fun t ↦ X t ω') ω; P]) = 1 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : Ioo 0 2 = {1} := by decide
      have h1 : Ioo 1 2 = ∅ := by decide
      rw [h0, h1, sum_empty, add_zero, sum_singleton,
        hX.covariance_blockPeriodogram_eq zero_le_one L 1 0 1 twoPointUnitTaper ω]
      rcases twoPoint_cross_comp_one hL hγ0 ω with ⟨hcr, hco⟩
      rw [Nat.cast_one, Nat.cast_zero, sub_zero, hcr, hco, hcum0]; norm_num
    rw [hsum_d, hsum_od]; norm_num; ring
  exact ⟨hv_single, hv_welch⟩

/-- **Refutation of Theorem 1b under `IsUnitTaper` alone (frequency-independent constant $c$).**
Even for a single $L$-independent unit taper `twoPointUnitTaper`, the variance ratio at
$\omega = \pi / 2$ ($3/4$) differs from that at $\omega = \pi / 4$ ($2/3$), so no constant $c$
independent of $\omega$ satisfies Theorem 1b for all $\omega \neq 0, \omega_{\mathcal{N}}$. -/
theorem theorem1b_not_exists_const_twoPointUnitTaper {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    (hγ0 : ∀ τ : ℤ, processAutocov X P τ = if τ = 0 then 1 else 0)
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0) :
    ¬ ∃ c : ℝ,
      Tendsto (fun L : ℕ ↦
        Var[fun ω' ↦ welchEstimator 1 2 L 1 twoPointUnitTaper (fun t ↦ X t ω') (Real.pi / 2); P] -
          c * Var[fun ω' ↦ taperedPeriodogram 1 L twoPointUnitTaper (fun t ↦ X t ω')
            (Real.pi / 2); P]) atTop (nhds 0) ∧
      Tendsto (fun L : ℕ ↦
        Var[fun ω' ↦ welchEstimator 1 2 L 1 twoPointUnitTaper (fun t ↦ X t ω') (Real.pi / 4); P] -
          c * Var[fun ω' ↦ taperedPeriodogram 1 L twoPointUnitTaper (fun t ↦ X t ω')
            (Real.pi / 4); P]) atTop (nhds 0) := by
  rintro ⟨c, hc1, hc2⟩
  have hpi2 : ‖(1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * (2 * ((Real.pi / 2 : ℝ) : ℂ))))‖ ^ 2 =
      0 := by
    rw [show -Complex.I * (2 * ((Real.pi / 2 : ℝ) : ℂ)) = ((-Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi, Real.sin_pi]
  have hpi4 : ‖(1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * (2 * ((Real.pi / 4 : ℝ) : ℂ))))‖ ^ 2 =
      1 / 2 := by
    rw [show -Complex.I * (2 * ((Real.pi / 4 : ℝ) : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_neg, Real.cos_neg, Real.cos_pi_div_two, Complex.ofReal_zero,
      Real.sin_neg, Real.sin_pi_div_two, zero_add]
    rw [norm_mul, mul_pow, show ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 by norm_num,
      show ‖(1 : ℂ) + (-(1 : ℝ) : ℂ) * Complex.I‖ ^ 2 = 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num]
    norm_num
  have hl1 : Tendsto (fun L : ℕ ↦
      Var[fun ω' ↦ welchEstimator 1 2 L 1 twoPointUnitTaper (fun t ↦ X t ω') (Real.pi / 2); P] -
        c * Var[fun ω' ↦ taperedPeriodogram 1 L twoPointUnitTaper (fun t ↦ X t ω')
          (Real.pi / 2); P]) atTop (nhds (3 / 4 - c * 1)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun L hL ↦ ?_)
    rcases twoPoint_var_eval hX hγ0 hK0 hL (Real.pi / 2) with ⟨hs, hw⟩
    dsimp only; rw [hs, hw, hpi2]; ring
  have hl2 : Tendsto (fun L : ℕ ↦
      Var[fun ω' ↦ welchEstimator 1 2 L 1 twoPointUnitTaper (fun t ↦ X t ω') (Real.pi / 4); P] -
        c * Var[fun ω' ↦ taperedPeriodogram 1 L twoPointUnitTaper (fun t ↦ X t ω')
          (Real.pi / 4); P]) atTop (nhds (1 - c * (3 / 2))) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun L hL ↦ ?_)
    rcases twoPoint_var_eval hX hγ0 hK0 hL (Real.pi / 4) with ⟨hs, hw⟩
    dsimp only; rw [hs, hw, hpi4]; ring
  have h1 := tendsto_nhds_unique hc1 hl1
  have h2 := tendsto_nhds_unique hc2 hl2
  linarith

/-- Parity-oscillating unit taper ($50\%$ two-point mass for even $L$, Dirac at $0$ for odd $L$). -/
noncomputable def oscTwoPointTaper (L t : ℕ) : ℝ :=
  if Even L then (if t = 0 ∨ t = L / 2 then 1 / Real.sqrt 2 else 0) else (if t = 0 then 1 else 0)

/-- Function-level definitional equality for `oscTwoPointTaper`. -/
lemma oscTwoPointTaper_def (L : ℕ) :
    oscTwoPointTaper L = fun t : ℕ ↦
      if Even L then (if t = 0 ∨ t = L / 2 then 1 / Real.sqrt 2 else 0)
      else (if t = 0 then 1 else 0) := by rfl

/-- Pointwise evaluation of `oscTwoPointTaper`. -/
@[simp, grind =] lemma oscTwoPointTaper_apply (L t : ℕ) :
    oscTwoPointTaper L t =
      if Even L then (if t = 0 ∨ t = L / 2 then 1 / Real.sqrt 2 else 0)
      else (if t = 0 then 1 else 0) := by rfl

/-- `oscTwoPointTaper L` is a unit taper for every positive length $L > 0$. -/
theorem isUnitTaper_oscTwoPointTaper {L : ℕ} (hL : 0 < L) :
    IsUnitTaper L (oscTwoPointTaper L) := by
  rw [isUnitTaper_iff]
  by_cases hEv : Even L
  · have hhalf : 0 < L / 2 ∧ L / 2 < L := by rcases hEv with ⟨k, rfl⟩; omega
    have hsub : ({0, L / 2} : Finset ℕ) ⊆ range L := fun t ht ↦ by
      simp only [mem_insert, mem_singleton, mem_range] at ht ⊢; omega
    rw [← sum_subset hsub (fun t _ ht ↦ by
      simp only [mem_insert, mem_singleton, not_or] at ht
      simp [oscTwoPointTaper_apply, hEv, ht.1, ht.2])]
    rw [sum_pair hhalf.1.ne]; simp [oscTwoPointTaper_apply, hEv]; norm_num
  · rw [Finset.sum_eq_single 0]
    · simp [oscTwoPointTaper_apply, hEv]
    · exact fun t _ ht ↦ by simp [oscTwoPointTaper_apply, hEv, ht]
    · exact fun h0 ↦ (h0 (mem_range.mpr hL)).elim

private lemma oscTwoPoint_even_eval {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFourthOrderStationary X P)
    (hγ0 : ∀ τ : ℤ, processAutocov X P τ = if τ = 0 then 1 else 0)
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0)
    {k : ℕ} (hk : 0 < k) :
    Var[fun ω' ↦ taperedPeriodogram 1 (2 * k) (oscTwoPointTaper (2 * k))
      (fun t ↦ X t ω') (Real.pi / 2); P] = 1 + (1 + (-1 : ℝ) ^ k) ^ 2 / 4 ∧
      Var[fun ω' ↦ welchEstimator 1 2 (2 * k) k (oscTwoPointTaper (2 * k))
        (fun t ↦ X t ω') (Real.pi / 2); P] = (1 + (1 + (-1 : ℝ) ^ k) ^ 2 / 4) / 2 + 1 / 4 := by
  have hEv : Even (2 * k) := even_two_mul k
  have hhalf : (2 * k) / 2 = k := by omega
  have hunit := isUnitTaper_oscTwoPointTaper (by omega : 0 < 2 * k)
  have hcross0 :
      blockCrossCovDFT 1 (2 * k) k 0 (oscTwoPointTaper (2 * k)) (processAutocov X P)
        (Real.pi / 2) = 1 := by
    rw [blockCrossCovDFT_apply, Complex.ofReal_one, one_mul]
    trans (∑ t₁ ∈ range (2 * k), ((oscTwoPointTaper (2 * k) t₁ ^ 2 : ℝ) : ℂ))
    · refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
      rw [Finset.sum_eq_single t₁]
      · rw [show (t₁ : ℤ) - (t₁ : ℤ) - 0 * (k : ℤ) = 0 by ring, hγ0]
        simp only [↓reduceIte, Complex.ofReal_one, mul_one]
        rw [show (((t₁ : ℤ) - (t₁ : ℤ) : ℤ) : ℂ) = 0 by simp, mul_zero,
          Complex.exp_zero, mul_one, ← Complex.ofReal_mul, ← sq]
      · exact fun t₂ _ hne ↦ by
          rw [show (t₁ : ℤ) - (t₂ : ℤ) - 0 * (k : ℤ) = (t₁ : ℤ) - (t₂ : ℤ) by ring, hγ0]
          simp [show (t₁ : ℤ) - (t₂ : ℤ) ≠ 0 by omega]
      · exact fun hnot ↦ (hnot ht₁).elim
    · rw [← Complex.ofReal_sum, isUnitTaper_iff.mp hunit, Complex.ofReal_one]
  have hcomp0 :
      ‖blockCompCovDFT 1 (2 * k) k 0 (oscTwoPointTaper (2 * k)) (processAutocov X P)
        (Real.pi / 2)‖ ^ 2 = (1 + (-1 : ℝ) ^ k) ^ 2 / 4 := by
    rw [blockCompCovDFT_apply, Complex.ofReal_one, one_mul]
    have hdiag : (∑ t₁ ∈ range (2 * k), ∑ t₂ ∈ range (2 * k),
        (oscTwoPointTaper (2 * k) t₁ : ℂ) * (oscTwoPointTaper (2 * k) t₂ : ℂ) *
          (processAutocov X P ((t₁ : ℤ) - (t₂ : ℤ) - 0 * (k : ℤ)) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
            (((t₁ : ℤ) + (t₂ : ℤ) : ℤ) : ℂ) * (1 : ℂ))) =
        ∑ t₁ ∈ range (2 * k), (if t₁ = 0 ∨ t₁ = k then (1 / 2 : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (2 * (t₁ : ℂ))) else 0) := by
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      by_cases ht₁ : t₁ = 0 ∨ t₁ = k
      · have ht₁_mem : t₁ ∈ range (2 * k) := mem_range.mpr (by omega)
        simp only [ht₁, ↓reduceIte]
        rw [Finset.sum_eq_single t₁]
        · rw [show (t₁ : ℤ) - (t₁ : ℤ) - 0 * (k : ℤ) = 0 by ring, hγ0]
          simp only [↓reduceIte, Complex.ofReal_one, mul_one, oscTwoPointTaper_apply, hEv, hhalf,
            ht₁]
          rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by
            rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
            norm_num]
          congr 2; push_cast; ring
        · exact fun t₂ _ hne ↦ by
            rw [show (t₁ : ℤ) - (t₂ : ℤ) - 0 * (k : ℤ) = (t₁ : ℤ) - (t₂ : ℤ) by ring, hγ0]
            simp [show (t₁ : ℤ) - (t₂ : ℤ) ≠ 0 by omega]
        · exact fun hnot ↦ (hnot ht₁_mem).elim
      · simp only [ht₁, ↓reduceIte]
        exact Finset.sum_eq_zero fun t₂ _ ↦ by
          simp only [oscTwoPointTaper_apply, hEv, hhalf, ht₁, ↓reduceIte, Complex.ofReal_zero,
            zero_mul]
    rw [hdiag]
    have hsub : ({0, k} : Finset ℕ) ⊆ range (2 * k) := fun t ht ↦ by
      simp only [mem_insert, mem_singleton, mem_range] at ht ⊢; omega
    rw [← sum_subset hsub (fun t _ ht ↦ by
      simp only [mem_insert, mem_singleton, not_or] at ht
      simp only [ht.1, ht.2, or_self, ↓reduceIte])]
    rw [sum_pair hk.ne]
    have hexpk : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (2 * (k : ℂ))) =
        (-1 : ℂ) ^ k := by
      rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (2 * (k : ℂ)) =
        (k : ℕ) * (((-Real.pi : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_ofReal_mul_I]
      simp [Real.cos_pi, Real.sin_pi]
    simp only [or_true, true_or, ↓reduceIte, Nat.cast_zero, mul_zero, Complex.exp_zero, hexpk]
    rw [show (1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * (-1 : ℂ) ^ k =
        (((1 + (-1 : ℝ) ^ k) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]; norm_num
  have heval1 (f : ℕ → ℕ → ℂ)
      (hzero : ∀ t₁ t₂ : ℕ, ¬(t₁ = k ∧ t₂ = 0) → f t₁ t₂ = 0)
      (hk0 : ‖f k 0‖ = 1 / 2) :
      ‖∑ t₁ ∈ range (2 * k), ∑ t₂ ∈ range (2 * k), f t₁ t₂‖ ^ 2 = 1 / 4 := by
    have hk_mem : k ∈ range (2 * k) := mem_range.mpr (by omega)
    have h0_mem : 0 ∈ range (2 * k) := mem_range.mpr (by omega)
    have hsum : ∑ t₁ ∈ range (2 * k), ∑ t₂ ∈ range (2 * k), f t₁ t₂ = f k 0 := by
      rw [Finset.sum_eq_single k _ (fun h ↦ (h hk_mem).elim)]
      · rw [Finset.sum_eq_single 0 _ (fun h ↦ (h h0_mem).elim)]
        exact fun t₂ _ ht₂ ↦ hzero k t₂ (by simp [ht₂])
      · exact fun t₁ _ ht₁ ↦ Finset.sum_eq_zero fun t₂ _ ↦ hzero t₁ t₂ (by simp [ht₁])
    rw [hsum, hk0]; norm_num
  have hzero_c (t₁ t₂ : ℕ) (hne : ¬(t₁ = k ∧ t₂ = 0)) :
      (oscTwoPointTaper (2 * k) t₁ : ℂ) * (oscTwoPointTaper (2 * k) t₂ : ℂ) *
        (processAutocov X P ((t₁ : ℤ) - (t₂ : ℤ) - 1 * (k : ℤ)) : ℂ) = 0 := by
    by_cases ht₁ : t₁ = 0 ∨ t₁ = k
    · by_cases ht₂ : t₂ = 0 ∨ t₂ = k
      · have hlag : (t₁ : ℤ) - (t₂ : ℤ) - 1 * (k : ℤ) ≠ 0 := by omega
        simp only [hγ0, hlag, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      · simp only [oscTwoPointTaper_apply, hEv, hhalf, ht₂, ↓reduceIte, Complex.ofReal_zero,
          mul_zero, zero_mul]
    · simp only [oscTwoPointTaper_apply, hEv, hhalf, ht₁, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  have hcoeffk0 : (oscTwoPointTaper (2 * k) k : ℂ) * (oscTwoPointTaper (2 * k) 0 : ℂ) *
      (processAutocov X P (((k : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 * (k : ℤ)) : ℂ) = (1 / 2 : ℂ) := by
    rw [show (((k : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 * (k : ℤ)) = 0 by ring, hγ0]
    simp only [↓reduceIte, Complex.ofReal_one, mul_one, oscTwoPointTaper_apply, hEv, hhalf,
      or_true, true_or]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hcross1 :
      ‖blockCrossCovDFT 1 (2 * k) k 1 (oscTwoPointTaper (2 * k)) (processAutocov X P)
        (Real.pi / 2)‖ ^ 2 = 1 / 4 := by
    rw [blockCrossCovDFT_apply, Complex.ofReal_one, one_mul]
    refine heval1 _ (fun t₁ t₂ hne ↦ by rw [hzero_c t₁ t₂ hne, zero_mul]) ?_
    rw [hcoeffk0, norm_mul,
      show ((((k : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℂ) = (k : ℂ) by simp, mul_one,
      show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (k : ℂ) =
        (((-(Real.pi / 2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  have hcomp1 :
      ‖blockCompCovDFT 1 (2 * k) k 1 (oscTwoPointTaper (2 * k)) (processAutocov X P)
        (Real.pi / 2)‖ ^ 2 = 1 / 4 := by
    rw [blockCompCovDFT_apply, Complex.ofReal_one, one_mul]
    refine heval1 _ (fun t₁ t₂ hne ↦ by rw [hzero_c t₁ t₂ hne, zero_mul]) ?_
    rw [hcoeffk0, norm_mul,
      show ((((k : ℕ) : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℂ) = (k : ℂ) by simp, mul_one,
      show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (k : ℂ) =
        (((-(Real.pi / 2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  have hcum0 (d : ℤ) :
      blockCumulantCov 1 (2 * k) k d (oscTwoPointTaper (2 * k)) (fourthCumulant X P)
        (Real.pi / 2) = 0 := by
    simp only [blockCumulantCov_apply, hK0, mul_zero, sum_const_zero]
  have hv_single :
      Var[fun ω' ↦ taperedPeriodogram 1 (2 * k) (oscTwoPointTaper (2 * k))
        (fun t ↦ X t ω') (Real.pi / 2); P] = 1 + (1 + (-1 : ℝ) ^ k) ^ 2 / 4 := by
    have hcov := hX.covariance_blockPeriodogram_eq zero_le_one (2 * k) k 0 0
      (oscTwoPointTaper (2 * k)) (Real.pi / 2)
    simp only [blockPeriodogram_zero, sub_self, covariance_self
      (hX.memLp_two_taperedPeriodogram zero_le_one (2 * k) (oscTwoPointTaper (2 * k))
        (Real.pi / 2)).aemeasurable] at hcov
    rw [hcov, hcross0, norm_one, one_pow, hcomp0, hcum0, add_zero]
  have hv_welch :
      Var[fun ω' ↦ welchEstimator 1 2 (2 * k) k (oscTwoPointTaper (2 * k))
        (fun t ↦ X t ω') (Real.pi / 2); P] = (1 + (1 + (-1 : ℝ) ^ k) ^ 2 / 4) / 2 + 1 / 4 := by
    rw [variance_welchEstimator_eq_sum_add_two_sum_cov hX zero_le_one 2 (2 * k) k
      (oscTwoPointTaper (2 * k)) (Real.pi / 2)]
    have hsum_d : ∑ m ∈ range 2, Var[fun ω' ↦ blockPeriodogram 1 (2 * k) k m
        (oscTwoPointTaper (2 * k)) (fun t ↦ X t ω') (Real.pi / 2); P] =
        2 * (1 + (1 + (-1 : ℝ) ^ k) ^ 2 / 4) := by
      simp_rw [hX.variance_blockPeriodogram_eq zero_le_one (2 * k) k _ (oscTwoPointTaper (2 * k))
        (Real.pi / 2), hv_single]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    have hsum_od : (∑ m ∈ range 2, ∑ m' ∈ Ioo m 2, cov[fun ω' ↦ blockPeriodogram 1 (2 * k) k m
        (oscTwoPointTaper (2 * k)) (fun t ↦ X t ω') (Real.pi / 2),
        fun ω' ↦ blockPeriodogram 1 (2 * k) k m' (oscTwoPointTaper (2 * k))
          (fun t ↦ X t ω') (Real.pi / 2); P]) = 1 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : Ioo 0 2 = {1} := by decide
      have h1 : Ioo 1 2 = ∅ := by decide
      rw [h0, h1, sum_empty, add_zero, sum_singleton,
        hX.covariance_blockPeriodogram_eq zero_le_one (2 * k) k 0 1 (oscTwoPointTaper (2 * k))
          (Real.pi / 2)]
      rw [Nat.cast_one, Nat.cast_zero, sub_zero, hcross1, hcomp1, hcum0]; norm_num
    rw [hsum_d, hsum_od]; norm_num; ring
  exact ⟨hv_single, hv_welch⟩

/-- **Refutation of Theorem 1b under `IsUnitTaper` alone at a fixed frequency $\omega = \pi/2$ and
exact $50\%$ overlap.** For `oscTwoPointTaper`, the variance difference $\mathrm{Var}[\bar{I}_L] -
c\,\mathrm{Var}[I_L]$ oscillates between $5/4 - 2c$ ($L = 4m$) and $3/4 - c$ ($L = 4m+2$), so no
constant $c \in \mathbb{R}$ satisfies Theorem 1b. -/
theorem theorem1b_not_exists_const_oscTwoPointTaper {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    (hγ0 : ∀ τ : ℤ, processAutocov X P τ = if τ = 0 then 1 else 0)
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0) :
    ¬ ∃ c : ℝ, Tendsto (fun L : ℕ ↦
      Var[fun ω' ↦ welchEstimator 1 2 L (L / 2) (oscTwoPointTaper L)
        (fun t ↦ X t ω') (Real.pi / 2); P] -
        c * Var[fun ω' ↦ taperedPeriodogram 1 L (oscTwoPointTaper L)
          (fun t ↦ X t ω') (Real.pi / 2); P]) atTop (nhds 0) := by
  rintro ⟨c, hc⟩
  let g : ℕ → ℝ := fun L ↦
    Var[fun ω' ↦ welchEstimator 1 2 L (L / 2) (oscTwoPointTaper L)
      (fun t ↦ X t ω') (Real.pi / 2); P] -
      c * Var[fun ω' ↦ taperedPeriodogram 1 L (oscTwoPointTaper L)
        (fun t ↦ X t ω') (Real.pi / 2); P]
  have h4 : Tendsto (fun m : ℕ ↦ g (4 * (m + 1))) atTop (nhds (5 / 4 - 2 * c)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
    have hk : 0 < 2 * (m + 1) := by omega
    rcases oscTwoPoint_even_eval hX hγ0 hK0 hk with ⟨hs, hw⟩
    have h4eq : 4 * (m + 1) = 2 * (2 * (m + 1)) := by ring
    have hhalf : 4 * (m + 1) / 2 = 2 * (m + 1) := by omega
    dsimp only [g]; rw [hhalf, h4eq, hs, hw]
    rw [show (-1 : ℝ) ^ (2 * (m + 1)) = 1 by rw [pow_mul]; norm_num]; norm_num; ring
  have h2 : Tendsto (fun m : ℕ ↦ g (4 * (m + 1) + 2)) atTop (nhds (3 / 4 - c)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
    have hk : 0 < 2 * (m + 1) + 1 := by omega
    rcases oscTwoPoint_even_eval hX hγ0 hK0 hk with ⟨hs, hw⟩
    have h2eq : 4 * (m + 1) + 2 = 2 * (2 * (m + 1) + 1) := by ring
    have hhalf : (4 * (m + 1) + 2) / 2 = 2 * (m + 1) + 1 := by omega
    dsimp only [g]; rw [hhalf, h2eq, hs, hw]
    rw [show (-1 : ℝ) ^ (2 * (m + 1) + 1) = -1 by rw [pow_add, pow_mul]; norm_num]; norm_num
  have hsub4 : Tendsto (fun m : ℕ ↦ g (4 * (m + 1))) atTop (nhds 0) :=
    hc.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
  have hsub2 : Tendsto (fun m : ℕ ↦ g (4 * (m + 1) + 2)) atTop (nhds 0) :=
    hc.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
  have h_eq4 := tendsto_nhds_unique hsub4 h4
  have h_eq2 := tendsto_nhds_unique hsub2 h2
  linarith
end Theorem1b

/-! ### Uncentered vs. centered asymptotic distribution -/
section Theorem1c
variable {Ω : Type*} [MeasurableSpace Ω]
private lemma integral_inv_sqrt_mul_welchEstimator_sq_le {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {M : ℕ} (hM : 0 < M) (L S : ℕ) (h : ℕ → ℝ) (ω : ℝ) {C_L : ℝ} (hCL_nn : 0 ≤ C_L)
    (hCL : Var[fun ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P] ≤ C_L / (M : ℝ)) :
    (∫ ω', (((M : ℝ) ^ (-(1 / 2 : ℝ))) * welchEstimator Δ M L S h (fun t ↦ X t ω') ω) ^ 2 ∂P) ≤
      (C_L + (∫ ω', taperedPeriodogram Δ L h (fun t ↦ X t ω') ω ∂P) ^ 2) / (M : ℝ) := by
  let W : Ω → ℝ := fun ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hvar : Var[W; P] = (∫ ω', W ω' ^ 2 ∂P) - (∫ ω', W ω' ∂P) ^ 2 :=
    variance_eq_sub (hX.memLp_two_welchEstimator hΔ M L S h ω)
  rw [integral_welchEstimator_eq_integral_taperedPeriodogram hX hΔ hM L S h ω] at hvar
  rw [show (fun ω' ↦ (((M : ℝ) ^ (-(1 / 2 : ℝ))) * W ω') ^ 2) = fun ω' ↦ (M : ℝ)⁻¹ * W ω' ^ 2
      by ext ω'; rw [mul_pow, rpow_neg_half_sq hM_pos], integral_const_mul, div_eq_mul_inv,
    mul_comm _ (M : ℝ)⁻¹]
  nlinarith [inv_nonneg.mpr hM_pos.le, hCL.trans (div_le_self hCL_nn (by exact_mod_cast hM))]
/-- The uncentered estimator $M^{-1/2} \bar{I}_L(\omega; h)$ converges in $L^2(P)$ to $0$. -/
theorem theorem1c_tendsto_L2_inv_sqrt_mul_welchEstimator_zero {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (L : ℕ) {S : ℕ} (hS : 0 < S) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant X P q.1 q.2.1 q.2.2|)) (ω : ℝ) : Tendsto (fun M : ℕ ↦ ∫ ω',
      (((M : ℝ) ^ (-(1 / 2 : ℝ))) * welchEstimator Δ M L S h (fun t ↦ X t ω') ω) ^ 2 ∂P)
      atTop (nhds 0) := by
  rcases variance_welchEstimator_le_div_M hX hΔ L hS hh hγ hK ω with ⟨C_L, hCL_nn, hCL⟩
  exact tendsto_zero_of_eventually_le_div (C_L + (∫ ω', taperedPeriodogram Δ L h
    (fun t ↦ X t ω') ω ∂P) ^ 2) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_gt_atTop 0).mono fun M hM ↦
      integral_inv_sqrt_mul_welchEstimator_sq_le hX hΔ hM L S h ω hCL_nn (hCL M hM))
/-- The uncentered estimator $M^{-1/2} \bar{I}_L(\omega; h)$ is $\mathcal{O}_p(M^{-1/2})$. -/
theorem theorem1c_isBigOInProb_inv_sqrt_mul_welchEstimator {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (L : ℕ) {S : ℕ} (hS : 0 < S) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant X P q.1 q.2.1 q.2.2|)) (ω : ℝ) : IsBigOInProb P atTop
      (fun (M : ℕ) ω' ↦ ((M : ℝ) ^ (-(1 / 2 : ℝ))) * welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
      (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rcases variance_welchEstimator_le_div_M hX hΔ L hS hh hγ hK ω with ⟨C_L, hCL_nn, hCL⟩
  refine isBigOInProb_of_L2_bound (.of_forall fun M ↦ ((hX.memLp_two_welchEstimator hΔ M L S h
    ω).const_mul _).integrable_sq) ((eventually_gt_atTop 0).mono fun M hM ↦ (Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr hM) _).ne') ⟨C_L + (∫ ω', taperedPeriodogram Δ L h (fun t ↦ X t ω') ω ∂P)
    ^ 2, by positivity, (eventually_gt_atTop 0).mono fun M hM ↦ by
      rw [rpow_neg_half_sq (Nat.cast_pos.mpr hM), ← div_eq_mul_inv]
      exact integral_inv_sqrt_mul_welchEstimator_sq_le hX hΔ hM L S h ω hCL_nn (hCL M hM)⟩
/-- Refutation of any nondegenerate Gaussian weak limit for $M^{-1/2} \bar{I}_L(\omega; h)$. -/
theorem theorem1c_not_tendstoInDistribution_nondegenerate_gaussian {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hX : IsFourthOrderStationary X P) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (L : ℕ) {S : ℕ} (hS : 0 < S) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant X P q.1 q.2.1 q.2.2|)) (ω : ℝ) {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hZ : HasLaw Z (gaussianReal μ v) P') : ¬ TendstoInDistribution (fun (M : ℕ) ω' ↦
      ((M : ℝ) ^ (-(1 / 2 : ℝ))) * welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
      atTop Z (fun _ ↦ P) P' := by
  intro h_dist
  let Y : ℕ → Ω → ℝ := fun M ω' ↦
    ((M : ℝ) ^ (-(1 / 2 : ℝ))) * welchEstimator Δ M L S h (fun t ↦ X t ω') ω
  have hY_L2 (M : ℕ) : MemLp (Y M) 2 P := (hX.memLp_two_welchEstimator hΔ M L S h ω).const_mul _
  have hmeas : TendstoInMeasure P Y atTop (0 : Ω → ℝ) := by
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    have hε2 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [Y, Function.comp_def, ENNReal.ofReal_zero, ENNReal.zero_div] using
        ENNReal.Tendsto.div_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (theorem1c_tendsto_L2_inv_sqrt_mul_welchEstimator_zero hX hΔ L hS hh hγ hK ω))
          (Or.inr hε2)) (.of_forall fun _ ↦ zero_le) (.of_forall fun M ↦ ?_)
    have hsq := (hY_L2 M).integrable_sq
    rw [show {ω' | ε ≤ ‖Y M ω' - (0 : Ω → ℝ) ω'‖} =
        {ω' | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (Y M ω' ^ 2)} by
      ext ω'; simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ← sq_abs (Y M ω'), sq_le_sq₀ hε.le
          (abs_nonneg _)]]
    exact (meas_ge_le_lintegral_div hsq.aestronglyMeasurable.aemeasurable.ennreal_ofReal hε2
      ENNReal.ofReal_ne_top).trans_eq
      (by rw [ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ sq_nonneg _)])
  have hmap_eq : P'.map Z = P.map (0 : Ω → ℝ) := tendstoInDistribution_unique Y h_dist
    (hmeas.tendstoInDistribution fun M ↦ (hY_L2 M).aestronglyMeasurable.aemeasurable)
  rw [hZ.map_eq, show P.map (0 : Ω → ℝ) = gaussianReal 0 0 by
    rw [show (0 : Ω → ℝ) = fun _ ↦ (0 : ℝ) from rfl, Measure.map_const,
      IsProbabilityMeasure.measure_univ, one_smul, gaussianReal_zero_var],
    gaussianReal_ext_iff] at hmap_eq; exact hv.ne' hmap_eq.2
/-- Centered $m$-th block periodogram $I_L^m(\omega; h) - \mathbb{E}[I_L(\omega; h)]$. -/
noncomputable def centeredBlockPeriodogram (P : Measure Ω) (Δ : ℝ) (L S : ℕ) (h : ℕ → ℝ)
    (X : ℤ → Ω → ℝ) (ω : ℝ) (m : ℕ) (ω' : Ω) : ℝ :=
  blockPeriodogram Δ L S m h (fun t ↦ X t ω') ω -
    ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P
/-- Definitional equality for `centeredBlockPeriodogram`. -/
lemma centeredBlockPeriodogram_def (P : Measure Ω) (Δ : ℝ) (L S : ℕ) (h : ℕ → ℝ) (X : ℤ → Ω → ℝ)
    (ω : ℝ) (m : ℕ) : centeredBlockPeriodogram P Δ L S h X ω m = fun ω' : Ω ↦
      blockPeriodogram Δ L S m h (fun t ↦ X t ω') ω -
        ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P := by rfl
/-- Pointwise evaluation of `centeredBlockPeriodogram`. -/
@[simp, grind =] lemma centeredBlockPeriodogram_apply (P : Measure Ω) (Δ : ℝ) (L S : ℕ)
    (h : ℕ → ℝ) (X : ℤ → Ω → ℝ) (ω : ℝ) (m : ℕ) (ω' : Ω) :
    centeredBlockPeriodogram P Δ L S h X ω m ω' = blockPeriodogram Δ L S m h (fun t ↦ X t ω') ω -
      ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P := by rfl
/-- Centered $M^{1/2}$-scaled CLT for Welch's estimator under $\alpha$-mixing. -/
theorem theorem1c_tendstoInDistribution_centered_welchEstimator_gaussian {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) {L S : ℕ} {h : ℕ → ℝ}
    {ω σ : ℝ} (hX : IsFourthOrderStationary X P) (hmeas : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryProcess (centeredBlockPeriodogram P Δ L S h X ω) P)
    (hLp12 : MemLp (centeredBlockPeriodogram P Δ L S h X ω 0) 12 P) (hα : (natProcessAlphaMixing
      (centeredBlockPeriodogram P Δ L S h X ω) P) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ))
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = Var[centeredBlockPeriodogram P Δ L S h X ω 0; P] +
      2 * ∑' k : ℕ, cov[centeredBlockPeriodogram P Δ L S h X ω 0,
        centeredBlockPeriodogram P Δ L S h X ω (k + 1); P])
    (hZ : HasLaw Z (gaussianReal 0 1) P') : TendstoInDistribution (fun (M : ℕ) ω' ↦
      Real.sqrt (M : ℝ) * (welchEstimator Δ M L S h (fun t ↦ X t ω') ω -
        ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P) / σ) atTop Z (fun _ ↦ P) P' := by
  have hmeas_c (m : ℕ) : Measurable (centeredBlockPeriodogram P Δ L S h X ω m) := by
    simp only [centeredBlockPeriodogram_def, blockPeriodogram_eq_double_sum hΔ]
    exact (Measurable.const_mul (Finset.measurable_sum _ fun t₁ _ ↦ Finset.measurable_sum _
      fun t₂ _ ↦ (measurable_const.mul ((hmeas _).mul (hmeas _))).mul measurable_const) Δ).sub
      measurable_const
  have hint0 : (∫ ω', centeredBlockPeriodogram P Δ L S h X ω 0 ω' ∂P) = 0 := by
    simp_rw [centeredBlockPeriodogram_apply]
    rw [integral_sub (hX.integrable_blockPeriodogram hΔ L S 0 h ω) (integrable_const _),
      hX.integral_blockPeriodogram_eq hΔ L S 0 h ω]; simp
  rw [show (fun (M : ℕ) ω' ↦ Real.sqrt (M : ℝ) * (welchEstimator Δ M L S h (fun t ↦ X t ω') ω -
      ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P) / σ) = fun (M : ℕ) ω' ↦
      (∑ i ∈ range M, centeredBlockPeriodogram P Δ L S h X ω i ω') / (σ * Real.sqrt (M : ℝ)) by
    ext M ω'; rcases Nat.eq_zero_or_pos M with rfl | hM; · simp [welchEstimator_apply]
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    simp only [centeredBlockPeriodogram_apply, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, welchEstimator_apply]
    field_simp [hM_pos.ne', (Real.sqrt_pos.mpr hM_pos).ne', hσ_pos.ne']
    rw [Real.sq_sqrt hM_pos.le]]
  exact hstat.tendstoInDistribution_sum_range_div_of_alphaMixing hmeas_c hint0 hLp12 hα hσ_pos
    hσ_sq hZ
end Theorem1c

/-! ### Fejér bias bounds for Welch's estimator under the uniform taper -/
section Remark1Fejer
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Finite-sample $O(1/L)$ bias bound for uniform Welch under $\sum |\tau| |\gamma| < \infty$. -/
theorem remark1_abs_bias_welchEstimator_uniformTaper_le {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (S : ℕ) (hγ : Summable (fun τ : ℤ ↦
      |processAutocov X P τ|)) (hγ1 : Summable (fun τ : ℤ ↦ |(τ : ℝ)| * |processAutocov X P τ|))
    (ω : ℝ) : |(∫ ω', welchEstimator Δ M L S (uniformTaper L) (fun t ↦ X t ω') ω ∂P) -
      spectralDensity Δ (processAutocov X P) ω| ≤
      (Δ * ∑' τ : ℤ, |(τ : ℝ)| * |processAutocov X P τ|) / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let c : ℤ → ℝ := fun τ ↦ max 0 (1 - |(τ : ℝ)| / (L : ℝ))
  let E (τ : ℤ) := Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))
  let g2 (τ : ℤ) : ℂ := (processAutocov X P τ : ℂ) * E τ
  let g1 (τ : ℤ) : ℂ := (c τ : ℂ) * (processAutocov X P τ : ℂ) * E τ
  have hg2_norm (τ : ℤ) : ‖g2 τ‖ = |processAutocov X P τ| := by
    dsimp only [g2, E]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_exp_neg_I_mul_int, mul_one]
  have hc_le1 (τ : ℤ) : c τ ≤ 1 := max_le zero_le_one (sub_le_self 1 (by positivity))
  have hg2 : Summable g2 := Summable.of_norm_bounded hγ fun τ ↦ (hg2_norm τ).le
  have hg1 : Summable g1 := Summable.of_norm_bounded hγ fun τ ↦ by
    rw [show g1 τ = (c τ : ℂ) * g2 τ by dsimp [g1, g2]; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _), hg2_norm]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc_le1 τ)
  rw [integral_welchEstimator_eq_integral_taperedPeriodogram hX hΔ hM L S (uniformTaper L) ω,
    ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    integral_taperedPeriodogram_eq_double_sum hX hΔ L (uniformTaper L) ω,
    ← blockCrossCovDFT_zero_eq_ofReal Δ L S (uniformTaper L) hX.processAutocov_neg ω,
    blockCrossCovDFT_uniformTaper_eq_tsum hL Δ S 0 (processAutocov X P) ω,
    ofReal_spectralDensity_eq_tsum Δ hX.processAutocov_neg hγ ω]
  simp only [zero_mul, Int.cast_zero, mul_zero, Complex.exp_zero, one_mul, add_zero]
  change ‖(Δ : ℂ) * ∑' τ : ℤ, g1 τ - (Δ : ℂ) * ∑' τ : ℤ, g2 τ‖ ≤ _
  rw [← mul_sub, ← hg1.tsum_sub hg2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hΔ]
  have hsum_le : ∑' τ : ℤ, ‖g1 τ - g2 τ‖ ≤
      (∑' τ : ℤ, |(τ : ℝ)| * |processAutocov X P τ|) / (L : ℝ) := by
    refine (Summable.tsum_le_tsum (fun τ ↦ ?_) (hg1.sub hg2).norm (by
      simpa only [div_eq_inv_mul, mul_assoc] using hγ1.mul_left (L : ℝ)⁻¹ :
      Summable fun τ : ℤ ↦ (|(τ : ℝ)| / (L : ℝ)) * |processAutocov X P τ|)).trans_eq ?_
    · rw [show g1 τ - g2 τ = ((c τ - 1 : ℝ) : ℂ) * g2 τ by dsimp [g1, g2]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, hg2_norm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr
        ⟨by linarith [le_max_right (0 : ℝ) (1 - |(τ : ℝ)| / (L : ℝ))],
         by linarith [hc_le1 τ, div_nonneg (abs_nonneg (τ : ℝ)) hL_pos.le]⟩) (abs_nonneg _)
    · rw [div_eq_inv_mul, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  exact (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (hg1.sub hg2).norm).trans hsum_le)
    hΔ).trans_eq (mul_div_assoc _ _ _).symm
/-- Fejér bias bound for $K_L$-Lipschitz spectral densities under uniform taper ($L \ge 2$). -/
theorem remark1_abs_bias_welchEstimator_fejer_lipschitz_le {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ)
    {M L : ℕ} (hM : 0 < M) (hL : 2 ≤ L) (S : ℕ) (hγ : Summable (fun τ : ℤ ↦
      |processAutocov X P τ|)) {K_L : ℝ} (hK_nn : 0 ≤ K_L) (hlip : ∀ x y : ℝ,
      |spectralDensity Δ (processAutocov X P) x - spectralDensity Δ (processAutocov X P) y| ≤
      K_L * |x - y|) (ω : ℝ) : |(∫ ω', welchEstimator Δ M L S (uniformTaper L) (fun t ↦ X t ω') ω
      ∂P) - spectralDensity Δ (processAutocov X P) ω| ≤ (K_L * Real.pi / (Δ * (L : ℝ))) * (1 +
      Real.log (L : ℝ)) := by
  have hL_pos : 0 < L := by omega
  have hL_rpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  let f := spectralDensity Δ (processAutocov X P)
  let a : ℝ := Real.pi / Δ; let δ : ℝ := Real.pi / (Δ * (L : ℝ))
  have ha_pos : 0 < a := div_pos Real.pi_pos hΔ; have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < a := div_lt_div_of_pos_left Real.pi_pos hΔ
    (lt_mul_of_one_lt_right hΔ (by exact_mod_cast (by omega : 1 < L)))
  have hf_c : Continuous f := continuous_spectralDensity Δ hγ
  have hfej_c : Continuous (fejerKernel Δ L) := by rw [fejerKernel_def]; fun_prop
  have hfej_one : (∫ u in (-a)..a, fejerKernel Δ L u) = 1 := by
    simpa only [a, neg_div] using integral_fejerKernel hΔ hL_pos
  have hsplit (ψ : ℝ → ℝ) (hψ : Continuous ψ) : (∫ u in (-a)..a, ψ u) =
      (∫ u in (-a)..(-δ), ψ u) + (∫ u in (-δ)..δ, ψ u) + (∫ u in δ..a, ψ u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hψ.intervalIntegrable (-a) δ)
      (hψ.intervalIntegrable δ a), ← intervalIntegral.integral_add_adjacent_intervals
      (hψ.intervalIntegrable (-a) (-δ)) (hψ.intervalIntegrable (-δ) δ)]
  let g : ℝ → ℝ := fun u ↦ |f (ω - u) - f ω| * fejerKernel Δ L u
  have hg_c : Continuous g :=
    (((hf_c.comp (continuous_const.sub continuous_id)).sub continuous_const).abs).mul hfej_c
  have habs_le : |(∫ ω', welchEstimator Δ M L S (uniformTaper L) (fun t ↦ X t ω') ω ∂P) - f ω| ≤
      ∫ u in (-a)..a, g u := by
    have hE : (∫ ω', welchEstimator Δ M L S (uniformTaper L) (fun t ↦ X t ω') ω ∂P) =
        ∫ u in (-a)..a, f (ω - u) * fejerKernel Δ L u := by
      simpa only [a, neg_div, spectralWindow_uniformTaper] using
        integral_welchEstimator_eq_conv_spectralWindow hX hΔ hM S
          (isUnitTaper_uniformTaper hL_pos) hγ ω
    have hfω_c : Continuous fun u ↦ f (ω - u) * fejerKernel Δ L u :=
      (hf_c.comp (continuous_const.sub continuous_id)).mul hfej_c
    rw [hE, show f ω = ∫ u in (-a)..a, f ω * fejerKernel Δ L u by
        rw [intervalIntegral.integral_const_mul, hfej_one, mul_one],
      ← intervalIntegral.integral_sub (hfω_c.intervalIntegrable _ _)
        ((hfej_c.const_mul (f ω)).intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans_eq
      (intervalIntegral.integral_congr fun u _ ↦ ?_)
    dsimp only [g]; rw [← sub_mul, abs_mul, abs_of_nonneg (fejerKernel_nonneg hΔ.le L u)]
  have hcenter : (∫ u in (-δ)..δ, g u) ≤ K_L * δ := by
    have hfej_le1 : (∫ u in (-δ)..δ, fejerKernel Δ L u) ≤ 1 := by
      linarith [hsplit _ hfej_c, intervalIntegral.integral_nonneg (μ := volume) (by linarith :
        -a ≤ -δ) fun u _ ↦ fejerKernel_nonneg hΔ.le L u, intervalIntegral.integral_nonneg
        (μ := volume) hδ_lt.le fun u _ ↦ fejerKernel_nonneg hΔ.le L u]
    refine ((intervalIntegral.integral_mono_on (by linarith) (hg_c.intervalIntegrable _ _)
      ((hfej_c.const_mul (K_L * δ)).intervalIntegrable _ _) fun u hu ↦
        mul_le_mul_of_nonneg_right ((hlip (ω - u) ω).trans (by
          rw [sub_sub_cancel_left, abs_neg]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr hu) hK_nn))
        (fejerKernel_nonneg hΔ.le L u)).trans_eq (intervalIntegral.integral_const_mul _ _)).trans
      (mul_le_of_le_one_right (mul_nonneg hK_nn hδ_pos.le) hfej_le1)
  have hwings : (∫ u in (-a)..(-δ), g u) + (∫ u in δ..a, g u) ≤
      (K_L * Real.pi / (Δ * (L : ℝ))) * Real.log (L : ℝ) := by
    have hgn : Continuous fun u ↦ g (-u) := hg_c.comp continuous_neg
    rw [show (∫ u in (-a)..(-δ), g u) = ∫ u in δ..a, g (-u) by simpa only [neg_neg] using
      (intervalIntegral.integral_comp_neg g (a := δ) (b := a)).symm,
      ← intervalIntegral.integral_add (hgn.intervalIntegrable _ _) (hg_c.intervalIntegrable _ _)]
    refine (intervalIntegral.integral_mono_on hδ_lt.le ((hgn.add hg_c).intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable (u := fun u ↦ (K_L * Real.pi / (Δ * (L : ℝ))) * u⁻¹) <|
        by rw [Set.uIcc_of_le hδ_lt.le]; exact continuousOn_const.mul (continuousOn_inv₀.mono
          fun u hu ↦ (hδ_pos.trans_le hu.1).ne')) fun u hu ↦ ?_).trans_eq (by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ_pos ha_pos,
          show a / δ = (L : ℝ) by dsimp [a, δ]; field_simp])
    have hu_pos : 0 < u := hδ_pos.trans_le hu.1
    have hsin_gt : u * Δ / Real.pi ≤ Real.sin (u * Δ / 2) := le_of_eq_of_le (by ring)
      (Real.mul_le_sin (by positivity) (by linarith [(le_div_iff₀ hΔ).mp hu.2]))
    have hK_bnd : g (-u) + g u ≤ (2 * K_L * u) * fejerKernel Δ L u := by
      dsimp only [g]; rw [sub_neg_eq_add, fejerKernel_neg]
      nlinarith [fejerKernel_nonneg hΔ.le L u, (hlip (ω + u) ω).trans_eq
        (by rw [add_sub_cancel_left, abs_of_nonneg hu_pos.le]), (hlip (ω - u) ω).trans_eq
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hu_pos.le])]
    refine hK_bnd.trans ((mul_le_mul_of_nonneg_left ((fejerKernel_le_div_mul_sin_sq hΔ.le L
      (lt_of_lt_of_le (by positivity) hsin_gt).ne').trans (div_le_div_of_nonneg_left hΔ.le
      (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsin_gt 2)
      (by positivity)))) (by positivity : 0 ≤ 2 * K_L * u)).trans_eq ?_)
    field_simp [hΔ.ne', hL_rpos.ne', hu_pos.ne', Real.pi_pos.ne']
  have htot : (∫ u in (-a)..(-δ), g u) + (∫ u in (-δ)..δ, g u) + (∫ u in δ..a, g u) ≤
      (K_L * Real.pi / (Δ * (L : ℝ))) * Real.log (L : ℝ) + K_L * δ := by linarith
  exact ((habs_le.trans_eq (hsplit g hg_c)).trans htot).trans_eq (by dsimp [δ]; ring)
end Remark1Fejer

end Papers.arxiv_2312_13643
