module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pishtiwan Othman Sabir, Ravi P. Agarwal,
   Shabaz Jalil MohammedFaeq, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, Thabet Abdeljawad,
   "Hankel determinant for a general subclass of m-fold symmetric bi-univalent functions defined
   by Ruscheweyh operator", arXiv:2304.11695 (v1), https://arxiv.org/abs/2304.11695. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BiUnivalent.MFold
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import Papers.arxiv_2304_11695.Caratheodory

/-!
# $m$-Fold Symmetric Bi-Univalent Functions, Hankel Determinants, and Rotational Equivariance

This module develops the Hankel determinant evaluation and rotational equivariance results in
Section 1 of `arXiv:2304.11695v1` on the canonical carriers
`Complex.IsMFoldBiUnivalent` (`PaperLib.Analysis.BiUnivalent.MFold`) and
`Complex.taylorHankelDet` (`PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel`):

* Evaluation of the second Hankel determinant $H_2(2) = a_2 a_4 - a_3^2$
  (`taylorHankelDet_two_two`, eq. (1.4)).
* Rotational conjugation $z \mapsto e^{-i\theta} f(e^{i\theta} z)$ on $\Sigma_m$
  (`isMFoldBiUnivalent_rotateConj`) and rotational phase shifts $z \mapsto h(e^{i\theta} z)$ on
  $\mathcal{P}_m$ (`isMFoldSymmetricCaratheodory_rotateCaratheodory`), preserving
  $|a_{m+1} a_{3m+1} - a_{2m+1}^2|$ while aligning $p_m \in [0, 2]$.

## Main declarations

* `Papers.arxiv_2304_11695.taylorHankelDet_two_two`: evaluation of the second Hankel
  determinant $H_2(2) = a_2 a_4 - a_3^2$ on `Complex.taylorHankelDet`.
* `Papers.arxiv_2304_11695.rotateConj`, `Papers.arxiv_2304_11695.rotateCaratheodory`:
  rotational conjugation on $\Sigma_m$ and phase rotation on $\mathcal{P}_m$.
* `Papers.arxiv_2304_11695.isMFoldBiUnivalent_rotateConj`,
  `Papers.arxiv_2304_11695.norm_hankelDet_mFold_rotateConj`,
  `Papers.arxiv_2304_11695.exists_rotateCaratheodory_coeff_nonneg_real`: rotational invariance of
  $|a_{m+1} a_{3m+1} - a_{2m+1}^2|$ and phase alignment of $p_m$.

## Source correspondence

In `Hankel-Sabir-etal-2023.tex` (`arXiv:2304.11695v1`, Section 1):

* Equation (1.3) (L147): `Complex.IsBiUnivalent.taylorCoeffZero_biUnivalentInv_two`,
  `Complex.IsBiUnivalent.taylorCoeffZero_biUnivalentInv_three`,
  `Complex.IsBiUnivalent.taylorCoeffZero_biUnivalentInv_four` (`PaperLib`).
* Equation (1.4) (L167–190): `Complex.taylorHankelDet`,
  `Complex.IsNormalizedAnalytic.taylorHankelDet_two_one` (`PaperLib`), and
  `taylorHankelDet_two_two`.
* Equation (1.7) (L214–220): `Complex.IsMFoldBiUnivalent`,
  `Complex.IsMFoldBiUnivalent.biUnivalentInv`,
  `Complex.IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_add_one`,
  `Complex.IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_two_mul_add_one`,
  `Complex.IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_three_mul_add_one`,
  `Complex.isMFoldBiUnivalent_one_iff` (`PaperLib`).
-/

@[expose] public section

namespace Complex
export PaperLib.Complex (IsMFoldBiUnivalent)
end Complex

open Filter Metric Set Topology

namespace Papers.arxiv_2304_11695

/-! ### Second Hankel determinant $H_{2,2}(f) = a_2 a_4 - a_3^2$ (eq. (1.4)) -/

section HankelDeterminant

/-- Evaluation of the second Taylor Hankel determinant $H_{2,2}(f) = a_2 a_4 - a_3^2$
(`Complex.taylorHankelDet f 2 2`, eq. (1.4)). -/
theorem taylorHankelDet_two_two (f : ℂ → ℂ) :
    Complex.taylorHankelDet f 2 2 =
      Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 -
        Complex.taylorCoeffZero f 3 ^ 2 := by
  rw [Complex.taylorHankelDet_def, Complex.coeffHankelDet_two]

end HankelDeterminant

/-! ### Rotational conjugation on $\Sigma_m$ and phase rotation on $\mathcal{P}_m$ -/

section Rotation

/-- Rotational conjugation $f_\theta(z) = e^{-i\theta} f(e^{i\theta} z)$ on the unit disc. -/
noncomputable def rotateConj (θ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-(θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I) * z)

/-- Phase rotation $h_\theta(z) = h(e^{i\theta} z)$ of a function on the unit disc. -/
noncomputable def rotateCaratheodory (θ : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  h (Complex.exp ((θ : ℂ) * Complex.I) * z)

/-- Evaluation lemma for `rotateCaratheodory`. -/
@[simp] theorem rotateCaratheodory_apply (θ : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    rotateCaratheodory θ h z = h (Complex.exp ((θ : ℂ) * Complex.I) * z) := rfl

private lemma norm_exp_ofReal_mul_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  simp

private lemma exp_ofReal_mul_I_mul_mem_ball (θ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp ((θ : ℂ) * Complex.I) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact hz

private lemma isNormalizedCaratheodory_differentiableOn {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedCaratheodory h) :
    DifferentiableOn ℂ h (Metric.ball 0 1) :=
  (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hh).1).1

/-- Taylor coefficients of `rotateConj θ f` at `n + 1`. -/
theorem taylorCoeffZero_rotateConj_succ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (θ : ℝ) (n : ℕ) :
    Complex.taylorCoeffZero (rotateConj θ f) (n + 1) =
      Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) * Complex.taylorCoeffZero f (n + 1) := by
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hc_inv : Complex.exp (-(θ : ℂ) * Complex.I) = c⁻¹ := by
    dsimp only [c]; rw [← Complex.exp_neg]; congr 1; ring
  have hcomp := taylorCoeffZero_comp_const_mul c
    (analyticAt_zero_of_differentiableOn_ball one_pos hf) (n + 1)
  have hcmul := taylorCoeffZero_const_mul (Complex.exp (-(θ : ℂ) * Complex.I))
    (fun z ↦ f (c * z)) (n + 1)
  change Complex.taylorCoeffZero
    (fun z ↦ Complex.exp (-(θ : ℂ) * Complex.I) * f (c * z)) (n + 1) = _
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  rw [hcmul, hcomp, hc_inv, pow_succ', ← mul_assoc, inv_mul_cancel_left₀ hc_ne]
  dsimp only [c]
  rw [← Complex.exp_nat_mul]

/-- Taylor coefficients of `rotateCaratheodory θ h` at `n`. -/
theorem taylorCoeffZero_rotateCaratheodory {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (θ : ℝ) (n : ℕ) :
    Complex.taylorCoeffZero (rotateCaratheodory θ h) n =
      Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) * Complex.taylorCoeffZero h n := by
  have hcomp := taylorCoeffZero_comp_const_mul
    (Complex.exp ((θ : ℂ) * Complex.I)) (analyticAt_zero_of_differentiableOn_ball one_pos hh) n
  change Complex.taylorCoeffZero (fun z ↦ h (Complex.exp ((θ : ℂ) * Complex.I) * z)) n = _
  rw [hcomp, ← Complex.exp_nat_mul]

/-- Rotational phase shift preserves membership in `Complex.IsMFoldSymmetricCaratheodory m`. -/
theorem isMFoldSymmetricCaratheodory_rotateCaratheodory {m : ℕ} {h : ℂ → ℂ}
    (hh : Complex.IsMFoldSymmetricCaratheodory m h) (θ : ℝ) :
    Complex.IsMFoldSymmetricCaratheodory m (rotateCaratheodory θ h) := by
  have hh_diff := isNormalizedCaratheodory_differentiableOn hh.isNormalizedCaratheodory
  have hdiff : DifferentiableOn ℂ (rotateCaratheodory θ h) (Metric.ball 0 1) :=
    hh_diff.comp ((differentiableOn_const _).mul differentiableOn_id)
      fun _ hz ↦ exp_ofReal_mul_I_mul_mem_ball θ hz
  have h0 : rotateCaratheodory θ h 0 = 1 := by
    simp [rotateCaratheodory,
      (Complex.isNormalizedCaratheodory_iff.mp hh.isNormalizedCaratheodory).2]
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (rotateCaratheodory θ h z).re := fun z hz ↦
    (hh.isNormalizedCaratheodory.re_pos (exp_ofReal_mul_I_mul_mem_ball θ hz)).le
  refine PaperLib.Complex.isMFoldSymmetricCaratheodory_def.mpr
    ⟨hh.one_le, Complex.isNormalizedCaratheodory_iff.mpr
      ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hdiff, hre⟩, h0⟩, fun n hn ↦ ?_⟩
  rw [taylorCoeffZero_rotateCaratheodory hh_diff θ n,
    hh.taylorCoeffZero_eq_zero hn, mul_zero]

/-- Rotational conjugation preserves `Complex.IsMFoldSymmetricAnalytic m`. -/
theorem isMFoldSymmetricAnalytic_rotateConj {m : ℕ} {f : ℂ → ℂ}
    (hf : Complex.IsMFoldSymmetricAnalytic m f) (θ : ℝ) :
    Complex.IsMFoldSymmetricAnalytic m (rotateConj θ f) := by
  have hf_norm := hf.isNormalizedAnalytic
  have hdiff : DifferentiableOn ℂ (rotateConj θ f) (Metric.ball 0 1) :=
    (differentiableOn_const _).mul
      (hf_norm.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id)
        fun _ hz ↦ exp_ofReal_mul_I_mul_mem_ball θ hz)
  have h0 : rotateConj θ f 0 = 0 := by simp [rotateConj, hf_norm.map_zero]
  have hd0 : deriv (rotateConj θ f) 0 = 1 := by
    rw [← Complex.taylorCoeffZero_one,
      taylorCoeffZero_rotateConj_succ hf_norm.differentiableOn θ 0]
    simp [hf_norm.taylorCoeffZero_eq_one]
  refine PaperLib.Complex.isMFoldSymmetricAnalytic_def.mpr
    ⟨hf.one_le, Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, h0, hd0⟩, fun n hn ↦ ?_⟩
  rcases n with _ | k
  · rw [Complex.taylorCoeffZero_zero, h0]
  · rw [taylorCoeffZero_rotateConj_succ hf_norm.differentiableOn θ k,
      hf.taylorCoeffZero_eq_zero hn, mul_zero]

/-- Rotational conjugation preserves `Complex.IsSchlicht`. -/
theorem isSchlicht_rotateConj {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) (θ : ℝ) :
    Complex.IsSchlicht (rotateConj θ f) := by
  have hnorm : Complex.IsNormalizedAnalytic (rotateConj θ f) :=
    (isMFoldSymmetricAnalytic_rotateConj
      (PaperLib.Complex.isMFoldSymmetricAnalytic_one_iff.mpr hf.isNormalizedAnalytic)
      θ).isNormalizedAnalytic
  refine Complex.isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hnorm, ?_⟩
  intro z₁ hz₁ z₂ hz₂ heq
  change Complex.exp (-(θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I) * z₁) =
    Complex.exp (-(θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I) * z₂) at heq
  have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) heq
  have h2 := hf.injOn (exp_ofReal_mul_I_mul_mem_ball θ hz₁)
    (exp_ofReal_mul_I_mul_mem_ball θ hz₂) h1
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) h2

/-- Rotational conjugation preserves `Complex.IsBiUnivalent` and commutes with
`Complex.biUnivalentInv` on `Metric.ball 0 1`. -/
theorem isBiUnivalent_rotateConj {f : ℂ → ℂ} (hf : Complex.IsBiUnivalent f) (θ : ℝ) :
    Complex.IsBiUnivalent (rotateConj θ f) ∧
      Set.EqOn (Complex.biUnivalentInv (rotateConj θ f))
        (rotateConj θ (Complex.biUnivalentInv f)) (Metric.ball 0 1) := by
  have hf_rot : Complex.IsSchlicht (rotateConj θ f) := isSchlicht_rotateConj hf.isSchlicht θ
  have hg_rot : Complex.IsSchlicht (rotateConj θ (Complex.biUnivalentInv f)) :=
    isSchlicht_rotateConj hf.isSchlicht_biUnivalentInv θ
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hc_inv : Complex.exp (-(θ : ℂ) * Complex.I) = c⁻¹ := by
    dsimp only [c]; rw [← Complex.exp_neg]; congr 1; ring
  have hinv : Complex.IsLocalInverseAtZero (rotateConj θ f)
      (rotateConj θ (Complex.biUnivalentInv f)) := by
    obtain ⟨_, _, hev⟩ := Complex.isLocalInverseAtZero_iff.mp
      hf.isLocalInverseAtZero_biUnivalentInv
    refine Complex.isLocalInverseAtZero_iff.mpr
      ⟨hg_rot.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
        hg_rot.map_zero, ?_⟩
    have htend : Tendsto (fun w : ℂ ↦ c * w) (𝓝 0) (𝓝 0) := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul c).continuousAt.tendsto
    filter_upwards [htend.eventually hev] with w hw
    simp only [Function.comp_apply, id_eq] at hw ⊢
    dsimp only [rotateConj]
    rw [hc_inv]
    change c⁻¹ * f (c * (c⁻¹ * Complex.biUnivalentInv f (c * w))) = w
    rw [mul_inv_cancel_left₀ (Complex.exp_ne_zero _), hw,
      inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  have hbi : Complex.IsBiUnivalent (rotateConj θ f) :=
    Complex.isBiUnivalent_iff.mpr ⟨hf_rot, rotateConj θ (Complex.biUnivalentInv f), hg_rot, hinv⟩
  exact ⟨hbi, (hbi.eqOn_biUnivalentInv hg_rot.differentiableOn hinv).symm⟩

/-- Rotational conjugation preserves `Complex.IsMFoldBiUnivalent m`. -/
theorem isMFoldBiUnivalent_rotateConj {m : ℕ} {f : ℂ → ℂ}
    (hf : Complex.IsMFoldBiUnivalent m f) (θ : ℝ) :
    Complex.IsMFoldBiUnivalent m (rotateConj θ f) :=
  PaperLib.Complex.isMFoldBiUnivalent_iff.mpr
    ⟨isMFoldSymmetricAnalytic_rotateConj hf.isMFoldSymmetricAnalytic θ,
      (isBiUnivalent_rotateConj hf.isBiUnivalent θ).1⟩

/-- The magnitude $|a_{m+1} a_{3m+1} - a_{2m+1}^2|$ is invariant under rotational conjugation
`rotateConj θ f`. -/
theorem norm_hankelDet_mFold_rotateConj {m : ℕ} {f : ℂ → ℂ}
    (hf : Complex.IsMFoldSymmetricAnalytic m f) (θ : ℝ) :
    ‖Complex.taylorCoeffZero (rotateConj θ f) (m + 1) *
        Complex.taylorCoeffZero (rotateConj θ f) (3 * m + 1) -
      Complex.taylorCoeffZero (rotateConj θ f) (2 * m + 1) ^ 2‖ =
    ‖Complex.taylorCoeffZero f (m + 1) *
        Complex.taylorCoeffZero f (3 * m + 1) -
      Complex.taylorCoeffZero f (2 * m + 1) ^ 2‖ := by
  have hdiff := hf.isNormalizedAnalytic.differentiableOn
  rw [taylorCoeffZero_rotateConj_succ hdiff θ m,
    taylorCoeffZero_rotateConj_succ hdiff θ (2 * m),
    taylorCoeffZero_rotateConj_succ hdiff θ (3 * m)]
  set e : ℂ := Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I))
  have he2 : Complex.exp (((2 * m : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) = e ^ 2 := by
    dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he3 : Complex.exp (((3 * m : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) = e ^ 3 := by
    dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [he2, he3]
  have hfac : (e * Complex.taylorCoeffZero f (m + 1)) *
      (e ^ 3 * Complex.taylorCoeffZero f (3 * m + 1)) -
      (e ^ 2 * Complex.taylorCoeffZero f (2 * m + 1)) ^ 2 =
    e ^ 4 * (Complex.taylorCoeffZero f (m + 1) *
      Complex.taylorCoeffZero f (3 * m + 1) -
      Complex.taylorCoeffZero f (2 * m + 1) ^ 2) := by ring
  rw [hfac, norm_mul, norm_pow]
  have he_norm : ‖e‖ = 1 := by
    have he_eq : e = Complex.exp ((((m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [e]; push_cast; congr 1; ring
    rw [he_eq, norm_exp_ofReal_mul_I]
  rw [he_norm, one_pow, one_mul]

/-- Given any `p ∈ Complex.IsMFoldSymmetricCaratheodory m`, there exists a phase `θ : ℝ` such
that `rotateCaratheodory θ p` has real nonnegative `m`-th coefficient
`(taylorCoeffZero (rotateCaratheodory θ p) m).im = 0` and
`0 ≤ (taylorCoeffZero (rotateCaratheodory θ p) m).re`. -/
theorem exists_rotateCaratheodory_coeff_nonneg_real {m : ℕ} {p : ℂ → ℂ}
    (hp : Complex.IsMFoldSymmetricCaratheodory m p) :
    ∃ θ : ℝ,
      (Complex.taylorCoeffZero (rotateCaratheodory θ p) m).im = 0 ∧
      0 ≤ (Complex.taylorCoeffZero (rotateCaratheodory θ p) m).re := by
  have hm_pos : 0 < m := hp.one_le
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hp_diff := isNormalizedCaratheodory_differentiableOn hp.isNormalizedCaratheodory
  let c : ℂ := Complex.taylorCoeffZero p m
  let θ : ℝ := -(Complex.arg c) / (m : ℝ)
  have hmul : Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) * c = (‖c‖ : ℂ) := by
    have harg : (m : ℂ) * ((θ : ℂ) * Complex.I) = -(Complex.arg c : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; field_simp [hm_ne]
    rw [harg]
    have hdecomp := Complex.norm_mul_exp_arg_mul_I c
    calc Complex.exp (-(Complex.arg c : ℂ) * Complex.I) * c
        = Complex.exp (-(Complex.arg c : ℂ) * Complex.I) *
            ((‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) := by rw [hdecomp]
      _ = (‖c‖ : ℂ) * (Complex.exp (-(Complex.arg c : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg c : ℂ) * Complex.I)) := by ring
      _ = (‖c‖ : ℂ) * Complex.exp (-(Complex.arg c : ℂ) * Complex.I +
            (Complex.arg c : ℂ) * Complex.I) := by rw [← Complex.exp_add]
      _ = (‖c‖ : ℂ) := by simp
  refine ⟨θ, ?_, ?_⟩
  · rw [taylorCoeffZero_rotateCaratheodory hp_diff θ m]
    change (Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) * c).im = 0
    rw [hmul, Complex.ofReal_im]
  · rw [taylorCoeffZero_rotateCaratheodory hp_diff θ m]
    change 0 ≤ (Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) * c).re
    rw [hmul, Complex.ofReal_re]
    exact norm_nonneg c

end Rotation

end Papers.arxiv_2304_11695
